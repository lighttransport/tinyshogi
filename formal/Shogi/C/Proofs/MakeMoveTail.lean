/-
  R5: `shogi_make_move_internal` move-number field update. The C store at
  offset 100 increments the little-endian move number of the encoded block,
  preserving the rest of the position. Axiom-clean.
-/
import Shogi.C.Proofs.MakeMove
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

theorem readBytes_moveNumber (p : Position) {w T : List UInt8} (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088) (posBlock : Nat) {M : Mem}
    (hm : M posBlock = some (encodeW p w ++ T)) :
    readBytes M posBlock 100 4 = .ok (w.take 4) := by
  unfold readBytes
  rw [hm]
  simp only
  rw [if_pos (by rw [hTlen]; omega)]
  rw [show (encodeW p w ++ T).drop 100 = w ++ ((encode p).drop 112 ++ T) by
    unfold encodeW
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (i := 100)
      (by simp [Shogi.C.encode_length p] : 100 ≤ ((encode p).take 100).length)]
    rw [List.drop_eq_nil_of_le (by simp [Shogi.C.encode_length p] : ((encode p).take 100).length ≤ 100)]
    simp]
  rw [List.take_append_of_le_length (i := 4) (by rw [hw]; omega)]

theorem ev_moveNumber {K : Keys} {s : State} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (hw : w.length = 12) (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hmn : p.moveNumber < 2 ^ 32)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 p.moveNumber) := by
  have hp : EvE Gen.prog s (.field (.var 0) 100) (.ptr posBlock 100) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  apply EvE.load hp
  have hr := readBytes_moveNumber p hw hTlen posBlock hpos
  rw [hwdef] at hr
  simp [load, Ty.size, IntTy.bytes, IntTy.u32, hr, u32]
  rw [List.take_append_of_le_length (i := 4) (by simp [encodeLE] : (encodeLE 4 p.moveNumber).length ≥ 4)]
  have ht : List.take 4 (encodeLE 4 p.moveNumber) = encodeLE 4 p.moveNumber := by
    rw [List.take_eq_self_of_length (by simp [encodeLE])]
  rw [ht]
  simp [encodeLE, decodeLE]
  omega

/-- The side field (offset 96) of the encoded position block, read as `u32`.
    Feeds the `A0c` hypothesis of the fid 41 success path. -/
theorem ev_side {s : State} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 p.side.idx) := by
  have hp : EvE Gen.prog s (.field (.var 0) 96) (.ptr posBlock 96) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  apply EvE.load hp
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hr : readBytes s.mem posBlock 96 4 = .ok (le32 p.side.idx) := by
    unfold readBytes
    rw [hpos]
    simp only
    rw [if_pos (by rw [hTlen]; omega)]
    rw [show (encodeW p w ++ T).drop 96 = (encodeW p w).drop 96 ++ T by
      rw [List.drop_append_of_le_length (i := 96) (by rw [hlen]; omega)]]
    rw [List.take_append_of_le_length (i := 4) (by rw [List.length_drop]; rw [hlen]; omega)]
    exact congrArg Res.ok (encodeW_side_bytes p)
  simp [load, Ty.size, IntTy.bytes, IntTy.u32, hr, u32]
  cases p.side <;> simp [le32, decodeLE, Color.idx]

/-- The `history_length` field (offset 41080) of the position block, read as
    `u64`. Feeds the `A0e` hypothesis of the fid 41 success path; the byte
    read is supplied by `FullRel`. -/
theorem ev_histLen {s : State} {posBlock hl : Nat} {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hr : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl))
    (hhl : hl < 2 ^ 64) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl) := by
  have hp : EvE Gen.prog s (.field (.var 0) 41080) (.ptr posBlock 41080) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  apply EvE.load hp
  simp [load, Ty.size, IntTy.bytes, IntTy.u64, hr, decode_encode8 hl hhl]

/-- Read the `to` field (offset 1) of the encoded move block, as `u8`. -/
theorem ev_move_to {s : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 2 ≤ Bmove.length) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1))
      (.int IntTy.u8 (Bmove.getD 1 0).toNat) := by
  have hp : EvE Gen.prog s (.field (.var 1) 1) (.ptr moveBlock 1) :=
    EvE.field (EvE.var hl1) (by
      have h : 1 ≤ Bmove.length := by omega
      simp [ptrAddN, posPtr', hmove, Nat.zero_add, h])
  apply EvE.load hp
  have hlen : 1 + 1 ≤ Bmove.length := by omega
  have hr : readBytes s.mem moveBlock 1 1 = .ok ((Bmove.drop 1).take 1) := by
    simp [readBytes, hmove, hlen]
  simp only [load, Ty.size, IntTy.bytes, IntTy.u8, hr]
  have hoff : 1 < Bmove.length := by omega
  rw [List.drop_eq_getElem_cons hoff]
  simp only [List.take_succ_cons, List.take_zero]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff]
  simp [decodeLE]

/-- The fid 41 early-reject condition is false, assembled from the five
    component facts of `makeMoveEarly_false_of_fields`. -/
theorem makeMoveEarly_false_of_wellformed {s : State} {posBlock to hl : Nat} {p : Position}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hto_load : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (.int IntTy.u8 to))
    (hto : to < 81)
    (hside : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 p.side.idx))
    (hsv : p.side.idx = 0 ∨ p.side.idx = 1)
    (hmnload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 p.moveNumber))
    (hmn : p.moveNumber + 1 < 2 ^ 32)
    (hhlload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hhl : hl ≤ 4096) :
    EvE Gen.prog s makeMoveEarlyCond (boolVal false) := by
  have h0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, posPtr']
  have h1 : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
      (.const (.int ⟨32, true⟩ 81))) (boolVal false) := by
    have hc : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
        (.int IntTy.i32 to) :=
      EvE.cast hto_load (by simp [evalCast, IntTy.u8, IntTy.i32, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : to < 2 ^ 32)])
    apply EvE.bin hc (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
      boolVal, show ¬ (2147483648 ≤ to) by omega]
    all_goals omega
  have h2 : EvE Gen.prog s (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (boolVal false) := by
    have hsc : EvE Gen.prog s (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.int IntTy.u32 p.side.idx) :=
      EvE.cast hside (by
        simp [evalCast, u32, IntTy.u32, IntTy.modulus]
        rcases hsv with h | h <;> omega)
    have hc0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
        (.int IntTy.u32 0) := by
      apply EvE_of_eval (n := 2)
      simp [evalExpr, evalCast, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
    have hc1 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))
        (.int IntTy.u32 1) := by
      apply EvE_of_eval (n := 2)
      simp [evalExpr, evalCast, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
    have hn0 := ev_ne_u32 hsc hc0
    have hn1 := ev_ne_u32 hsc hc1
    rcases hsv with h | h
    · simpa [h] using ev_land s hn0 hn1
    · simpa [h] using ev_land s hn0 hn1
  have h3 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
      (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2)))
        (.const (.int ⟨32, false⟩ 1)))) (boolVal false) := by
    have hcA : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647)))
        (.int IntTy.u32 2147483647) := by
      apply EvE_of_eval (n := 2)
      simp [evalExpr, evalCast, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus,
        show ¬ (2147483648 ≤ 2147483647) by omega]
    have hmul : EvE Gen.prog s (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2)))
        (.int IntTy.u32 4294967294) :=
      EvE.bin hcA (EvE.const _) (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32,
        IntTy.modulus, Res.bind, Nat.mod_eq_of_lt (by omega : 2147483647 * 2 < 2 ^ 32)])
    have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2)))
        (.const (.int ⟨32, false⟩ 1))) (.int IntTy.u32 4294967295) :=
      EvE.bin hmul (EvE.const _) (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32,
        IntTy.modulus, Res.bind, Nat.mod_eq_of_lt (by omega : 4294967294 + 1 < 2 ^ 32)])
    apply EvE.bin hmnload hadd
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal,
      show ¬ (p.moveNumber = 4294967295) by omega]
  have h4 : EvE Gen.prog s (.bin .gt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal false) := by
    have hc4 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))
        (.int IntTy.u64 4096) := by
      apply EvE_of_eval (n := 2)
      simp [evalExpr, evalCast, IntTy.u64, IntTy.wrap, IntTy.modulus, IntTy.toInt,
        show ¬ (2147483648 ≤ 4096) by omega]
    apply EvE.bin hhlload hc4
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, IntTy.u64,
      show ¬ (4096 < hl) by omega]
  exact makeMoveEarly_false_of_fields h0 h1 h2 h3 h4

/-- The fid 41 early-reject condition is false, assembled directly from the
    encoded position block and the move block (`A0` fully wired). -/
theorem makeMoveEarly_false_of_blocks {K : Keys} {s : State} {posBlock moveBlock hl to : Nat}
    {p : Position} {w T : List UInt8} {Bmove : Block}
    (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 2 ≤ Bmove.length)
    (hbyte : (Bmove.getD 1 0).toNat = to) (hto : to < 81)
    (hrlen : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) (hhl : hl ≤ 4096)
    (hmn : p.moveNumber + 1 < 2 ^ 32) :
    EvE Gen.prog s makeMoveEarlyCond (boolVal false) := by
  have hsv : p.side.idx = 0 ∨ p.side.idx = 1 := by cases p.side <;> simp [Color.idx]
  have hto_load : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1))
      (.int IntTy.u8 to) := by
    have h := ev_move_to hl1 hmove hBlen
    rw [hbyte] at h
    exact h
  exact makeMoveEarly_false_of_wellformed hl0
    hto_load hto
    (ev_side hw hl0 hTlen hpos) hsv
    (ev_moveNumber hw hwdef (by omega) hl0 hTlen hpos) hmn
    (ev_histLen hw hl0 hTlen hpos hrlen (by omega)) hhl

/-- The fid 41 early-reject `ite` skips on the success path, entering the
    store sequence (`A1` fully wired from block-level facts). -/
theorem makeMoveEarlyIte_skip_of_blocks {K : Keys} {s : State} {posBlock moveBlock hl to : Nat}
    {p : Position} {w T : List UInt8} {Bmove : Block}
    (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 2 ≤ Bmove.length)
    (hbyte : (Bmove.getD 1 0).toNat = to) (hto : to < 81)
    (hrlen : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) (hhl : hl ≤ 4096)
    (hmn : p.moveNumber + 1 < 2 ^ 32) :
    ExS Gen.prog s makeMoveEarlyIte .normal s :=
  makeMoveEarlyIte_skip
    (makeMoveEarly_false_of_blocks hw hwdef hl0 hl1 hTlen hpos hmove hBlen hbyte hto
      hrlen hhl hmn)

theorem makeMove_moveNumber_store {K : Keys} {s : State} {posBlock : Nat} {p : Position}
    {w T : List UInt8} (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmn : p.moveNumber + 1 < 2 ^ 32)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 0) 100)
      (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
        (.const (.int ⟨32, false⟩ 1))))) .normal s' ∧
      s'.mem posBlock = some (encodeW p (encodeLE 4 (p.moveNumber + 1) ++
        encodeLE 8 (Position.zobrist K p)) ++ T) := by
  have hp : EvE Gen.prog s (.field (.var 0) 100) (.ptr posBlock 100) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  have hmn0 : p.moveNumber < 2 ^ 32 := by omega
  have hload := ev_moveNumber (K := K) (s := s) (posBlock := posBlock) (p := p)
    (w := w) (T := T) hw hwdef hmn0 hl0 hTlen hpos
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
        (.const (.int ⟨32, false⟩ 1))) (u32 (p.moveNumber + 1)) := by
    apply EvE.bin hload (EvE.const (u32 1))
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal,
      IntTy.modulus, Nat.mod_eq_of_lt hmn]
  have hev : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.field (.var 0) 100))
        (.const (.int ⟨32, false⟩ 1)))) (u32 (p.moveNumber + 1)) := by
    exact EvE.cast hadd (by simp [evalCast, u32, IntTy.u32, IntTy.modulus, IntTy.wrap,
      IntTy.toInt, Nat.mod_eq_of_lt hmn])
  let s' : State := { s with mem := (s.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (p.moveNumber + 1))) }
  have hbs : (encodeLE (IntTy.u32).bytes (p.moveNumber + 1)).length = 4 := by simp [encodeLE, IntTy.bytes, IntTy.u32]
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hp hev hro (by
      change writeBytes s.mem posBlock 100 (encodeLE (IntTy.u32).bytes (p.moveNumber + 1)) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by rw [hTlen]; simp [IntTy.bytes, IntTy.u32, encodeLE])]
      simp [s', Mem.write, hpos, IntTy.bytes, IntTy.u32])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = (encodeW p w ++ T).take 100 ++ encodeLE 4 (p.moveNumber + 1) ++
        (encodeW p w ++ T).drop (100 + 4) by
      simpa [s', hbs, IntTy.u32, IntTy.bytes, encodeLE] using write_some2 posBlock 100 (encodeLE (IntTy.u32).bytes (p.moveNumber + 1)) hpos]
    rw [hwdef]
    simp [encodeW, IntTy.bytes, Shogi.C.encode_length p, List.take_append, List.drop_append, encodeLE]

theorem makeMove_hash_store {K : Keys} {s : State} {posBlock : Nat} {p : Position}
    {w T : List UInt8} (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hl8 : s.locals 8 = some (.int ⟨64, false⟩ (Position.zobrist K p)))
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8)) .normal s' ∧
      s'.mem posBlock = some (encodeW p (encodeLE 4 p.moveNumber ++
        encodeLE 8 (Position.zobrist K p)) ++ T) := by
  let hash := Position.zobrist K p
  have hp : EvE Gen.prog s (.field (.var 0) 104) (.ptr posBlock 104) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  let s' : State := { s with mem := (s.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes hash)) }
  have hbs : (encodeLE (IntTy.u64).bytes hash).length = 8 := by
    simp [encodeLE, IntTy.bytes, IntTy.u64]
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hp (EvE.var hl8) hro (by
      change writeBytes s.mem posBlock 104 (encodeLE (IntTy.u64).bytes hash) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by rw [hTlen]; simp [IntTy.bytes, IntTy.u64, encodeLE])]
      simp [s', Mem.write, hpos, IntTy.bytes, IntTy.u64])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = (encodeW p w ++ T).take 104 ++ encodeLE 8 hash ++
        (encodeW p w ++ T).drop (104 + 8) by
      simpa [s', hbs, IntTy.u64, IntTy.bytes, encodeLE] using
        write_some2 posBlock 104 (encodeLE (IntTy.u64).bytes hash) hpos]
    rw [hwdef]
    simp [encodeW, IntTy.bytes, Shogi.C.encode_length p, List.take_append, List.drop_append, encodeLE]
    rw [List.take_of_length_le (by simp [Shogi.C.encode_length p] : ((encode p).take 100).length ≤ 104)]
    rw [List.drop_eq_nil_of_le (by simp [Shogi.C.encode_length p] : ((encode p).take 100).length ≤ 112)]
    simp [hash]

theorem makeMove_side_store {s : State} {posBlock side : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 100 ≤ B.length)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 0) 96)
      (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .normal s' ∧
      s'.mem posBlock = some (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100) ∧
      s'.locals 0 = s.locals 0 ∧ s'.ro = s.ro ∧
      (∀ x, x ≠ posBlock → s'.mem x = s.mem x) := by
  have hp : EvE Gen.prog s (.field (.var 0) 96) (.ptr posBlock 96) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hBlen]; omega)
  have hconst : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus,
      IntTy.toInt, show ¬ (2147483648 ≤ 1) by omega,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32)]
  have hloadcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (u32 side) := EvE.cast hload (by simp [evalCast, u32, IntTy.u32, IntTy.modulus,
        Nat.mod_eq_of_lt hside])
  have hxor : EvE Gen.prog s (.bin .bxor (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (u32 (side ^^^ 1)) := by
    apply EvE.bin hloadcast hconst
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hside, hside']
  have hev : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (u32 (side ^^^ 1)) := by
    exact EvE.cast hxor (by simp [evalCast, u32, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt hside'])
  let s' : State := { s with mem := (s.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))) }
  have hbs : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  refine ⟨s', ?_, ?_, rfl, rfl, ?_⟩
  · exact ExS.store hp hev hro (by
      change writeBytes s.mem posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.bytes, IntTy.u32])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop (96 + 4) by
      simpa [s', hbs, IntTy.u32, IntTy.bytes, encodeLE] using
        write_some2 posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) hpos]
  · intro x hx
    simp [s', Mem.write_ne hx]

theorem makeMove_history_hash_store {s : State} {posBlock idx : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl41 : s.locals 41 = some (.int IntTy.i64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hidx : idx < 2 ^ 63) (hfit : 120 + 8 * idx + 8 ≤ B.length)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hlenhash : hashBytes.length = 8) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨64, false⟩)
      (.index (.field (.var 0) 120) (.var 41) 8)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) .normal s' ∧
      s'.mem posBlock = some (B.take (120 + 8 * idx) ++ hashBytes ++
        B.drop (120 + 8 * idx + 8)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 120) (.ptr posBlock 120) := by
    exact EvE.field (EvE.var hl0) (by
      have : 120 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hpidx : EvE Gen.prog s (.index (.field (.var 0) 120) (.var 41) 8) (.ptr posBlock (120 + idx * 8)) := by
    exact EvE.index (pb := .ptr posBlock 120) hp0 (EvE.var hl41) (by
      have hto : ({width:=64,signed:=true} : IntTy).toInt idx = idx := by
        simp [IntTy.toInt, show ¬ (2 ^ 63 ≤ idx) by omega]
      have hcond : 0 ≤ (120 : Int) + (idx : Int) * 8 ∧
          (120 : Int) + (idx : Int) * 8 ≤ (B.length : Int) := by omega
      have htoNat : ((120 : Int) + (idx : Int) * 8).toNat = 120 + idx * 8 := by omega
      simp [ptrAdd, hcond, hpos, IntTy.i64, hto, htoNat])
  have hpHash : EvE Gen.prog s (.field (.var 0) 104) (.ptr posBlock 104) := by
    exact EvE.field (EvE.var hl0) (by
      have : 104 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hloadHash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int ⟨64, false⟩ (decodeLE hashBytes)) := by
    apply EvE.load hpHash
    simp [load, Ty.size, IntTy.bytes, IntTy.u64, hhash]
  let s' : State := { s with mem := s.mem.write posBlock (120 + idx * 8) (encodeLE 8 (decodeLE hashBytes)) }
  have henc : encodeLE 8 (decodeLE hashBytes) = hashBytes := by
    rw [← hlenhash]
    exact encodeLE_decodeLE hashBytes
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hpidx hloadHash hro (by
      change writeBytes s.mem posBlock (120 + idx * 8) (encodeLE (IntTy.u64).bytes (decodeLE hashBytes)) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by
        have hlen8 : (encodeLE (IntTy.u64).bytes (decodeLE hashBytes)).length = 8 := by
          simp [encodeLE, IntTy.bytes, IntTy.u64]
        rw [hlen8]
        simpa [Nat.mul_comm] using hfit)]
      simp [s', Mem.write, hpos, IntTy.u64, IntTy.bytes, henc])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take (120 + idx * 8) ++ encodeLE 8 (decodeLE hashBytes) ++
        B.drop (120 + idx * 8 + 8) by
      simpa [s', henc, hlenhash, IntTy.u64, IntTy.bytes] using
        write_some2 posBlock (120 + idx * 8) (encodeLE (IntTy.u64).bytes (decodeLE hashBytes)) hpos]
    rw [henc]
    simp [Nat.mul_comm]

theorem makeMove_history_byte_store {s : State} {posBlock idx off v : Nat} {B : Block} {ev : Expr}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl41 : s.locals 41 = some (.int IntTy.i64 idx))
    (hidx : idx < 2 ^ 63) (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : off + idx < B.length) (hv : EvE Gen.prog s ev (u8 v)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨8, false⟩) (.index (.field (.var 0) off) (.var 41) 1) ev) .normal s' ∧
      s'.mem posBlock = some (B.take (off + idx) ++ [UInt8.ofNat v] ++ B.drop (off + idx + 1)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      have : off ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hidxpath : EvE Gen.prog s (.index (.field (.var 0) off) (.var 41) 1) (.ptr posBlock (off + idx)) := by
    exact EvE.index (pb := .ptr posBlock off) hp0 (EvE.var hl41) (by
      have hto : ({width:=64,signed:=true} : IntTy).toInt idx = idx := by
        simp [IntTy.toInt, show ¬ (2 ^ 63 ≤ idx) by omega]
      have hcond : 0 ≤ (off : Int) + (idx : Int) ∧ (off : Int) + (idx : Int) ≤ (B.length : Int) := by omega
      have htoNat : ((off : Int) + (idx : Int)).toNat = off + idx := by omega
      simp [ptrAdd, IntTy.i64, hto, hcond, hpos, htoNat])
  let s' : State := { s with mem := (s.mem.write posBlock (off + idx) (encodeLE (IntTy.u8).bytes v)) }
  have hbs : (encodeLE (IntTy.u8).bytes v).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hidxpath hv hro (by
      change writeBytes s.mem posBlock (off + idx) (encodeLE (IntTy.u8).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u8, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take (off + idx) ++ encodeLE 1 v ++ B.drop (off + idx + 1) by
      simpa [s', hbs, IntTy.u8, IntTy.bytes, encodeLE] using
        write_some2 posBlock (off + idx) (encodeLE (IntTy.u8).bytes v) hpos]
    congr 1
    have hv' : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
      rw [← UInt8.toNat_inj]
      simp
    simpa [encodeLE] using hv'

theorem makeMove_board_store {s : State} {posBlock sq v : Nat} {B : Block} {ev : Expr} {j : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hlsq : s.locals j = some (u8 sq))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hfit : sq < B.length)
    (hv : EvE Gen.prog s ev (u8 v)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var j) 1) ev) .normal s' ∧
      s'.mem posBlock = some (B.take sq ++ [UInt8.ofNat v] ++ B.drop (sq + 1)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr posBlock 0) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos])
  have hpidx : EvE Gen.prog s (.index (.field (.var 0) 0) (.var j) 1) (.ptr posBlock sq) := by
    exact EvE.index (pb := .ptr posBlock 0) hp0 (EvE.var hlsq) (by
      simp [ptrAdd, ptrAddN, IntTy.u8, IntTy.toInt, hpos]
      omega)
  let s' : State := { s with mem := (s.mem.write posBlock sq (encodeLE (IntTy.u8).bytes v)) }
  have hbs : (encodeLE (IntTy.u8).bytes v).length = 1 := by simp [encodeLE, IntTy.bytes, IntTy.u8]
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hpidx hv hro (by
      change writeBytes s.mem posBlock sq (encodeLE (IntTy.u8).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u8, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take sq ++ encodeLE 1 v ++ B.drop (sq + 1) by
      simpa [s', hbs, IntTy.u8, IntTy.bytes, encodeLE] using
        write_some2 posBlock sq (encodeLE (IntTy.u8).bytes v) hpos]
    congr 1
    have hv' : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
      rw [← UInt8.toNat_inj]
      simp
    simpa [encodeLE] using hv'

theorem makeMove_hand_store {s : State} {posBlock cidx i v off : Nat} {B : Block} {ev : Expr}
    {jc ji : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hlc : s.locals jc = some (u8 cidx)) (hli : s.locals ji = some (u8 i))
    (hoff : off = 81 + 7 * cidx + i)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hfit : off < B.length)
    (hv : EvE Gen.prog s ev (u8 v)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var jc) 7) (.var ji) 1) ev) .normal s' ∧
      s'.mem posBlock = some (B.take off ++ [UInt8.ofNat v] ++ B.drop (off + 1)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 81) (.ptr posBlock 81) := by
    exact EvE.field (EvE.var hl0) (by
      have : 81 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hp1 : EvE Gen.prog s (.index (.field (.var 0) 81) (.var jc) 7) (.ptr posBlock (81 + cidx * 7)) := by
    exact EvE.index (pb := .ptr posBlock 81) hp0 (EvE.var hlc) (by
      simp [ptrAdd, ptrAddN, IntTy.u8, IntTy.toInt, hpos]
      omega)
  have hp2 : EvE Gen.prog s (.index (.index (.field (.var 0) 81) (.var jc) 7) (.var ji) 1)
      (.ptr posBlock off) := by
    exact EvE.index (pb := .ptr posBlock (81 + cidx * 7)) hp1 (EvE.var hli) (by
      have hle : 81 + cidx * 7 + i ≤ B.length := by
        rw [Nat.mul_comm cidx 7]
        rw [← hoff]
        exact Nat.le_of_lt hfit
      simp [ptrAdd, ptrAddN, IntTy.u8, IntTy.toInt, hpos]
      rw [if_pos hle]
      rw [Nat.mul_comm 7 cidx] at hoff
      rw [← hoff])
  let s' : State := { s with mem := (s.mem.write posBlock off (encodeLE (IntTy.u8).bytes v)) }
  have hbs : (encodeLE (IntTy.u8).bytes v).length = 1 := by simp [encodeLE, IntTy.bytes, IntTy.u8]
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hp2 hv hro (by
      change writeBytes s.mem posBlock off (encodeLE (IntTy.u8).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u8, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take off ++ encodeLE 1 v ++ B.drop (off + 1) by
      simpa [s', hbs, IntTy.u8, IntTy.bytes, encodeLE] using
        write_some2 posBlock off (encodeLE (IntTy.u8).bytes v) hpos]
    congr 1
    have hv' : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
      rw [← UInt8.toNat_inj]
      simp
    simpa [encodeLE] using hv'

theorem shogi_make_move_prologue {s : State} {posBlock moveBlock n : Nat} {Bmove : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0)
    (hfresh : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 2 (.var 1)) (.seq (.alloc 1 5)
        (.memcpy (.var 1) (.var 2) (.const (.int ⟨64, false⟩ 5))))) .normal s' ∧
      s'.mem n = some (Bmove.take 5) ∧ s'.locals 0 = s.locals 0 ∧
      s'.locals 1 = some (posPtr' n) ∧ s'.ro = false := by
  let s1 : State := { s with locals := s.locals.upd 2 (posPtr' moveBlock) }
  have hset2 : ExS Gen.prog s (.set 2 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hfresh
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl2s2 : s2.locals 2 = some (posPtr' moveBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hfresh.2.1]
  have hmvB : s2.mem moveBlock = some Bmove := by
    have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
    simp [s2, s1, Mem.upd_ne hmove0,
      Mem.upd_ne (by omega : moveBlock ≠ n), hmove]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (Bmove.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 2)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (bytes := Bmove.take 5) (hd := EvE.var hl1s2) (hs := EvE.var hl2s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
      have hne : ¬ n = moveBlock := by omega
      simp [posPtr', hne]
    · simp [readBytes, hmvB, hBlen]
    · simpa [m3] using (writeBytes_ok hnew (by simp [hBlen] : 0 + (Bmove.take 5).length ≤
          (List.replicate 5 (0 : UInt8)).length))
  let s3 : State := { s2 with mem := m3 }
  refine ⟨s3, ?_, ?_, ?_, ?_, hro2⟩
  · exact ExS.seq hset2 (ExS.seq halloc hmemcpy)
  · change m3 n = some (Bmove.take 5)
    have hlenbs : (Bmove.take 5).length = 5 := by simp [hBlen]
    rw [show m3 n = (List.replicate 5 (0 : UInt8)).take 0 ++ Bmove.take 5 ++
        (List.replicate 5 (0 : UInt8)).drop (0 + (Bmove.take 5).length) by
      simpa [m3, hlenbs] using write_some2 n 0 (Bmove.take 5) hnew]
    simp [hBlen]
  · simp [s3, s2, s1, Locals.upd]
  · simp [s3, s2, Locals.upd]

theorem shogi_make_move_calls_internal {s : State} {posBlock moveBlock n : Nat} {Bmove : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0)
    (hfresh : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (h41 : ∀ (m : Mem), ExS Gen.prog
      ⟨frameLocals Gen.shogi_make_move_internal.params
         [posPtr' posBlock, posPtr' n, u8 1, u8 1], m, false⟩
      Gen.shogi_make_move_internal.body (.ret (some (u8 1))) sF) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move.body (.ret (some (u8 1))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (posPtr' moveBlock) }
  have hset2 : ExS Gen.prog s (.set 2 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hfresh
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl2s2 : s2.locals 2 = some (posPtr' moveBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hfresh.2.1]
  have hmvB : s2.mem moveBlock = some Bmove := by
    have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
    simp [s2, s1, Mem.upd_ne hmove0, Mem.upd_ne (by omega : moveBlock ≠ n), hmove]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let s3 : State := { s2 with mem := s2.mem.write n 0 (Bmove.take 5) }
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 2)
      (.const (.int ⟨64, false⟩ 5))) .normal s3 := by
    apply ExS.memcpy (bytes := Bmove.take 5) (hd := EvE.var hl1s2) (hs := EvE.var hl2s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
      have hne : ¬ n = moveBlock := by omega
      simp [posPtr', hne]
    · simp [readBytes, hmvB, hBlen]
    · simpa [s3] using (writeBytes_ok hnew (by simp [hBlen] : 0 + (Bmove.take 5).length ≤
          (List.replicate 5 (0 : UInt8)).length))
  have hl0s3 : s3.locals 0 = s.locals 0 := by simp [s3, s2, s1, Locals.upd]
  have hro3 : s3.ro = false := by simpa [s3, s2] using hro
  have hargs : EvArgs Gen.prog s3
      [(.var 0), (.var 1),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))]
      [posPtr' posBlock, posPtr' n, u8 1, u8 1] := by
    refine EvArgs.cons (EvE.var (hl0s3.trans hl0)) ?_
    refine EvArgs.cons (EvE.var (by simpa [s3] using hl1s2)) ?_
    refine EvArgs.cons ?_ ?_
    · apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, u8, IntTy.u8,
        IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
    refine EvArgs.cons ?_ EvArgs.nil
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, u8, IntTy.u8,
      IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  let s4 : State := { s3 with mem := sF.mem, locals := s3.locals.upd 3 (u8 1) }
  have hcall : ExS Gen.prog s3 (.call (some 3) 41
      [(.var 0), (.var 1),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))]) .normal s4 := by
    have h41' : ExS Gen.prog ⟨frameLocals Gen.shogi_make_move_internal.params
        [posPtr' posBlock, posPtr' n, u8 1, u8 1], s3.mem, s3.ro⟩
        Gen.shogi_make_move_internal.body (.ret (some (u8 1))) sF := by
      rw [hro3]
      simpa using h41 s3.mem
    simpa [s4] using ExS.call_dst (p := Gen.prog) (d := 3) (f := 41)
      hargs rfl rfl h41'
  have hret : ExS Gen.prog s4 (.ret (some (.var 3))) (.ret (some (u8 1))) s4 :=
    ExS.ret (EvE.var (by simp [s4, Locals.upd]))
  refine ⟨s4, ?_⟩
  exact ExS.seq hset2 (ExS.seq halloc (ExS.seq hmemcpy (ExS.seq hcall hret)))

def undoEarlyCond : Expr :=
  (.lor (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 2) (.const .null)))

theorem undoEarly_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s undoEarlyCond (boolVal true) := by
  unfold undoEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  exact EvE.lor_true hA (by simp [truthy, boolVal])

theorem undoEarly_null_reject {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s
      (.ite undoEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold undoEarlyCond
  apply ExS.ite (bc := true) (undoEarly_null hl0) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

theorem undoEarly_undoNull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl2 : s.locals 2 = some .null) :
    EvE Gen.prog s undoEarlyCond (boolVal true) := by
  unfold undoEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 2) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl2, boolVal]
  exact EvE.lor_false hA (by rfl) hB (by rfl)

theorem undoEarly_undoNull_reject {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl2 : s.locals 2 = some .null) :
    ExS Gen.prog s
      (.ite undoEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold undoEarlyCond
  apply ExS.ite (bc := true) (undoEarly_undoNull hl0 hl2) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

/-- Early-reject condition of `shogi_unmake_move` (fid 46). -/
def unmakeEarlyCond : Expr :=
  (.lor (.lor (.bin .eq none (.var 0) (.const .null))
              (.bin .eq none (.var 1) (.const .null)))
        (.bin .eq (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 11)))
          (.const (.int ⟨32, true⟩ 0))))

theorem unmakeEarly_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s unmakeEarlyCond (boolVal true) := by
  unfold unmakeEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  exact EvE.lor_true (EvE.lor_true hA (by simp [truthy, boolVal])) (by simp [truthy, boolVal])

theorem unmakeEarly_null_reject {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s
      (.ite unmakeEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold unmakeEarlyCond
  apply ExS.ite (bc := true) (unmakeEarly_null hl0) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

theorem unmakeEarly_undoNull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) :
    EvE Gen.prog s unmakeEarlyCond (boolVal true) := by
  unfold unmakeEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  exact EvE.lor_true (EvE.lor_false hA (by rfl) hB (by rfl)) (by rfl)

theorem unmakeEarly_undoNull_reject {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) :
    ExS Gen.prog s
      (.ite unmakeEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold unmakeEarlyCond
  apply ExS.ite (bc := true) (unmakeEarly_undoNull hl0 hl1) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

theorem search_null_move_null {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s Gen.shogi_search_null_move.body (.ret none) s := by
  have hcond : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hite : ExS Gen.prog s (.ite (.bin .eq none (.var 0) (.const .null))
      (.ret none) .skip) (.ret none) s := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    exact ExS.ret_none
  simpa [Gen.shogi_search_null_move] using (ExS.seq_ret hite)

theorem shogi_make_move_undo_calls_internal {s : State} {posBlock moveBlock n : Nat} {Bmove : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl2 : s.locals 2 = some (.ptr 8197 0))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0)
    (hfresh : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (h43 : ∀ (m : Mem), ∃ sF, ExS Gen.prog
      ⟨frameLocals Gen.shogi_make_move_undo_internal.params
         [posPtr' posBlock, posPtr' n, .ptr 8197 0, u8 1, u8 1], m, false⟩
      Gen.shogi_make_move_undo_internal.body (.ret (some (u8 1))) sF) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo.body (.ret (some (u8 1))) sF := by
  let s1 : State := { s with locals := s.locals.upd 3 (posPtr' moveBlock) }
  have hset3 : ExS Gen.prog s (.set 3 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hfresh
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl3s2 : s2.locals 3 = some (posPtr' moveBlock) := by simp [s2, s1, Locals.upd]
  have hl0s2 : s2.locals 0 = s.locals 0 := by simp [s2, s1, Locals.upd]
  have hl2s2 : s2.locals 2 = some (.ptr 8197 0) := by
    simpa [s2, s1, Locals.upd] using hl2
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq]
  have hmvB : s2.mem moveBlock = some Bmove := by
    have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
    simp [s2, s1, Mem.upd_ne hmove0, Mem.upd_ne (by omega : moveBlock ≠ n), hmove]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let s3 : State := { s2 with mem := s2.mem.write n 0 (Bmove.take 5) }
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 3)
      (.const (.int ⟨64, false⟩ 5))) .normal s3 := by
    apply ExS.memcpy (bytes := Bmove.take 5) (hd := EvE.var hl1s2) (hs := EvE.var hl3s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
      have hne : ¬ n = moveBlock := by omega
      simp [posPtr', hne]
    · simp [readBytes, hmvB, hBlen]
    · simpa [s3] using (writeBytes_ok hnew (by simp [hBlen] : 0 + (Bmove.take 5).length ≤
          (List.replicate 5 (0 : UInt8)).length))
  have hargs : EvArgs Gen.prog s3
      [(.var 0), (.var 1), (.var 2),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))]
      [posPtr' posBlock, posPtr' n, .ptr 8197 0, u8 1, u8 1] := by
    refine EvArgs.cons (EvE.var ((hl0s2.trans hl0) : s3.locals 0 = some (posPtr' posBlock))) ?_
    refine EvArgs.cons (EvE.var (by simpa [s3] using hl1s2)) ?_
    refine EvArgs.cons (EvE.var (by simpa [s3] using hl2s2)) ?_
    refine EvArgs.cons ?_ ?_
    · apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, u8, IntTy.u8,
        IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
    refine EvArgs.cons ?_ EvArgs.nil
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, u8, IntTy.u8,
      IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  obtain ⟨sF, hbody⟩ := h43 s3.mem
  have hcall : ExS Gen.prog s3 (.call (some 4) 43
      [(.var 0), (.var 1), (.var 2),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))]) .normal
      { s3 with mem := sF.mem, locals := s3.locals.upd 4 (u8 1) } := by
    have hb : ExS Gen.prog ⟨frameLocals Gen.shogi_make_move_undo_internal.params
        [posPtr' posBlock, posPtr' n, .ptr 8197 0, u8 1, u8 1], s3.mem, s3.ro⟩
        Gen.shogi_make_move_undo_internal.body (.ret (some (u8 1))) sF := by
      have hro3 : s3.ro = false := by simpa [s3, s2] using hro
      rw [hro3]
      simpa using hbody
    simpa using ExS.call_dst (p := Gen.prog) (d := 4) (f := 43) hargs rfl rfl hb
  let s4 : State := { s3 with mem := sF.mem, locals := s3.locals.upd 4 (u8 1) }
  have hret : ExS Gen.prog s4 (.ret (some (.var 4))) (.ret (some (u8 1))) s4 :=
    ExS.ret (EvE.var (by simp [s4, Locals.upd]))
  refine ⟨s4, ?_⟩
  exact ExS.seq hset3 (ExS.seq halloc (ExS.seq hmemcpy (ExS.seq hcall hret)))

/-- Early-reject condition of `shogi_make_move_undo_fast` (fid 45). -/
def fastUndoEarlyCond : Expr :=
  (.lor (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 2) (.const .null)))

theorem fastUndoEarly_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s fastUndoEarlyCond (boolVal true) := by
  unfold fastUndoEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  exact EvE.lor_true hA (by simp [truthy, boolVal])

theorem fastUndoEarly_null_reject {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s
      (.ite fastUndoEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold fastUndoEarlyCond
  apply ExS.ite (bc := true) (fastUndoEarly_null hl0) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

theorem fastUndoEarly_undoNull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl2 : s.locals 2 = some .null) :
    EvE Gen.prog s fastUndoEarlyCond (boolVal true) := by
  unfold fastUndoEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 2) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl2, boolVal]
  exact EvE.lor_false hA (by rfl) hB (by rfl)

theorem fastUndoEarly_undoNull_reject {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl2 : s.locals 2 = some .null) :
    ExS Gen.prog s
      (.ite fastUndoEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold fastUndoEarlyCond
  apply ExS.ite (bc := true) (fastUndoEarly_undoNull hl0 hl2) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

/-- `FullRel` is invariant under changes to blocks other than the live one. -/
theorem FullRel.frame {M M' : Mem} {b : Nat} {K : Keys} {g : Game}
    (h : FullRel M b K g) (hb : M' b = M b)
    (hother : ∀ x, x ≠ b → M' x = M x) : FullRel M' b K g := by
  rcases h with ⟨hmn, hh, ⟨T, hT⟩, hlen, hhist, hmover, hcheck⟩
  refine ⟨hmn, hh, ⟨T, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hb]; exact hT
  · simpa [readBytes, hb] using hlen
  · intro j hj1 hj2
    simpa [readBytes, hb] using hhist j hj1 hj2
  · intro j hj1 hj2
    simpa [readBytes, hb] using hmover j hj1 hj2
  · intro j hj1 hj2
    simpa [readBytes, hb] using hcheck j hj1 hj2

theorem makeMove_histlen_store {s : State} {posBlock len : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 41080 + 8 ≤ B.length)
    (hlen : len + 1 < 2 ^ 64)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 len)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 0) 41080)
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
        (.const (.int ⟨64, false⟩ 1))))) .normal s' ∧
      s'.mem posBlock = some (B.take 41080 ++ encodeLE 8 (len + 1) ++ B.drop 41088) := by
  have hp : EvE Gen.prog s (.field (.var 0) 41080) (.ptr posBlock 41080) := by
    exact EvE.field (EvE.var hl0) (by
      have : 41080 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hc : EvE Gen.prog s (.const (.int ⟨64, false⟩ 1)) (.int IntTy.u64 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, IntTy.u64]
  have hadd : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.const (.int ⟨64, false⟩ 1))) (.int IntTy.u64 (len + 1)) := by
    apply EvE.bin hload hc
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, boolVal,
      Nat.mod_eq_of_lt hlen]
  have hev : EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.const (.int ⟨64, false⟩ 1)))) (.int IntTy.u64 (len + 1)) := by
    exact EvE.cast hadd (by simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt hlen])
  let s' : State := { s with mem := (s.mem.write posBlock 41080 (encodeLE (IntTy.u64).bytes (len + 1))) }
  have hbs : (encodeLE (IntTy.u64).bytes (len + 1)).length = 8 := by
    simp [encodeLE, IntTy.bytes, IntTy.u64]
  refine ⟨s', ?_, ?_⟩
  · exact ExS.store hp hev hro (by
      change writeBytes s.mem posBlock 41080 (encodeLE (IntTy.u64).bytes (len + 1)) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u64, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take 41080 ++ encodeLE 8 (len + 1) ++ B.drop 41088 by
      simpa [s', hbs, IntTy.u64, IntTy.bytes, encodeLE] using
        write_some2 posBlock 41080 (encodeLE (IntTy.u64).bytes (len + 1)) hpos]

theorem encodeW_take114 (p : Position) {w : List UInt8} (hw : w.length = 12) :
    (encodeW p w).take 114 = (encode p).take 100 ++ w ++
      [kingByte p .black, kingByte p .white] := by
  rw [encodeW]
  rw [encode_drop112]
  rw [List.take_eq_self_of_length (by simp [hw, Shogi.C.encode_length p] : ((encode p).take 100 ++ w ++
    [kingByte p .black, kingByte p .white]).length = 114)]

theorem encodeW_play_prefix (p : Position) (hS : p.Shaped) (hK : KingsUnique p)
    {s d : Square} {pr : Bool} {pc : Piece}
    (hpc : p.pieceAt s = some pc) (hcol : pc.color = p.side)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩)
    (mn hash : Nat) (hwmn : (encodeLE 4 mn).length = 4) (hwhash : (encodeLE 8 hash).length = 8) :
    (encodeW (p.play (.normal s d pr)) (encodeLE 4 mn ++ encodeLE 8 hash)).take 114 =
      (encode (p.play (.normal s d pr))).take 100 ++ encodeLE 4 mn ++ encodeLE 8 hash ++
        [kingByte (p.play (.normal s d pr)) .black, kingByte (p.play (.normal s d pr)) .white] := by
  exact encodeW_take114 _ (by simp [encodeLE])

theorem encodeW_play_normal_full (p : Position) (hS : p.Shaped) (hK : KingsUnique p)
    {s d : Square} {pr : Bool} {pc : Piece}
    (hpc : p.pieceAt s = some pc) (hcol : pc.color = p.side)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩)
    (mn hash : Nat) :
    encodeW (p.play (.normal s d pr)) (encodeLE 4 mn ++ encodeLE 8 hash) =
      (encode (p.play (.normal s d pr))).take 100 ++ encodeLE 4 mn ++ encodeLE 8 hash ++
        [kingByte (p.play (.normal s d pr)) .black, kingByte (p.play (.normal s d pr)) .white] := by
  rw [encodeW]
  rw [encode_drop112]
  simp [List.append_assoc]

theorem encodeW_play_drop_full (p : Position) (hS : p.Shaped) {t : PieceType} {d : Square} {i : Fin 7}
    (hi : t.handIndex = some i) (hd : p.pieceAt d = none)
    (mn hash : Nat) :
    encodeW (p.play (.drop t d)) (encodeLE 4 mn ++ encodeLE 8 hash) =
      (encode (p.play (.drop t d))).take 100 ++ encodeLE 4 mn ++ encodeLE 8 hash ++
        [kingByte (p.play (.drop t d)) .black, kingByte (p.play (.drop t d)) .white] := by
  rw [encodeW]
  rw [encode_drop112]
  simp [List.append_assoc]

/-- A block with the encoded position and the initial history fields is
    `FullRel` for `Game.init p`. -/
theorem fullRel_init_of_fields (K : Keys) {M : Mem} {b : Nat} {p : Position}
    {T : List UInt8}
    (hblock : M b = some (encodeW p (encodeLE 4 p.moveNumber ++
      encodeLE 8 (Position.zobrist K p)) ++ T))
    (hmn : p.moveNumber < 2 ^ 32) (hh : Position.zobrist K p < 2 ^ 64)
    (hlen : readBytes M b Gen.off_history_length 8 = .ok (encodeLE 8 1))
    (hhist : readBytes M b Gen.off_history 8 = .ok (encodeLE 8 (Position.zobrist K p)))
    (hmv : readBytes M b Gen.off_history_mover 1 = .ok (encodeLE 1 2))
    (hck : readBytes M b Gen.off_history_check 1 = .ok (encodeLE 1 0)) :
    FullRel M b K (Game.init p) := by
  apply FullRel.of_parts (K := K) (g := Game.init p) hmn hh
  · exact ⟨T, hblock⟩
  · simpa [Game.init, maxHistory] using hlen
  · intro j hj1 hj2
    have hj0 : j = 0 := by simp [Game.init] at hj1; omega
    subst j
    simpa [Game.init, zobrist_keyPos_key] using hhist
  · intro j hj1 hj2
    have hj0 : j = 0 := by simp [Game.init] at hj1; omega
    subst j
    simpa [Game.init, moverByte] using hmv
  · intro j hj1 hj2
    have hj0 : j = 0 := by simp [Game.init] at hj1; omega
    subst j
    simpa [Game.init] using hck

theorem makeMove_hash_xor_store {s : State} {posBlock hash key : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 104 + 8 ≤ B.length)
    (hhash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 hash)) (hhashlt : hash < 2 ^ 64) (hkeylt : key < 2 ^ 64)
    (hnew : hash ^^^ key < 2 ^ 64)
    (hkey : load s.mem (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 key)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 0) 104)
      (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))) .normal s' ∧
      s'.mem posBlock = some (B.take 104 ++ encodeLE 8 (hash ^^^ key) ++ B.drop 112) ∧
      readBytes s'.mem posBlock 96 4 = readBytes s.mem posBlock 96 4 ∧
      readBytes s'.mem posBlock 104 8 = .ok (encodeLE 8 (hash ^^^ key)) ∧
      readBytes s'.mem posBlock 96 4 = readBytes s.mem posBlock 96 4 := by
  have hp : EvE Gen.prog s (.field (.var 0) 104) (.ptr posBlock 104) := by
    exact EvE.field (EvE.var hl0) (by
      have : 104 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hpG : EvE Gen.prog s (.const (.ptr 8199 0)) (.ptr 8199 0) := EvE.const _
  have hloadKey : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0)))
      (.int IntTy.u64 key) := EvE.load hpG hkey
  have hhashcast : EvE Gen.prog s (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
      (.int IntTy.u64 hash) := EvE.cast hhash (by simp [evalCast, IntTy.u64, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : hash < 2 ^ 64)])
  have hxor : EvE Gen.prog s (.bin .bxor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))) (.int IntTy.u64 (hash ^^^ key)) := by
    have hkeycast : EvE Gen.prog s (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))
        (.int IntTy.u64 key) := EvE.cast hloadKey (by simp [evalCast, IntTy.u64, IntTy.modulus,
          Nat.mod_eq_of_lt hkeylt])
    apply EvE.bin hhashcast hkeycast
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, boolVal,
      Nat.mod_eq_of_lt hnew]
  have hev : EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0)))))) (.int IntTy.u64 (hash ^^^ key)) := by
    exact EvE.cast hxor (by simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt hnew])
  let s' : State := { s with mem := (s.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes (hash ^^^ key))) }
  have hbs : (encodeLE (IntTy.u64).bytes (hash ^^^ key)).length = 8 := by
    simp [encodeLE, IntTy.bytes, IntTy.u64]
  have hread96 : readBytes s'.mem posBlock 96 4 = readBytes s.mem posBlock 96 4 := by
    change readBytes (s.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes (hash ^^^ key))) posBlock 96 4 = _
    exact readBytes_write_disjoint hpos (by rw [hbs]; simp [IntTy.u64, IntTy.bytes]; omega)
      (Or.inl (by omega))
  have hread104 : readBytes s'.mem posBlock 104 8 = .ok (encodeLE 8 (hash ^^^ key)) := by
    change readBytes (s.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes (hash ^^^ key))) posBlock 104 8 = _
    have hw := readBytes_write_window (o := 104) (bs := encodeLE (IntTy.u64).bytes (hash ^^^ key))
      (o' := 104) (k := 8) hpos (by rw [hbs]; simp [IntTy.u64, IntTy.bytes]; omega)
      (by constructor <;> omega)
    rw [show 104 - 104 = 0 by omega, List.drop_zero] at hw
    have htake : List.take 8 (encodeLE (IntTy.u64).bytes (hash ^^^ key)) =
        encodeLE 8 (hash ^^^ key) := by
      rw [List.take_eq_self_of_length hbs]
      simp [IntTy.u64, IntTy.bytes]
    rw [htake] at hw
    simpa [IntTy.u64, IntTy.bytes] using hw
  refine ⟨s', ?_, ?_, hread96, hread104, hread96⟩
  · exact ExS.store hp hev hro (by
      change writeBytes s.mem posBlock 104 (encodeLE (IntTy.u64).bytes (hash ^^^ key)) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u64, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take 104 ++ encodeLE 8 (hash ^^^ key) ++ B.drop (104 + 8) by
      simpa [s', hbs, IntTy.u64, IntTy.bytes, encodeLE] using
        write_some2 posBlock 104 (encodeLE (IntTy.u64).bytes (hash ^^^ key)) hpos]

theorem read96_after_side (B : List UInt8) (side : Nat) (hfit : 100 ≤ B.length) :
    List.take 4 (List.drop 96 (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100)) =
      encodeLE 4 (side ^^^ 1) := by
  have hlen96 : (B.take 96).length = 96 := by
    simp [Nat.min_eq_left (by omega : 96 ≤ B.length)]
  rw [List.drop_append_of_le_length (i := 96)
    (by simp [List.length_take, Nat.min_eq_left (by omega : 96 ≤ B.length), encodeLE])]
  rw [List.drop_append_of_le_length (l₁ := B.take 96) (l₂ := encodeLE 4 (side ^^^ 1))
    (i := 96) (by rw [hlen96]; omega)]
  rw [List.drop_eq_nil_of_le (by omega : (B.take 96).length ≤ 96)]
  simp
  rw [List.take_append_of_le_length (i := 4) (by simp [encodeLE] : (encodeLE 4 (side ^^^ 1)).length ≥ 4)]
  rw [List.take_eq_self_of_length (by simp [encodeLE] : (encodeLE 4 (side ^^^ 1)).length = 4)]

theorem drop104_of_side_store (B : List UInt8) (side : Nat) (hfit : 100 ≤ B.length) :
    (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 104 = B.drop 104 := by
  have hlen : (B.take 96 ++ encodeLE 4 (side ^^^ 1)).length = 100 := by
    simp [List.length_take, Nat.min_eq_left (by omega : 96 ≤ B.length), encodeLE]
  rw [show B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100 =
      (B.take 96 ++ encodeLE 4 (side ^^^ 1)) ++ B.drop 100 by simp [List.append_assoc]]
  rw [List.drop_append]
  have hmin : min 96 B.length = 96 := by omega
  rw [hlen]
  simp [List.drop_drop, hmin, encodeLE]

theorem search_null_move_success {s : State} {posBlock side hash key : Nat} {B : List UInt8}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfitS : 100 ≤ B.length) (hfitH : 104 + 8 ≤ B.length)
    (hside0 : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hhash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 hash)) (hhashlt : hash < 2 ^ 64) (hnew : hash ^^^ key < 2 ^ 64)
    (hkey : load s.mem (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 key))
    (hkeylt : key < 2 ^ 64)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hglob : posBlock ≠ 8199) :
    ∃ sF, ExS Gen.prog s Gen.shogi_search_null_move.body .normal sF ∧
      readBytes sF.mem posBlock 96 4 = .ok (encodeLE 4 (side ^^^ 1)) ∧
      readBytes sF.mem posBlock 104 8 = .ok (encodeLE 8 (hash ^^^ key)) := by
  have hcond : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal, posPtr']
  have hskip : ExS Gen.prog s (.ite (.bin .eq none (.var 0) (.const .null)) (.ret none) .skip)
      .normal s := by
    apply ExS.ite (bc := false) hcond (by simp [truthy, boolVal])
    exact ExS.skip
  let s1 := Classical.choose (makeMove_side_store hl0 hro hpos hfitS hside0 hside' hloadSide)
  have hs1 := Classical.choose_spec (makeMove_side_store hl0 hro hpos hfitS hside0 hside' hloadSide)
  have hstS : ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 0) 96)
      (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .normal s1 := hs1.1
  have hblockS : s1.mem posBlock = some (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100) := by
    exact hs1.2.1
  have hl0S : s1.locals 0 = s.locals 0 := by exact hs1.2.2.1
  have hroS : s1.ro = s.ro := by exact hs1.2.2.2.1
  have hframeS : ∀ x, x ≠ posBlock → s1.mem x = s.mem x := by exact hs1.2.2.2.2
  have hlenNew : (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).length = B.length := by
    have hbs4 : (encodeLE 4 (side ^^^ 1)).length = 4 := by simp [encodeLE]
    simp [List.length_append, hbs4]
    omega
  have hpH : EvE Gen.prog s1 (.field (.var 0) 104) (.ptr posBlock 104) := by
    exact EvE.field (EvE.var (hl0S.trans hl0)) (by
      have : 104 ≤ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).length := by
        rw [hlenNew]; omega
      simpa [ptrAddN, posPtr', hblockS] using this)
  have hloadEq : load s.mem (.int ⟨64, false⟩) (.ptr posBlock 104) =
      .ok (.int IntTy.u64 hash) := by
    obtain ⟨K0, hK0⟩ := hhash
    have hh := hK0 (K0 + 10) (by omega)
    have hh' := hh
    simp [evalExpr, hl0, posPtr', ptrAddN, Res.bind_eq, Res.bind_ok, hpos, hfitH] at hh'
    rw [if_pos (by omega : 104 ≤ B.length)] at hh'
    simpa [Res.bind_eq, Res.bind_ok] using hh'
  have hdrop104 := drop104_of_side_store B side hfitS
  have hread1 : readBytes s1.mem posBlock 104 8 = readBytes s.mem posBlock 104 8 := by
    simp only [readBytes, hblockS, hpos]
    rw [if_pos (by rw [hlenNew]; omega)]
    rw [if_pos hfitH]
    rw [hdrop104]
  have hloadHash1 : EvE Gen.prog s1 (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 hash) := by
    apply EvE.load hpH
    simp [load, Ty.size, IntTy.bytes, IntTy.u64]
    rw [hread1]
    exact hloadEq
  have hkey1 : load s1.mem (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 key) := by
    rw [load, readBytes, hframeS 8199 (Ne.symm hglob)]
    exact hkey
  let s2 := Classical.choose (makeMove_hash_xor_store (hl0S.trans hl0) (hroS.trans hro) hblockS
    (by rw [hlenNew]; exact hfitH) hloadHash1 hhashlt hkeylt hnew hkey1)
  have hs2 := Classical.choose_spec (makeMove_hash_xor_store (hl0S.trans hl0) (hroS.trans hro) hblockS
    (by rw [hlenNew]; exact hfitH) hloadHash1 hhashlt hkeylt hnew hkey1)
  have hstH : ExS Gen.prog s1 (.store (.int ⟨64, false⟩) (.field (.var 0) 104)
      (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))) .normal s2 := hs2.1
  have hblockH : s2.mem posBlock = some ((B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 104 ++
      encodeLE 8 (hash ^^^ key) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 112) := by
    exact hs2.2.1
  have hread96H : readBytes s2.mem posBlock 96 4 = readBytes s1.mem posBlock 96 4 := by
    exact hs2.2.2.1
  have hread104H : readBytes s2.mem posBlock 104 8 = .ok (encodeLE 8 (hash ^^^ key)) := by
    exact hs2.2.2.2.1
  refine ⟨s2, ?_, ?_, ?_⟩
  · simpa [Gen.shogi_search_null_move, evalCast, u32, IntTy.u32, IntTy.u64] using
      (ExS.seq hskip (ExS.seq hstS hstH))
  · rw [hread96H]
    unfold readBytes
    rw [hblockS]
    simp only
    rw [if_pos (by rw [hlenNew]; omega)]
    exact congrArg Res.ok (read96_after_side B side hfitS)
  · exact hread104H

theorem shogi_make_move_null_wrapper {s : State} {m : Mem} {posBlock moveBlock n : Nat} {Bmove : Block}
    (hl0 : s.locals 0 = some .null)
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0)
    (hfresh : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hmem_eq : m = (((s.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8))).write n 0 (Bmove.take 5)))
    (hcall : ExS Gen.prog
      ⟨frameLocals Gen.shogi_make_move_internal.params
        [.null, posPtr' n, u8 1, u8 1], m, false⟩
      Gen.shogi_make_move_internal.body (.ret (some (u8 0)))
      sF) :
    ∃ sF', ExS Gen.prog s Gen.shogi_make_move.body (.ret (some (u8 0))) sF' := by
  let s1 : State := { s with locals := s.locals.upd 2 (posPtr' moveBlock) }
  have hset2 : ExS Gen.prog s (.set 2 (.var 1)) .normal s1 := ExS.set (p := Gen.prog) (i := 2) (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hfresh
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl2s2 : s2.locals 2 = some (posPtr' moveBlock) := by simp [s2, s1, Locals.upd]
  have hl0s2 : s2.locals 0 = s.locals 0 := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by simp [s2, Mem.upd_eq]
  have hmvB : s2.mem moveBlock = some Bmove := by
    have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
    have hs0move : s1.mem moveBlock = some Bmove := by simpa [s1] using hmove
    change (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)) moveBlock = some Bmove
    rw [Mem.upd]
    rw [if_neg (by omega : ¬ moveBlock = n)]
    change (if moveBlock = 0 then some (encodeLE 8 (n+1)) else s1.mem moveBlock) = some Bmove
    rw [if_neg hmove0]
    exact hs0move
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let s3 : State := { s2 with mem := s2.mem.write n 0 (Bmove.take 5) }
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 2)
      (.const (.int ⟨64, false⟩ 5))) .normal s3 := by
    apply ExS.memcpy (bytes := Bmove.take 5) (hd := EvE.var hl1s2) (hs := EvE.var hl2s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : moveBlock < n := Fresh.lt hfresh (by rw [hmove]; simp)
      have hne : ¬ n = moveBlock := by omega
      simp [posPtr', hne]
    · simp [readBytes, hmvB, hBlen]
    · simpa [s3] using (writeBytes_ok hnew (by simp [hBlen] : 0 + (Bmove.take 5).length ≤
          (List.replicate 5 (0 : UInt8)).length))
  have hargs : EvArgs Gen.prog s3
      [(.var 0), (.var 1),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))]
      [.null, posPtr' n, u8 1, u8 1] := by
    refine EvArgs.cons (EvE.var (by simpa [s3, s2, s1, Locals.upd] using hl0)) ?_
    refine EvArgs.cons (EvE.var (by simpa [s3] using hl1s2)) ?_
    refine EvArgs.cons ?_ ?_
    · apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, u8, IntTy.u8,
        IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
    refine EvArgs.cons ?_ EvArgs.nil
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, u8, IntTy.u8,
      IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  have hro3 : s3.ro = false := by simpa [s3, s2] using hro
  have hcall' : ExS Gen.prog s3 (.call (some 3) 41
      [(.var 0), (.var 1),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))),
       (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
         (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))]) .normal
      { s3 with mem := sF.mem, locals := s3.locals.upd 3 (u8 0) } := by
    have hmem3 : m = s3.mem := hmem_eq
    have hframe : ExS Gen.prog ⟨frameLocals Gen.shogi_make_move_internal.params
        [.null, posPtr' n, u8 1, u8 1], s3.mem, s3.ro⟩
        Gen.shogi_make_move_internal.body (.ret (some (u8 0))) sF := by
      rw [hro3, ← hmem3]
      simpa using hcall
    simpa using ExS.call_dst (p := Gen.prog) (d := 3) (f := 41) hargs rfl rfl hframe
  have hret : ExS Gen.prog { s3 with mem := sF.mem, locals := s3.locals.upd 3 (u8 0) }
      (.ret (some (.var 3))) (.ret (some (u8 0)))
      { s3 with mem := sF.mem, locals := s3.locals.upd 3 (u8 0) } := by
    exact ExS.ret (p := Gen.prog) (EvE.var (by simp [Locals.upd]))
  refine ⟨{ s3 with mem := sF.mem, locals := s3.locals.upd 3 (u8 0) }, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move.body (.ret (some (u8 0)))
    { s3 with mem := sF.mem, locals := s3.locals.upd 3 (u8 0) }
  dsimp [Gen.shogi_make_move]
  exact ExS.seq hset2 (ExS.seq halloc (ExS.seq hmemcpy (ExS.seq hcall' hret)))

theorem side_store_length (B : List UInt8) (side : Nat) (hfit : 100 ≤ B.length) :
  (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).length = B.length := by
  have hbs : (encodeLE 4 (side ^^^ 1)).length = 4 := by simp [encodeLE]
  simp [List.length_append, List.length_take, Nat.min_eq_left (by omega : 96 ≤ B.length), hbs]
  omega

theorem side_store_readBytes_facts {s : State} {posBlock side : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 100 ≤ B.length) (hfit112 : 112 ≤ B.length)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side)) :
    ∃ s', ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 0) 96)
      (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .normal s' ∧
      readBytes s'.mem posBlock 96 4 = .ok (encodeLE 4 (side ^^^ 1)) ∧
      readBytes s'.mem posBlock 104 8 = readBytes s.mem posBlock 104 8 := by
  obtain ⟨s', hh⟩ := makeMove_side_store hl0 hro hpos hfit hside hside' hload
  have hst := hh.1
  have hblock : s'.mem posBlock = some (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100) := hh.2.1
  have hframe : ∀ x, x ≠ posBlock → s'.mem x = s.mem x := hh.2.2.2.2
  refine ⟨s', hst, ?_, ?_⟩
  · unfold readBytes
    rw [hblock]
    simp only
    rw [if_pos (by
      rw [side_store_length B side hfit]
      omega)]
    exact congrArg Res.ok (read96_after_side B side hfit)
  · unfold readBytes
    rw [hblock, hpos]
    simp only
    rw [if_pos (by have hlen := side_store_length B side hfit; omega)]
    rw [if_pos hfit112]
    rw [drop104_of_side_store B side hfit]

theorem unmake_result_reject {s : State}
    (hcond : EvE Gen.prog s unmakeEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_unmake_move.body (.ret (some (u8 0))) sF := by
  have hite : ExS Gen.prog s (.ite unmakeEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s, ?_⟩
  change ExS Gen.prog s Gen.shogi_unmake_move.body (.ret (some (u8 0))) s
  dsimp [Gen.shogi_unmake_move]
  exact ExS.seq_ret hite

theorem unmake_result_reject_null {s : State} (hl0 : s.locals 0 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_unmake_move.body (.ret (some (u8 0))) sF :=
  unmake_result_reject (unmakeEarly_null hl0)

theorem unmake_result_reject_undoNull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_unmake_move.body (.ret (some (u8 0))) sF :=
  unmake_result_reject (unmakeEarly_undoNull hl0 hl1)

theorem fastUndo_null_reject_body {s : State} {posBlock n : Nat} {B : Block}
    (hl0 : s.locals 0 = some .null) (hl1 : s.locals 1 = some (posPtr' posBlock))
    (hb : s.mem posBlock = some B) (hB : 5 ≤ B.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : posBlock ≠ 0) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo_fast.body (.ret (some (u8 0))) sF := by
  let s1 : State := { s with locals := s.locals.upd 3 (posPtr' posBlock) }
  have hset3 : ExS Gen.prog s (.set 3 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl3s2 : s2.locals 3 = some (posPtr' posBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem posBlock = some B := by
    have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : posBlock ≠ n), hb]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (B.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 3)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl3s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
      have hne : ¬ n = posBlock := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem posBlock 0 5 = .ok (B.take 5) := by
        simp [readBytes, hposB, hB]
      exact hr
    · have hwfit : 0 + (B.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 B.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 B.length
  let s3 : State := { s2 with mem := m3 }
  have hl0s3 : s3.locals 0 = some .null := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hcond : EvE Gen.prog s3 fastUndoEarlyCond (boolVal true) := fastUndoEarly_null hl0s3
  have hite : ExS Gen.prog s3 (.ite fastUndoEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s3 := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s3, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move_undo_fast.body (.ret (some (u8 0))) s3
  dsimp [Gen.shogi_make_move_undo_fast]
  refine ExS.seq hset3 (ExS.seq halloc (ExS.seq hmemcpy ?_))
  exact ExS.seq_ret hite

theorem fastUndo_undoNull_reject_body {s : State} {bpos bmove n : Nat} {B : Block}
    (hl0 : s.locals 0 = some (.ptr bpos 0)) (hl1 : s.locals 1 = some (posPtr' bmove))
    (hl2 : s.locals 2 = some .null)
    (hb : s.mem bmove = some B) (hB : 5 ≤ B.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : bmove ≠ 0) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo_fast.body (.ret (some (u8 0))) sF := by
  let s1 : State := { s with locals := s.locals.upd 3 (posPtr' bmove) }
  have hset3 : ExS Gen.prog s (.set 3 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl3s2 : s2.locals 3 = some (posPtr' bmove) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem bmove = some B := by
    have hlt : bmove < n := Fresh.lt hf (by rw [hb]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : bmove ≠ n), hb]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (B.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 3)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl3s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : bmove < n := Fresh.lt hf (by rw [hb]; simp)
      have hne : ¬ n = bmove := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem bmove 0 5 = .ok (B.take 5) := by
        simp [readBytes, hposB, hB]
      exact hr
    · have hwfit : 0 + (B.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 B.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 B.length
  let s3 : State := { s2 with mem := m3 }
  have hl0s3 : s3.locals 0 = some (.ptr bpos 0) := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hl2s3 : s3.locals 2 = some .null := by simpa [s3, s2, s1, Locals.upd] using hl2
  have hcond : EvE Gen.prog s3 fastUndoEarlyCond (boolVal true) := fastUndoEarly_undoNull hl0s3 hl2s3
  have hite : ExS Gen.prog s3 (.ite fastUndoEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s3 := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s3, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move_undo_fast.body (.ret (some (u8 0))) s3
  dsimp [Gen.shogi_make_move_undo_fast]
  refine ExS.seq hset3 (ExS.seq halloc (ExS.seq hmemcpy ?_))
  exact ExS.seq_ret hite

theorem undo_null_reject_body {s : State} {posBlock n : Nat} {B : Block}
    (hl0 : s.locals 0 = some .null) (hl1 : s.locals 1 = some (posPtr' posBlock))
    (hb : s.mem posBlock = some B) (hB : 5 ≤ B.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : posBlock ≠ 0) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo_internal.body (.ret (some (u8 0))) sF := by
  let s1 : State := { s with locals := s.locals.upd 5 (posPtr' posBlock) }
  have hset5 : ExS Gen.prog s (.set 5 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl5s2 : s2.locals 5 = some (posPtr' posBlock) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem posBlock = some B := by
    have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : posBlock ≠ n), hb]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (B.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 5)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl5s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : posBlock < n := Fresh.lt hf (by rw [hb]; simp)
      have hne : ¬ n = posBlock := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem posBlock 0 5 = .ok (B.take 5) := by
        simp [readBytes, hposB, hB]
      exact hr
    · have hwfit : 0 + (B.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 B.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 B.length
  let s3 : State := { s2 with mem := m3 }
  have hl0s3 : s3.locals 0 = some .null := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hcond : EvE Gen.prog s3 undoEarlyCond (boolVal true) := undoEarly_null hl0s3
  have hite : ExS Gen.prog s3 (.ite undoEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s3 := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s3, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move_undo_internal.body (.ret (some (u8 0))) s3
  dsimp [Gen.shogi_make_move_undo_internal]
  refine ExS.seq hset5 (ExS.seq halloc (ExS.seq hmemcpy ?_))
  exact ExS.seq_ret hite

theorem undo_undoNull_reject_body {s : State} {bpos bmove n : Nat} {B : Block}
    (hl0 : s.locals 0 = some (.ptr bpos 0)) (hl1 : s.locals 1 = some (posPtr' bmove))
    (hl2 : s.locals 2 = some .null)
    (hb : s.mem bmove = some B) (hB : 5 ≤ B.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : bmove ≠ 0) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo_internal.body (.ret (some (u8 0))) sF := by
  let s1 : State := { s with locals := s.locals.upd 5 (posPtr' bmove) }
  have hset5 : ExS Gen.prog s (.set 5 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl5s2 : s2.locals 5 = some (posPtr' bmove) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by
    simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem bmove = some B := by
    have hlt : bmove < n := Fresh.lt hf (by rw [hb]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : bmove ≠ n), hb]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (B.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 5)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl5s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : bmove < n := Fresh.lt hf (by rw [hb]; simp)
      have hne : ¬ n = bmove := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem bmove 0 5 = .ok (B.take 5) := by
        simp [readBytes, hposB, hB]
      exact hr
    · have hwfit : 0 + (B.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 B.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 B.length
  let s3 : State := { s2 with mem := m3 }
  have hl0s3 : s3.locals 0 = some (.ptr bpos 0) := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hl2s3 : s3.locals 2 = some .null := by simpa [s3, s2, s1, Locals.upd] using hl2
  have hcond : EvE Gen.prog s3 undoEarlyCond (boolVal true) := undoEarly_undoNull hl0s3 hl2s3
  have hite : ExS Gen.prog s3 (.ite undoEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s3 := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s3, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move_undo_internal.body (.ret (some (u8 0))) s3
  dsimp [Gen.shogi_make_move_undo_internal]
  refine ExS.seq hset5 (ExS.seq halloc (ExS.seq hmemcpy ?_))
  exact ExS.seq_ret hite

def fastUndoEarlyCond2 : Expr :=
  (.lor (.lor (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) (.const (.int ⟨32, true⟩ 81))) (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.bin .eq (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2))) (.const (.int ⟨32, false⟩ 1))))) (.bin .gt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))))

theorem fastUndo_secondReject_body {s : State} {bpos bmove undoBlock n : Nat} {Bmove Bundo : Block}
    (hl0 : s.locals 0 = some (.ptr bpos 0)) (hl1 : s.locals 1 = some (posPtr' bmove))
    (hl2 : s.locals 2 = some (posPtr' undoBlock))
    (hbmove : s.mem bmove = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hbundo : s.mem undoBlock = some Bundo) (hBundo : 12 ≤ Bundo.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : bmove ≠ 0) (hundo0 : undoBlock ≠ 0) (hundoN : undoBlock ≠ n)
    (hcond1 : ∀ s3, s3.locals 0 = some (.ptr bpos 0) → s3.locals 1 = some (posPtr' n) →
      s3.locals 2 = some (posPtr' undoBlock) → s3.mem undoBlock = some Bundo → s3.ro = false →
      EvE Gen.prog s3 fastUndoEarlyCond (boolVal false))
    (hcond2 : ∀ s4, s4.locals 0 = some (.ptr bpos 0) → s4.locals 1 = some (posPtr' n) →
      s4.locals 2 = some (posPtr' undoBlock) → s4.ro = false →
      EvE Gen.prog s4 fastUndoEarlyCond2 (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo_fast.body (.ret (some (u8 0))) sF := by
  let s1 : State := { s with locals := s.locals.upd 3 (posPtr' bmove) }
  have hset3 : ExS Gen.prog s (.set 3 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl3s2 : s2.locals 3 = some (posPtr' bmove) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem bmove = some Bmove := by
    have hlt : bmove < n := Fresh.lt hf (by rw [hbmove]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : bmove ≠ n), hbmove]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (Bmove.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 3)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl3s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : bmove < n := Fresh.lt hf (by rw [hbmove]; simp)
      have hne : ¬ n = bmove := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem bmove 0 5 = .ok (Bmove.take 5) := by
        simp [readBytes, hposB, hBmove]
      exact hr
    · have hwfit : 0 + (Bmove.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 Bmove.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 Bmove.length
  let s3 : State := { s2 with mem := m3 }
  have hl0s3 : s3.locals 0 = some (.ptr bpos 0) := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hl1s3 : s3.locals 1 = some (posPtr' n) := by simpa [s3, Locals.upd] using hl1s2
  have hl2s3 : s3.locals 2 = some (posPtr' undoBlock) := by simpa [s3, s2, s1, Locals.upd] using hl2
  have hundoS3 : s3.mem undoBlock = some Bundo := by
    simp [s3, m3, s2, s1, Mem.write_ne hundoN, Mem.upd_ne hundo0, Mem.upd_ne hundoN, hbundo]
  have hro3 : s3.ro = false := by simpa [s3, s2, s1] using hro
  have hcond1s3 : EvE Gen.prog s3 fastUndoEarlyCond (boolVal false) :=
    hcond1 s3 hl0s3 hl1s3 hl2s3 hundoS3 hro3
  have hite1 : ExS Gen.prog s3 (.ite fastUndoEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      .normal s3 := by
    apply ExS.ite (bc := false) hcond1s3 (by simp [truthy, boolVal])
    exact ExS.skip
  have hfield : EvE Gen.prog s3 (.field (.var 2) 11) (.ptr undoBlock 11) := by
    exact EvE.field (EvE.var hl2s3) (by
      have : 11 ≤ Bundo.length := by omega
      simpa [ptrAddN, posPtr', hundoS3] using this)
  have hval : EvE Gen.prog s3 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))) (u8 0) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, u8, IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  let s4 : State := { s3 with mem := s3.mem.write undoBlock 11 (encodeLE (IntTy.u8).bytes 0) }
  have hstore : ExS Gen.prog s3 (.store (.int ⟨8, false⟩) (.field (.var 2) 11)
      (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    apply ExS.store hfield hval hro3
    simp [store, u8, IntTy.u8, IntTy.bytes, encodeLE]
    unfold writeBytes
    rw [hundoS3]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [if_pos (by omega : 11 + 1 ≤ Bundo.length)]
    simp [s4, Mem.write, hundoS3]
  have hl0s4 : s4.locals 0 = some (.ptr bpos 0) := by simpa [s4] using hl0s3
  have hl1s4 : s4.locals 1 = some (posPtr' n) := by simpa [s4] using hl1s3
  have hl2s4 : s4.locals 2 = some (posPtr' undoBlock) := by simpa [s4] using hl2s3
  have hro4 : s4.ro = false := by simpa [s4] using hro3
  have hcond2s4 : EvE Gen.prog s4 fastUndoEarlyCond2 (boolVal true) :=
    hcond2 s4 hl0s4 hl1s4 hl2s4 hro4
  have hite2 : ExS Gen.prog s4 (.ite fastUndoEarlyCond2
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s4 := by
    apply ExS.ite (bc := true) hcond2s4 (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s4, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move_undo_fast.body (.ret (some (u8 0))) s4
  dsimp [Gen.shogi_make_move_undo_fast]
  refine ExS.seq hset3 (ExS.seq halloc (ExS.seq hmemcpy ?_))
  refine ExS.seq hite1 ?_
  refine ExS.seq hstore ?_
  exact ExS.seq_ret hite2

def undoEarlyCond2 : Expr :=
  (.lor (.lor (.lor (.lor (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) (.const (.int ⟨32, true⟩ 81))) (.land (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 255))) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0))) (.const (.int ⟨32, true⟩ 81))))) (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.bin .eq (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (.bin .add (some ⟨32, false⟩) (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2147483647))) (.const (.int ⟨32, false⟩ 2))) (.const (.int ⟨32, false⟩ 1))))) (.bin .gt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))))

theorem undo_secondReject_body {s : State} {bpos bmove undoBlock n : Nat} {Bmove Bundo : Block}
    (hl0 : s.locals 0 = some (.ptr bpos 0)) (hl1 : s.locals 1 = some (posPtr' bmove))
    (hl2 : s.locals 2 = some (posPtr' undoBlock))
    (hbmove : s.mem bmove = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hbundo : s.mem undoBlock = some Bundo) (hBundo : 12 ≤ Bundo.length)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false)
    (hpos0 : bmove ≠ 0) (hundo0 : undoBlock ≠ 0) (hundoN : undoBlock ≠ n)
    (hcond1 : ∀ s3, s3.locals 0 = some (.ptr bpos 0) → s3.locals 1 = some (posPtr' n) →
      s3.locals 2 = some (posPtr' undoBlock) → s3.mem undoBlock = some Bundo → s3.ro = false →
      EvE Gen.prog s3 undoEarlyCond (boolVal false))
    (hcond2 : ∀ s4, s4.locals 0 = some (.ptr bpos 0) → s4.locals 1 = some (posPtr' n) →
      s4.locals 2 = some (posPtr' undoBlock) → s4.ro = false →
      EvE Gen.prog s4 undoEarlyCond2 (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_make_move_undo_internal.body (.ret (some (u8 0))) sF := by
  let s1 : State := { s with locals := s.locals.upd 5 (posPtr' bmove) }
  have hset5 : ExS Gen.prog s (.set 5 (.var 1)) .normal s1 := ExS.set (EvE.var hl1)
  have hf1 : Fresh s1.mem n := by simpa [s1] using hf
  let s2 : State := { s1 with
    mem := (s1.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 5 (0 : UInt8)),
    locals := s1.locals.upd 1 (posPtr' n) }
  have halloc : ExS Gen.prog s1 (.alloc 1 5) .normal s2 := by
    simpa [s2, s1, posPtr'] using (exec_alloc (s := s1) (Fresh.allocAt hf1 h64) 1 5)
  have hl1s2 : s2.locals 1 = some (posPtr' n) := by simp [s2, Locals.upd]
  have hl5s2 : s2.locals 5 = some (posPtr' bmove) := by simp [s2, s1, Locals.upd]
  have hnew : s2.mem n = some (List.replicate 5 (0 : UInt8)) := by simp [s2, Mem.upd_eq, hf.2.1]
  have hposB : s2.mem bmove = some Bmove := by
    have hlt : bmove < n := Fresh.lt hf (by rw [hbmove]; simp)
    simp [s2, s1, Mem.upd_ne hpos0, Mem.upd_ne (by omega : bmove ≠ n), hbmove]
  have hro2 : s2.ro = false := by simpa [s2, s1] using hro
  let m3 : Mem := s2.mem.write n 0 (Bmove.take 5)
  have hmemcpy : ExS Gen.prog s2 (.memcpy (.var 1) (.var 5)
      (.const (.int ⟨64, false⟩ 5))) .normal { s2 with mem := m3 } := by
    apply ExS.memcpy (hd := EvE.var hl1s2) (hs := EvE.var hl5s2)
      (hn := EvE.const (.int ⟨64, false⟩ 5)) hro2
    · have hlt : bmove < n := Fresh.lt hf (by rw [hbmove]; simp)
      have hne : ¬ n = bmove := by omega
      simp [posPtr', hne]
    · have hr : readBytes s2.mem bmove 0 5 = .ok (Bmove.take 5) := by
        simp [readBytes, hposB, hBmove]
      exact hr
    · have hwfit : 0 + (Bmove.take 5).length ≤ (List.replicate 5 (0 : UInt8)).length := by
        have hm := Nat.min_le_left 5 Bmove.length
        simpa [List.length_take] using hm
      simp [writeBytes, hnew, hwfit, Mem.write, m3]
      exact Nat.min_le_left 5 Bmove.length
  let s3 : State := { s2 with mem := m3 }
  have hl0s3 : s3.locals 0 = some (.ptr bpos 0) := by simpa [s3, s2, s1, Locals.upd] using hl0
  have hl1s3 : s3.locals 1 = some (posPtr' n) := by simpa [s3, Locals.upd] using hl1s2
  have hl2s3 : s3.locals 2 = some (posPtr' undoBlock) := by simpa [s3, s2, s1, Locals.upd] using hl2
  have hundoS3 : s3.mem undoBlock = some Bundo := by
    simp [s3, m3, s2, s1, Mem.write_ne hundoN, Mem.upd_ne hundo0, Mem.upd_ne hundoN, hbundo]
  have hro3 : s3.ro = false := by simpa [s3, s2, s1] using hro
  have hcond1s3 : EvE Gen.prog s3 undoEarlyCond (boolVal false) :=
    hcond1 s3 hl0s3 hl1s3 hl2s3 hundoS3 hro3
  have hite1 : ExS Gen.prog s3 (.ite undoEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      .normal s3 := by
    apply ExS.ite (bc := false) hcond1s3 (by simp [truthy, boolVal])
    exact ExS.skip
  have hfield : EvE Gen.prog s3 (.field (.var 2) 11) (.ptr undoBlock 11) := by
    exact EvE.field (EvE.var hl2s3) (by
      have : 11 ≤ Bundo.length := by omega
      simpa [ptrAddN, posPtr', hundoS3] using this)
  have hval : EvE Gen.prog s3 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))) (u8 0) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, u8, IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  let s4 : State := { s3 with mem := s3.mem.write undoBlock 11 (encodeLE (IntTy.u8).bytes 0) }
  have hstore : ExS Gen.prog s3 (.store (.int ⟨8, false⟩) (.field (.var 2) 11)
      (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    apply ExS.store hfield hval hro3
    simp [store, u8, IntTy.u8, IntTy.bytes, encodeLE]
    unfold writeBytes
    rw [hundoS3]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [if_pos (by omega : 11 + 1 ≤ Bundo.length)]
    simp [s4, Mem.write, hundoS3]
  have hl0s4 : s4.locals 0 = some (.ptr bpos 0) := by simpa [s4] using hl0s3
  have hl1s4 : s4.locals 1 = some (posPtr' n) := by simpa [s4] using hl1s3
  have hl2s4 : s4.locals 2 = some (posPtr' undoBlock) := by simpa [s4] using hl2s3
  have hro4 : s4.ro = false := by simpa [s4] using hro3
  have hcond2s4 : EvE Gen.prog s4 undoEarlyCond2 (boolVal true) :=
    hcond2 s4 hl0s4 hl1s4 hl2s4 hro4
  have hite2 : ExS Gen.prog s4 (.ite undoEarlyCond2
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s4 := by
    apply ExS.ite (bc := true) hcond2s4 (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s4, ?_⟩
  change ExS Gen.prog s Gen.shogi_make_move_undo_internal.body (.ret (some (u8 0))) s4
  dsimp [Gen.shogi_make_move_undo_internal]
  refine ExS.seq hset5 (ExS.seq halloc (ExS.seq hmemcpy ?_))
  refine ExS.seq hite1 ?_
  refine ExS.seq hstore ?_
  exact ExS.seq_ret hite2


theorem searchNullMove_null_reject {s : State}
    (hl0 : s.locals 0 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_search_null_move.body (.ret none) sF := by
  have hcond : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, isPtr, evalBinInt, binInt, hl0, boolVal, Res.bind, MiniC.ptrEq]
  have hite : ExS Gen.prog s (.ite (.bin .eq none (.var 0) (.const .null)) (.ret none) .skip)
      (.ret none) s := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    exact ExS.ret_none
  refine ⟨s, ?_⟩
  change ExS Gen.prog s Gen.shogi_search_null_move.body (.ret none) s
  dsimp [Gen.shogi_search_null_move]
  exact ExS.seq_ret hite
