/-
  Fid 40, part 1: the king-square scan of `reset_history`.

  `reset_history` first clears both cached king squares to 255, then scans
  all 81 board squares, writing each king's square into its cached field.
  We model the partially scanned block as `scanBlock p w T i`, whose king
  bytes are the first king of each colour among squares `0..i-1`
  (`kingByteUpTo`). Under `KingsUnique`, after scanning all 81 squares the
  block is byte-identical to the encoded position block. The loop proof is
  a strong induction over the remaining square count, with one body-step
  lemma for each of the three cases (empty square, non-king piece, king).

  All results are axiom-clean (only the three standard axioms).
-/
import Shogi.C.Proofs.FullRel
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

def boardOpt (p : Position) (j : Nat) : Option Piece := p.board.getD j none
def boardByte (p : Position) (j : Nat) : UInt8 := pieceByte (boardOpt p j)

def kingByteUpTo (p : Position) (c : Color) (i : Nat) : Nat :=
  match (List.range i).find? (fun j => boardOpt p j == some ⟨c, .king⟩) with
  | some j => j
  | none => 255

def scanW (p : Position) (w : List UInt8) (b0 b1 : Nat) : Block :=
  (encode p).take 100 ++ w ++ [UInt8.ofNat b0, UInt8.ofNat b1]

def scanBlock (p : Position) (w T : List UInt8) (i : Nat) : Block :=
  scanW p w (kingByteUpTo p .black i) (kingByteUpTo p .white i) ++ T

theorem scanW_length (p : Position) {w : List UInt8} (hw : w.length = 12) (b0 b1 : Nat) :
    (scanW p w b0 b1).length = 114 := by
  simp [scanW, hw, Shogi.C.encode_length p]

theorem boardOpt_eq (p : Position) (j : Nat) (hj : j < 81) :
    boardOpt p j = p.pieceAt ⟨j, hj⟩ := by
  simp [boardOpt, Position.pieceAt]

theorem scanW_getD_lt100 (p : Position) {w : List UInt8} (hw : w.length = 12)
    (b0 b1 : Nat) (i : Nat) (hi : i < 100) :
    (scanW p w b0 b1).getD i 0 = (encodeW p w).getD i 0 := by
  simp [scanW, encodeW, List.getD_eq_getElem?_getD, List.getElem?_append_left,
    hi, Shogi.C.encode_length p]

theorem scanW_getD_king0 (p : Position) {w : List UInt8} (hw : w.length = 12)
    (b0 b1 : Nat) : (scanW p w b0 b1).getD 112 0 = UInt8.ofNat b0 := by
  simp [scanW, hw, Shogi.C.encode_length p]

theorem scanW_getD_king1 (p : Position) {w : List UInt8} (hw : w.length = 12)
    (b0 b1 : Nat) : (scanW p w b0 b1).getD 113 0 = UInt8.ofNat b1 := by
  simp [scanW, hw, Shogi.C.encode_length p]

theorem scanBlock_getD_board (p : Position) {w : List UInt8} (hw : w.length = 12)
    (T : List UInt8) (i : Nat) (hi : i < 81) :
    (scanBlock p w T i).getD i 0 = pieceByte (p.pieceAt ⟨i, hi⟩) := by
  rw [show (scanBlock p w T i).getD i 0 =
      (scanW p w (kingByteUpTo p .black i) (kingByteUpTo p .white i)).getD i 0 by
    simp only [scanBlock]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [scanW_length p hw]; omega)]]
  rw [scanW_getD_lt100 p hw _ _ i (by omega)]
  exact encodeW_getD_board p ⟨i, hi⟩

theorem scanBlock_getD_king (p : Position) {w : List UInt8} (hw : w.length = 12)
    (T : List UInt8) (i : Nat) (c : Color) :
    (scanBlock p w T i).getD (112 + c.idx) 0 = UInt8.ofNat (kingByteUpTo p c i) := by
  have hlen : (scanW p w (kingByteUpTo p .black i) (kingByteUpTo p .white i)).length = 114 :=
    scanW_length p hw _ _
  unfold scanBlock
  rw [List.getD_eq_getElem?_getD]
  cases c
  · simp only [Color.idx, Nat.add_zero]
    rw [List.getElem?_append_left (l₁ := scanW p w (kingByteUpTo p .black i) (kingByteUpTo p .white i))
      (l₂ := T) (i := 112) (by rw [hlen]; omega)]
    exact scanW_getD_king0 p hw _ _
  · simp only [Color.idx, Nat.add_one]
    rw [List.getElem?_append_left (l₁ := scanW p w (kingByteUpTo p .black i) (kingByteUpTo p .white i))
      (l₂ := T) (i := 113) (by rw [hlen]; omega)]
    exact scanW_getD_king1 p hw _ _

theorem scanBlock_length {p : Position} {w T : List UInt8} (hw : w.length = 12) (i : Nat) :
    (scanBlock p w T i).length = 114 + T.length := by
  simp [scanBlock, scanW_length p hw]

theorem take1_drop_eq_getD {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    List.take 1 (List.drop i l) = [l.getD i default] := by
  calc
    List.take 1 (List.drop i l) = List.take 1 (l[i] :: List.drop (i+1) l) := by
      rw [List.drop_eq_getElem_cons h]
    _ = [l[i]] := by rfl
    _ = [l.getD i default] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem kingByteUpTo_zero (p : Position) (c : Color) : kingByteUpTo p c 0 = 255 := by
  simp [kingByteUpTo]

theorem kingByteUpTo_81 (p : Position) (hS : p.Shaped) (hK : KingsUnique p) (c : Color) :
    kingByteUpTo p c 81 = (kingByte p c).toNat := by
  unfold kingByteUpTo
  by_cases hex : ∃ k : Square, p.pieceAt k = some ⟨c, .king⟩
  · rcases hex with ⟨k, hk⟩
    have huniq : ∀ x, p.pieceAt x = some ⟨c, .king⟩ ↔ x = k := by
      intro x; constructor
      · intro hx; exact hK c x k hx hk
      · intro e; subst e; exact hk
    have hks : p.kingSquare c = some k := kingSquare_some huniq
    have hbo : boardOpt p k.val = some ⟨c, .king⟩ := by simpa [boardOpt, Position.pieceAt] using hk
    have hfind : (List.range 81).find? (fun j => boardOpt p j == some ⟨c, .king⟩) = some k.val := by
      rw [List.find?_eq_some_iff_getElem]
      constructor
      · simp [hbo]
      · refine ⟨k.val, by simp [k.isLt], ?_⟩
        constructor
        · simp [List.getElem_range, k.isLt]
        · intro j hj
          have hklt : (k : Nat) < 81 := k.isLt
          have hj81 : j < 81 := by omega
          have hsq : boardOpt p j ≠ some ⟨c, .king⟩ := by
            have hsq' : p.pieceAt ⟨j, hj81⟩ ≠ some ⟨c, .king⟩ := by
              intro e
              have hv : (⟨j, hj81⟩ : Square).val = k.val := congrArg Fin.val ((huniq ⟨j, hj81⟩).mp e)
              have hv' : j = k.val := by simpa using hv
              omega
            simpa [boardOpt, Position.pieceAt] using hsq'
          simp [List.getElem_range (by simpa : j < (List.range 81).length), hsq]
    rw [hfind]
    simp [kingByte, hks, Piece.code, Nat.mod_eq_of_lt (by omega : k.val < 256)]
  · have hnone : p.kingSquare c = none := kingSquare_none (by
      intro x hx; apply hex; exact ⟨x, hx⟩)
    have hfind : (List.range 81).find? (fun j => boardOpt p j == some ⟨c, .king⟩) = none := by
      rw [List.find?_eq_none]
      intro j hj
      have hj81 : j < 81 := by simpa using hj
      have hsq : boardOpt p j ≠ some ⟨c, .king⟩ := by
        have hsq' : p.pieceAt ⟨j, hj81⟩ ≠ some ⟨c, .king⟩ := by
          intro e; apply hex; exact ⟨⟨j, hj81⟩, e⟩
        simpa [boardOpt, Position.pieceAt] using hsq'
      simp [hsq]
    rw [hfind]
    simp [kingByte, hnone]

theorem run_type_piece (pc : Piece) :
    run Gen.fid_shogi_piece_type [u8 pc.code] = some (some (u32 pc.type.code)) := by
  obtain ⟨c, t⟩ := pc
  cases c <;> cases t <;> decide +kernel

theorem run_color_piece (pc : Piece) :
    run Gen.fid_shogi_piece_color [u8 pc.code] = some (some (u32 pc.color.idx)) := by
  obtain ⟨c, t⟩ := pc
  cases c <;> cases t <;> decide +kernel


theorem take1_drop_eq_getD8 (l : List UInt8) (i : Nat) (h : i < l.length) :
    List.take 1 (List.drop i l) = [l.getD i 0] := by
  calc
    List.take 1 (List.drop i l) = List.take 1 (l[i] :: List.drop (i+1) l) := by
      rw [List.drop_eq_getElem_cons h]
    _ = [l[i]] := by rfl
    _ = [l.getD i 0] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem kingByteUpTo_succ_of_not_king (p : Position) (c : Color) (i : Nat) (hi : i < 81)
    (h : boardOpt p i ≠ some ⟨c, .king⟩) : kingByteUpTo p c (i + 1) = kingByteUpTo p c i := by
  unfold kingByteUpTo
  rw [List.range_succ, List.find?_append]
  simp [h]

theorem ev_scan_board_byte {s : State} {p : Position} {w T : List UInt8} {posBlock i : Nat}
    (hw : w.length = 12) (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (u8 i)) (hpos : s.mem posBlock = some (scanBlock p w T i))
    (hi : i < 81) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 1) 1))
      (u8 (pieceByte (p.pieceAt ⟨i, hi⟩)).toNat) := by
  have hlen : (scanBlock p w T i).length = 114 + T.length := scanBlock_length hw i
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr posBlock 0) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos])
  have hr : ptrAddN s.mem (.ptr posBlock 0) (i * 1) = .ok (.ptr posBlock i) := by
    simp [ptrAddN, hpos, hlen]
    omega
  have hpi : EvE Gen.prog s (.index (.field (.var 0) 0) (.var 1) 1) (.ptr posBlock i) := by
    exact EvE.index (pb := .ptr posBlock 0) hp0 (EvE.var hl1) hr
  have hbyte : (scanBlock p w T i).getD i 0 = pieceByte (p.pieceAt ⟨i, hi⟩) :=
    scanBlock_getD_board p hw T i hi
  have hle : i + 1 ≤ (scanBlock p w T i).length := by rw [hlen]; omega
  have hlt : i < (scanBlock p w T i).length := by rw [hlen]; omega
  have hload : load s.mem (.int ⟨8, false⟩) (.ptr posBlock i) =
      .ok (u8 (pieceByte (p.pieceAt ⟨i, hi⟩)).toNat) := by
    unfold load readBytes
    simp only [Res.bind_eq, Res.bind_ok]
    simp [hpos, Ty.size, IntTy.bytes, hle]
    rw [take1_drop_eq_getD8 _ i hlt]
    rw [hbyte]
    rfl
  exact EvE.load hpi hload

theorem ec_i32u8 (v : Nat) (hv : v < 256) : evalCast ⟨32,true⟩ (u8 v) = .ok (.int ⟨32,true⟩ v) := by
  simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)]

theorem ec_u32 (v : Nat) (hv : v < 2 ^ 32) : evalCast ⟨32,false⟩ (u32 v) = .ok (u32 v) := by
  simp [evalCast, u32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem ec_u32c (v : Nat) (hv : v < 2 ^ 31) : evalCast ⟨32,false⟩ (.int ⟨32,true⟩ v) = .ok (u32 v) := by
  simp [evalCast, u32, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 32), show ¬ (2147483648 ≤ v) by omega,
    show ((v : Int) % 4294967296) = (v : Int) by exact Int.emod_eq_of_lt (by omega) (by omega)]

theorem ev_ne0 {s : State} {j v : Nat} (h : s.locals j = some (u8 v)) (hvlt : v < 256) (hv : v ≠ 0) :
    EvE Gen.prog s (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var j))
      (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
  apply EvE_of_eval (n := 6)
  simp only [evalExpr, h, Res.bind_eq, Res.bind_ok]
  rw [ec_i32u8 v (by omega)]
  simp [evalBin, evalBinInt, binInt, isPtr, intOf, IntTy.i32, IntTy.toInt, IntTy.wrap,
    boolVal, u8, hv, show ¬ (2147483648 ≤ v) by omega, show ((v : Int) ≠ 0) by omega]

theorem ev_eq8u {s : State} {j v : Nat} (h : s.locals j = some (u32 v)) (hvlt : v < 2 ^ 32) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var j))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (boolVal (decide (v = 8))) := by
  apply EvE_of_eval (n := 6)
  simp only [evalExpr, h, Res.bind_eq, Res.bind_ok]
  rw [ec_u32 v hvlt, ec_u32c 8 (by omega)]
  simp [evalBin, evalBinInt, binInt, isPtr, intOf, u32, IntTy.u32, boolVal]

theorem ev_set4_king {s : State} (h3 : s.locals 3 = some (u32 8)) :
    EvE Gen.prog s (.land (.const (.int ⟨32, true⟩ 1))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (boolVal true) := by
  have hc : EvE Gen.prog s (.const (.int ⟨32, true⟩ 1)) (.int ⟨32, true⟩ 1) := by
    apply EvE_of_eval (n := 2)
    rfl
  have heq : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (boolVal true) := by
    simpa using ev_eq8u (s := s) (j := 3) (v := 8) h3 (by omega)
  exact EvE.land_true hc (by simp [truthy, boolVal]) heq (by simp [truthy, boolVal])

theorem ev_set4_nonking {s : State} {v : Nat} (h3 : s.locals 3 = some (u32 v)) (hvlt : v < 2 ^ 32) (hv : v ≠ 8) :
    EvE Gen.prog s (.land (.const (.int ⟨32, true⟩ 1))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))) (boolVal false) := by
  have hc : EvE Gen.prog s (.const (.int ⟨32, true⟩ 1)) (.int ⟨32, true⟩ 1) := by
    apply EvE_of_eval (n := 2)
    rfl
  have heq : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))) (boolVal false) := by
    simpa [hv] using ev_eq8u (s := s) (j := 3) (v := v) h3 hvlt
  exact EvE.land_true hc (by simp [truthy, boolVal]) heq (by simp [truthy, boolVal])

theorem ev_eqzero_u8 {s : State} {j v : Nat} (h : s.locals j = some (u8 v)) (hv : v = 0) :
    EvE Gen.prog s (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var j))
      (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
  apply EvE_of_eval (n := 6)
  simp only [evalExpr, h, Res.bind_eq, Res.bind_ok]
  rw [ec_i32u8 v (by omega)]
  simp [evalBin, evalBinInt, binInt, isPtr, intOf, IntTy.i32, IntTy.toInt, boolVal, u8, hv]

def resetLoopBody : Stmt :=
  (.ite (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
      (.const (.int ⟨32, true⟩ 81)))
    (.seq (.set 2 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 1) 1)))
      (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
          (.const (.int ⟨32, true⟩ 0)))
        (.seq (.call (some 3) 2 [(.var 2)])
          (.set 4 (.land (.const (.int ⟨32, true⟩ 1))
            (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
              (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))))))
        (.set 4 (.const (.int ⟨32, true⟩ 0))))
        (.ite (.var 4)
          (.seq (.call (some 5) 1 [(.var 2)])
            (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.var 1)))
          .skip)))
    .brk)

theorem resetLoopBody_step_none {p w T} (hw : w.length = 12)
    {s posBlock i} (hi : i < 81)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (u8 i))
    (hpos : s.mem posBlock = some (scanBlock p w T i)) (hro : s.ro = false)
    (hbi : boardOpt p i = none) :
    ∃ s', ExS Gen.prog s resetLoopBody .normal s' ∧
      s'.mem posBlock = some (scanBlock p w T (i + 1)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.ro = false ∧
      (∀ b, b ≠ posBlock → s'.mem b = s.mem b) := by
  have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
      (.const (.int ⟨32, true⟩ 81))) (boolVal true) := by
    apply EvE_of_eval
    simpa [show decide (i < 81) = true by simp [hi]] using
      (ev_lt81 s i (by omega : i < 256) hl1)
  let s1 : State := { s with locals := s.locals.upd 2 (u8 0) }
  have hset2 : ExS Gen.prog s (.set 2 (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.var 1) 1))) .normal s1 := by
    apply ExS.set
    have he := ev_scan_board_byte hw hl0 hl1 hpos hi
    have hnone : p.pieceAt ⟨i, hi⟩ = none := by
      simpa [boardOpt_eq p i hi] using hbi
    simpa [s1, hnone, pieceByte] using he
  have hl1s1 : s1.locals 1 = some (u8 i) := by simp [s1, Locals.upd, hl1]
  have hl2s1 : s1.locals 2 = some (u8 0) := by simp [s1, Locals.upd]
  have hne : EvE Gen.prog s1 (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
      (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    exact ev_eqzero_u8 hl2s1 rfl
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨32, true⟩ 0) }
  have hset4 : ExS Gen.prog s1 (.set 4 (.const (.int ⟨32, true⟩ 0))) .normal s2 := by
    apply ExS.set
    apply EvE_of_eval (n := 2)
    simp [evalExpr, IntTy.i32, IntTy.wrap, IntTy.modulus]
  have hl4s2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by simp [s2, Locals.upd]
  have hskip : ExS Gen.prog s2 (.ite (.var 4)
      (.seq (.call (some 5) 1 [(.var 2)])
        (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.var 1))) .skip)
      .normal s2 := by
    apply ExS.ite (bc := false) (EvE.var hl4s2) (by simp [truthy, boolVal])
    exact ExS.skip
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold resetLoopBody
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal, hi])
    apply ExS.seq hset2
    apply ExS.seq
    · apply ExS.ite (bc := false) hne (by simp [truthy, boolVal])
      exact hset4
    · exact hskip
  · have heq : scanBlock p w T (i + 1) = scanBlock p w T i := by
      unfold scanBlock
      rw [kingByteUpTo_succ_of_not_king p .black i hi (by simp [hbi])]
      rw [kingByteUpTo_succ_of_not_king p .white i hi (by simp [hbi])]
    rw [heq]
    simpa [s2, s1] using hpos
  · simp [s2, s1, Locals.upd, hl1]
  · simp [s2, s1, Locals.upd, hl1]
  · simpa [s2, s1] using hro
  · intro b hb; rfl

theorem scanW_take112 (p : Position) {w : List UInt8} (hw : w.length = 12) (b0 b1 : Nat) :
    (scanW p w b0 b1).take 112 = (encode p).take 100 ++ w := by
  unfold scanW
  rw [List.take_append]
  rw [List.take_eq_self_of_length (by simp [Shogi.C.encode_length p, hw])]
  simp [Shogi.C.encode_length p, hw]

theorem scanW_take113 (p : Position) {w : List UInt8} (hw : w.length = 12) (b0 b1 : Nat) :
    (scanW p w b0 b1).take 113 = (encode p).take 100 ++ w ++ [UInt8.ofNat b0] := by
  unfold scanW
  rw [List.take_append]
  rw [List.take_of_length_le (by simp [Shogi.C.encode_length p, hw])]
  simp [Shogi.C.encode_length p, hw]

theorem scanW_drop113 (p : Position) {w : List UInt8} (hw : w.length = 12) (b0 b1 : Nat) :
    (scanW p w b0 b1).drop 113 = [UInt8.ofNat b1] := by
  unfold scanW
  rw [List.drop_append]
  simp [hw, Shogi.C.encode_length p]

theorem scanW_drop114 (p : Position) {w : List UInt8} (hw : w.length = 12) (b0 b1 : Nat) :
    (scanW p w b0 b1).drop 114 = [] := by
  unfold scanW
  rw [List.drop_append]
  simp [hw, Shogi.C.encode_length p]

theorem scanBlock_write_king0 {p : Position} {w T : List UInt8} (hw : w.length = 12)
    (b0 b1 v : Nat) (hv : v < 256) :
    (scanW p w b0 b1 ++ T).take 112 ++ encodeLE 1 v ++ (scanW p w b0 b1 ++ T).drop (112 + 1)
      = scanW p w v b1 ++ T := by
  rw [List.take_append_of_le_length (l₁ := scanW p w b0 b1) (l₂ := T) (i := 112)
    (by rw [scanW_length p hw]; omega)]
  rw [List.drop_append_of_le_length (l₁ := scanW p w b0 b1) (l₂ := T) (i := 113)
    (by rw [scanW_length p hw]; omega)]
  rw [scanW_take112 p hw, scanW_drop113 p hw]
  simp [encodeLE, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv, scanW]

theorem scanBlock_write_king1 {p : Position} {w T : List UInt8} (hw : w.length = 12)
    (b0 b1 v : Nat) (hv : v < 256) :
    (scanW p w b0 b1 ++ T).take 113 ++ encodeLE 1 v ++ (scanW p w b0 b1 ++ T).drop (113 + 1)
      = scanW p w b0 v ++ T := by
  rw [List.take_append_of_le_length (l₁ := scanW p w b0 b1) (l₂ := T) (i := 113)
    (by rw [scanW_length p hw]; omega)]
  rw [List.drop_append_of_le_length (l₁ := scanW p w b0 b1) (l₂ := T) (i := 114)
    (by rw [scanW_length p hw]; omega)]
  rw [scanW_take113 p hw, scanW_drop114 p hw]
  simp [encodeLE, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv, scanW]

theorem kingByteUpTo_succ_king (p : Position) (hK : KingsUnique p) (c : Color) (i : Nat) (hi : i < 81)
    (h : boardOpt p i = some ⟨c, .king⟩) : kingByteUpTo p c (i + 1) = i := by
  unfold kingByteUpTo
  rw [List.range_succ, List.find?_append]
  have hprev : (List.range i).find? (fun j => boardOpt p j == some ⟨c, .king⟩) = none := by
    rw [List.find?_eq_none]
    intro j hj
    have hji : j < i := by simpa using hj
    have hj81 : j < 81 := by omega
    have hsq : boardOpt p j ≠ some ⟨c, .king⟩ := by
      have hsq' : p.pieceAt ⟨j, hj81⟩ ≠ some ⟨c, .king⟩ := by
        intro e
        have hiPiece : p.pieceAt ⟨i, hi⟩ = some ⟨c, .king⟩ := by
          simpa [boardOpt, Position.pieceAt] using h
        have heq := hK c ⟨j, hj81⟩ ⟨i, hi⟩ e hiPiece
        have hv0 := congrArg Fin.val heq
        have hv : j = i := by simpa using hv0
        omega
      simpa [boardOpt, Position.pieceAt] using hsq'
    simp [hsq]
  rw [hprev]
  simp [h]

theorem scanBlock_store_king (p : Position) (hK : KingsUnique p) {w T : List UInt8}
    (hw : w.length = 12) (i : Nat) (hi : i < 81) (c : Color)
    (hbi : boardOpt p i = some ⟨c, .king⟩) :
    (scanBlock p w T i).take (112 + c.idx) ++ encodeLE 1 i ++
      (scanBlock p w T i).drop (112 + c.idx + 1) = scanBlock p w T (i + 1) := by
  cases c
  · simp only [Color.idx, Nat.add_zero]
    simp only [scanBlock]
    rw [scanBlock_write_king0 (p := p) hw (kingByteUpTo p .black i) (kingByteUpTo p .white i) i (by omega)]
    rw [kingByteUpTo_succ_king p hK .black i hi hbi]
    rw [kingByteUpTo_succ_of_not_king p .white i hi (by
      rw [hbi]; simp)]
  · simp only [Color.idx, Nat.add_one]
    simp only [scanBlock]
    rw [scanBlock_write_king1 (p := p) hw (kingByteUpTo p .black i) (kingByteUpTo p .white i) i (by omega)]
    rw [kingByteUpTo_succ_king p hK .white i hi hbi]
    rw [kingByteUpTo_succ_of_not_king p .black i hi (by
      rw [hbi]; simp)]

theorem pieceCode_ne_zero (pc : Piece) : pc.code ≠ 0 := by
  obtain ⟨c, t⟩ := pc
  cases c <;> cases t <;> decide

theorem resetLoopBody_step_nonking {p w T} (hw : w.length = 12)
    {s posBlock i pc} (hi : i < 81)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (u8 i))
    (hpos : s.mem posBlock = some (scanBlock p w T i)) (hro : s.ro = false)
    (hbi : boardOpt p i = some pc) (ht : pc.type ≠ .king) :
    ∃ s', ExS Gen.prog s resetLoopBody .normal s' ∧
      s'.mem posBlock = some (scanBlock p w T (i + 1)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.ro = false ∧
      (∀ b, b ≠ posBlock → s'.mem b = s.mem b) := by
  have hpiece : p.pieceAt ⟨i, hi⟩ = some pc := by simpa [boardOpt_eq p i hi] using hbi
  have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
      (.const (.int ⟨32, true⟩ 81))) (boolVal true) := by
    apply EvE_of_eval
    simpa [show decide (i < 81) = true by simp [hi]] using
      (ev_lt81 s i (by omega : i < 256) hl1)
  have hcode256 : pc.code < 256 := by
    obtain ⟨c', t'⟩ := pc
    cases c' <;> cases t' <;> decide
  let s1 : State := { s with locals := s.locals.upd 2 (u8 pc.code) }
  have hset2 : ExS Gen.prog s (.set 2 (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.var 1) 1))) .normal s1 := by
    apply ExS.set
    have he := ev_scan_board_byte hw hl0 hl1 hpos hi
    simpa [s1, hpiece, pieceByte, Nat.mod_eq_of_lt hcode256] using he
  have hl1s1 : s1.locals 1 = some (u8 i) := by simp [s1, Locals.upd, hl1]
  have hl2s1 : s1.locals 2 = some (u8 pc.code) := by simp [s1, Locals.upd]
  have hne : EvE Gen.prog s1 (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
      (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
    exact ev_ne0 hl2s1 hcode256 (pieceCode_ne_zero pc)
  have hcode_lt : pc.code < 2 ^ 32 := by omega
  have htcode : pc.type.code ≠ 8 := by
    intro h
    apply ht
    cases pc with
    | mk c' t' =>
      cases t' <;> simp_all [PieceType.code]
  let s3 : State := { s1 with locals := s1.locals.upd 3 (u32 pc.type.code) }
  have hcall3 : ExS Gen.prog s1 (.call (some 3) 2 [(.var 2)]) .normal s3 := by
    simpa [s3, PieceType.code] using call_pure (s := s1) (d := 3) (f := 2) rfl rfl (by decide)
      (by simp [Gen.shogi_piece_type]) (run_type_piece pc)
      (EvArgs.cons (EvE.var hl2s1) EvArgs.nil)
  have hl3s3 : s3.locals 3 = some (u32 pc.type.code) := by simp [s3, Locals.upd]
  let s4 : State := { s3 with locals := s3.locals.upd 4 (boolVal false) }
  have hset4 : ExS Gen.prog s3 (.set 4 (.land (.const (.int ⟨32, true⟩ 1))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))))) .normal s4 := by
    apply ExS.set
    have htypelt : pc.type.code < 2 ^ 32 := by
      have h16 : pc.type.code < 16 := by
        cases pc with
        | mk c' t' => cases t' <;> simp [PieceType.code]
      omega
    exact ev_set4_nonking hl3s3 htypelt htcode
  have hl4s4 : s4.locals 4 = some (boolVal false) := by simp [s4, Locals.upd]
  have hskip : ExS Gen.prog s4 (.ite (.var 4)
      (.seq (.call (some 5) 1 [(.var 2)])
        (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.var 1))) .skip)
      .normal s4 := by
    apply ExS.ite (bc := false) (EvE.var hl4s4) (by simp [truthy, boolVal])
    exact ExS.skip
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold resetLoopBody
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal, hi])
    apply ExS.seq hset2
    apply ExS.seq
    · apply ExS.ite (bc := true) hne (by simp [truthy, boolVal])
      apply ExS.seq hcall3
      exact hset4
    · exact hskip
  · have heq : scanBlock p w T (i + 1) = scanBlock p w T i := by
      unfold scanBlock
      rw [kingByteUpTo_succ_of_not_king p .black i hi (by
        rw [hbi]; cases pc; simp [ht])]
      rw [kingByteUpTo_succ_of_not_king p .white i hi (by
        rw [hbi]; cases pc; simp [ht])]
    rw [heq]
    simpa [s4, s3, s1] using hpos
  · simp [s4, s3, s1, Locals.upd, hl1]
  · simp [s4, s3, s1, Locals.upd, hl1]
  · simpa [s4, s3, s1] using hro
  · intro b hb; rfl

theorem st_scan_u {s : State} {e ev : Expr} {base x v : Nat} {t : IntTy}
    {p : Position} {w T : List UInt8} {posBlock i : Nat} (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some (scanBlock p w T i))
    (ht : t.signed = false) (he : EvE Gen.prog s e (.int t x))
    (hx : base + x < 114) (hv : EvE Gen.prog s ev (.int IntTy.u8 v))
    (hro : s.ro = false) :
    ExS Gen.prog s (.store (.int ⟨8, false⟩) (.index (.field (.var 0) base) e 1) ev) .normal
      { s with mem := s.mem.write posBlock (base + x) (encodeLE 1 v) } := by
  have hlen : (scanBlock p w T i).length = 114 + T.length := scanBlock_length hw i
  exact ExS.store (p := Gen.prog) (s := s) (ty := .int ⟨8, false⟩)
    (pa := .ptr posBlock (0 + base + x * 1))
    (EvE.index (pb := .ptr posBlock (0 + base))
      (EvE.field (off := base) (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos]; omega)) (elem := 1) he
      (by simp [ht, ptrAddN, hpos, hlen]; omega)) hv hro
      (by
        rw [show store s.mem (.int ⟨8, false⟩) (.ptr posBlock (0 + base + x * 1))
              (.int IntTy.u8 v) = writeBytes s.mem posBlock (0 + base + x * 1) (encodeLE 1 v) by
          simp [store, IntTy.u8, Ty.size, IntTy.bytes]]
        unfold writeBytes
        rw [hpos]
        simp only
        rw [if_pos (by rw [hlen]; simp [IntTy.bytes, encodeLE]; omega)]
        simp [Mem.write, hpos])

theorem resetLoopBody_step_king {p w T} (hw : w.length = 12) (hK : KingsUnique p)
    {s posBlock i c} (hi : i < 81)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (u8 i))
    (hpos : s.mem posBlock = some (scanBlock p w T i)) (hro : s.ro = false)
    (hbi : boardOpt p i = some ⟨c, .king⟩) :
    ∃ s', ExS Gen.prog s resetLoopBody .normal s' ∧
      s'.mem posBlock = some (scanBlock p w T (i + 1)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.ro = false ∧
      (∀ b, b ≠ posBlock → s'.mem b = s.mem b) := by
  have hpiece : p.pieceAt ⟨i, hi⟩ = some ⟨c, .king⟩ := by
    simpa [boardOpt_eq p i hi] using hbi
  have hcode256 : (Piece.code ⟨c, .king⟩) < 256 := by
    cases c <;> decide
  have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
      (.const (.int ⟨32, true⟩ 81))) (boolVal true) := by
    apply EvE_of_eval
    simpa [show decide (i < 81) = true by simp [hi]] using
      (ev_lt81 s i (by omega : i < 256) hl1)
  let s1 : State := { s with locals := s.locals.upd 2 (u8 (Piece.code ⟨c, .king⟩)) }
  have hset2 : ExS Gen.prog s (.set 2 (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.var 1) 1))) .normal s1 := by
    apply ExS.set
    have he := ev_scan_board_byte hw hl0 hl1 hpos hi
    simpa [s1, hpiece, pieceByte, Nat.mod_eq_of_lt hcode256] using he
  have hl1s1 : s1.locals 1 = some (u8 i) := by simp [s1, Locals.upd, hl1]
  have hl2s1 : s1.locals 2 = some (u8 (Piece.code ⟨c, .king⟩)) := by simp [s1, Locals.upd]
  have hne : EvE Gen.prog s1 (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
      (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
    exact ev_ne0 hl2s1 hcode256 (by
      have : (Piece.code ⟨c, .king⟩) = 8 + 16 * c.idx := by rfl
      omega)
  let s3 : State := { s1 with locals := s1.locals.upd 3 (u32 8) }
  have hcall3 : ExS Gen.prog s1 (.call (some 3) 2 [(.var 2)]) .normal s3 := by
    simpa [s3, PieceType.code] using call_pure (s := s1) (d := 3) (f := 2) rfl rfl (by decide)
      (by simp [Gen.shogi_piece_type]) (run_type_piece ⟨c, .king⟩)
      (EvArgs.cons (EvE.var hl2s1) EvArgs.nil)
  have hl3s3 : s3.locals 3 = some (u32 8) := by simp [s3, Locals.upd]
  let s4 : State := { s3 with locals := s3.locals.upd 4 (boolVal true) }
  have hset4 : ExS Gen.prog s3 (.set 4 (.land (.const (.int ⟨32, true⟩ 1))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))))) .normal s4 := by
    apply ExS.set
    exact ev_set4_king hl3s3
  have hl4s4 : s4.locals 4 = some (boolVal true) := by simp [s4, Locals.upd]
  have hl2s4 : s4.locals 2 = some (u8 (Piece.code ⟨c, .king⟩)) := by
    simpa [s4, s3, Locals.upd] using hl2s1
  let s5 : State := { s4 with locals := s4.locals.upd 5 (u32 c.idx) }
  have hcall5 : ExS Gen.prog s4 (.call (some 5) 1 [(.var 2)]) .normal s5 := by
    simpa [s5] using call_pure (s := s4) (d := 5) (f := 1) rfl rfl (by decide)
      (by simp [Gen.shogi_piece_color]) (run_color_piece ⟨c, .king⟩)
      (EvArgs.cons (EvE.var hl2s4) EvArgs.nil)
  have hl5s5 : s5.locals 5 = some (u32 c.idx) := by simp [s5, Locals.upd]
  have hl1s5 : s5.locals 1 = some (u8 i) := by simp [s5, s4, s3, s1, Locals.upd, hl1]
  let s6 : State := { s5 with mem := s5.mem.write posBlock (112 + c.idx) (encodeLE 1 i) }
  have hstore : ExS Gen.prog s5 (.store (.int ⟨8, false⟩)
      (.index (.field (.var 0) 112) (.var 5) 1) (.var 1)) .normal s6 := by
    exact st_scan_u hw hl0 hpos (t := IntTy.u32) rfl
      (show EvE Gen.prog s5 (.var 5) (.int IntTy.u32 c.idx) from EvE.var hl5s5)
      (by cases c <;> simp [Color.idx]) (EvE.var hl1s5) hro
  have hwriteBlock : s6.mem posBlock = some (scanBlock p w T (i + 1)) := by
    rw [show s6.mem posBlock =
        (scanBlock p w T i).take (112 + c.idx) ++ encodeLE 1 i ++
          (scanBlock p w T i).drop (112 + c.idx + 1) by
      exact write_some2 posBlock (112 + c.idx) (encodeLE 1 i) hpos]
    exact congrArg some (scanBlock_store_king (p := p) hK hw i hi c hbi (T := T))
  have hite4 : ExS Gen.prog s4 (.ite (.var 4)
      (.seq (.call (some 5) 1 [(.var 2)])
        (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1) (.var 1))) .skip)
      .normal s6 := by
    apply ExS.ite (bc := true) (EvE.var hl4s4) (by simp [truthy, boolVal])
    exact ExS.seq hcall5 hstore
  have hite1 : ExS Gen.prog s1 (.ite (.bin .ne (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.var 2)) (.const (.int ⟨32, true⟩ 0)))
      (.seq (.call (some 3) 2 [(.var 2)])
        (.set 4 (.land (.const (.int ⟨32, true⟩ 1))
          (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8)))))))
      (.set 4 (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    apply ExS.ite (bc := true) hne (by simp [truthy, boolVal])
    exact ExS.seq hcall3 hset4
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold resetLoopBody
    exact ExS.ite (bc := true) hcond (by simp [truthy, boolVal, hi])
      (ExS.seq hset2 (ExS.seq hite1 hite4))
  · exact hwriteBlock

  · simp [s6, s5, s4, s3, s1, Locals.upd, hl1]
  · simp [s6, s5, s4, s3, s1, Locals.upd, hl1]
  · simpa [s6, s5, s4, s3, s1] using hro
  · intro b hb
    simp [s6, s5, s4, s3, s1, Locals.upd, Mem.write_ne hb]

theorem resetLoopBody_step {p w T} (hw : w.length = 12) (hS : p.Shaped) (hK : KingsUnique p)
    {s posBlock i} (hi : i < 81)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (u8 i))
    (hpos : s.mem posBlock = some (scanBlock p w T i)) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s resetLoopBody .normal s' ∧
      s'.mem posBlock = some (scanBlock p w T (i + 1)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.ro = false ∧
      (∀ b, b ≠ posBlock → s'.mem b = s.mem b) := by
  cases hbi : boardOpt p i with
  | none =>
      exact resetLoopBody_step_none hw hi hl0 hl1 hpos hro hbi
  | some pc =>
      cases pc with
      | mk c t =>
        cases t with
        | king =>
          simpa using resetLoopBody_step_king hw hK hi hl0 hl1 hpos hro hbi
        | pawn => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | lance => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | knight => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | silver => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | gold => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | bishop => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | rook => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | proPawn => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | proLance => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | proKnight => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | proSilver => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | horse => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)
        | dragon => exact resetLoopBody_step_nonking hw hi hl0 hl1 hpos hro hbi (by cases c <;> decide)

theorem reset_history_loop0_runs {p w T} (hw : w.length = 12) (hS : p.Shaped) (hK : KingsUnique p)
    {s posBlock i} (hi_le : i ≤ 81)
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (u8 i))
    (hpos : s.mem posBlock = some (scanBlock p w T i)) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.reset_history_loop0 .normal s' ∧
      s'.mem posBlock = some (scanBlock p w T 81) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = some (u8 81) ∧ s'.ro = false ∧
      (∀ b, b ≠ posBlock → s'.mem b = s.mem b) := by
  let P : Nat → Prop := fun d => ∀ (i : Nat) (s : State), i + d = 81 → i ≤ 81 →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (u8 i) →
    s.mem posBlock = some (scanBlock p w T i) → s.ro = false →
    ∃ s', ExS Gen.prog s Gen.reset_history_loop0 .normal s' ∧
      s'.mem posBlock = some (scanBlock p w T 81) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = some (u8 81) ∧ s'.ro = false ∧
      (∀ b, b ≠ posBlock → s'.mem b = s.mem b)
  have hP : ∀ d, P d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i s hi_eq hi_le' hl0' hl1' hpos' hro'
      by_cases hi81 : i = 81
      · subst i
        refine ⟨s, ?_, ?_, rfl, ?_, hro', fun b hb => rfl⟩
        · unfold Gen.reset_history_loop0
          apply ExS.loop_brk
          apply ExS.ite (bc := false)
          · apply EvE_of_eval
            simpa [show decide (81 < 81) = false by decide] using
              (ev_lt81 s 81 (by decide : 81 < 256) hl1')
          · simp [truthy, boolVal]
          · exact ExS.brk
        · simpa using hpos'
        · simpa using hl1'
      · have hi : i < 81 := by omega
        obtain ⟨s1, hbody, hpos1, hl0_1, hl1_1, hro1, hframeBody⟩ :=
          resetLoopBody_step hw hS hK hi hl0' hl1' hpos' hro'
        let s2 : State := { s1 with locals := s1.locals.upd 1 (u8 (i + 1)) }
        have hl1_1' : s1.locals 1 = some (u8 i) := by rw [hl1_1]; exact hl1'
        have hstep : ExS Gen.prog s1 (.set 1 (.cast ⟨8, false⟩
            (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
              (.const (.int ⟨32, true⟩ 1))))) .normal s2 := by
          apply ExS.set
          apply EvE_of_eval
          simpa [s2, u8, Nat.mod_eq_of_lt (by omega : i + 1 < 256)] using ev_succ s1 i hi hl1_1'
        have hl0_2 : s2.locals 0 = some (posPtr' posBlock) := by
          simpa [s2, Locals.upd] using
            (show s1.locals 0 = some (posPtr' posBlock) by rw [hl0_1]; exact hl0')
        have hpos2 : s2.mem posBlock = some (scanBlock p w T (i + 1)) := by
          simpa [s2] using hpos1
        have hro2 : s2.ro = false := by simpa [s2] using hro1
        obtain ⟨s', hrest, hposF, hl0F, hl1F, hroF, hframeRest⟩ :=
          ih (d - 1) (by omega) (i + 1) s2 (by omega) (by omega) hl0_2 rfl hpos2 hro2
        refine ⟨s', ?_, ?_, ?_, ?_, hroF, ?_⟩
        · unfold Gen.reset_history_loop0
          exact ExS.loop_next hbody (Or.inl rfl) hstep hrest
        · exact hposF
        · simpa [s2, Locals.upd] using hl0F.trans hl0_1
        · exact hl1F
        · intro b hb
          exact (hframeRest b hb).trans (hframeBody b hb)
  exact hP (81 - i) i s (by omega) hi_le hl0 hl1 hpos hro

theorem w0len (p : Position) : (((encode p).drop 100).take 12).length = 12 := by
  simp [Shogi.C.encode_length p]
theorem encode_drop112 (p : Position) : (encode p).drop 112 = [kingByte p .black, kingByte p .white] := by
  have hlen : (encode p).length = 114 := Shogi.C.encode_length p
  have hw0 : (((encode p).drop 100).take 12).length = 12 := w0len p
  apply List.ext_getElem?
  intro i
  by_cases hi : i = 0
  · subst i
    rw [List.getElem?_drop]
    have hlt : 112 < (encode p).length := by rw [hlen]; omega
    rw [List.getElem?_eq_getElem hlt]
    have hkw := encodeW_getD_king p (w := ((encode p).drop 100).take 12) hw0 .black
    rw [encodeW_self] at hkw
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Color.idx] using hkw
  · by_cases hi1 : i = 1
    · subst i
      rw [List.getElem?_drop]
      have hlt : 113 < (encode p).length := by rw [hlen]; omega
      rw [List.getElem?_eq_getElem hlt]
      have hkw := encodeW_getD_king p (w := ((encode p).drop 100).take 12) hw0 .white
      rw [encodeW_self] at hkw
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Color.idx] using hkw
    · have hdrop : (List.drop 112 (encode p)).length ≤ i := by simp [hlen]; omega
      have hdrop2 : ([kingByte p .black, kingByte p .white] : List UInt8).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hdrop, List.getElem?_eq_none hdrop2]


theorem scanBlock_81 (p : Position) (hS : p.Shaped) (hK : KingsUnique p) {w T : List UInt8}
    (hw : w.length = 12) : scanBlock p w T 81 = encodeW p w ++ T := by
  unfold scanBlock scanW encodeW
  rw [kingByteUpTo_81 p hS hK .black, kingByteUpTo_81 p hS hK .white]
  rw [encode_drop112]
  simp

theorem ev_const_u8_255 {s : State} :
    EvE Gen.prog s (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255))) (u8 255) := by
  apply EvE_of_eval (n := 2)
  simp [evalExpr, evalCast, u8, IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt,
    Nat.mod_eq_of_lt (by omega : 255 < 256), show ¬ (2147483648 ≤ 255) by decide]

theorem reset_history_king_scan (p : Position) (hS : p.Shaped) (hK : KingsUnique p)
    {w T : List UInt8} (hw : w.length = 12) (hWlen : (encodeW p w ++ T).length = 41088)
    {M : Mem} {posBlock : Nat} (hm : M posBlock = some (encodeW p w ++ T)) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.reset_history.params [posPtr' posBlock], M, false⟩
      (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 0)) 1)
          (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255))))
        (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 1)) 1)
          (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255))))
          (.seq (.set 1 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.reset_history_loop0))) .normal s' ∧
      s'.mem posBlock = some (encodeW p w ++ T) ∧ s'.ro = false ∧
      s'.locals 0 = some (posPtr' posBlock) ∧ s'.mem = M ∧
      (∃ sa sb sc : State,
        ExS Gen.prog ⟨frameLocals Gen.reset_history.params [posPtr' posBlock], M, false⟩
          (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 0)) 1)
            (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255)))) .normal sa ∧
        ExS Gen.prog sa
          (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 1)) 1)
            (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255)))) .normal sb ∧
        ExS Gen.prog sb (.set 1 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal sc ∧
        ExS Gen.prog sc Gen.reset_history_loop0 .normal s') := by
  let s0 : State := ⟨frameLocals Gen.reset_history.params [posPtr' posBlock], M, false⟩
  have hl0 : s0.locals 0 = some (posPtr' posBlock) := by simp [s0, frameLocals, Gen.reset_history]
  have hpos81 : s0.mem posBlock = some (scanBlock p w T 81) := by
    simpa [s0, scanBlock_81 p hS hK hw] using hm
  let s1 : State := { s0 with mem := s0.mem.write posBlock 112 (encodeLE 1 255) }
  have hstore0 : ExS Gen.prog s0 (.store (.int ⟨8, false⟩)
      (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 0)) 1)
      (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255)))) .normal s1 := by
    have hp0 : EvE Gen.prog s0 (.field (.var 0) 112) (.ptr posBlock 112) := by
      exact EvE.field (EvE.var hl0) (by
        simp [ptrAddN, posPtr', hpos81, scanBlock_length hw 81]; omega)
    have hp : EvE Gen.prog s0 (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 0)) 1)
        (.ptr posBlock 112) := by
      have hto : ({width:=32,signed:=true} : IntTy).toInt 0 = 0 := by simp [IntTy.toInt, IntTy.i32]
      have hr : ptrAdd s0.mem (.ptr posBlock 112) (({width:=32,signed:=true} : IntTy).toInt 0 * 1) =
          .ok (.ptr posBlock 112) := by
        rw [hto]
        simp [ptrAdd]
        rw [hpos81]
        simp only
        rw [if_pos (by rw [scanBlock_length hw 81]; omega)]
      exact EvE.index (pb := .ptr posBlock 112) hp0 (EvE.const _) (by simpa using hr)
    exact ExS.store hp ev_const_u8_255 rfl (by
      change writeBytes s0.mem posBlock 112 (encodeLE 1 255) = .ok s1.mem
      unfold writeBytes
      rw [hpos81]
      simp only
      rw [if_pos (by rw [scanBlock_length hw 81]; simp [encodeLE]; omega)]
      simp [s1, Mem.write, hpos81])
  have hpos1 : s1.mem posBlock = some (scanW p w 255 (kingByteUpTo p .white 81) ++ T) := by
    rw [show s1.mem posBlock = (scanBlock p w T 81).take 112 ++ encodeLE 1 255 ++
        (scanBlock p w T 81).drop 113 by
      exact write_some2 posBlock 112 (encodeLE 1 255) hpos81]
    exact congrArg some (scanBlock_write_king0 (p := p) hw
      (kingByteUpTo p .black 81) (kingByteUpTo p .white 81) 255 (by omega) (T := T))
  let s2 : State := { s1 with mem := s1.mem.write posBlock 113 (encodeLE 1 255) }
  have hp0 : EvE Gen.prog s1 (.field (.var 0) 112) (.ptr posBlock 112) := by
    exact EvE.field (EvE.var (by simpa [s1] using hl0)) (by
      simp [ptrAddN, posPtr', hpos1]
      have hsw : (scanW p w 255 (kingByteUpTo p .white 81)).length = 114 :=
        scanW_length p hw 255 (kingByteUpTo p .white 81)
      omega)
  have hp1 : EvE Gen.prog s1 (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 1)) 1)
      (.ptr posBlock 113) := by
    have hto : ({width:=32,signed:=true} : IntTy).toInt 1 = 1 := by simp [IntTy.toInt]
    have hr : ptrAdd s1.mem (.ptr posBlock 112) (({width:=32,signed:=true} : IntTy).toInt 1 * 1) =
        .ok (.ptr posBlock 113) := by
      rw [hto]
      simp [ptrAdd]
      rw [hpos1]
      simp only
      rw [if_pos (by
        have hlen := scanW_length p hw 255 (kingByteUpTo p .white 81)
        rw [List.length_append, hlen]
        omega)]
    exact EvE.index (pb := .ptr posBlock 112) hp0 (EvE.const _) (by simpa using hr)
  have hstore1 : ExS Gen.prog s1 (.store (.int ⟨8, false⟩)
      (.index (.field (.var 0) 112) (.const (.int ⟨32, true⟩ 1)) 1)
      (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 255)))) .normal s2 := by
    exact ExS.store hp1 ev_const_u8_255 rfl (by
      change writeBytes s1.mem posBlock 113 (encodeLE 1 255) = .ok s2.mem
      unfold writeBytes
      rw [hpos1]
      simp only
      rw [if_pos (by
        have hlen := scanW_length p hw 255 (kingByteUpTo p .white 81)
        rw [List.length_append, hlen]
        simp [encodeLE])]
      simp [s2, Mem.write, hpos1])
  have hpos2 : s2.mem posBlock = some (scanBlock p w T 0) := by
    rw [show s2.mem posBlock = (scanW p w 255 (kingByteUpTo p .white 81) ++ T).take 113 ++
        encodeLE 1 255 ++ (scanW p w 255 (kingByteUpTo p .white 81) ++ T).drop 114 by
      exact write_some2 posBlock 113 (encodeLE 1 255) hpos1]
    rw [scanBlock_write_king1 (p := p) hw 255 (kingByteUpTo p .white 81) 255 (by omega)]
    rfl
  let s3 : State := { s2 with locals := s2.locals.upd 1 (u8 0) }
  have hset1 : ExS Gen.prog s2 (.set 1 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s3 := by
    apply ExS.set
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u8, IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt,
      Nat.mod_eq_of_lt (by omega : 0 < 256), show ¬ (2147483648 ≤ 0) by omega]
  have hpos3 : s3.mem posBlock = some (scanBlock p w T 0) := by simpa [s3] using hpos2
  obtain ⟨s4, hloop, hpos4, hl0_4, _, hro4, hframe4⟩ :=
    reset_history_loop0_runs (s := s3) hw hS hK (i := 0) (by omega)
      (by simpa [s3, s2, s1, Locals.upd] using hl0) rfl hpos3 rfl
  have hmemFull : s4.mem = M := by
    funext b
    by_cases hb : b = posBlock
    · subst b
      rw [hm]
      simpa [scanBlock_81 p hS hK hw] using hpos4
    · have h := hframe4 b hb
      simpa [s3, s2, s1, s0, Mem.upd_ne hb, Mem.write_ne hb] using h
  refine ⟨s4, ?_, ?_, hro4, ?_, hmemFull, ?_⟩
  · exact ExS.seq hstore0 (ExS.seq hstore1 (ExS.seq hset1 hloop))
  · simpa [scanBlock_81 p hS hK hw] using hpos4
  · exact hl0_4.trans hl0
  · exact ⟨s1, s2, s3, hstore0, hstore1, hset1, hloop⟩
