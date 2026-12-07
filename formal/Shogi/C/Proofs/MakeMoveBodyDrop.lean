import Shogi.C.Proofs.MakeMoveBody
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs
/-- The `bDrop4` bounds check is false on the drop success path: the hand index
    is in range, the hand count is `1 ≤ v ≤ 18`, and the destination square is
    empty. -/
theorem bDrop4Cond_false {s : State} {iw v : Nat}
    (hl10 : s.locals 10 = some (.int IntTy.i32 iw)) (hi : iw < 2 ^ 31)
    (hhand : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)) (.int IntTy.u8 v))
    (hv0 : 0 < v) (hv18 : v ≤ 18)
    (hboard : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))
      (.int IntTy.u8 0)) :
    EvE Gen.prog s bDrop4Cond (boolVal false) := by
  have hA : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0)))
      (boolVal false) := by
    apply EvE.bin (EvE.var hl10) (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ iw) by omega,
      show ¬ ((↑iw : Int) < 0) by omega]
  have hcastB : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.int IntTy.i32 v) :=
    EvE.cast hhand (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)])
  have hB : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))
      (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    apply EvE.bin hcastB (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ v) by omega, show ¬ (v = 0) by omega]
  have hC : EvE Gen.prog s (.bin .gt (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))
      (.const (.int ⟨32, true⟩ 18))) (boolVal false) := by
    apply EvE.bin hcastB (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ v) by omega,
      show ¬ ((↑v : Int) > 18) by omega]
  have hcastD : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1)))
      (.int IntTy.i32 0) :=
    EvE.cast hboard (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hD : EvE Gen.prog s (.bin .ne (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1)))
      (.const (.int ⟨32, true⟩ 0))) (boolVal false) :=
    EvE.bin hcastD (EvE.const _) (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal])
  unfold bDrop4Cond
  exact EvE.lor_false
    (EvE.lor_false
      (EvE.lor_false hA (truthy_boolVal false) hB (truthy_boolVal false))
      (truthy_boolVal false) hC (truthy_boolVal false))
    (truthy_boolVal false) hD (truthy_boolVal false)

theorem binInt_i32_sub {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hab : b ≤ a) :
    binInt .sub IntTy.i32 (.int IntTy.i32 a) (.int IntTy.i32 b) = .ok (.int IntTy.i32 (a - b)) := by
  simp [binInt, intOf, arith, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal,
    show ¬ (2147483648 ≤ a) by omega, show ¬ (2147483648 ≤ b) by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1; congr 1
  have h0 : (0 : Int) ≤ (a : Int) - (b : Int) := by omega
  have h1 : (a : Int) - (b : Int) < 4294967296 := by omega
  have h2 : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt h0 h1, h2]
  simp

theorem i32_to_u8 {n : Nat} (h : n < 256) :
    evalCast IntTy.u8 (.int IntTy.i32 n) = .ok (u8 n) := by
  simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    show ¬ (2147483648 ≤ n) by omega]
  have h0 : (0 : Int) ≤ (n : Int) := by omega
  have h1 : (n : Int) < 256 := by omega
  rw [Int.emod_eq_of_lt h0 h1]
  simp

/-- The decremented hand count: `bDrop8Val` evaluates to `nb - 1`. -/
theorem bDrop8Val_concrete {s : State} {nb : Nat}
    (hhand : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)) (.int IntTy.u8 nb))
    (hnb : 0 < nb) (hnb8 : nb < 256) :
    EvE Gen.prog s bDrop8Val (u8 (nb - 1)) := by
  unfold bDrop8Val
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))) (.int IntTy.i32 nb) :=
    EvE.cast hhand (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : nb < 2 ^ 32)])
  have hsub : EvE Gen.prog s (.bin .sub (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1)))
      (.const (.int ⟨32, true⟩ 1))) (.int IntTy.i32 (nb - 1)) := by
    apply EvE.bin hcast (EvE.const _)
    exact binInt_i32_sub (by omega : nb < 2 ^ 31) (by omega : 1 < 2 ^ 31) (by omega : 1 ≤ nb)
  exact EvE.cast hsub (i32_to_u8 (by omega))

/-- The hand store of `bDrop8` into the position block. -/
theorem bDrop8_store {s : State} {posBlock off v : Nat} {B : Block}
    (hb : s.mem posBlock = some B) (hfit : off + 1 ≤ B.length) :
    store s.mem (.int ⟨8, false⟩) (.ptr posBlock off) (u8 v) =
      .ok (s.mem.write posBlock off (encodeLE 1 v)) := by
  simp [store, u8, IntTy.u8, IntTy.bytes,
    writeBytes_ok hb (by simp [encodeLE]; omega : off + (encodeLE 1 v).length ≤ B.length)]

/-- The `board[to]` byte read from the live position block. -/
theorem ev_board_byte_to {s : State} {p : Position} {w T : List UInt8} {posBlock i : Nat}
    (hw : w.length = 12) (hl0 : s.locals 0 = some (posPtr' posBlock))
    (he : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 i))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088) (hi : i < 81) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))
      (u8 (pieceByte (p.pieceAt ⟨i, hi⟩)).toNat) := by
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr posBlock 0) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  have hpi : EvE Gen.prog s
      (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1)
      (.ptr posBlock i) := by
    apply EvE.index (pb := .ptr posBlock 0) hp0 he
    simp [ptrAddN, IntTy.u8, hpos, hTlen, Nat.zero_add]
    omega
  apply EvE.load hpi
  have hoff : i < (encodeW p w).length := by rw [hlen]; omega
  have hr : readBytes s.mem posBlock i 1 = .ok [pieceByte (p.pieceAt ⟨i, hi⟩)] := by
    unfold readBytes
    rw [hpos]; simp only
    rw [if_pos (by rw [hTlen]; omega)]
    rw [show (encodeW p w ++ T).drop i = (encodeW p w).drop i ++ T by
      rw [List.drop_append_of_le_length (i := i) (by rw [hlen]; omega)]]
    rw [List.take_append_of_le_length (i := 1) (by rw [List.length_drop]; rw [hlen]; omega)]
    rw [List.drop_eq_getElem_cons hoff]
    simp only [List.take_succ_cons, List.take_zero]
    congr 1
    rw [show (encodeW p w)[i] = pieceByte (p.pieceAt ⟨i, hi⟩) by
      have h := encodeW_getD_board (w := w) p ⟨i, hi⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some] at h
      exact h]
  simp [load, Ty.size, IntTy.bytes, hr, decodeLE, Nat.add_zero, Nat.mul_zero]
  rfl

