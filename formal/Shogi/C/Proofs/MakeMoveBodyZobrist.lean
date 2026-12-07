import Shogi.C.Proofs.MakeMoveBodyDrop
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs
theorem binInt_u32_sub {a b : Nat} (hab : b ≤ a) :
    binInt .sub IntTy.u32 (.int IntTy.u32 a) (.int IntTy.u32 b) = .ok (.int IntTy.u32 (a - b)) := by
  simp [binInt, intOf, IntTy.u32, IntTy.modulus]
  omega

/-- The two-level Zobrist hand-key pointer `&K.hand[side][type]`. -/
theorem ev_handkey_ptr2 {s : State} {cidx iw : Nat} {B : Block}
    (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hc : cidx < 2) (hi : iw < 7) :
    EvE Gen.prog s (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152)
      (.ptr 8198 (cidx * 1064 + iw * 152)) := by
  have hp0 : EvE Gen.prog s (.const (.ptr 8198 0)) (.ptr 8198 0) := EvE.const _
  have hp1 : EvE Gen.prog s (.index (.const (.ptr 8198 0)) (.var 5) 1064)
      (.ptr 8198 (cidx * 1064)) := by
    apply EvE.index (pb := .ptr 8198 0) hp0 (EvE.var hl5)
    simp [ptrAddN, IntTy.u32, hB, Nat.zero_add]
    omega
  apply EvE.index (pb := .ptr 8198 (cidx * 1064)) hp1 (EvE.var hl10)
  rw [if_pos (show IntTy.i32.signed = true from rfl)]
  rw [i32_toInt_of_lt (by omega : iw < 2 ^ 31)]
  simp only [ptrAdd]
  rw [hB]
  simp only
  rw [if_pos]
  · refine congrArg (fun n => Res.ok (Val.ptr 8198 n)) ?_
    have hnn : (0 : Int) ≤ (↑(cidx * 1064) : Int) + ↑iw * ↑152 := by omega
    have h1 : ((↑(cidx * 1064) : Int) + ↑iw * ↑152) = ((cidx * 1064 + iw * 152 : Nat) : Int) := by
      omega
    apply Int.natCast_inj.mp
    exact (Int.toNat_of_nonneg (a := (↑(cidx * 1064) : Int) + ↑iw * ↑152) hnn).trans h1
  · omega

/-- The Zobrist hand-key pointer `&K.hand[side][type][n]`. -/
theorem ev_handkey_ptr3 {s : State} {cidx iw nb : Nat} {B : Block}
    (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hl13 : s.locals 13 = some (u32 nb))
    (hc : cidx < 2) (hi : iw < 7) (hn : nb < 19) :
    EvE Gen.prog s (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152)
      (.var 13) 8) (.ptr 8198 (cidx * 1064 + iw * 152 + nb * 8)) := by
  apply EvE.index (pb := .ptr 8198 (cidx * 1064 + iw * 152))
    (ev_handkey_ptr2 hB hBl hl5 hl10 hc hi) (EvE.var hl13)
  simp only [IntTy.u32, Bool.false_eq_true, ↓reduceIte, ptrAddN]
  rw [hB]
  simp only
  have hfit : cidx * 1064 + iw * 152 + nb * 8 ≤ B.length := by
    calc cidx * 1064 + iw * 152 + nb * 8
      _ ≤ 1 * 1064 + 6 * 152 + 18 * 8 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 1064 (by omega : cidx ≤ 1))
            (Nat.mul_le_mul_right 152 (by omega : iw ≤ 6))) (Nat.mul_le_mul_right 8 (by omega : nb ≤ 18))
      _ ≤ 2 * 1064 := by decide
      _ ≤ B.length := hBl
  exact if_pos hfit

/-- The Zobrist hand-key pointer for the decremented count `n - 1`. -/
theorem ev_handkey_ptr3_pred {s : State} {cidx iw nb : Nat} {B : Block}
    (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hl13 : s.locals 13 = some (u32 nb))
    (hc : cidx < 2) (hi : iw < 7) (hn1 : 1 ≤ nb) (hn : nb < 19) :
    EvE Gen.prog s (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152)
      (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)
      (.ptr 8198 (cidx * 1064 + iw * 152 + (nb - 1) * 8)) := by
  have hc1 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  have hsub : EvE Gen.prog s (.bin .sub (some ⟨32, false⟩) (.var 13)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (u32 (nb - 1)) := by
    apply EvE.bin (EvE.var hl13) hc1
    exact binInt_u32_sub hn1
  apply EvE.index (pb := .ptr 8198 (cidx * 1064 + iw * 152))
    (ev_handkey_ptr2 hB hBl hl5 hl10 hc hi) hsub
  simp only [IntTy.u32, Bool.false_eq_true, ↓reduceIte, ptrAddN]
  rw [hB]
  simp only
  have hfit : cidx * 1064 + iw * 152 + (nb - 1) * 8 ≤ B.length := by
    calc cidx * 1064 + iw * 152 + (nb - 1) * 8
      _ ≤ 1 * 1064 + 6 * 152 + 18 * 8 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 1064 (by omega : cidx ≤ 1))
            (Nat.mul_le_mul_right 152 (by omega : iw ≤ 6)))
            (Nat.mul_le_mul_right 8 (by omega : nb - 1 ≤ 18))
      _ ≤ 2 * 1064 := by decide
      _ ≤ B.length := hBl
  exact if_pos hfit

/-- The `bDrop7` hash update: `next_hash ^^^= K.hand[side][type][before] ^^^
    K.hand[side][type][before - 1]`. -/
theorem bDrop7Val_concrete {s : State} {cidx iw nb nh0 : Nat} {K : Keys} {B : Block}
    (hZ : ZobristIn s.mem K) (hB : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hl10 : s.locals 10 = some (.int IntTy.i32 iw))
    (hl13 : s.locals 13 = some (u32 nb)) (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hc : cidx < 2) (hi : iw < 7) (hn1 : 1 ≤ nb) (hn : nb < 19) (h8 : nh0 < 2 ^ 64) :
    EvE Gen.prog s bDrop7Val
      (.int IntTy.u64 (nh0 ^^^ (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩))) := by
  unfold bDrop7Val
  let idxA : Expr := (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152)
    (.var 13) 8)
  let idxB : Expr := (.index (.index (.index (.const (.ptr 8198 0)) (.var 5) 1064) (.var 10) 152)
    (.bin .sub (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)
  have hbn : ∀ (c : Fin 2) (t : Fin 7) (n : Fin 19), K.hand c t n < 2 ^ 64 := hZ.2.1
  have hkA : K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩ < 2 ^ 64 := hbn _ _ _
  have hkB : K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩ < 2 ^ 64 := hbn _ _ _
  have hloadA : EvE Gen.prog s (.load (.int ⟨64, false⟩) idxA)
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩)) :=
    EvE.load (ev_handkey_ptr3 hB hBl hl5 hl10 hl13 hc hi hn)
      (hZ.loadHand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩)
  have hloadB : EvE Gen.prog s (.load (.int ⟨64, false⟩) idxB)
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩)) :=
    EvE.load (ev_handkey_ptr3_pred hB hBl hl5 hl10 hl13 hc hi hn1 hn)
      (hZ.loadHand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩)
  have hinner : EvE Gen.prog s (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) idxA)
      (.load (.int ⟨64, false⟩) idxB))
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩)) := by
    apply EvE.bin hloadA hloadB
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  have hcastInner : EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) idxA) (.load (.int ⟨64, false⟩) idxB)))
      (.int IntTy.u64 (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩)) :=
    EvE.cast hinner (by simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hkA hkB)])
  have hcast8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 8)) (.int IntTy.u64 nh0) :=
    EvE.cast (EvE.var hl8) (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt h8])
  have houter : EvE Gen.prog s (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
      (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) idxA)
        (.load (.int ⟨64, false⟩) idxB))))
      (.int IntTy.u64 (nh0 ^^^ (K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb, hn⟩ ^^^
        K.hand ⟨cidx, hc⟩ ⟨iw, hi⟩ ⟨nb - 1, by omega⟩))) := by
    apply EvE.bin hcast8 hcastInner
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  exact EvE.cast houter (by simp [evalCast, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h8 (Nat.xor_lt_two_pow hkA hkB))])
