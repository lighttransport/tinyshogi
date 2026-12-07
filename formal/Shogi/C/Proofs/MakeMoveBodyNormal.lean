/-
  R5 fid 41: ground facts for the normal (non-drop) branch of
  `shogi_make_move_internal`.  These discharge the early rejects on the
  success path: the from/to bounds, the `moving_piece`/colour consistency
  check, an optional promotion, and an absent capture.
-/
import Shogi.C.Proofs.MakeMoveBodyZobrist
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem piece_code_pos (q : Piece) : 0 < q.code := by
  rcases q with ⟨c, t⟩; cases c <;> cases t <;> decide

theorem piece_type_code_le (q : Piece) : q.type.code ≤ 14 := by
  cases q.type <;> decide

/-- `bNormal1` is false when `from < 81` and the move is not a drop. -/
theorem bNormal1Cond_false {s : State} {src : Nat}
    (hfrom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0))
      (.int IntTy.u8 src))
    (hdrop : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 4))
      (.int IntTy.u8 0))
    (hfrom81 : src < 81) :
    EvE Gen.prog s bNormal1Cond (boolVal false) := by
  have hcastF : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
      (.int IntTy.i32 src) :=
    EvE.cast hfrom (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : src < 2 ^ 32)])
  have hA : EvE Gen.prog s
      (.bin .ge (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
        (.const (.int ⟨32, true⟩ 81))) (boolVal false) := by
    apply EvE.bin hcastF (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ src) by omega,
      show ¬ ((↑src : Int) ≥ 81) by omega]
  have hcastD : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))
      (.int IntTy.i32 0) :=
    EvE.cast hdrop (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hB : EvE Gen.prog s
      (.bin .ne (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))
        (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    apply EvE.bin hcastD (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal]
  unfold bNormal1Cond
  exact EvE.lor_false hA (truthy_boolVal false) hB (truthy_boolVal false)

/-- The `bNormal4` moving-piece consistency condition. -/
def bNormal4Cond : Expr :=
  (.lor
    (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0)))
    (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))))

/-- `bNormal4` is false for a real piece (`moving_piece != EMPTY`,
    `moving_type <= DRAGON`). -/
theorem bNormal4Cond_false {s : State} {q : Piece}
    (h7 : EvE Gen.prog s (.var 7) (.int IntTy.u8 q.code))
    (h14 : EvE Gen.prog s (.var 14) (.int IntTy.u32 q.type.code)) :
    EvE Gen.prog s bNormal4Cond (boolVal false) := by
  have hcode0 : q.code ≠ 0 := Nat.ne_of_gt (piece_code_pos q)
  have hcode14 : q.type.code ≤ 14 := piece_type_code_le q
  have hcode256 : q.code < 256 := piece_code_lt q
  have hcast7 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 7)) (.int IntTy.i32 q.code) :=
    EvE.cast h7 (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : q.code < 2 ^ 32)])
  have hA : EvE Gen.prog s
      (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
        (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    apply EvE.bin hcast7 (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ q.code) by omega, hcode0]
  have hcast14 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 14)) (.int IntTy.u32 q.type.code) :=
    EvE.cast h14 (by simp [evalCast, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : q.type.code < 2 ^ 32)])
  have hB : EvE Gen.prog s
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (boolVal false) := by
    have hcast14' : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))
        (.int IntTy.u32 14) :=
      EvE.cast (EvE.const _) (by simp [evalCast, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus])
    apply EvE.bin hcast14 hcast14'
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, boolVal,
      show ¬ (q.type.code > 14) by omega]
  unfold bNormal4Cond
  exact EvE.lor_false hA (truthy_boolVal false) hB (truthy_boolVal false)

/-- `bNormal4` skips on the success path: `moving_piece` is a real piece of
    the side to move, so the consistency call agrees and local 17 is 0. -/
theorem exec_bNormal4_skip {s : State} {q : Piece}
    (h5 : s.locals 5 = some (u32 q.color.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (h14 : s.locals 14 = some (u32 q.type.code)) :
    ExS Gen.prog s bNormal4 .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } := by
  rw [bNormal4_decomp]
  have hcond : EvE Gen.prog s
      (.lor
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.const (.int ⟨32, true⟩ 0)))
        (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (boolVal false) :=
    bNormal4Cond_false (EvE.var h7) (EvE.var h14)
  have hcall : ExS Gen.prog s (.call (some 16) 0 [(.var 5), (.var 14)]) .normal
      { s with locals := s.locals.upd 16 (u8 q.code) } :=
    callS (fn := Gen.shogi_piece) rfl pureS_piece (by simp [Gen.shogi_piece])
      (by simpa [Gen.fid_shogi_piece, Piece.code] using run_piece q.color q.type)
      (EvArgs.cons (EvE.var h5) (EvArgs.cons (EvE.var h14) EvArgs.nil))
  have h16 : ({ s with locals := s.locals.upd 16 (u8 q.code) } : State).locals 7 =
      some (u8 q.code) := by simp [Locals.upd, h7]
  have h16' : ({ s with locals := s.locals.upd 16 (u8 q.code) } : State).locals 16 =
      some (u8 q.code) := by simp [Locals.upd]
  have hcastL : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.cast ⟨32, true⟩ (.var 7)) (.int IntTy.i32 q.code) :=
    EvE.cast (EvE.var h16) (by
      have : q.code < 256 := piece_code_lt q
      simp [u8, evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : q.code < 2 ^ 32)])
  have hcastR : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.cast ⟨32, true⟩ (.var 16)) (.int IntTy.i32 q.code) :=
    EvE.cast (EvE.var h16') (by
      have : q.code < 256 := piece_code_lt q
      simp [u8, evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : q.code < 2 ^ 32)])
  have hne : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
        (.cast ⟨32, true⟩ (.var 16))) (boolVal false) := by
    apply EvE.bin hcastL hcastR
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ q.code) by have : q.code < 256 := piece_code_lt q; omega]
  have hval : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.lor (.const (.int ⟨32, true⟩ 0))
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.cast ⟨32, true⟩ (.var 16)))) (boolVal false) :=
    EvE.lor_false (EvE.const _) (truthy_boolVal false) hne (truthy_boolVal false)
  have hset : ExS Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.set 17 (.lor (.const (.int ⟨32, true⟩ 0))
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.cast ⟨32, true⟩ (.var 16))))) .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } :=
    ExS.set hval
  have hA : ExS Gen.prog s
      (.ite
        (.lor
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
            (.const (.int ⟨32, true⟩ 0)))
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))))
        (.set 17 (.const (.int ⟨32, true⟩ 1)))
        (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor
          (.const (.int ⟨32, true⟩ 0))
          (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
            (.cast ⟨32, true⟩ (.var 16))))))) .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } :=
    ExS.ite (bc := false) hcond (truthy_boolVal false) (ExS.seq hcall hset)
  have h17 : ({ s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } : State).locals 17 =
      some (i32 0) := by simp [Locals.upd]
  have hB : ExS Gen.prog { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) }
      (.ite (.var 17)
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0))))))
        .skip) .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } := by
    apply ExS.ite (vc := i32 0) (bc := false) (EvE.var h17)
    · simp [truthy, i32, IntTy.i32, IntTy.wrap, IntTy.modulus]
    · exact ExS.skip
  exact ExS.seq hA hB

/-- `bNormal6` skips when the move does not promote. -/
theorem exec_bNormal6_skip {s : State}
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3))
      (.int IntTy.u8 0)) :
    ExS Gen.prog s bNormal6 .normal { s with locals := s.locals.upd 25 (i32 0) } := by
  have hcond : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (boolVal false) := by
    simpa [boolVal] using
      EvE.cast hprom (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hset : ExS Gen.prog s (.set 25 (.const (.int ⟨32, true⟩ 0))) .normal
      { s with locals := s.locals.upd 25 (i32 0) } := ExS.set (EvE.const _)
  have h25 : ({ s with locals := s.locals.upd 25 (i32 0) } : State).locals 25 =
      some (i32 0) := by simp [Locals.upd]
  rw [bNormal6_decomp]
  refine ExS.seq (s1 := { s with locals := s.locals.upd 25 (i32 0) }) ?_ ?_
  · exact ExS.ite (bc := false) hcond (truthy_boolVal false) hset
  · apply ExS.ite (vc := i32 0) (bc := false) (EvE.var h25)
    · simp [truthy, i32, IntTy.i32, IntTy.wrap, IntTy.modulus]
    · exact ExS.skip

/-- The shared `captured == 0` skip condition of `bNormal9/11/12`. -/
theorem bNormalCaptureCond_false {s : State} {e : Expr}
    (heq : e = (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26))
      (.const (.int ⟨32, true⟩ 0))))
    (h26 : s.locals 26 = some (u8 0)) :
    EvE Gen.prog s e (boolVal false) := by
  subst heq
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 26)) (.int IntTy.i32 0) :=
    EvE.cast (EvE.var h26) (by simp [u8, evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  apply EvE.bin hcast (EvE.const _)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal]

/-- `bNormal9` skips when there is no capture. -/
theorem exec_bNormal9_skip {s : State}
    (h26 : s.locals 26 = some (u8 0)) :
    ExS Gen.prog s bNormal9 .normal s := by
  rw [bNormal9_decomp]
  apply ExS.ite (bc := false)
    (bNormalCaptureCond_false rfl h26) (truthy_boolVal false)
  exact ExS.skip

/-- `bNormal11` skips when there is no capture. -/
theorem exec_bNormal11_skip {s : State}
    (h26 : s.locals 26 = some (u8 0)) :
    ExS Gen.prog s bNormal11 .normal s := by
  rw [bNormal11_decomp]
  apply ExS.ite (bc := false)
    (bNormalCaptureCond_false rfl h26) (truthy_boolVal false)
  exact ExS.skip

/-- `bNormal12` skips when there is no capture. -/
theorem exec_bNormal12_skip {s : State}
    (h26 : s.locals 26 = some (u8 0)) :
    ExS Gen.prog s bNormal12 .normal s := by
  rw [bNormal12_decomp]
  apply ExS.ite (bc := false)
    (bNormalCaptureCond_false rfl h26) (truthy_boolVal false)
  exact ExS.skip

end Shogi.C.Proofs
