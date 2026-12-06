/-
  R6: the early-reject path of `shogi_is_declaration_win` (fid 50).
  Axiom-clean.
-/
import Shogi.C.Proofs.Repetition
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

/-- Early-reject condition of `shogi_is_declaration_win` (fid 50). -/
def declarationEarlyCond : Expr :=
  (.lor (.bin .eq none (.var 0) (.const .null))
    (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))))

theorem declarationEarly_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s declarationEarlyCond (boolVal true) := by
  unfold declarationEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  exact EvE.lor_true hA (by simp [truthy, boolVal])

theorem declaration_result_null_reject {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s
      (.ite declarationEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold declarationEarlyCond
  apply ExS.ite (bc := true) (declarationEarly_null hl0) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

theorem points_eq_five_iff (t : PieceType) :
    Position.points t = 5 ↔ t.unpromote = PieceType.bishop ∨ t.unpromote = PieceType.rook := by
  cases h : t.unpromote <;> simp [Position.points, h]

theorem points_pos (t : PieceType) : 0 < Position.points t := by
  generalize h : t.unpromote = u
  cases u <;> simp [Position.points, h]

theorem declarationWin_false_of_no_king (p : Position) (c : Color)
    (h : p.kingSquare c = none) : p.declarationWin c = false := by
  simp [Position.declarationWin, h]

theorem declarationWin_false_of_not_in_zone (p : Position) (c : Color) (k : Square)
    (hk : p.kingSquare c = some k) (hz : inZone c (Square.row k) = false) :
    p.declarationWin c = false := by
  simp [Position.declarationWin, hk, hz]

theorem declarationWin_false_of_inCheck (p : Position) (c : Color)
    (h : p.inCheck c = true) : p.declarationWin c = false := by
  unfold Position.declarationWin
  rcases hk : p.kingSquare c with none | k
  · simp [hk]
  · by_cases hz : inZone c (Square.row k) = true
    · simp [hz, h]
    · simp [hz]

theorem declarationWin_false_of_few_camp (p : Position) (c : Color)
    (h : (p.campPieces c).length < 10) : p.declarationWin c = false := by
  unfold Position.declarationWin
  rcases hk : p.kingSquare c with none | k
  · simp [hk]
  · by_cases hz : inZone c (Square.row k) = true
    · simp [hz, Nat.not_le.mpr h]
    · simp [hz]

theorem declarationWin_false_of_low_points (p : Position) (c : Color)
    (h : p.declarationPoints c < if c == .black then 28 else 27) :
    p.declarationWin c = false := by
  unfold Position.declarationWin
  rcases hk : p.kingSquare c with none | k
  · simp [hk]
  · by_cases hz : inZone c (Square.row k) = true
    · simp [hz]
      exact fun _ _ => by simpa [beq_iff_eq] using h
    · simp [hz]

theorem declarationWin_true_of (p : Position) (c : Color) (k : Square)
    (hk : p.kingSquare c = some k) (hz : inZone c (Square.row k) = true)
    (hnc : p.inCheck c = false) (hcnt : 10 ≤ (p.campPieces c).length)
    (hpts : (if c == .black then 28 else 27) ≤ p.declarationPoints c) :
    p.declarationWin c = true := by
  unfold Position.declarationWin
  rw [hk]
  simp [hz, hnc, hcnt]
  simpa [beq_iff_eq] using hpts

theorem declarationEarly_false_of_valid {s : State} {c : Nat} {b o : Nat}
    (hl0 : s.locals 0 = some (.ptr b o)) (hl1 : s.locals 1 = some (u32 c))
    (hc0 : c = 0) (hc32 : c < 2 ^ 32) : EvE Gen.prog s declarationEarlyCond (boolVal false) := by
  unfold declarationEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have ec0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 1)) (u32 c) :=
    EvE.cast (EvE.var hl1) (by simp [evalCast, u32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hc32])
  have ecZ : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (u32 0) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hne0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (boolVal false) := by
    apply EvE.bin ec0 ecZ
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hc0]
  have hB : EvE Gen.prog s (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (boolVal false) := by
    apply EvE.land_false hne0
    simp [truthy, boolVal]
  apply EvE.lor_false hA (by simp [truthy, boolVal]) hB
  simp [truthy, boolVal]

theorem declarationEarly_false_of_valid1 {s : State} {c : Nat} {b o : Nat}
    (hl0 : s.locals 0 = some (.ptr b o)) (hl1 : s.locals 1 = some (u32 c))
    (hc1 : c = 1) (hc32 : c < 2 ^ 32) : EvE Gen.prog s declarationEarlyCond (boolVal false) := by
  unfold declarationEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have ec0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 1)) (u32 c) :=
    EvE.cast (EvE.var hl1) (by simp [evalCast, u32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hc32])
  have ecZ : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (u32 0) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have ec1 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hne0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (boolVal true) := by
    apply EvE.bin ec0 ecZ
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hc1]
  have hne1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (boolVal false) := by
    apply EvE.bin ec0 ec1
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hc1]
  have hB : EvE Gen.prog s (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (boolVal false) := by
    exact EvE.land_true hne0 (by simp [truthy, boolVal]) hne1 (by simp [truthy, boolVal])
  apply EvE.lor_false hA (by simp [truthy, boolVal]) hB
  simp [truthy, boolVal]

theorem declarationEarly_true_of_bad_color {s : State} {c b o : Nat}
    (hl0 : s.locals 0 = some (.ptr b o)) (hl1 : s.locals 1 = some (u32 c))
    (hc : 2 ≤ c) (hc32 : c < 2 ^ 32) :
    EvE Gen.prog s declarationEarlyCond (boolVal true) := by
  unfold declarationEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have ec0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 1)) (u32 c) :=
    EvE.cast (EvE.var hl1) (by simp [evalCast, u32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hc32])
  have ecZ : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (u32 0) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have ecOne : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hc_ne0 : ¬ c = 0 := by omega
  have hc_ne1 : ¬ c = 1 := by omega
  have hne0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (boolVal true) := by
    apply EvE.bin ec0 ecZ
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hc_ne0, Nat.mod_eq_of_lt hc32]
  have hne1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (boolVal true) := by
    refine EvE.bin ec0 ecOne ?_
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hc_ne1, Nat.mod_eq_of_lt hc32]
  have hB : EvE Gen.prog s (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (boolVal true) := by
    exact EvE.land_true hne0 (by simp [truthy, boolVal]) hne1 (by simp [truthy, boolVal])
  exact EvE.lor_false hA (by simp [truthy, boolVal]) hB (by simp [truthy, boolVal])

theorem declaration_result_reject {s : State}
    (hcond : EvE Gen.prog s declarationEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_is_declaration_win.body (.ret (some (u8 0))) sF := by
  have hite : ExS Gen.prog s (.ite declarationEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s, ?_⟩
  change ExS Gen.prog s Gen.shogi_is_declaration_win.body (.ret (some (u8 0))) s
  dsimp [Gen.shogi_is_declaration_win]
  exact ExS.seq_ret hite

def campFilter (p : Position) (c : Color) (s : Square) : Option PieceType :=
  match p.pieceAt s with
  | some pc => if pc.color == c && pc.type != .king && inZone c (Square.row s)
               then some pc.type else none
  | none => none

theorem campPieces_length_le_81 (p : Position) (c : Color) :
    (p.campPieces c).length ≤ 81 := by
  unfold Position.campPieces
  have h := List.length_filterMap_le (campFilter p c) (List.finRange 81)
  simp [List.length_finRange] at h
  exact h

def gameResultEarlyCond : Expr :=
  .lor (.lor (.bin .eq none (.var 0) (.const .null))
             (.bin .eq none (.var 1) (.const .null)))
       (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))

theorem gameResultEarly_false_of_valid {s : State} {b0 b1 cap : Nat}
    (hl0 : s.locals 0 = some (.ptr b0 0)) (hl1 : s.locals 1 = some (.ptr b1 0))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ cap)) (hcap : cap ≠ 0) (hcap64 : cap < 2 ^ 64) :
    EvE Gen.prog s gameResultEarlyCond (boolVal false) := by
  unfold gameResultEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hAB : EvE Gen.prog s (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 1) (.const .null))) (boolVal false) :=
    EvE.lor_false hA (by simp [truthy, boolVal]) hB (by simp [truthy, boolVal])
  have ecap : EvE Gen.prog s (.var 2) (.int ⟨64, false⟩ cap) := EvE.var hl2
  have e0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u64, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hC : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 2)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal false) := by
    apply EvE.bin ecap e0
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, IntTy.u64, Nat.mod_eq_of_lt hcap64, hcap]
  exact EvE.lor_false hAB (by simp [truthy, boolVal]) hC (by simp [truthy, boolVal])

theorem gameResultEarly_true_pos_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
  unfold gameResultEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, truthy, boolVal]
  exact EvE.lor_true (EvE.lor_true hA (by simp [truthy, boolVal])) (by simp [truthy, boolVal])

theorem gameResultEarly_true_moves_null {s : State} {b0 o0 : Nat}
    (hl0 : s.locals 0 = some (.ptr b0 o0)) (hl1 : s.locals 1 = some .null) :
    EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
  unfold gameResultEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, truthy, boolVal]
  exact EvE.lor_true (EvE.lor_false hA (by simp [truthy, boolVal]) hB (by rfl)) (by simp [truthy, boolVal])

theorem gameResultEarly_true_cap_zero {s : State} {b0 o0 b1 o1 cap : Nat}
    (hl0 : s.locals 0 = some (.ptr b0 o0)) (hl1 : s.locals 1 = some (.ptr b1 o1))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ cap)) (hcap : cap = 0) :
    EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
  unfold gameResultEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hAB : EvE Gen.prog s (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 1) (.const .null))) (boolVal false) :=
    EvE.lor_false hA (by simp [truthy, boolVal]) hB (by simp [truthy, boolVal])
  have ecap : EvE Gen.prog s (.var 2) (.int ⟨64, false⟩ cap) := EvE.var hl2
  have e0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u64, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hC : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 2)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
    apply EvE.bin ecap e0
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, IntTy.u64, hcap]
  exact EvE.lor_false hAB (by simp [truthy, boolVal]) hC (by rfl)

theorem gameResultEarlyCond_mem_irrel {p : Prog} {s : State} {m : Mem} {v : Val}
    (h : EvE p s gameResultEarlyCond v) :
    EvE p {s with mem := m} gameResultEarlyCond v := by
  exact EvE.mem_irrel (e := gameResultEarlyCond) (by
    unfold gameResultEarlyCond
    repeat constructor) h

theorem gameResult52_reject_mcnull {s : State} (hmc : s.locals 3 = some .null)
    (hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hmcne : EvE Gen.prog s (.bin .ne none (.var 3) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hmc, boolVal]
  have hfirst : ExS Gen.prog s (.ite (.bin .ne none (.var 3) (.const .null))
      (.store (.int ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .skip) .normal s := by
    apply ExS.ite (bc := false) hmcne (by rfl)
    exact ExS.skip
  have hsecond : ExS Gen.prog s (.ite gameResultEarlyCond
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))) .skip) (.ret (some (.int IntTy.u32 0))) s := by
    apply ExS.ite (bc := true) hcond (by rfl)
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  refine ⟨s, ?_⟩
  change ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) s
  dsimp [Gen.shogi_game_result_with_moves]
  exact ExS.seq hfirst (ExS.seq_ret hsecond)

theorem gameResult52_reject_mcptr {s : State} {cb co : Nat} {Bmc : Block}
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc)
    (hfit : co + 8 ≤ Bmc.length)
    (hro : s.ro = false)
    (hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hmcne : EvE Gen.prog s (.bin .ne none (.var 3) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hmc, boolVal]
  have hval : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hwb : writeBytes s.mem cb co (encodeLE 8 0) = .ok (s.mem.write cb co (encodeLE 8 0)) :=
    writeBytes_ok hmem (by simpa [encodeLE] using hfit)
  let s1 : State := { s with mem := s.mem.write cb co (encodeLE 8 0) }
  have hfirst : ExS Gen.prog s (.ite (.bin .ne none (.var 3) (.const .null))
      (.store (.int ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .skip) .normal s1 := by
    apply ExS.ite (bc := true) hmcne (by rfl)
    exact ExS.store (EvE.var hmc) hval hro hwb
  have hcond1 : EvE Gen.prog s1 gameResultEarlyCond (boolVal true) :=
    gameResultEarlyCond_mem_irrel (m := s.mem.write cb co (encodeLE 8 0)) hcond
  have hsecond : ExS Gen.prog s1 (.ite gameResultEarlyCond
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))) .skip) (.ret (some (.int IntTy.u32 0))) s1 := by
    apply ExS.ite (bc := true) hcond1 (by rfl)
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  refine ⟨s1, ?_⟩
  change ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) s1
  dsimp [Gen.shogi_game_result_with_moves]
  exact ExS.seq hfirst (ExS.seq_ret hsecond)

theorem gameResult52_null_mcnull {s : State} (hl0 : s.locals 0 = some .null) (hmc : s.locals 3 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
    exact EvE.lor_true (EvE.lor_true hcond0 (by rfl)) (by rfl)
  exact gameResult52_reject_mcnull hmc hcond

theorem gameResult52_null_mcptr {s : State} {cb co : Nat} {Bmc : Block}
    (hl0 : s.locals 0 = some .null)
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc) (hfit : co + 8 ≤ Bmc.length) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
    exact EvE.lor_true (EvE.lor_true hcond0 (by rfl)) (by rfl)
  exact gameResult52_reject_mcptr hmc hmem hfit hro hcond

theorem gameResult53_reject_mcnull {s : State} (hmc : s.locals 3 = some .null)
    (hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hmcne : EvE Gen.prog s (.bin .ne none (.var 3) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hmc, boolVal]
  have hfirst : ExS Gen.prog s (.ite (.bin .ne none (.var 3) (.const .null))
      (.store (.int ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .skip) .normal s := by
    apply ExS.ite (bc := false) hmcne (by rfl)
    exact ExS.skip
  have hsecond : ExS Gen.prog s (.ite gameResultEarlyCond
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))) .skip) (.ret (some (.int IntTy.u32 0))) s := by
    apply ExS.ite (bc := true) hcond (by rfl)
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  refine ⟨s, ?_⟩
  change ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) s
  dsimp [Gen.shogi_game_result_with_moves_mut]
  exact ExS.seq hfirst (ExS.seq_ret hsecond)

theorem gameResult53_reject_mcptr {s : State} {cb co : Nat} {Bmc : Block}
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc)
    (hfit : co + 8 ≤ Bmc.length)
    (hro : s.ro = false)
    (hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hmcne : EvE Gen.prog s (.bin .ne none (.var 3) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hmc, boolVal]
  have hval : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hwb : writeBytes s.mem cb co (encodeLE 8 0) = .ok (s.mem.write cb co (encodeLE 8 0)) :=
    writeBytes_ok hmem (by simpa [encodeLE] using hfit)
  let s1 : State := { s with mem := s.mem.write cb co (encodeLE 8 0) }
  have hfirst : ExS Gen.prog s (.ite (.bin .ne none (.var 3) (.const .null))
      (.store (.int ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .skip) .normal s1 := by
    apply ExS.ite (bc := true) hmcne (by rfl)
    exact ExS.store (EvE.var hmc) hval hro hwb
  have hcond1 : EvE Gen.prog s1 gameResultEarlyCond (boolVal true) :=
    gameResultEarlyCond_mem_irrel (m := s.mem.write cb co (encodeLE 8 0)) hcond
  have hsecond : ExS Gen.prog s1 (.ite gameResultEarlyCond
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))) .skip) (.ret (some (.int IntTy.u32 0))) s1 := by
    apply ExS.ite (bc := true) hcond1 (by rfl)
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  refine ⟨s1, ?_⟩
  change ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) s1
  dsimp [Gen.shogi_game_result_with_moves_mut]
  exact ExS.seq hfirst (ExS.seq_ret hsecond)

theorem gameResult53_null_mcnull {s : State} (hl0 : s.locals 0 = some .null) (hmc : s.locals 3 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) :=
    EvE.lor_true (EvE.lor_true hcond0 (by rfl)) (by rfl)
  exact gameResult53_reject_mcnull hmc hcond

theorem gameResult53_null_mcptr {s : State} {cb co : Nat} {Bmc : Block}
    (hl0 : s.locals 0 = some .null)
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc) (hfit : co + 8 ≤ Bmc.length) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) :=
    EvE.lor_true (EvE.lor_true hcond0 (by rfl)) (by rfl)
  exact gameResult53_reject_mcptr hmc hmem hfit hro hcond

theorem gameResult52_movesnull_mcnull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) (hmc : s.locals 3 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) :=
    EvE.lor_true (EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)) (by rfl)
  exact gameResult52_reject_mcnull hmc hcond

theorem gameResult52_movesnull_mcptr {s : State} {b cb co : Nat} {Bmc : Block}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null)
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc) (hfit : co + 8 ≤ Bmc.length) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) :=
    EvE.lor_true (EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)) (by rfl)
  exact gameResult52_reject_mcptr hmc hmem hfit hro hcond

theorem gameResult52_cap0_mcnull {s : State} {b0 b1 : Nat}
    (hl0 : s.locals 0 = some (.ptr b0 0)) (hl1 : s.locals 1 = some (.ptr b1 0))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ 0)) (hmc : s.locals 3 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond01 : EvE Gen.prog s (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 1) (.const .null))) (boolVal false) :=
    EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)
  have hcond2 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, evalBinInt, binInt, isPtr, intOf, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt, hl2, boolVal, IntTy.i32]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
    unfold gameResultEarlyCond
    exact EvE.lor_false hcond01 (by rfl) hcond2 (by rfl) |> fun h => by simpa [boolVal] using h
  exact gameResult52_reject_mcnull hmc hcond

theorem gameResult52_cap0_mcptr {s : State} {b0 b1 cb co : Nat} {Bmc : Block}
    (hl0 : s.locals 0 = some (.ptr b0 0)) (hl1 : s.locals 1 = some (.ptr b1 0))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ 0))
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc) (hfit : co + 8 ≤ Bmc.length) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond01 : EvE Gen.prog s (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 1) (.const .null))) (boolVal false) :=
    EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)
  have hcond2 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, evalBinInt, binInt, isPtr, intOf, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt, hl2, boolVal, IntTy.i32]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
    unfold gameResultEarlyCond
    exact EvE.lor_false hcond01 (by rfl) hcond2 (by rfl) |> fun h => by simpa [boolVal] using h
  exact gameResult52_reject_mcptr hmc hmem hfit hro hcond

theorem gameResult53_movesnull_mcnull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) (hmc : s.locals 3 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) :=
    EvE.lor_true (EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)) (by rfl)
  exact gameResult53_reject_mcnull hmc hcond

theorem gameResult53_movesnull_mcptr {s : State} {b cb co : Nat} {Bmc : Block}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null)
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc) (hfit : co + 8 ≤ Bmc.length) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) :=
    EvE.lor_true (EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)) (by rfl)
  exact gameResult53_reject_mcptr hmc hmem hfit hro hcond

theorem gameResult53_cap0_mcnull {s : State} {b0 b1 : Nat}
    (hl0 : s.locals 0 = some (.ptr b0 0)) (hl1 : s.locals 1 = some (.ptr b1 0))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ 0)) (hmc : s.locals 3 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond01 : EvE Gen.prog s (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 1) (.const .null))) (boolVal false) :=
    EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)
  have hcond2 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, evalBinInt, binInt, isPtr, intOf, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt, hl2, boolVal, IntTy.i32]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
    unfold gameResultEarlyCond
    exact EvE.lor_false hcond01 (by rfl) hcond2 (by rfl) |> fun h => by simpa [boolVal] using h
  exact gameResult53_reject_mcnull hmc hcond

theorem gameResult53_cap0_mcptr {s : State} {b0 b1 cb co : Nat} {Bmc : Block}
    (hl0 : s.locals 0 = some (.ptr b0 0)) (hl1 : s.locals 1 = some (.ptr b1 0))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ 0))
    (hmc : s.locals 3 = some (.ptr cb co))
    (hmem : s.mem cb = some Bmc) (hfit : co + 8 ≤ Bmc.length) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result_with_moves_mut.body (.ret (some (.int IntTy.u32 0))) sF := by
  have hcond0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hcond1 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hcond01 : EvE Gen.prog s (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 1) (.const .null))) (boolVal false) :=
    EvE.lor_false hcond0 (by rfl) hcond1 (by rfl)
  have hcond2 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, evalBinInt, binInt, isPtr, intOf, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt, hl2, boolVal, IntTy.i32]
  have hcond : EvE Gen.prog s gameResultEarlyCond (boolVal true) := by
    unfold gameResultEarlyCond
    exact EvE.lor_false hcond01 (by rfl) hcond2 (by rfl) |> fun h => by simpa [boolVal] using h
  exact gameResult53_reject_mcptr hmc hmem hfit hro hcond


theorem declarationEarly_side2 {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ 2)) :
    EvE Gen.prog s declarationEarlyCond (boolVal true) := by
  unfold declarationEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hne0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, evalBinInt, binInt, isPtr, intOf, evalCast, hl1, boolVal, IntTy.wrap, IntTy.modulus, IntTy.toInt, IntTy.i32, IntTy.u32]
  have hne1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, evalBinInt, binInt, isPtr, intOf, evalCast, hl1, boolVal, IntTy.wrap, IntTy.modulus, IntTy.toInt, IntTy.i32, IntTy.u32]
  have hB : EvE Gen.prog s (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (boolVal true) :=
    EvE.land_true hne0 (by rfl) hne1 (by rfl)
  exact EvE.lor_false hA (by rfl) hB (by rfl)

theorem declaration_result_reject_side2 {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ 2)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_is_declaration_win.body (.ret (some (u8 0))) sF :=
  declaration_result_reject (declarationEarly_side2 hl0 hl1)

theorem declaration_result_reject_null {s : State} (hl0 : s.locals 0 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_is_declaration_win.body (.ret (some (u8 0))) sF :=
  declaration_result_reject (declarationEarly_null hl0)

theorem declaration_result_reject_badColor {s : State} {c b o : Nat}
    (hl0 : s.locals 0 = some (.ptr b o)) (hl1 : s.locals 1 = some (u32 c))
    (hc : 2 ≤ c) (hc32 : c < 2 ^ 32) :
    ∃ sF, ExS Gen.prog s Gen.shogi_is_declaration_win.body (.ret (some (u8 0))) sF :=
  declaration_result_reject (declarationEarly_true_of_bad_color hl0 hl1 hc hc32)


theorem gameResult54_null_reject {s : State} {n : Nat}
    (hl0 : s.locals 0 = some .null)
    (hf : Fresh s.mem n) (h64 : n < 2 ^ 64) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s Gen.shogi_game_result.body (.ret (some (.int IntTy.u32 0))) sF := by
  let s1 : State := { s with
    mem := (s.mem.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 36000 (0 : UInt8)),
    locals := s.locals.upd 1 (.ptr n 0) }
  have halloc : ExS Gen.prog s (.alloc 1 36000) .normal s1 := by
    simpa only [s1] using (exec_alloc (s := s) (Fresh.allocAt hf h64) 1 36000)
  have hl0s1 : s1.locals 0 = some .null := by simpa [s1, Locals.upd] using hl0
  have hl1s1 : s1.locals 1 = some (.ptr n 0) := by simp [s1, Locals.upd]
  have hro1 : s1.ro = false := by simpa [s1] using hro
  have hargs : EvArgs Gen.prog s1
      [(.var 0), (.var 1), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7200))), (.const .null)]
      [.null, .ptr n 0, .int ⟨64, false⟩ 7200, .null] := by
    refine EvArgs.cons (EvE.var hl0s1) ?_
    refine EvArgs.cons (EvE.var hl1s1) ?_
    refine EvArgs.cons ?_ ?_
    · apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]
    exact EvArgs.cons (EvE.const .null) EvArgs.nil
  have hcallee : ∃ sF, ExS Gen.prog ⟨frameLocals Gen.shogi_game_result_with_moves.params
      [.null, .ptr n 0, .int ⟨64, false⟩ 7200, .null], s1.mem, s1.ro⟩
      Gen.shogi_game_result_with_moves.body (.ret (some (.int IntTy.u32 0))) sF := by
    have hl0f : (frameLocals Gen.shogi_game_result_with_moves.params
        [.null, .ptr n 0, .int ⟨64, false⟩ 7200, .null]) 0 = some .null := by
      simp only [frameLocals, Gen.shogi_game_result_with_moves, List.idxOf?, List.findIdx?]; rfl
    have hl3f : (frameLocals Gen.shogi_game_result_with_moves.params
        [.null, .ptr n 0, .int ⟨64, false⟩ 7200, .null]) 3 = some .null := by
      simp only [frameLocals, Gen.shogi_game_result_with_moves, List.idxOf?, List.findIdx?]; rfl
    exact gameResult52_null_mcnull (s := ⟨frameLocals Gen.shogi_game_result_with_moves.params
      [.null, .ptr n 0, .int ⟨64, false⟩ 7200, .null], s1.mem, s1.ro⟩) hl0f hl3f
  obtain ⟨sF, hbody⟩ := hcallee
  have hcall : ExS Gen.prog s1 (.call (some 2) 52
      [(.var 0), (.var 1), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7200))), (.const .null)])
      .normal { s1 with mem := sF.mem, locals := s1.locals.upd 2 (.int IntTy.u32 0) } := by
    simpa [hro1] using ExS.call_dst (p := Gen.prog) (d := 2) (f := 52) hargs rfl rfl hbody
  have hret : ExS Gen.prog { s1 with mem := sF.mem, locals := s1.locals.upd 2 (.int IntTy.u32 0) }
      (.ret (some (.var 2))) (.ret (some (.int IntTy.u32 0)))
      { s1 with mem := sF.mem, locals := s1.locals.upd 2 (.int IntTy.u32 0) } :=
    ExS.ret (EvE.var (by simp [Locals.upd]))
  refine ⟨{ s1 with mem := sF.mem, locals := s1.locals.upd 2 (.int IntTy.u32 0) }, ?_⟩
  change ExS Gen.prog s Gen.shogi_game_result.body (.ret (some (.int IntTy.u32 0))) _
  dsimp [Gen.shogi_game_result]
  exact ExS.seq halloc (ExS.seq hcall hret)
