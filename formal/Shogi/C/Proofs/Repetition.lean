/-
  R6 (repetition), part 1: `NoCollision` and the early-reject path of
  `shogi_repetition_result` (fid 51). Axiom-clean.
-/
import Shogi.C.Proofs.MakeMove
import Shogi.GameTheorems
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

/-- The early-reject condition of `shogi_repetition_result` (fid 51). -/
def repetitionEarlyCond : Expr :=
  (.lor (.lor (.bin .eq none (.var 0) (.const .null))
              (.bin .eq none (.var 1) (.const .null)))
        (.bin .gt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))))

theorem repetitionEarly_null {s : State} (hl0 : s.locals 0 = some .null) :
    EvE Gen.prog s repetitionEarlyCond (boolVal true) := by
  unfold repetitionEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  exact EvE.lor_true (EvE.lor_true hA (by simp [truthy, boolVal])) (by simp [truthy, boolVal])

theorem repetition_result_null_reject {s : State} (hl0 : s.locals 0 = some .null) :
    ExS Gen.prog s
      (.ite repetitionEarlyCond
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
  unfold repetitionEarlyCond
  apply ExS.ite (bc := true) (repetitionEarly_null hl0) (by simp [truthy, boolVal])
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
    IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

theorem ev_histlen_gt4096 {s : State} {posBlock : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hB : B.length = 41088)
    (hgt : 4096 < decodeLE ((B.drop 41080).take 8)) :
    EvE Gen.prog s (.bin .gt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal true) := by
  have hp : EvE Gen.prog s (.field (.var 0) 41080) (.ptr posBlock 41080) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hB])
  have hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int ⟨64, false⟩ (decodeLE ((B.drop 41080).take 8))) := by
    apply EvE.load hp
    simp [load, readBytes, hpos, hB, Ty.size, IntTy.bytes]
  have hconst : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))
      (.int ⟨64, false⟩ 4096) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u64, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt,
      show ¬ (2147483648 ≤ 4096) by omega,
      Nat.mod_eq_of_lt (by omega : 4096 < 2 ^ 64)]
  apply EvE.bin hload hconst
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, hgt, IntTy.u64]

/-- Zobrist keys of history positions are distinct from the live key. -/
def NoCollision (K : Keys) (g : Game) : Prop :=
  ∀ e ∈ g.history, Position.zobrist K (keyPos e.key) = Position.zobrist K g.pos →
    e.key = g.pos.key

theorem noCollision_init (K : Keys) (p : Position) : NoCollision K (Game.init p) := by
  intro e he hz
  simp [Game.init] at he
  subst e
  rfl

theorem occurrences_nil_of_no_key (g : Game)
    (h : ∀ e ∈ g.history, e.key ≠ g.pos.key) : g.occurrences = [] := by
  unfold Game.occurrences
  rw [List.map_eq_nil_iff]
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  rcases p with ⟨e, i⟩
  simp only [List.mem_filter, List.mem_zipIdx] at hp
  have hzi := List.mem_zipIdx' hp.1
  have hemem : e ∈ g.history := by rw [hzi.2]; exact List.getElem_mem hzi.1
  have he := h e hemem
  simp [he] at hp

theorem repetition_none_of_no_key (g : Game)
    (h : ∀ e ∈ g.history, e.key ≠ g.pos.key) : g.repetition = none := by
  apply Game.repetition_none_of_lt_four
  rw [occurrences_nil_of_no_key g h]
  simp

theorem result_ongoing_of (g : Game)
    (hrep : g.repetition = none)
    (hdecl : g.pos.declarationWin g.pos.side = false)
    (hlegal : g.pos.legalMoves.isEmpty = false) : g.result = .ongoing := by
  simp [Game.result, hrep, hdecl, hlegal]

theorem result_of_declaration (g : Game)
    (hrep : g.repetition = none)
    (hdecl : g.pos.declarationWin g.pos.side = true) :
    g.result = Result.winFor g.pos.side := by
  simp [Game.result, hrep, hdecl]

theorem result_of_no_legal (g : Game)
    (hrep : g.repetition = none)
    (hdecl : g.pos.declarationWin g.pos.side = false)
    (hlegal : g.pos.legalMoves.isEmpty = true) :
    g.result = Result.winFor g.pos.side.opp := by
  simp [Game.result, hrep, hdecl, hlegal]

theorem result_of_repetition (g : Game) (r : Result)
    (hrep : g.repetition = some r) : g.result = r := by
  simp [Game.result, hrep]

theorem repetition_draw_of (g : Game)
    (hocc : 4 ≤ g.occurrences.length)
    (hb : ¬ ((∃ x, x ∈ g.history.drop (g.occurrences[g.occurrences.length - 4]?.getD 0 + 1) ∧
        x.mover = some .black) ∧
      ∀ x, x ∈ g.history.drop (g.occurrences[g.occurrences.length - 4]?.getD 0 + 1) → (¬ x.mover = some .black ∨ x.check = true)))
    (hw : ¬ ((∃ x, x ∈ g.history.drop (g.occurrences[g.occurrences.length - 4]?.getD 0 + 1) ∧
        x.mover = some .white) ∧
      ∀ x, x ∈ g.history.drop (g.occurrences[g.occurrences.length - 4]?.getD 0 + 1) → (¬ x.mover = some .white ∨ x.check = true))) :
    g.repetition = some .draw := by
  unfold Game.repetition
  rw [if_neg (by omega : ¬ g.occurrences.length < 4)]
  simp [hb, hw]

theorem repetition_whiteWin_of (g : Game)
    (hocc : 4 ≤ g.occurrences.length)
    (hb : (!(List.filter (fun x => x.mover == some .black)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).isEmpty &&
      (List.filter (fun x => x.mover == some .black)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).all
        (fun x => x.check)) = true) :
    g.repetition = some .whiteWin := by
  unfold Game.repetition
  rw [if_neg (by omega : ¬ g.occurrences.length < 4)]
  dsimp
  rw [if_pos hb]

theorem repetition_blackWin_of (g : Game)
    (hocc : 4 ≤ g.occurrences.length)
    (hb : (!(List.filter (fun x => x.mover == some .black)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).isEmpty &&
      (List.filter (fun x => x.mover == some .black)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).all
        (fun x => x.check)) = false)
    (hw : (!(List.filter (fun x => x.mover == some .white)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).isEmpty &&
      (List.filter (fun x => x.mover == some .white)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).all
        (fun x => x.check)) = true) :
    g.repetition = some .blackWin := by
  unfold Game.repetition
  rw [if_neg (by omega : ¬ g.occurrences.length < 4)]
  dsimp
  have hb' : ¬ ((!(List.filter (fun x => x.mover == some .black)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).isEmpty &&
      (List.filter (fun x => x.mover == some .black)
        (g.history.drop (g.occurrences[g.occurrences.length - 4]! + 1))).all
        (fun x => x.check)) = true) := by
    intro hc
    rw [hb] at hc
    cases hc
  rw [if_neg hb']
  rw [if_pos hw]

theorem repetition_result_reject {s : State}
    (hcond : EvE Gen.prog s repetitionEarlyCond (boolVal true)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_repetition_result.body (.ret (some (u8 0))) sF := by
  have hite : ExS Gen.prog s (.ite repetitionEarlyCond
      (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
      (.ret (some (u8 0))) s := by
    apply ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
    apply ExS.ret
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, IntTy.u8, IntTy.i32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]
  refine ⟨s, ?_⟩
  change ExS Gen.prog s Gen.shogi_repetition_result.body (.ret (some (u8 0))) s
  dsimp [Gen.shogi_repetition_result]
  exact ExS.seq_ret hite

theorem ev_histlen_le4096 {s : State} {posBlock : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hB : B.length = 41088)
    (hle : decodeLE ((B.drop 41080).take 8) ≤ 4096) :
    EvE Gen.prog s (.bin .gt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal false) := by
  have hp : EvE Gen.prog s (.field (.var 0) 41080) (.ptr posBlock 41080) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hB])
  have hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int ⟨64, false⟩ (decodeLE ((B.drop 41080).take 8))) := by
    apply EvE.load hp
    simp [load, readBytes, hpos, hB, Ty.size, IntTy.bytes]
  have hconst : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))
      (.int ⟨64, false⟩ 4096) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u64, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt,
      show ¬ (2147483648 ≤ 4096) by omega,
      Nat.mod_eq_of_lt (by omega : 4096 < 2 ^ 64)]
  apply EvE.bin hload hconst
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, hle, IntTy.u64]

theorem repetitionEarly_false_of_valid {s : State} {posBlock resBlock : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' resBlock))
    (hpos : s.mem posBlock = some B) (hB : B.length = 41088)
    (hle : decodeLE ((B.drop 41080).take 8) ≤ 4096) :
    EvE Gen.prog s repetitionEarlyCond (boolVal false) := by
  unfold repetitionEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal, posPtr']
  have hA' : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal, posPtr']
  have hC : EvE Gen.prog s (.bin .gt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal false) :=
    ev_histlen_le4096 hl0 hpos hB hle
  have hAB : EvE Gen.prog s (.lor
      (.bin .eq none (.var 0) (.const .null))
      (.bin .eq none (.var 1) (.const .null))) (boolVal false) := by
    exact EvE.lor_false hA (by simp [truthy, boolVal]) hA' (by simp [truthy, boolVal])
  exact EvE.lor_false hAB (by simp [truthy, boolVal]) hC (by simp [truthy, boolVal])

theorem occurrences_of_key (g : Game) {i : Nat} (hi : i < g.history.length)
    (hkey : (g.history.get ⟨i, hi⟩).key = g.pos.key) : i ∈ g.occurrences := by
  unfold Game.occurrences
  rw [List.mem_map]
  refine ⟨(g.history.get ⟨i, hi⟩, i), ?_, rfl⟩
  rw [List.mem_filter]
  constructor
  · rw [List.mk_mem_zipIdx_iff_getElem?]
    simp [hi]
  · simpa [hkey]

theorem occurrences_nodup (g : Game) : g.occurrences.Nodup := by
  unfold Game.occurrences
  unfold List.Nodup
  rw [List.pairwise_map]
  have hidx : g.history.zipIdx.Pairwise (fun a b : Entry × Nat => a.2 ≠ b.2) := by
    rw [← List.pairwise_map]
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' 1
  exact List.Pairwise.filter _ hidx

/-- Unfold `Game.result` into its four cases. -/
theorem result_cases (g : Game) :
    (g.repetition = none → g.pos.declarationWin g.pos.side = true →
      g.result = Result.winFor g.pos.side) ∧
    (g.repetition = none → g.pos.declarationWin g.pos.side = false →
      g.pos.legalMoves.isEmpty = true → g.result = Result.winFor g.pos.side.opp) ∧
    (g.repetition = none → g.pos.declarationWin g.pos.side = false →
      g.pos.legalMoves.isEmpty = false → g.result = .ongoing) ∧
    (∀ r, g.repetition = some r → g.result = r) := by
  constructor
  · intro hrep hdecl
    exact result_of_declaration g hrep hdecl
  constructor
  · intro hrep hdecl hlegal
    exact result_of_no_legal g hrep hdecl hlegal
  constructor
  · intro hrep hdecl hlegal
    exact result_ongoing_of g hrep hdecl hlegal
  · intro r hrep
    exact result_of_repetition g r hrep

theorem occurrences_length_le_history_length (g : Game) :
    g.occurrences.length ≤ g.history.length := by
  unfold Game.occurrences
  rw [List.length_map]
  have hsub := List.filter_sublist (p := fun p : Entry × Nat => p.1.key == g.pos.key) (l := g.history.zipIdx)
  calc (List.filter (fun p : Entry × Nat => p.1.key == g.pos.key) (g.history.zipIdx)).length
      ≤ (g.history.zipIdx).length := hsub.length_le
    _ = g.history.length := by simp [List.length_zipIdx]

theorem repetition_some_implies_four (g : Game) (h : g.repetition ≠ none) :
    4 ≤ g.occurrences.length := by
  by_cases hc : 4 ≤ g.occurrences.length
  · exact hc
  · have hc' : g.occurrences.length < 4 := by omega
    have := Game.repetition_none_of_lt_four g hc'
    exact (h this).elim

theorem Game.repetition_ne_none_of_four (g : Game) (h : 4 ≤ g.occurrences.length) :
    g.repetition ≠ none := by
  have hlt : ¬ (g.occurrences.length < 4) := by omega
  simp only [Game.repetition, if_neg hlt]
  intro heq
  split at heq
  · simp at heq
  · split at heq <;> simp at heq

theorem Game.repetition_eq_none_iff (g : Game) :
    g.repetition = none ↔ g.occurrences.length < 4 := by
  constructor
  · intro h
    by_cases hc : g.occurrences.length < 4
    · exact hc
    · exact (Game.repetition_ne_none_of_four g (by omega) h).elim
  · exact Game.repetition_none_of_lt_four g

theorem Game.repetition_isSome_iff (g : Game) :
    g.repetition.isSome = true ↔ 4 ≤ g.occurrences.length := by
  cases h : g.repetition with
  | none =>
    constructor
    · intro hs; simp at hs
    · intro hl
      have := (Game.repetition_eq_none_iff g).mp h
      omega
  | some _ =>
    constructor
    · intro _
      have hne : g.repetition ≠ none := by simp [h]
      have : ¬ g.occurrences.length < 4 := by
        intro hlt
        exact hne (Game.repetition_none_of_lt_four g hlt)
      omega
    · intro _; simp [h]

theorem Game.repetition_isNone_iff (g : Game) :
    g.repetition.isNone = true ↔ g.occurrences.length < 4 := by
  cases h : g.repetition with
  | none =>
    constructor
    · intro _; exact (Game.repetition_eq_none_iff g).mp h
    · intro _; simp [h]
  | some r =>
    constructor
    · intro hs; simp [h] at hs
    · intro hl
      have := (Game.repetition_eq_none_iff g).mpr hl
      simp [h] at this

theorem Game.repetition_some_cases (g : Game) {r : Result} (h : g.repetition = some r) :
    r = .whiteWin ∨ r = .blackWin ∨ r = .draw := by
  unfold Game.repetition at h
  dsimp at h
  split at h
  · simp at h
  · split at h
    · simp at h; left; exact h.symm
    · split at h
      · simp at h; right; left; exact h.symm
      · simp at h; right; right; exact h.symm

theorem legalAux_sublist_pseudoMoves (fuel : Nat) (p : Position) :
    List.Sublist (Shogi.Position.legalAux fuel p) (p.pseudoMoves) := by
  induction fuel with
  | zero => simp [Shogi.Position.legalAux, List.nil_sublist]
  | succ n ih => simp [Shogi.Position.legalAux, List.filter_sublist]

theorem legalMoves_length_le_7200 (p : Position) :
    p.legalMoves.length ≤ 7200 := by
  unfold Shogi.Position.legalMoves
  have hsub := legalAux_sublist_pseudoMoves p.legalFuel p
  calc (Shogi.Position.legalAux p.legalFuel p).length ≤ p.pseudoMoves.length := hsub.length_le
    _ ≤ 7200 := pseudoMoves_le_7200 p


theorem repetitionEarly_resultNull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) :
    EvE Gen.prog s repetitionEarlyCond (boolVal true) := by
  unfold repetitionEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal]
  have hB : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal true) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  exact EvE.lor_true (EvE.lor_false hA (by rfl) hB (by rfl)) (by rfl)

theorem repetition_result_reject_resultNull {s : State} {b : Nat}
    (hl0 : s.locals 0 = some (.ptr b 0)) (hl1 : s.locals 1 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_repetition_result.body (.ret (some (u8 0))) sF :=
  repetition_result_reject (repetitionEarly_resultNull hl0 hl1)

theorem repetition_result_reject_null {s : State} (hl0 : s.locals 0 = some .null) :
    ∃ sF, ExS Gen.prog s Gen.shogi_repetition_result.body (.ret (some (u8 0))) sF :=
  repetition_result_reject (repetitionEarly_null hl0)

theorem repetitionEarly_historyGt {s : State} {posBlock resBlock : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (.ptr resBlock 0))
    (hpos : s.mem posBlock = some B) (hB : B.length = 41088)
    (hgt : 4096 < decodeLE ((B.drop 41080).take 8)) :
    EvE Gen.prog s repetitionEarlyCond (boolVal true) := by
  unfold repetitionEarlyCond
  have hA : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, posPtr', boolVal]
  have hB0 : EvE Gen.prog s (.bin .eq none (.var 1) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4); simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl1, boolVal]
  have hC := ev_histlen_gt4096 hl0 hpos hB hgt
  exact EvE.lor_false (EvE.lor_false hA (by rfl) hB0 (by rfl)) (by rfl) hC (by rfl)

theorem repetition_result_reject_historyGt {s : State} {posBlock resBlock : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hl1 : s.locals 1 = some (.ptr resBlock 0))
    (hpos : s.mem posBlock = some B) (hB : B.length = 41088)
    (hgt : 4096 < decodeLE ((B.drop 41080).take 8)) :
    ∃ sF, ExS Gen.prog s Gen.shogi_repetition_result.body (.ret (some (u8 0))) sF :=
  repetition_result_reject (repetitionEarly_historyGt hl0 hl1 hpos hB hgt)
