import Shogi.C.Proofs.FindKingT
import Shogi.C.Proofs.StepAttackT
import Shogi.C.Proofs.SquareAttackT
import Shogi.C.Proofs.InCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs
variable {posBlock : Nat}

theorem shogi_is_in_check_refinesW_T {w : List UInt8} (hw : w.length = 12)
    (p : Position) (c : Color) (m : Mem) (n : Nat)
    (hm : m posBlock = some (encodeW p w ++ T)) (ht : TablesIn m) (ha : AllocAt m n) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.shogi_is_in_check.params [posPtr' posBlock, .int IntTy.u32 c.idx], m, false⟩
      Gen.shogi_is_in_check.body (.ret (some (if p.inCheck c then true8 else false8))) s' ∧
      (∀ x, x ≠ 0 → x ≠ n → s'.mem x = m x) ∧ s'.mem 0 = some (encodeLE 8 (n + 1)) ∧ (s'.mem n).isSome := by
  have hci : c.idx < 2 := by cases c <;> decide
  have ⟨_, hn0, _, hfree⟩ := ha
  have hnpos : n ≠ posBlock := fun e => by rw [e, hm] at hfree; cases hfree
  let L0 := frameLocals Gen.shogi_is_in_check.params [posPtr' posBlock, .int IntTy.u32 c.idx]
  let s0 : State := ⟨L0, m, false⟩
  -- argument guard
  have hguard : ExS Gen.prog s0 (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.land (.bin .ne
      (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩
      (.const (.int ⟨32, true⟩ 1)))))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
      (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0)))))) .skip) .normal s0 := by
    refine ExS.ite (vc := boolVal false) (bc := false) (EvE_of_eval (n := 6) ?_) rfl ExS.skip
    cases c <;> rfl
  -- the local `king`
  let m1 := (m.upd 0 (encodeLE 8 (n + 1))).upd n (List.replicate 1 0)
  let s1 : State := { s0 with mem := m1, locals := s0.locals.upd 2 (.ptr n 0) }
  have halloc : ExS Gen.prog s0 (.alloc 2 1) .normal s1 := exec_alloc ⟨ha.1, hn0, ha.2.2.1, hfree⟩ 2 1
  have hm1 : m1 posBlock = some (encodeW p w ++ T) := by
    have hposb : posBlock ≠ 0 := posBlock_ne_zeroW_T hw ha.1 hm
    simp only [m1]; rw [Mem.upd_ne (Ne.symm hnpos), Mem.upd_ne hposb]; exact hm
  have ht1 : TablesIn m1 := (ht.upd0 _).upd _ (by rw [Mem.upd_ne hn0]; exact hfree)
  have hob : m1 n = some (List.replicate 1 0) := Mem.upd_eq
  have hfk := find_king_refinesW_T (T := T) hw p c m1 n _ hm1 hob (by simp)
  unfold Gen.shogi_is_in_check
  simp only
  unfold Position.inCheck
  revert hfk
  cases hks : p.kingSquare c with
  | some sq =>
    intro ⟨sF, hsF, hst⟩
    have hsq := sq.isLt
    have hmF : sF.mem = m1.upd n (encodeLE 1 sq.val ++ (List.replicate 1 (0 : UInt8)).drop 1) := by
      rw [store_u8_ok hob (by simp) sq.val] at hst
      simp only [Res.ok.injEq] at hst; exact hst.symm
    let s2 : State := { s1 with mem := sF.mem, locals := s1.locals.upd 3 true8 }
    have hcall1 : ExS Gen.prog s1 (.call (some 3) 19 [(.var 0), (.var 1), (.var 2)]) .normal s2 :=
      ExS.call_dst (EvArgs_of_eval (n := 4) rfl) rfl rfl hsF
    have hmF' : sF.mem posBlock = some (encodeW p w ++ T) := by rw [hmF, Mem.upd_ne (Ne.symm hnpos)]; exact hm1
    have htF : TablesIn sF.mem := by rw [hmF]; exact ht1.upd_not _ (ht.fresh hfree)
    have hnF : sF.mem n = some [sq.val.toUInt8] := by
      rw [hmF, Mem.upd_eq]; simp [encodeLE, Nat.mod_eq_of_lt (show sq.val < 256 by omega)]
    obtain ⟨sA, hsA, hsAm⟩ := square_attacked_refinesW_T (T := T) hw p sq c.opp sF.mem hmF' htF.g1 htF.g2 htF.g3 htF.g4 htF.g5
    show ∃ s', ExS Gen.prog _ _ (.ret (some (if p.attacked sq c.opp then true8 else false8))) s' ∧ _
    generalize p.attacked sq c.opp = att at hsA ⊢
    let v4 := if att then true8 else false8
    let s3 : State := { s2 with mem := sA.mem, locals := s2.locals.upd 4 v4 }
    have hargs : evalArgs Gen.prog 10 s2 [(.var 0), (.load (.int ⟨8, false⟩) (.var 2)),
        (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))] =
        .ok [posPtr' posBlock, .int IntTy.u8 sq.val, .int IntTy.u32 c.opp.idx] := by
      have hr : readBytes sF.mem n 0 1 = .ok [sq.val.toUInt8] := by simp [readBytes, hnF]
      simp only [evalArgs, evalExpr, s2, s1, s0, L0, Locals.upd, Res.bind_eq, Res.bind_ok, load,
        Ty.size, IntTy.bytes, hr]
      cases c <;> simp [frameLocals, Gen.shogi_is_in_check, decodeLE, evalCast, evalBin, isPtr, evalBinInt,
        binInt, intOf, IntTy.u8, IntTy.u32, IntTy.modulus, IntTy.wrap, IntTy.toInt, Res.bind, Color.opp,
        Color.idx, Nat.mod_eq_of_lt (show sq.val < 256 by omega), hr] <;> rfl
    have hcall2 : ExS Gen.prog s2 (.call (some 4) 17 [(.var 0), (.load (.int ⟨8, false⟩) (.var 2)),
        (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))]) .normal s3 :=
      ExS.call_dst (EvArgs_of_eval hargs) rfl rfl hsA
    let s4 : State := { s3 with locals := s3.locals.upd 5 (boolVal att) }
    have hset5 : ExS Gen.prog s3 (.set 5 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 4))))
        .normal s4 := by
      apply ExS.set
      cases att
      · exact EvE.land_true (EvE.const _) rfl (EvE_of_eval (n := 2) (by simp [evalExpr, s3, Locals.upd, v4]; rfl)) rfl
      · exact EvE.land_true (EvE.const _) rfl (EvE_of_eval (n := 2) (by simp [evalExpr, s3, Locals.upd, v4]; rfl)) rfl
    have hite : ExS Gen.prog s2 (.ite (.cast ⟨32, true⟩ (.var 3)) (.seq (.call (some 4) 17 [(.var 0),
        (.load (.int ⟨8, false⟩) (.var 2)), (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))])
        (.set 5 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 4)))))
        (.set 5 (.const (.int ⟨32, true⟩ 0)))) .normal s4 :=
      ExS.ite (vc := .int IntTy.i32 1) (bc := true) (EvE_of_eval (n := 2) (by
        simp [evalExpr, s2, Locals.upd, true8, evalCast, IntTy.wrap, IntTy.modulus]; rfl)) rfl
        (ExS.seq hcall2 hset5)
    have hm4 : s4.mem = m1.upd n (encodeLE 1 sq.val ++ (List.replicate 1 (0 : UInt8)).drop 1) := by
      show sA.mem = _; rw [hsAm, hmF]
    refine ⟨s4, ExS.seq hguard (ExS.seq halloc (ExS.seq hcall1 (ExS.seq hite (ExS.ret ?_)))), ?_, ?_, ?_⟩
    · apply EvE_of_eval (n := 4)
      cases att <;> rfl
    · intro x a b; rw [hm4, Mem.upd_ne b]; simp only [m1]; rw [Mem.upd_ne b, Mem.upd_ne a]
    · rw [hm4, Mem.upd_ne hn0.symm]; simp only [m1]; rw [Mem.upd_ne hn0.symm, Mem.upd_eq]
    · rw [hm4, Mem.upd_eq]; rfl
  | none =>
    intro ⟨sF, hsF, hmem⟩
    let s2 : State := { s1 with mem := sF.mem, locals := s1.locals.upd 3 false8 }
    have hcall1 : ExS Gen.prog s1 (.call (some 3) 19 [(.var 0), (.var 1), (.var 2)]) .normal s2 :=
      ExS.call_dst (EvArgs_of_eval (n := 4) rfl) rfl rfl hsF
    let s4 : State := { s2 with locals := s2.locals.upd 5 (.int IntTy.i32 0) }
    have hite : ExS Gen.prog s2 (.ite (.cast ⟨32, true⟩ (.var 3)) (.seq (.call (some 4) 17 [(.var 0),
        (.load (.int ⟨8, false⟩) (.var 2)), (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))])
        (.set 5 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 4)))))
        (.set 5 (.const (.int ⟨32, true⟩ 0)))) .normal s4 :=
      ExS.ite (vc := .int IntTy.i32 0) (bc := false) (EvE_of_eval (n := 2) (by
        simp [evalExpr, s2, Locals.upd, false8, evalCast, IntTy.wrap, IntTy.modulus]; rfl)) rfl
        (ExS.set (EvE.const _))
    have hm4 : s4.mem = m1 := hmem
    refine ⟨s4, ExS.seq hguard (ExS.seq halloc (ExS.seq hcall1 (ExS.seq hite
      (ExS.ret (EvE_of_eval (n := 4) rfl))))), ?_, ?_, ?_⟩
    · intro x a b; rw [hm4]; simp only [m1]; rw [Mem.upd_ne b, Mem.upd_ne a]
    · rw [hm4]; simp only [m1]; rw [Mem.upd_ne hn0.symm, Mem.upd_eq]
    · rw [hm4, hob]; rfl

/-- Running the in-check call on a full position block: the callee leaves the
    position block, locals 0/41 and the read-only flag alone, and returns the
    in-check bit in local 43. -/
theorem exec_in_check_call {s : State} {n : Nat} {p' : Position} {wq T' : List UInt8}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p' wq ++ T')) (hwq : wq.length = 12)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 p'.side.idx))
    (ht : TablesIn s.mem) (ha : AllocAt s.mem n) :
    ∃ sc, ExS Gen.prog s (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc ∧
      sc.mem posBlock = s.mem posBlock ∧ sc.locals 0 = s.locals 0 ∧
      sc.locals 41 = s.locals 41 ∧ sc.ro = false ∧
      sc.locals 43 = some (.int IntTy.u8 (if p'.inCheck p'.side then 1 else 0)) := by
  obtain ⟨ha0, hn0, hn64, hnfree⟩ := ha
  have hnpos : n ≠ posBlock := by
    intro e
    rw [e, hpos] at hnfree
    cases hnfree
  have hpos0 : posBlock ≠ 0 := posBlock_ne_zeroW_T hwq ha0 hpos
  obtain ⟨s', hs', hframe, h0', hn'⟩ :=
    shogi_is_in_check_refinesW_T hwq p' p'.side s.mem n hpos ht ⟨ha0, hn0, hn64, hnfree⟩
  let sc : State :=
    { s with mem := s'.mem, locals := s.locals.upd 43 (if p'.inCheck p'.side then true8 else false8) }
  refine ⟨sc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hargs : EvArgs Gen.prog s [(.var 0), (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]
        [posPtr' posBlock, .int IntTy.u32 p'.side.idx] :=
      EvArgs.cons (EvE.var hl0) (EvArgs.cons hloadSide EvArgs.nil)
    have h := ExS.call_dst (d := 43) (f := 21) (s := s) hargs
      (rfl : Gen.prog 21 = some Gen.shogi_is_in_check) rfl (by rw [hro]; exact hs')
    simpa [sc] using h
  · show s'.mem posBlock = s.mem posBlock
    exact hframe posBlock hpos0 (Ne.symm hnpos)
  · show (s.locals.upd 43 (if p'.inCheck p'.side then true8 else false8)) 0 = s.locals 0
    simp [Locals.upd]
  · show (s.locals.upd 43 (if p'.inCheck p'.side then true8 else false8)) 41 = s.locals 41
    simp [Locals.upd]
  · exact hro
  · show (s.locals.upd 43 (if p'.inCheck p'.side then true8 else false8)) 43
      = some (.int IntTy.u8 (if p'.inCheck p'.side then 1 else 0))
    by_cases h : p'.inCheck p'.side <;> simp [Locals.upd, true8, false8, h]

end Shogi.C.Proofs
