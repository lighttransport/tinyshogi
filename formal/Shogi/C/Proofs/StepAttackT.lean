/-
  T7 layer 2, `step_square_attacked` refinement over a position block with an
  arbitrary tail (`m posBlock = some (encodeW p w ++ T)`), continuing
  `FindKingT`.
-/
import Shogi.C.Proofs.FindKingT
import Shogi.C.Proofs.StepAttack
set_option maxRecDepth 1000000
open MiniC Shogi Shogi.C

namespace Shogi.C.Proofs
variable {posBlock : Nat}

theorem evPieceW_T (p : Position) (c : Color) (t : Fin 81) (s : State) (i : Nat)
    (hi : i < cnt c t) {w T : List UInt8} (hw : w.length = 12)
    (h0 : s.locals 0 = some (posPtr' posBlock)) (h5 : s.locals 5 = some (.ptr 8192 (pbase c t i)))
    (hm : s.mem posBlock = some (encodeW p w ++ T))
    (hG1 : s.mem 8192 = some Gen.global_step_attack_probes) :
    evalExpr Gen.prog 6 s (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
      (.load (.int ⟨8, false⟩) (.field (.var 5) 0)) 1)) = .ok (.int IntTy.u8 (bb p (prb c t i).square)) := by
  have hsq := prb_square_lt c t i hi
  have hcl := cnt_le c t
  have hci : c.idx < 2 := by cases c <;> decide
  have hpb : pbase c t i < 6480 := by unfold pbase; have := t.isLt; omega
  have hr1 := readByte hG1 (pbase c t i) (by rw [G1_len]; exact hpb)
  have hsqb : (Gen.global_step_attack_probes.getD (pbase c t i) 0).toNat = (prb c t i).square := rfl
  have hlenT : (encodeW p w ++ T).length = 114 + T.length := by
    rw [List.length_append, encodeW_length p hw]
  have hr2 := readBoardW_T hw hm _ hsq
  have hbb : bb p (prb c t i).square = (pieceByte (p.pieceAt ⟨_, hsq⟩)).toNat := by simp [bb, hsq]
  simp only [evalExpr, h0, h5, Res.bind_eq, Res.bind_ok, posPtr', ptrAddN, hm, hlenT, hG1, G1_len,
    show pbase c t i + 0 ≤ 6480 by omega, show (0 : Nat) + 0 ≤ 114 + T.length by omega, ite_true,
    Nat.add_zero,
    load, Ty.size, IntTy.bytes, show (8:Nat) / 8 = 1 by rfl, hr1, Res.bind, IntTy.u8,
    Bool.false_eq_true, ite_false, Nat.zero_add, Nat.mul_one]
  simp only [show pbase c t i ≤ 6480 by omega, ite_true, hr1, Res.pure_eq, decodeLE, Nat.mul_zero,
    Nat.add_zero]
  rw [hsqb]
  simp only [show (prb c t i).square ≤ 114 + T.length by omega, ite_true, hr2, decodeLE,
    Nat.mul_zero, Nat.add_zero, Res.pure_eq]
  simp only [Bool.false_eq_true, ite_false, hr2, Res.bind, decodeLE, Nat.mul_zero, Nat.add_zero, ← hbb]

/-- `step_loopW` with an arbitrary block tail. -/
theorem step_loopW_T {w T : List UInt8} (hw : w.length = 12) (p : Position) (c : Color)
    (t : Fin 81) :
    ∀ d i (s : State), i + d = cnt c t →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (.int IntTy.u8 t.val) →
    s.locals 2 = some (.int IntTy.u32 c.idx) → s.locals 3 = some (.int IntTy.u8 (16 * c.idx)) →
    s.locals 4 = some (.int IntTy.u8 i) →
    s.mem posBlock = some (encodeW p w ++ T) →
    s.mem 8192 = some Gen.global_step_attack_probes →
    s.mem 8193 = some Gen.global_step_attack_probe_count →
    if hitsFrom p c t i then ∃ s', ExS Gen.prog s Gen.step_square_attacked_loop0 (.ret (some true8)) s' ∧ s'.mem = s.mem
    else ∃ s', ExS Gen.prog s Gen.step_square_attacked_loop0 .normal s' ∧ s'.mem = s.mem := by
  intro d
  induction d with
  | zero =>
    intro i s hd h0 h1 h2 h3 h4 hm hG1 hG2
    have hi : i = cnt c t := by omega
    subst hi
    rw [hitsFrom_end]
    simp only [Bool.false_eq_true, ite_false]
    have hcl := cnt_le c t
    refine ⟨s, ?_, rfl⟩
    unfold Gen.step_square_attacked_loop0
    apply ExS.loop_brk
    exact ExS.ite (bc := false) (EvE_of_eval (evCnt c t s _ (by omega) h4 h2 h1 hG2))
      (by simp [truthy_boolVal]) ExS.brk
  | succ d ih =>
    intro i s hd h0 h1 h2 h3 h4 hm hG1 hG2
    have hi : i < cnt c t := by omega
    have hcl := cnt_le c t
    have hci : c.idx < 2 := by cases c <;> decide
    have hcond := EvE_of_eval (evCnt c t s i (by omega) h4 h2 h1 hG2)
    let s5 : State := { s with locals := s.locals.upd 5 (.ptr 8192 (pbase c t i)) }
    have hset5 : ExS Gen.prog s (.set 5 (.index (.index (.index (.const (.ptr 8192 0)) (.var 2) 3240)
        (.var 1) 40) (.var 4) 4)) .normal s5 :=
      ExS.set (EvE_of_eval (evPtr c t s i (by omega) h4 h2 h1 hG1))
    let b := bb p (prb c t i).square
    let s6 : State := { s5 with locals := s5.locals.upd 6 (.int IntTy.u8 b) }
    have hset6 : ExS Gen.prog s5 (.set 6 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
        (.load (.int ⟨8, false⟩) (.field (.var 5) 0)) 1))) .normal s6 :=
      ExS.set (EvE_of_eval (evPieceW_T p c t s5 i hi (T := T) hw (by simp [s5, Locals.upd, h0])
        (by simp [s5, Locals.upd]) hm hG1))
    have hb : b < 256 := bb_lt p _
    have hpb : pbase c t i + 2 + 1 < Gen.global_step_attack_probes.length := by
      rw [G1_len]; unfold pbase; have := t.isLt; omega
    have hrm : readBytes s6.mem 8192 (pbase c t i + 2) 2 = .ok (encodeLE 2 (prb c t i).mask) := by
      rw [readByte2 hG1 _ hpb, mask_bytes c t i hi]
    have hA := EvE_of_eval (evA s6 b hb (by simp [s6, Locals.upd]))
    have hB := EvE_of_eval (evB s6 b (16 * c.idx) hb (by omega) (by simp [s6, Locals.upd])
      (by simp [s6, s5, Locals.upd, h3]))
    have hC := EvE_of_eval (evC s6 b (prb c t i).mask (pbase c t i) Gen.global_step_attack_probes hb
      (prb_mask_lt c t i hi) (by simp [s6, Locals.upd]) (by simp [s6, s5, Locals.upd]) hG1
      (by rw [G1_len]; unfold pbase; have := t.isLt; omega) hrm)
    have hcnd := ev_land s6 (ev_land s6 hA hB) hC
    have hval : (decide (b ≠ 0) && decide (b &&& 16 = 16 * c.idx) &&
        decide ((prb c t i).mask &&& 2 ^ (b &&& 15) ≠ 0)) = probeHit p c (prb c t i) := by
      have hsq := prb_square_lt c t i hi
      have hbb : b = (pieceByte (p.pieceAt ⟨_, hsq⟩)).toNat := by simp [b, bb, hsq]
      have := condVal_hit (p.pieceAt ⟨_, hsq⟩) c (prb c t i).mask
      unfold condVal at this
      rw [hbb, this]
      simp [probeHit, hsq]
    rw [hval] at hcnd
    rw [hitsFrom_step p c t i hi]
    by_cases hh : probeHit p c (prb c t i) = true
    · simp only [hh, Bool.true_or, ite_true]
      refine ⟨s6, ?_, rfl⟩
      unfold Gen.step_square_attacked_loop0
      apply ExS.loop_ret
      refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hi]) ?_
      simp only [ite_true]
      refine ExS.seq hset5 (ExS.seq hset6 ?_)
      refine ExS.ite (bc := true) hcnd (by rw [hh]; rfl) ?_
      exact ExS.ret (EvE_of_eval (ev_true8 _))
    · simp only [Bool.not_eq_true] at hh
      simp only [hh, Bool.false_or]
      let s7 : State := { s6 with locals := s6.locals.upd 4 (.int IntTy.u8 (i + 1)) }
      have hbody : ExS Gen.prog s (.ite (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.const (.ptr 8193 0)) (.var 2) 81)
          (.var 1) 1)))) (.seq (.set 5 (.index (.index (.index (.const (.ptr 8192 0)) (.var 2) 3240)
          (.var 1) 40) (.var 4) 4)) (.seq (.set 6 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
          (.load (.int ⟨8, false⟩) (.field (.var 5) 0)) 1))) (.ite (.land (.land (.bin .ne
          (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 6)) (.const (.int ⟨32, true⟩ 0))) (.bin .eq
          (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 6))
          (.const (.int ⟨32, false⟩ 16))) (.cast ⟨32, false⟩ (.var 3)))) (.bin .ne (some ⟨32, true⟩)
          (.bin .band (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨16, false⟩) (.field (.var 5) 2)))
          (.bin .shl (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.cast ⟨16, false⟩ (.const (.int ⟨32, false⟩ 1))))
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 6)) (.const (.int ⟨32, false⟩ 15)))))
          (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))))) .skip))) .brk) .normal s6 := by
        refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hi]) ?_
        simp only [ite_true]
        refine ExS.seq hset5 (ExS.seq hset6 ?_)
        exact ExS.ite (bc := false) hcnd (by rw [hh]; rfl) ExS.skip
      have hstep : ExS Gen.prog s6 (.set 4 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ 1))))) .normal s7 :=
        ExS.set (EvE_of_eval (ev_succ s6 i (by omega) (by simp [s6, s5, Locals.upd, h4])))
      have ihs := ih (i + 1) s7 (by omega) (by simp [s7, s6, s5, Locals.upd, h0])
        (by simp [s7, s6, s5, Locals.upd, h1]) (by simp [s7, s6, s5, Locals.upd, h2])
        (by simp [s7, s6, s5, Locals.upd, h3]) (by simp [s7, Locals.upd]) hm hG1 hG2
      split at ihs
      · rename_i hhit
        rw [if_pos hhit]
        obtain ⟨s', hs', hmem⟩ := ihs
        exact ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hs', hmem⟩
      · rename_i hhit
        rw [if_neg hhit]
        obtain ⟨s', hs', hmem⟩ := ihs
        exact ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hs', hmem⟩

/-- **`step_square_attacked` refines the spec's step attacks**, with an
    arbitrary tail on the position block. -/
theorem step_square_attacked_refinesW_T {w T : List UInt8} (hw : w.length = 12)
    (p : Position) (t : Square) (c : Color) (m : Mem)
    (hm : m posBlock = some (encodeW p w ++ T)) (hG1 : m 8192 = some Gen.global_step_attack_probes)
    (hG2 : m 8193 = some Gen.global_step_attack_probe_count) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.step_square_attacked.params
        [posPtr' posBlock, .int IntTy.u8 t.val, .int IntTy.u32 c.idx], m, false⟩
      Gen.step_square_attacked.body
      (.ret (some (if stepAttacked p t c then true8 else false8))) s' ∧ s'.mem = m := by
  have hci : c.idx < 2 := by cases c <;> decide
  let L0 := frameLocals Gen.step_square_attacked.params [posPtr' posBlock, .int IntTy.u8 t.val, .int IntTy.u32 c.idx]
  let s0 : State := ⟨L0, m, false⟩
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int IntTy.u8 (16 * c.idx)) }
  have hset3 : ExS Gen.prog s0 (.set 3 (.cast ⟨8, false⟩ (.bin .shl (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 2)) (.const (.int ⟨32, true⟩ 4))))) .normal s1 := by
    apply ExS.set
    apply EvE_of_eval (n := 4)
    cases c <;> rfl
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int IntTy.u8 0) }
  have hset4 : ExS Gen.prog s1 (.set 4 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s2 :=
    ExS.set (EvE_of_eval (n := 3) rfl)
  have hloop := step_loopW_T (T := T) hw p c t (cnt c t) 0 s2 (by omega) (by simp [s2, s1, s0, L0, Locals.upd]; rfl)
    (by simp [s2, s1, s0, L0, Locals.upd]; rfl) (by simp [s2, s1, s0, L0, Locals.upd]; rfl)
    (by simp [s2, s1, Locals.upd]) (by simp [s2, Locals.upd]) hm hG1 hG2
  rw [hitsFrom_zero] at hloop
  unfold Gen.step_square_attacked
  simp only
  split
  · rename_i hh
    rw [if_pos hh] at hloop
    obtain ⟨s', hs', hmem⟩ := hloop
    exact ⟨s', ExS.seq hset3 (ExS.seq_ret (ExS.seq hset4 hs')), hmem⟩
  · rename_i hh
    rw [if_neg hh] at hloop
    obtain ⟨s', hs', hmem⟩ := hloop
    exact ⟨s', ExS.seq hset3 (ExS.seq (ExS.seq hset4 hs') (ExS.ret (EvE_of_eval (n := 5) rfl))), hmem⟩

end Shogi.C.Proofs
