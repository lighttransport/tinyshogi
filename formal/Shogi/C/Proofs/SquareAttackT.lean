/-
  T7 layer 2, `square_attacked` refinement over a position block with an
  arbitrary tail (`m posBlock = some (encodeW p w ++ T)`), continuing
  `FindKingT`/`StepAttackT`.
-/
import Shogi.C.Proofs.StepAttackT
import Shogi.C.Proofs.SquareAttack
set_option maxRecDepth 1000000
open MiniC Shogi Shogi.C Shogi.Tables Shogi.Position

namespace Shogi.C.Proofs
variable {posBlock : Nat}

theorem evRayPieceW_T {w T : List UInt8} (hw : w.length = 12) (hr : r < 8) (hk : k < (ray t (rdir r)).length)
    (h0 : s.locals 0 = some (posPtr' posBlock)) (h6 : s.locals 6 = some (.int IntTy.u8 k))
    (h1 : s.locals 1 = some (.int IntTy.u8 t.val)) (h5 : s.locals 5 = some (.int IntTy.u32 r))
    (hm : s.mem posBlock = some (encodeW p w ++ T)) (hG : s.mem 8194 = some Gen.global_attack_rays) :
    evalExpr Gen.prog 8 s (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
      (.load (.int ⟨8, false⟩) (.index (.index (.index (.const (.ptr 8194 0)) (.var 1) 64) (.var 5) 8)
        (.var 6) 1)) 1)) = .ok (.int IntTy.u8 (bb p ((ray t (rdir r))[k]).val)) := by
  have ht := t.isLt
  have hl8 := ray_length_le t (rdir r)
  have hrb := readByte hG (t.val * 64 + (r * 8 + k)) (by rw [G3_len]; omega)
  have hsq := raySq_G t r k _ attack_rays_refine hr hk
  have hsqlt := ((ray t (rdir r))[k]).isLt
  have hle : (encodeW p w ++ T).length = 114 + T.length := by rw [List.length_append, encodeW_length p hw]
  have hr2 := readBoardW_T hw hm _ hsqlt
  have hbb : bb p ((ray t (rdir r))[k]).val = (pieceByte (p.pieceAt ⟨_, hsqlt⟩)).toNat := by
    simp [bb, hsqlt]
  simp only [evalExpr, h0, h6, h1, h5, Res.bind_eq, Res.bind_ok, IntTy.u32, IntTy.u8, Bool.false_eq_true,
    ite_false, Res.bind, ptrAddN, hG, G3_len, Nat.zero_add, Nat.mul_one, posPtr', hm, hle]
  simp only [hG, G3_len, show t.val * 64 ≤ 5184 by omega, show t.val * 64 + r * 8 ≤ 5184 by omega,
    show t.val * 64 + r * 8 + k ≤ 5184 by omega, ite_true, Res.bind, load, Ty.size, IntTy.bytes,
    show (8:Nat) / 8 = 1 by rfl, show (0:Nat) ≤ 114 + T.length by omega]
  have hrb' : readBytes s.mem 8194 (t.val * 64 + r * 8 + k) 1 =
      .ok [Gen.global_attack_rays.getD (t.val * 64 + (r * 8 + k)) 0] := by
    rw [show t.val * 64 + r * 8 + k = t.val * 64 + (r * 8 + k) by omega]; exact hrb
  simp only [hrb', Res.bind_eq, Res.bind_ok, decodeLE, Nat.mul_zero, Nat.add_zero, hsq, Bool.false_eq_true,
    ite_false, hm, hle, Nat.zero_add, show ((ray t (rdir r))[k]).val ≤ 114 + T.length by omega, ite_true,
    Res.bind, load, Ty.size, IntTy.bytes, show (8:Nat) / 8 = 1 by rfl, hr2, Res.pure_eq, ← hbb]


theorem ray_loopW_T {w T : List UInt8} (hw : w.length = 12) (p : Position) (c : Color) (t : Square) (r : Nat) (hr : r < 8) :
    ∀ d k (s : State), k + d = (ray t (rdir r)).length →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (.int IntTy.u8 t.val) →
    s.locals 2 = some (.int IntTy.u32 c.idx) → s.locals 4 = some (.int IntTy.u8 (16 * c.idx)) →
    s.locals 5 = some (.int IntTy.u32 r) → s.locals 6 = some (.int IntTy.u8 k) →
    s.mem posBlock = some (encodeW p w ++ T) → s.mem 8194 = some Gen.global_attack_rays →
    s.mem 8195 = some Gen.global_attack_ray_length → s.mem 8196 = some Gen.global_attack_ray_masks →
    if rayHitFrom p c t r k then ∃ s', ExS Gen.prog s Gen.square_attacked_loop0 (.ret (some true8)) s'
    else ∃ s', ExS Gen.prog s Gen.square_attacked_loop0 .normal s' ∧ s'.mem = s.mem ∧
      ∀ i, i ≠ 6 → i ≠ 7 → s'.locals i = s.locals i := by
  have hl8 := ray_length_le t (rdir r)
  have hci : c.idx < 2 := by cases c <;> decide
  intro d
  induction d with
  | zero =>
    intro k s hd h0 h1 h2 h4 h5 h6 hm hG3 hG4 hG5
    have hk : k = (ray t (rdir r)).length := by omega
    subst hk
    rw [rayHitFrom_end]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨s, ?_, rfl, fun _ _ _ => rfl⟩
    unfold Gen.square_attacked_loop0
    apply ExS.loop_brk
    exact ExS.ite (bc := false) (EvE_of_eval (evRayCond t s r _ hr (by omega) h6 h1 h5 hG4))
      (by simp [truthy_boolVal]) ExS.brk
  | succ d ih =>
    intro k s hd h0 h1 h2 h4 h5 h6 hm hG3 hG4 hG5
    have hk : k < (ray t (rdir r)).length := by omega
    have hcond := EvE_of_eval (evRayCond t s r k hr (by omega) h6 h1 h5 hG4)
    let sq := (ray t (rdir r))[k]
    let b := bb p sq.val
    let s7 : State := { s with locals := s.locals.upd 7 (.int IntTy.u8 b) }
    have hset7 : ExS Gen.prog s (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
        (.load (.int ⟨8, false⟩) (.index (.index (.index (.const (.ptr 8194 0)) (.var 1) 64) (.var 5) 8)
        (.var 6) 1)) 1))) .normal s7 :=
      ExS.set (EvE_of_eval (evRayPieceW_T (p := p) (t := t) (s := s) (r := r) (k := k) (T := T) hw hr hk h0 h6 h1 h5 hm hG3))
    have hb : b < 256 := bb_lt p _
    have h77 : s7.locals 7 = some (.int IntTy.u8 b) := by simp [s7, Locals.upd]
    have heq0 := EvE_of_eval (evEq0 s7 hb h77)
    rw [rayHitFrom_step p c t r k hk]
    by_cases hemp : p.isEmpty ((ray t (rdir r))[k]) = true
    · -- empty square: `continue`
      have hb0 : b = 0 := by rw [isEmpty_bb] at hemp; simpa [b, sq] using hemp
      simp only [hemp, ite_true]
      let s8 : State := { s7 with locals := s7.locals.upd 6 (.int IntTy.u8 (k + 1)) }
      have hbody : ExS Gen.prog s (.ite (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 6))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.index (.const (.ptr 8195 0)) (.var 1) 8)
          (.var 5) 1)))) (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
          (.load (.int ⟨8, false⟩) (.index (.index (.index (.const (.ptr 8194 0)) (.var 1) 64) (.var 5) 8)
          (.var 6) 1)) 1))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.const (.int ⟨32, true⟩ 0))) .cont .skip) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.bin .band
          (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 7)) (.const (.int ⟨32, false⟩ 16)))
          (.cast ⟨32, false⟩ (.var 4))) (.ite (.bin .ne (some ⟨32, true⟩) (.bin .band (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨16, false⟩) (.index (.index (.index (.const (.ptr 8196 0)) (.var 2)
          1296) (.var 1) 16) (.var 5) 2))) (.bin .shl (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.cast ⟨16, false⟩
          (.const (.int ⟨32, false⟩ 1)))) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 7))
          (.const (.int ⟨32, false⟩ 15))))) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.cast ⟨8, false⟩
          (.bin .ne (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))))) .skip)
          .skip) .brk))) .brk) .cont s7 := by
        refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hk]) ?_
        simp only [ite_true]
        refine ExS.seq hset7 (ExS.seq_cont ?_)
        exact ExS.ite (bc := true) heq0 (by simp [truthy_boolVal, hb0]) ExS.cont
      have hstep : ExS Gen.prog s7 (.set 6 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 6)) (.const (.int ⟨32, true⟩ 1))))) .normal s8 :=
        ExS.set (EvE_of_eval (ev_succ s7 k (by omega) (by simp [s7, Locals.upd, h6])))
      have ihs := ih (k + 1) s8 (by omega) (by simp [s8, s7, Locals.upd, h0])
        (by simp [s8, s7, Locals.upd, h1]) (by simp [s8, s7, Locals.upd, h2])
        (by simp [s8, s7, Locals.upd, h4]) (by simp [s8, s7, Locals.upd, h5]) (by simp [s8, Locals.upd])
        hm hG3 hG4 hG5
      split at ihs
      · rename_i hh; rw [if_pos hh]; obtain ⟨s', hs'⟩ := ihs
        exact ⟨s', ExS.loop_next hbody (Or.inr rfl) hstep hs'⟩
      · rename_i hh; rw [if_neg hh]; obtain ⟨s', hs', hmem, hloc⟩ := ihs
        refine ⟨s', ExS.loop_next hbody (Or.inr rfl) hstep hs', hmem, fun i h6' h7' => ?_⟩
        rw [hloc i h6' h7']
        simp [s8, s7, Locals.upd, h6', h7']
    · -- occupied square: test, then `break`
      have hb0 : b ≠ 0 := by rw [isEmpty_bb] at hemp; simpa [b, sq] using hemp
      simp only [hemp, Bool.false_eq_true, ite_false]
      have hcol := EvE_of_eval (evColor s7 (v := 7) (w := 4) hb (show 16 * c.idx < 256 by omega) h77
        (by simp [s7, Locals.upd, h4]))
      have hmask := evMask s7 (v := 7) 8196 (c.idx * 1296 + t.val * 16 + r * 2) hb
        (rayMask_lt c r hr) h77
        (EvE_of_eval (evMaskAddr c t s7 r hr (by simp [s7, Locals.upd, h2]) (by simp [s7, Locals.upd, h1])
          (by simp [s7, Locals.upd, h5]) hG5)) (readMask c t s7 r hr hG5)
      have hval : (decide (b &&& 16 = 16 * c.idx) && decide (rayMask c (rdir r) &&& 2 ^ (b &&& 15) ≠ 0)) =
          (match p.pieceAt ((ray t (rdir r))[k]) with
            | some pc => pc.color == c && maskHas (rayMask c (rdir r)) pc.type
            | none => false) := by
        have hsq := ((ray t (rdir r))[k]).isLt
        have hbb : b = (pieceByte (p.pieceAt (ray t (rdir r))[k])).toNat := by simp [b, sq, bb, hsq]
        have := condVal_hit (p.pieceAt (ray t (rdir r))[k]) c (rayMask c (rdir r))
        unfold condVal at this
        rw [← hbb] at this
        simp only [hb0, decide_false, Bool.not_false, decide_true, Bool.true_and,
          show decide (b ≠ 0) = true by simp [hb0]] at this
        exact this
      have hpre : ExS Gen.prog s (.seq (.set 7 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
          (.load (.int ⟨8, false⟩) (.index (.index (.index (.const (.ptr 8194 0)) (.var 1) 64) (.var 5) 8)
          (.var 6) 1)) 1))) (.ite (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.const (.int ⟨32, true⟩ 0))) .cont .skip)) .normal s7 :=
        ExS.seq hset7 (ExS.ite (bc := false) heq0 (by simp [truthy_boolVal, hb0]) ExS.skip)
      have hite0 : ExS Gen.prog s7 (.ite (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.const (.int ⟨32, true⟩ 0))) .cont .skip) .normal s7 :=
        ExS.ite (bc := false) heq0 (by simp [truthy_boolVal, hb0]) ExS.skip
      have hs := rayHitFrom_step p c t r k hk
      simp only [hemp, Bool.false_eq_true, ite_false] at hs
      rw [← hs]
      have hval2 : rayHitFrom p c t r k =
          (decide (b &&& 16 = 16 * c.idx) && decide (rayMask c (rdir r) &&& 2 ^ (b &&& 15) ≠ 0)) := by
        cases hpc : p.pieceAt ((ray t (rdir r))[k]) with
        | none => simp [Position.isEmpty, hpc] at hemp
        | some pc =>
          have hsq := ((ray t (rdir r))[k]).isLt
          have hbb : b = (pieceByte (p.pieceAt ((ray t (rdir r))[k]))).toNat := by
            simp [b, sq, bb, hsq]
          unfold rayHitFrom
          rw [List.drop_eq_getElem_cons hk]
          simp only [firstOcc, hemp, Bool.false_eq_true, ite_false, hpc]
          rw [hbb]
          simp only [hpc, pieceByte]
          obtain ⟨c', t⟩ := pc
          cases c <;> cases c' <;> cases t <;>
            simp [Piece.code, PieceType.code, Color.idx, maskHas, Nat.shiftLeft_eq, dec0]
      rw [hval2]
      by_cases hc1 : b &&& 16 = 16 * c.idx
      · by_cases hc2 : rayMask c (rdir r) &&& 2 ^ (b &&& 15) ≠ 0
        · simp only [hc1, hc2, decide_true, Bool.and_self, ite_true, ne_eq, not_false_eq_true]
          refine ⟨s7, ?_⟩
          unfold Gen.square_attacked_loop0
          apply ExS.loop_ret
          refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hk]) ?_
          simp only [ite_true]
          refine ExS.seq hset7 (ExS.seq hite0 (ExS.seq_ret ?_))
          refine ExS.ite (bc := true) hcol (by simp [truthy_boolVal, hc1]) ?_
          simp only [ite_true]
          refine ExS.ite (bc := true) hmask (by simp [truthy_boolVal, hc2]) ?_
          exact ExS.ret (EvE_of_eval (ev_true8 _))
        · have hc2' : rayMask c (rdir r) &&& 2 ^ (b &&& 15) = 0 := by simpa using hc2
          simp only [hc1, hc2', decide_true, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
            Bool.false_eq_true, ite_false]
          refine ⟨s7, ?_, rfl, fun i _ h7' => by simp [s7, Locals.upd, h7']⟩
          unfold Gen.square_attacked_loop0
          apply ExS.loop_brk
          refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hk]) ?_
          simp only [ite_true]
          refine ExS.seq hset7 (ExS.seq hite0 (ExS.seq ?_ ExS.brk))
          refine ExS.ite (bc := true) hcol (by simp [truthy_boolVal, hc1]) ?_
          simp only [ite_true]
          exact ExS.ite (bc := false) hmask (by simp [truthy_boolVal, hc2']) ExS.skip
      · simp only [hc1, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        refine ⟨s7, ?_, rfl, fun i _ h7' => by simp [s7, Locals.upd, h7']⟩
        unfold Gen.square_attacked_loop0
        apply ExS.loop_brk
        refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hk]) ?_
        simp only [ite_true]
        refine ExS.seq hset7 (ExS.seq hite0 (ExS.seq ?_ ExS.brk))
        exact ExS.ite (bc := false) hcol (by simp [truthy_boolVal, hc1]) ExS.skip


theorem rays_loopW_T {w T : List UInt8} (hw : w.length = 12) (p : Position) (c : Color) (t : Square) :
    ∀ d r (s : State), r + d = 8 →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (.int IntTy.u8 t.val) →
    s.locals 2 = some (.int IntTy.u32 c.idx) → s.locals 4 = some (.int IntTy.u8 (16 * c.idx)) →
    s.locals 5 = some (.int IntTy.u32 r) →
    s.mem posBlock = some (encodeW p w ++ T) → s.mem 8194 = some Gen.global_attack_rays →
    s.mem 8195 = some Gen.global_attack_ray_length → s.mem 8196 = some Gen.global_attack_ray_masks →
    if raysFrom p c t r then ∃ s', ExS Gen.prog s Gen.square_attacked_loop1 (.ret (some true8)) s'
    else ∃ s', ExS Gen.prog s Gen.square_attacked_loop1 .normal s' := by
  intro d
  induction d with
  | zero =>
    intro r s hd h0 h1 h2 h4 h5 hm hG3 hG4 hG5
    have : r = 8 := by omega
    subst this
    rw [raysFrom_end]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨s, ?_⟩
    unfold Gen.square_attacked_loop1
    apply ExS.loop_brk
    exact ExS.ite (bc := false) (EvE_of_eval (evOuterCond s 8 (by decide) h5)) (by rfl) ExS.brk
  | succ d ih =>
    intro r s hd h0 h1 h2 h4 h5 hm hG3 hG4 hG5
    have hr : r < 8 := by omega
    have hcond := EvE_of_eval (evOuterCond s r (by omega) h5)
    let s6 : State := { s with locals := s.locals.upd 6 (.int IntTy.u8 0) }
    have hset6 : ExS Gen.prog s (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s6 :=
      ExS.set (EvE_of_eval (n := 3) rfl)
    have hin := ray_loopW_T (T := T) hw p c t r hr (ray t (rdir r)).length 0 s6 (by omega)
      (by simp [s6, Locals.upd, h0]) (by simp [s6, Locals.upd, h1]) (by simp [s6, Locals.upd, h2])
      (by simp [s6, Locals.upd, h4]) (by simp [s6, Locals.upd, h5]) (by simp [s6, Locals.upd]) hm hG3 hG4 hG5
    rw [raysFrom_step p c t r hr]
    split at hin
    · rename_i hh
      simp only [hh, Bool.true_or, ite_true]
      obtain ⟨s', hs'⟩ := hin
      refine ⟨s', ?_⟩
      unfold Gen.square_attacked_loop1
      apply ExS.loop_ret
      refine ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hr]) ?_
      exact ExS.seq hset6 hs'
    · rename_i hh
      simp only [Bool.not_eq_true] at hh
      simp only [hh, Bool.false_or]
      obtain ⟨s', hs', hmem, hloc⟩ := hin
      have hl : ∀ i, i ≠ 6 → i ≠ 7 → s'.locals i = s.locals i := fun i a b => by
        rw [hloc i a b]; simp [s6, Locals.upd, a]
      let s7 : State := { s' with locals := s'.locals.upd 5 (.int IntTy.u32 (r + 1)) }
      have hstep : ExS Gen.prog s' (.set 5 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 5)) (.const (.int ⟨32, false⟩ 1))))) .normal s7 :=
        ExS.set (EvE_of_eval (evOuterStep s' r hr (by rw [hl 5 (by decide) (by decide)]; exact h5)))
      have hm7 : s7.mem = s.mem := hmem
      have ihs := ih (r + 1) s7 (by omega)
        (by simp [s7, Locals.upd]; rw [hl 0 (by decide) (by decide)]; exact h0)
        (by simp [s7, Locals.upd]; rw [hl 1 (by decide) (by decide)]; exact h1)
        (by simp [s7, Locals.upd]; rw [hl 2 (by decide) (by decide)]; exact h2)
        (by simp [s7, Locals.upd]; rw [hl 4 (by decide) (by decide)]; exact h4)
        (by simp [s7, Locals.upd]) (by rw [hm7]; exact hm) (by rw [hm7]; exact hG3)
        (by rw [hm7]; exact hG4) (by rw [hm7]; exact hG5)
      have hbody : ExS Gen.prog s (.ite (.bin .lt (some ⟨32, false⟩) (.var 5) (.cast ⟨32, false⟩
          (.const (.int ⟨32, true⟩ 8)))) (.seq (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))))
          Gen.square_attacked_loop0) .brk) .normal s' :=
        ExS.ite (bc := true) hcond (by simp [truthy_boolVal, hr]) (ExS.seq hset6 hs')
      split at ihs
      · rename_i hh2; rw [if_pos hh2]; obtain ⟨s'', hs''⟩ := ihs
        exact ⟨s'', ExS.loop_next hbody (Or.inl rfl) hstep hs''⟩
      · rename_i hh2; rw [if_neg hh2]; obtain ⟨s'', hs''⟩ := ihs
        exact ⟨s'', ExS.loop_next hbody (Or.inl rfl) hstep hs''⟩


theorem square_attacked_refinesW_T {w T : List UInt8} (hw : w.length = 12)
    (p : Position) (t : Square) (c : Color) (m : Mem)
    (hm : m posBlock = some (encodeW p w ++ T))
    (hG1 : m 8192 = some Gen.global_step_attack_probes) (hG2 : m 8193 = some Gen.global_step_attack_probe_count)
    (hG3 : m 8194 = some Gen.global_attack_rays) (hG4 : m 8195 = some Gen.global_attack_ray_length)
    (hG5 : m 8196 = some Gen.global_attack_ray_masks) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.square_attacked.params
        [posPtr' posBlock, .int IntTy.u8 t.val, .int IntTy.u32 c.idx], m, false⟩
      Gen.square_attacked.body (.ret (some (if p.attacked t c then true8 else false8))) s' ∧ s'.mem = m := by
  have hci : c.idx < 2 := by cases c <;> decide
  let L0 := frameLocals Gen.square_attacked.params [posPtr' posBlock, .int IntTy.u8 t.val, .int IntTy.u32 c.idx]
  let s0 : State := ⟨L0, m, false⟩
  obtain ⟨ss, hss, hssm⟩ := step_square_attacked_refinesW_T (T := T) hw p t c m hm hG1 hG2
  let v3 := if stepAttacked p t c then true8 else false8
  let s1 : State := { s0 with mem := ss.mem, locals := s0.locals.upd 3 v3 }
  have hcall : ExS Gen.prog s0 (.call (some 3) 16 [(.var 0), (.var 1), (.var 2)]) .normal s1 :=
    ExS.call_dst (EvArgs_of_eval (n := 4) rfl) rfl rfl hss
  have hs1m : s1.mem = m := hssm
  rw [attacked_eq, ← stepAttacked_eqS]
  unfold Gen.square_attacked
  simp only
  by_cases hst : stepAttacked p t c = true
  · simp only [hst, Bool.true_or, ite_true]
    refine ⟨s1, ExS.seq_ret (ExS.seq hcall ?_), hs1m⟩
    refine ExS.ite (vc := v3) (bc := true) (EvE_of_eval (n := 2) (by simp [evalExpr, s1, Locals.upd]))
      (by simp [v3, hst, true8]; rfl) ?_
    exact ExS.ret (EvE_of_eval (ev_true8 _))
  · simp only [Bool.not_eq_true] at hst
    simp only [hst, Bool.false_or]
    have hite : ExS Gen.prog s1 (.ite (.var 3) (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))))) .skip) .normal s1 :=
      ExS.ite (vc := v3) (bc := false) (EvE_of_eval (n := 2) (by simp [evalExpr, s1, Locals.upd]))
        (by simp [v3, hst, false8]; rfl) ExS.skip
    let s2 : State := { s1 with locals := s1.locals.upd 4 (.int IntTy.u8 (16 * c.idx)) }
    have hset4 : ExS Gen.prog s1 (.set 4 (.cast ⟨8, false⟩ (.bin .shl (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 2)) (.const (.int ⟨32, true⟩ 4))))) .normal s2 := by
      apply ExS.set; apply EvE_of_eval (n := 4); cases c <;> rfl
    let s3 : State := { s2 with locals := s2.locals.upd 5 (.int IntTy.u32 0) }
    have hset5 : ExS Gen.prog s2 (.set 5 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s3 :=
      ExS.set (EvE_of_eval (n := 3) rfl)
    have hloop := rays_loopW_T (T := T) hw p c t 8 0 s3 (by omega) (by simp [s3, s2, s1, s0, L0, Locals.upd]; rfl)
      (by simp [s3, s2, s1, s0, L0, Locals.upd]; rfl) (by simp [s3, s2, s1, s0, L0, Locals.upd]; rfl)
      (by simp [s3, s2, Locals.upd]) (by simp [s3, Locals.upd])
      (by rw [show s3.mem = m from hs1m]; exact hm) (by rw [show s3.mem = m from hs1m]; exact hG3)
      (by rw [show s3.mem = m from hs1m]; exact hG4) (by rw [show s3.mem = m from hs1m]; exact hG5)
    rw [raysFrom_zero] at hloop
    split
    · rename_i hr
      rw [if_pos hr] at hloop
      obtain ⟨s', hs'⟩ := hloop
      have hw := (ExS_noWrite (by decide) hs').1
      exact ⟨s', ExS.seq (ExS.seq hcall hite) (ExS.seq hset4 (ExS.seq_ret (ExS.seq hset5 hs'))), by rw [hw]; exact hs1m⟩
    · rename_i hr
      rw [if_neg hr] at hloop
      obtain ⟨s', hs'⟩ := hloop
      have hw := (ExS_noWrite (by decide) hs').1
      exact ⟨s', ExS.seq (ExS.seq hcall hite) (ExS.seq hset4 (ExS.seq (ExS.seq hset5 hs')
        (ExS.ret (EvE_of_eval (n := 5) rfl)))), by rw [hw]; exact hs1m⟩

end Shogi.C.Proofs
