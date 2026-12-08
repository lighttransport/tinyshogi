/-
  R5 fid 41: the promotion path of `bNormal6` in the normal (non-drop)
  branch of `shogi_make_move_internal`.  On the success side the moving piece
  can promote and either the source or the destination rank lies in the
  promotion zone.
-/
import Shogi.C.Proofs.MakeMoveBodyCapture
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-! ## Purity and run helpers for the promotion checks -/

theorem pureS_can_promote : pureS Gen.shogi_can_promote.body = true := by decide

theorem pureS_row_of : pureS Gen.row_of.body = true := by decide

theorem pureS_in_zone : pureS Gen.in_promotion_zone.body = true := by decide

theorem run_can_promote (t : PieceType) :
    run Gen.fid_shogi_can_promote [u32 t.code] = some (some (bool8 t.canPromote)) := by
  cases t <;> decide +kernel

theorem run_row_of (src : Fin 81) :
    run Gen.fid_row_of [u8 src.val] = some (some (i32 ((src.val / 9 : Nat) : Int))) :=
  row_of_refines src

theorem run_in_zone (c : Color) (r : Fin 9) :
    run Gen.fid_in_promotion_zone [u32 c.idx, i32 ((r.val : Nat) : Int)] =
      some (some (bool8 (inZone c r.val))) :=
  in_promotion_zone_refines c r

theorem truthy_bool8 (b : Bool) : truthy (bool8 b) = .ok b := by cases b <;> rfl

theorem truthy_i32_pos {n : Nat} (h : n ≠ 0) : truthy (.int IntTy.i32 n) = .ok true := by
  simp [truthy, h]

/-- Evaluating `(&p->a[k])` only looks at `locals k` and the memory. -/
theorem evalExpr_field_agree {p : Prog} {n : Nat} {s s' : State} {k w : Nat}
    (hmem : s'.mem = s.mem) (hloc : s'.locals k = s.locals k) :
    evalExpr p n s' (.field (.var k) w) = evalExpr p n s (.field (.var k) w) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => simp [evalExpr, hmem]
    | succ n => simp [evalExpr, hloc, hmem]

/-- A `u8` load of `(&p->a[k])` is unchanged when `locals k` and the memory
    agree. -/
theorem EvE.load_field_agree {s s' : State} {k w v : Nat}
    (hmem : s'.mem = s.mem) (hloc : s'.locals k = s.locals k)
    (h : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var k) w))
      (.int IntTy.u8 v)) :
    EvE Gen.prog s' (.load (.int ⟨8, false⟩) (.field (.var k) w))
      (.int IntTy.u8 v) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun n hn => ?_⟩
  have he : evalExpr Gen.prog n s'
      (.load (.int ⟨8, false⟩) (.field (.var k) w)) =
      evalExpr Gen.prog n s (.load (.int ⟨8, false⟩) (.field (.var k) w)) := by
    cases n with
    | zero => rfl
    | succ n => simp [evalExpr, evalExpr_field_agree hmem hloc, hmem]
  rw [he]
  exact hK n hn

/-! ## States along the `bNormal6` promotion block -/

/-- After `shogi_can_promote(moving_type)`. -/
def bNPF1 (s : State) (cp : Bool) : State :=
  { s with locals := s.locals.upd 18 (bool8 cp) }

/-- After `row_of(move.from)`. -/
def bNPF2 (s : State) (cp : Bool) (rowS : Nat) : State :=
  { bNPF1 s cp with locals := (bNPF1 s cp).locals.upd 19 (i32 (rowS : Int)) }

/-- After `in_promotion_zone(color, row_from)`. -/
def bNPF3 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) : State :=
  { bNPF2 s cp rowS with locals := (bNPF2 s cp rowS).locals.upd 20 (bool8 izf) }

/-- After the `!in_zone` branch sets `promote_ok = 0`. -/
def bNPF4 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) : State :=
  { bNPF3 s cp rowS izf with
    locals := (bNPF3 s cp rowS izf).locals.upd 23 (.int IntTy.i32 0) }

/-- After `promote_ok = 0 || (source-zone flag)`. -/
def bNPF5 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) : State :=
  { bNPF4 s cp rowS izf with
    locals := (bNPF4 s cp rowS izf).locals.upd 24 (.int IntTy.i32 0) }

/-- After `allow_promote = 1 && promote_ok` when the source is in the zone. -/
def bNPF6 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) : State :=
  { bNPF5 s cp rowS izf with
    locals := (bNPF5 s cp rowS izf).locals.upd 25 (.int IntTy.i32 0) }

/-- After `row_of(move.to)`. -/
def bNPT4 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) (rowD : Nat) : State :=
  { bNPF3 s cp rowS izf with
    locals := (bNPF3 s cp rowS izf).locals.upd 21 (i32 (rowD : Int)) }

/-- After `in_promotion_zone(color, row_to)`. -/
def bNPT5 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) (rowD : Nat) (izt : Bool) : State :=
  { bNPT4 s cp rowS izf rowD with
    locals := (bNPT4 s cp rowS izf rowD).locals.upd 22 (bool8 izt) }

/-- After `promote_ok = 1 && !iz_to` (false when `iz_to` holds). -/
def bNPT6 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) (rowD : Nat) (izt : Bool) : State :=
  { bNPT5 s cp rowS izf rowD izt with
    locals := (bNPT5 s cp rowS izf rowD izt).locals.upd 23 (.int IntTy.i32 0) }

/-- After `promote_ok = 0 || promote_ok`. -/
def bNPT7 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) (rowD : Nat) (izt : Bool) : State :=
  { bNPT6 s cp rowS izf rowD izt with
    locals := (bNPT6 s cp rowS izf rowD izt).locals.upd 24 (.int IntTy.i32 0) }

/-- After `allow_promote = 1 && promote_ok` when only the destination is in
    the zone. -/
def bNPT8 (s : State) (cp : Bool) (rowS : Nat) (izf : Bool) (rowD : Nat) (izt : Bool) : State :=
  { bNPT7 s cp rowS izf rowD izt with
    locals := (bNPT7 s cp rowS izf rowD izt).locals.upd 25 (.int IntTy.i32 0) }

/-! ## The two successful promotion paths -/

/-- Promotion is legal because the source rank is in the zone. -/
theorem exec_bNormal6_promote_from {s : State} {q : Piece} {c : Color} {src pr : Nat}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h14 : s.locals 14 = some (u32 q.type.code))
    (hcp : q.type.canPromote = true)
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3))
      (.int IntTy.u8 pr))
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hsrcE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src))
    (hsrc81 : src < 81)
    (hiz : inZone c (src / 9) = true) :
    ExS Gen.prog s bNormal6 Outcome.normal
      (bNPF6 s q.type.canPromote (src / 9) (inZone c (src / 9))) := by
  have hsrc9 : src / 9 < 9 := by omega
  have hcastProm : EvE Gen.prog s (.cast ⟨32, true⟩
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.int IntTy.i32 pr) :=
    EvE.cast hprom (cast_i32_u8 hpr32)
  refine exec_bNormal6 (s1 := bNPF6 s q.type.canPromote (src / 9)
    (inZone c (src / 9))) ?_ ?_
  · refine ExS.ite (bc := true) hcastProm (truthy_i32_pos hpr0) ?_
    simp only [ite_true]
    have hcall18 : ExS Gen.prog s (.call (some 18) 5 [(.var 14)]) Outcome.normal
        (bNPF1 s q.type.canPromote) :=
      callS (fn := Gen.shogi_can_promote) rfl pureS_can_promote
        (by simp [Gen.shogi_can_promote]) (run_can_promote q.type)
        (EvArgs.cons (EvE.var h14) EvArgs.nil)
    refine ExS.seq (s1 := bNPF1 s q.type.canPromote) hcall18 ?_
    have h18 : (bNPF1 s q.type.canPromote).locals 18 = some (bool8 q.type.canPromote) := by
      simp [bNPF1, Locals.upd]
    have hcond18 : EvE Gen.prog (bNPF1 s q.type.canPromote)
        (.un .lnot ⟨32, true⟩ (.var 18)) (boolVal false) :=
      EvE.un (EvE.var h18) (by simp [evalUn, truthy_bool8, hcp])
    have hsrcE1 : EvE Gen.prog (bNPF1 s q.type.canPromote)
        (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) :=
      EvE.load_field_agree (by simp [bNPF1]) (by simp [bNPF1, Locals.upd]) hsrcE
    have hcall19 : ExS Gen.prog (bNPF1 s q.type.canPromote)
        (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) Outcome.normal
        (bNPF2 s q.type.canPromote (src / 9)) :=
      callS (fn := Gen.row_of) rfl pureS_row_of (by simp [Gen.row_of])
        (run_row_of ⟨src, hsrc81⟩)
        (EvArgs.cons hsrcE1 EvArgs.nil)
    have h19 : (bNPF2 s q.type.canPromote (src / 9)).locals 19 =
        some (i32 ((src / 9 : Nat) : Int)) := by
      simp [bNPF2, Locals.upd]
    have h5' : (bNPF2 s q.type.canPromote (src / 9)).locals 5 = some (u32 c.idx) := by
      simp [bNPF2, bNPF1, Locals.upd]; exact h5
    have hcall20 : ExS Gen.prog (bNPF2 s q.type.canPromote (src / 9))
        (.call (some 20) 11 [(.var 5), (.var 19)]) Outcome.normal
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9))) :=
      callS (fn := Gen.in_promotion_zone) rfl pureS_in_zone
        (by simp [Gen.in_promotion_zone])
        (run_in_zone c ⟨src / 9, hsrc9⟩)
        (EvArgs.cons (EvE.var h5') (EvArgs.cons (EvE.var h19) EvArgs.nil))
    have h20 : (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9))).locals 20 =
        some (bool8 (inZone c (src / 9))) := by
      simp [bNPF3, Locals.upd]
    have hcond20 : EvE Gen.prog
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.un .lnot ⟨32, true⟩ (.var 20)) (boolVal false) :=
      EvE.un (EvE.var h20) (by simp [evalUn, truthy_bool8, hiz])
    have hset23 : ExS Gen.prog
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.set 23 (.const (.int ⟨32, true⟩ 0))) Outcome.normal
        (bNPF4 s q.type.canPromote (src / 9) (inZone c (src / 9))) :=
      ExS.set (EvE.const _)
    have h23 : (bNPF4 s q.type.canPromote (src / 9) (inZone c (src / 9))).locals 23 =
        some (.int IntTy.i32 0) := by
      simp [bNPF4, Locals.upd]
    have hlor : EvE Gen.prog
        (bNPF4 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23)) (boolVal false) :=
      EvE.lor_false (EvE.const _) truthy_i32_zero (EvE.var h23) truthy_i32_zero
    have hset24 : ExS Gen.prog
        (bNPF4 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))) Outcome.normal
        (bNPF5 s q.type.canPromote (src / 9) (inZone c (src / 9))) :=
      ExS.set hlor
    have hite2 : ExS Gen.prog
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.ite (.un .lnot ⟨32, true⟩ (.var 20))
          (.seq (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))])
            (.seq (.call (some 22) 11 [(.var 5), (.var 21)])
              (.set 23 (.land (.const (.int ⟨32, true⟩ 1))
                (.un .lnot ⟨32, true⟩ (.var 22))))))
          (.set 23 (.const (.int ⟨32, true⟩ 0)))) Outcome.normal
        (bNPF4 s q.type.canPromote (src / 9) (inZone c (src / 9))) :=
      ExS.ite (bc := false) hcond20 (truthy_boolVal false) hset23
    refine ExS.seq (s1 := bNPF5 s q.type.canPromote (src / 9)
      (inZone c (src / 9))) ?_ ?_
    · exact ExS.ite (bc := false) hcond18 (truthy_boolVal false)
        (ExS.seq hcall19 (ExS.seq hcall20 (ExS.seq hite2 hset24)))
    · have h24 : (bNPF5 s q.type.canPromote (src / 9) (inZone c (src / 9))).locals 24 =
          some (.int IntTy.i32 0) := by
        simp [bNPF5, Locals.upd]
      have hland : EvE Gen.prog
          (bNPF5 s q.type.canPromote (src / 9) (inZone c (src / 9)))
          (.land (.const (.int ⟨32, true⟩ 1)) (.var 24)) (boolVal false) :=
        EvE.land_true (EvE.const _) truthy_i32_one (EvE.var h24) truthy_i32_zero
      exact ExS.set hland
  · have h25 : (bNPF6 s q.type.canPromote (src / 9) (inZone c (src / 9))).locals 25 =
        some (.int IntTy.i32 0) := by
      simp [bNPF6, Locals.upd]
    exact ExS.ite (bc := false) (EvE.var h25) truthy_i32_zero ExS.skip

/-- Promotion is legal because only the destination rank is in the zone. -/
theorem exec_bNormal6_promote_to {s : State} {q : Piece} {c : Color} {src dst pr : Nat}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h14 : s.locals 14 = some (u32 q.type.code))
    (hcp : q.type.canPromote = true)
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3))
      (.int IntTy.u8 pr))
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hsrcE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src))
    (hdstE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst))
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hizf : inZone c (src / 9) = false)
    (hizt : inZone c (dst / 9) = true) :
    ExS Gen.prog s bNormal6 Outcome.normal
      (bNPT8 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
        (inZone c (dst / 9))) := by
  have hsrc9 : src / 9 < 9 := by omega
  have hdst9 : dst / 9 < 9 := by omega
  have hcastProm : EvE Gen.prog s (.cast ⟨32, true⟩
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (.int IntTy.i32 pr) :=
    EvE.cast hprom (cast_i32_u8 hpr32)
  refine exec_bNormal6 (s1 := bNPT8 s q.type.canPromote (src / 9)
    (inZone c (src / 9)) (dst / 9) (inZone c (dst / 9))) ?_ ?_
  · refine ExS.ite (bc := true) hcastProm (truthy_i32_pos hpr0) ?_
    simp only [ite_true]
    have hcall18 : ExS Gen.prog s (.call (some 18) 5 [(.var 14)]) Outcome.normal
        (bNPF1 s q.type.canPromote) :=
      callS (fn := Gen.shogi_can_promote) rfl pureS_can_promote
        (by simp [Gen.shogi_can_promote]) (run_can_promote q.type)
        (EvArgs.cons (EvE.var h14) EvArgs.nil)
    refine ExS.seq (s1 := bNPF1 s q.type.canPromote) hcall18 ?_
    have h18 : (bNPF1 s q.type.canPromote).locals 18 = some (bool8 q.type.canPromote) := by
      simp [bNPF1, Locals.upd]
    have hcond18 : EvE Gen.prog (bNPF1 s q.type.canPromote)
        (.un .lnot ⟨32, true⟩ (.var 18)) (boolVal false) :=
      EvE.un (EvE.var h18) (by simp [evalUn, truthy_bool8, hcp])
    have hsrcE1 : EvE Gen.prog (bNPF1 s q.type.canPromote)
        (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) :=
      EvE.load_field_agree (by simp [bNPF1]) (by simp [bNPF1, Locals.upd]) hsrcE
    have hcall19 : ExS Gen.prog (bNPF1 s q.type.canPromote)
        (.call (some 19) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 0))]) Outcome.normal
        (bNPF2 s q.type.canPromote (src / 9)) :=
      callS (fn := Gen.row_of) rfl pureS_row_of (by simp [Gen.row_of])
        (run_row_of ⟨src, hsrc81⟩)
        (EvArgs.cons hsrcE1 EvArgs.nil)
    have h19 : (bNPF2 s q.type.canPromote (src / 9)).locals 19 =
        some (i32 ((src / 9 : Nat) : Int)) := by
      simp [bNPF2, Locals.upd]
    have h5' : (bNPF2 s q.type.canPromote (src / 9)).locals 5 = some (u32 c.idx) := by
      simp [bNPF2, bNPF1, Locals.upd]; exact h5
    have hcall20 : ExS Gen.prog (bNPF2 s q.type.canPromote (src / 9))
        (.call (some 20) 11 [(.var 5), (.var 19)]) Outcome.normal
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9))) :=
      callS (fn := Gen.in_promotion_zone) rfl pureS_in_zone
        (by simp [Gen.in_promotion_zone])
        (run_in_zone c ⟨src / 9, hsrc9⟩)
        (EvArgs.cons (EvE.var h5') (EvArgs.cons (EvE.var h19) EvArgs.nil))
    have h20 : (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9))).locals 20 =
        some (bool8 (inZone c (src / 9))) := by
      simp [bNPF3, Locals.upd]
    have hcond20 : EvE Gen.prog
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.un .lnot ⟨32, true⟩ (.var 20)) (boolVal true) :=
      EvE.un (EvE.var h20) (by simp [evalUn, truthy_bool8, hizf])
    have hdstE3 : EvE Gen.prog
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
      EvE.load_field_agree (by simp [bNPF3, bNPF2, bNPF1])
        (by simp [bNPF3, bNPF2, bNPF1, Locals.upd]) hdstE
    have h5'' : (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9))).locals 5 =
        some (u32 c.idx) := by
      simp [bNPF3, bNPF2, bNPF1, Locals.upd]; exact h5
    have hcall21 : ExS Gen.prog
        (bNPF3 s q.type.canPromote (src / 9) (inZone c (src / 9)))
        (.call (some 21) 7 [(.load (.int ⟨8, false⟩) (.field (.var 1) 1))]) Outcome.normal
        (bNPT4 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)) :=
      callS (fn := Gen.row_of) rfl pureS_row_of (by simp [Gen.row_of])
        (run_row_of ⟨dst, hdst81⟩)
        (EvArgs.cons hdstE3 EvArgs.nil)
    have h21 : (bNPT4 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)).locals 21 =
        some (i32 ((dst / 9 : Nat) : Int)) := by
      simp [bNPT4, Locals.upd]
    have h5''' : (bNPT4 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)).locals 5 =
        some (u32 c.idx) := by
      simp [bNPT4, bNPF3, bNPF2, bNPF1, Locals.upd]; exact h5
    have hcall22 : ExS Gen.prog
        (bNPT4 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9))
        (.call (some 22) 11 [(.var 5), (.var 21)]) Outcome.normal
        (bNPT5 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))) :=
      callS (fn := Gen.in_promotion_zone) rfl pureS_in_zone
        (by simp [Gen.in_promotion_zone])
        (run_in_zone c ⟨dst / 9, hdst9⟩)
        (EvArgs.cons (EvE.var h5''') (EvArgs.cons (EvE.var h21) EvArgs.nil))
    have hset23 : ExS Gen.prog
        (bNPT5 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9)))
        (.set 23 (.land (.const (.int ⟨32, true⟩ 1)) (.un .lnot ⟨32, true⟩ (.var 22))))
        Outcome.normal
        (bNPT6 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))) := by
      have h22 : (bNPT5 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))).locals 22 = some (bool8 (inZone c (dst / 9))) := by
        simp [bNPT5, Locals.upd]
      have hlnot22 : EvE Gen.prog
          (bNPT5 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
            (inZone c (dst / 9)))
          (.un .lnot ⟨32, true⟩ (.var 22)) (boolVal false) :=
        EvE.un (EvE.var h22) (by simp [evalUn, truthy_bool8, hizt])
      exact ExS.set (EvE.land_true (EvE.const _) truthy_i32_one hlnot22 truthy_i32_zero)
    have hset24 : ExS Gen.prog
        (bNPT6 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9)))
        (.set 24 (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23))) Outcome.normal
        (bNPT7 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))) := by
      have h23 : (bNPT6 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))).locals 23 = some (.int IntTy.i32 0) := by
        simp [bNPT6, Locals.upd]
      have hlor : EvE Gen.prog
          (bNPT6 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
            (inZone c (dst / 9)))
          (.lor (.const (.int ⟨32, true⟩ 0)) (.var 23)) (boolVal false) :=
        EvE.lor_false (EvE.const _) truthy_i32_zero (EvE.var h23) truthy_i32_zero
      exact ExS.set hlor
    have hset25 : ExS Gen.prog
        (bNPT7 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9)))
        (.set 25 (.land (.const (.int ⟨32, true⟩ 1)) (.var 24))) Outcome.normal
        (bNPT8 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))) := by
      have h24 : (bNPT7 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
          (inZone c (dst / 9))).locals 24 = some (.int IntTy.i32 0) := by
        simp [bNPT7, Locals.upd]
      exact ExS.set (EvE.land_true (EvE.const _) truthy_i32_one (EvE.var h24) truthy_i32_zero)
    refine ExS.seq (s1 := bNPT7 s q.type.canPromote (src / 9) (inZone c (src / 9))
      (dst / 9) (inZone c (dst / 9))) ?_ hset25
    exact ExS.ite (bc := false) hcond18 (truthy_boolVal false)
      (ExS.seq hcall19 (ExS.seq hcall20 (ExS.seq
        (ExS.ite (bc := true) hcond20 (truthy_boolVal true)
          (ExS.seq hcall21 (ExS.seq hcall22 hset23))) hset24)))
  · have h25 : (bNPT8 s q.type.canPromote (src / 9) (inZone c (src / 9)) (dst / 9)
        (inZone c (dst / 9))).locals 25 = some (.int IntTy.i32 0) := by
      simp [bNPT8, Locals.upd]
    exact ExS.ite (bc := false) (EvE.var h25) truthy_i32_zero ExS.skip

end Shogi.C.Proofs
