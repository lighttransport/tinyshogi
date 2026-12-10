/-
  R5 fid 41: promotion sub-block, entry helpers and store helpers.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveBodyPromote
import Shogi.C.Proofs.MakeMoveTail
import Shogi.C.Proofs.MakeMoveNormalTail
import Shogi.C.Proofs.MakeMoveNormalExec
import Shogi.C.Proofs.MakeMoveNormalConcrete
import Shogi.C.Proofs.MakeMoveNormalCases
import Shogi.C.Proofs.MakeMoveDropExec
import Shogi.C.Proofs.MakeMoveNull
import Shogi.C.Proofs.MakeMoveDropConcrete
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

def mmT5Promote : Stmt :=
  (.ite (.load (.int ⟨8, false⟩) (.field (.var 1) 3))
    (.seq (.seq (.call (some 36) 2 [(.var 7)]) (.set 35 (.var 36)))
      (.seq (.seq (.call (some 37) 5 [(.var 35)])
        (.ite (.un .lnot ⟨32, true⟩ (.var 37))
          (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
            (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0))))))
          .skip))
        (.seq (.call (some 38) 6 [(.var 35)])
          (.seq (.call (some 39) 0 [(.var 5), (.var 38)]) (.set 7 (.var 39))))))
    .skip)

/-- After `moving_type = shogi_piece_type(moving_piece)`. -/
def mmT5P1 (s : State) (t : PieceType) : State :=
  { s with locals := s.locals.upd 36 (u32 t.code) }

/-- After `type = __t20`. -/
def mmT5P2 (s : State) (t : PieceType) : State :=
  { mmT5P1 s t with locals := (mmT5P1 s t).locals.upd 35 (u32 t.code) }

/-- After `shogi_can_promote(type)`. -/
def mmT5P3 (s : State) (t : PieceType) : State :=
  { mmT5P2 s t with locals := (mmT5P2 s t).locals.upd 37 (bool8 t.canPromote) }

/-- After `promoted_type(type)`. -/
def mmT5P4 (s : State) (t : PieceType) : State :=
  { mmT5P3 s t with locals := (mmT5P3 s t).locals.upd 38 (u32 t.promote.code) }

/-- After `shogi_piece(color, promoted_type(type))`. -/
def mmT5P5 (s : State) (t : PieceType) (c : Color) : State :=
  { mmT5P4 s t with
    locals := (mmT5P4 s t).locals.upd 39 (u8 (Piece.code ⟨c, t.promote⟩)) }

/-- The successful promotion rewrite (`moving_piece` becomes the promoted piece). -/
def mmT5P6 (s : State) (t : PieceType) (c : Color) : State :=
  { mmT5P5 s t c with
    locals := (mmT5P5 s t c).locals.upd 7 (u8 (Piece.code ⟨c, t.promote⟩)) }

/-- `move.promote = 0`: the block is a no-op. -/
theorem exec_mmT5Promote_zero {s : State}
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0)) :
    ExS Gen.prog s mmT5Promote .normal s := by
  refine ExS.ite (bc := false) hprom ?_ ?_
  · change truthy (.int IntTy.u8 0) = .ok false
    rw [truthy_u8]; rfl
  · exact ExS.skip

/-- `move.promote != 0` and the piece can promote: rewrite `moving_piece`. -/
theorem exec_mmT5Promote_some {s : State} {q : Piece} {c : Color} {pr : Nat}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (hcp : q.type.canPromote = true)
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr))
    (hpr0 : pr ≠ 0) :
    ExS Gen.prog s mmT5Promote .normal (mmT5P6 s q.type c) := by
  refine ExS.ite (bc := true) hprom ?_ ?_
  · change truthy (.int IntTy.u8 pr) = .ok true
    rw [truthy_u8]; simp [hpr0]
  · simp only [ite_true]
    have hcall36 : ExS Gen.prog s (.call (some 36) 2 [(.var 7)]) .normal
        (mmT5P1 s q.type) :=
      callS (fn := Gen.shogi_piece_type) rfl pureS_type
        (by simp [Gen.shogi_piece_type]) (run_type q)
        (EvArgs.cons (EvE.var h7) EvArgs.nil)
    have h36 : (mmT5P1 s q.type).locals 36 = some (u32 q.type.code) := by
      simp [mmT5P1, Locals.upd]
    have hset35 : ExS Gen.prog (mmT5P1 s q.type) (.set 35 (.var 36)) .normal
        (mmT5P2 s q.type) := ExS.set (EvE.var h36)
    have h35 : (mmT5P2 s q.type).locals 35 = some (u32 q.type.code) := by
      simp [mmT5P2, Locals.upd]
    have hcall37 : ExS Gen.prog (mmT5P2 s q.type) (.call (some 37) 5 [(.var 35)])
        .normal (mmT5P3 s q.type) :=
      callS (fn := Gen.shogi_can_promote) rfl pureS_can_promote
        (by simp [Gen.shogi_can_promote]) (run_can_promote q.type)
        (EvArgs.cons (EvE.var h35) EvArgs.nil)
    have h37 : (mmT5P3 s q.type).locals 37 = some (bool8 q.type.canPromote) := by
      simp [mmT5P3, Locals.upd]
    have hcond37 : EvE Gen.prog (mmT5P3 s q.type)
        (.un .lnot ⟨32, true⟩ (.var 37)) (boolVal false) :=
      EvE.un (EvE.var h37) (by simp [evalUn, truthy_bool8, hcp])
    have hite37 : ExS Gen.prog (mmT5P3 s q.type)
        (.ite (.un .lnot ⟨32, true⟩ (.var 37))
          (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
            (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0))))))
          .skip) .normal (mmT5P3 s q.type) :=
      ExS.ite (bc := false) hcond37 (truthy_boolVal false) ExS.skip
    have h35' : (mmT5P3 s q.type).locals 35 = some (u32 q.type.code) := by
      simp [mmT5P3, mmT5P2, mmT5P1, Locals.upd]
    have hcall38 : ExS Gen.prog (mmT5P3 s q.type) (.call (some 38) 6 [(.var 35)])
        .normal (mmT5P4 s q.type) :=
      callS (fn := Gen.promoted_type) rfl pureS_promote
        (by simp [Gen.promoted_type]) (run_promote q.type)
        (EvArgs.cons (EvE.var h35') EvArgs.nil)
    have h5' : (mmT5P4 s q.type).locals 5 = some (u32 c.idx) := by
      simp [mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd]; exact h5
    have h38 : (mmT5P4 s q.type).locals 38 = some (u32 q.type.promote.code) := by
      simp [mmT5P4, Locals.upd]
    have hcall39 : ExS Gen.prog (mmT5P4 s q.type)
        (.call (some 39) 0 [(.var 5), (.var 38)]) .normal (mmT5P5 s q.type c) :=
      callS (fn := Gen.shogi_piece) rfl pureS_piece
        (by simp [Gen.shogi_piece]) (run_piece c q.type.promote)
        (EvArgs.cons (EvE.var h5') (EvArgs.cons (EvE.var h38) EvArgs.nil))
    have h39 : (mmT5P5 s q.type c).locals 39 =
        some (u8 (Piece.code ⟨c, q.type.promote⟩)) := by
      simp [mmT5P5, Locals.upd]
    have hset7 : ExS Gen.prog (mmT5P5 s q.type c) (.set 7 (.var 39)) .normal
        (mmT5P6 s q.type c) := ExS.set (EvE.var h39)
    exact ExS.seq (ExS.seq hcall36 hset35)
      (ExS.seq (ExS.seq hcall37 hite37)
        (ExS.seq hcall38 (ExS.seq hcall39 hset7)))

/-- `move.promote != 0` but the piece cannot promote: the block returns false. -/
theorem exec_mmT5Promote_reject {s : State} {q : Piece} {pr : Nat}
    (h7 : s.locals 7 = some (u8 q.code))
    (hcp : q.type.canPromote = false)
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr))
    (hpr0 : pr ≠ 0) :
    ExS Gen.prog s mmT5Promote (.ret (some false8)) (mmT5P3 s q.type) := by
  refine ExS.ite (bc := true) hprom ?_ ?_
  · change truthy (.int IntTy.u8 pr) = .ok true
    rw [truthy_u8]; simp [hpr0]
  · simp only [ite_true]
    have hcall36 : ExS Gen.prog s (.call (some 36) 2 [(.var 7)]) .normal
        (mmT5P1 s q.type) :=
      callS (fn := Gen.shogi_piece_type) rfl pureS_type
        (by simp [Gen.shogi_piece_type]) (run_type q)
        (EvArgs.cons (EvE.var h7) EvArgs.nil)
    have h36 : (mmT5P1 s q.type).locals 36 = some (u32 q.type.code) := by
      simp [mmT5P1, Locals.upd]
    have hset35 : ExS Gen.prog (mmT5P1 s q.type) (.set 35 (.var 36)) .normal
        (mmT5P2 s q.type) := ExS.set (EvE.var h36)
    have h35 : (mmT5P2 s q.type).locals 35 = some (u32 q.type.code) := by
      simp [mmT5P2, Locals.upd]
    have hcall37 : ExS Gen.prog (mmT5P2 s q.type) (.call (some 37) 5 [(.var 35)])
        .normal (mmT5P3 s q.type) :=
      callS (fn := Gen.shogi_can_promote) rfl pureS_can_promote
        (by simp [Gen.shogi_can_promote]) (run_can_promote q.type)
        (EvArgs.cons (EvE.var h35) EvArgs.nil)
    have h37 : (mmT5P3 s q.type).locals 37 = some (bool8 q.type.canPromote) := by
      simp [mmT5P3, Locals.upd]
    have hcond37 : EvE Gen.prog (mmT5P3 s q.type)
        (.un .lnot ⟨32, true⟩ (.var 37)) (boolVal true) :=
      EvE.un (EvE.var h37) (by simp [evalUn, truthy_bool8, hcp])
    have hret : ExS Gen.prog (mmT5P3 s q.type)
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0))))))
        (.ret (some false8)) (mmT5P3 s q.type) := by
      apply ExS.ret
      apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, u8, false8,
        boolVal, Res.bind, IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
    refine ExS.seq (ExS.seq hcall36 hset35) (ExS.seq_ret (ExS.seq hcall37 ?_))
    refine ExS.ite (bc := true) hcond37 (truthy_boolVal true) ?_
    simp only [ite_true]
    exact hret

/-! ## Generic byte stores with an explicit resulting state -/

/-- Store one byte at `off + o` through an arbitrary unsigned index expression. -/
theorem mm_store_u8_index_expr {s : State} {posBlock off o v : Nat} {B : Block}
    {ie ev : Expr} {t : IntTy}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hie : EvE Gen.prog s ie (.int t o)) (ht : t.signed = false)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : off + o < B.length) (hv : EvE Gen.prog s ev (u8 v)) :
    ExS Gen.prog s (.store (.int ⟨8, false⟩) (.index (.field (.var 0) off) ie 1) ev)
        .normal { s with mem := s.mem.write posBlock (off + o) (encodeLE (IntTy.u8).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock (off + o) (encodeLE (IntTy.u8).bytes v) }).mem posBlock =
        some (B.take (off + o) ++ [UInt8.ofNat v] ++ B.drop (off + o + 1)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      have : off ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hpidx : EvE Gen.prog s (.index (.field (.var 0) off) ie 1) (.ptr posBlock (off + o)) := by
    refine EvE.index (pb := .ptr posBlock off) hp0 hie ?_
    have hle : off + o ≤ B.length := by omega
    simp [ptrAddN, hpos, hle, Nat.mul_one, ht]
  let s' : State := { s with mem := (s.mem.write posBlock (off + o) (encodeLE (IntTy.u8).bytes v)) }
  have hbs : (encodeLE (IntTy.u8).bytes v).length = 1 := by simp [encodeLE, IntTy.bytes, IntTy.u8]
  constructor
  · exact ExS.store hpidx hv hro (by
      change writeBytes s.mem posBlock (off + o) (encodeLE (IntTy.u8).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u8, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take (off + o) ++ encodeLE 1 v ++ B.drop (off + o + 1) by
      simpa [s', hbs, IntTy.u8, IntTy.bytes, encodeLE] using
        write_some2 posBlock (off + o) (encodeLE (IntTy.u8).bytes v) hpos]
    congr 1
    have hv' : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
      rw [← UInt8.toNat_inj]
      simp
    simpa [encodeLE] using hv'

/-- Store a `u32` word at a fixed field offset. -/
theorem mm_store_u32_field {s : State} {posBlock off v : Nat} {B : Block} {ev : Expr}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : off + 4 ≤ B.length)
    (hv : EvE Gen.prog s ev (u32 v)) :
    ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 0) off) ev) .normal
        { s with mem := s.mem.write posBlock off (encodeLE (IntTy.u32).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock off (encodeLE (IntTy.u32).bytes v) }).mem posBlock =
        some (B.take off ++ encodeLE 4 v ++ B.drop (off + 4)) := by
  have hp : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      have : off ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  let s' : State := { s with mem := s.mem.write posBlock off (encodeLE (IntTy.u32).bytes v) }
  have hbs : (encodeLE (IntTy.u32).bytes v).length = 4 := by simp [encodeLE, IntTy.bytes, IntTy.u32]
  constructor
  · exact ExS.store hp hv hro (by
      change writeBytes s.mem posBlock off (encodeLE (IntTy.u32).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.bytes, IntTy.u32])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take off ++ encodeLE 4 v ++ B.drop (off + 4) by
      simpa [s', hbs, IntTy.u32, IntTy.bytes, encodeLE] using
        write_some2 posBlock off (encodeLE (IntTy.u32).bytes v) hpos]

/-- Store a `u64` word at a fixed field offset. -/
theorem mm_store_u64_field {s : State} {posBlock off v : Nat} {B : Block} {ev : Expr}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : off + 8 ≤ B.length)
    (hv : EvE Gen.prog s ev (.int IntTy.u64 v)) :
    ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 0) off) ev) .normal
        { s with mem := s.mem.write posBlock off (encodeLE (IntTy.u64).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock off (encodeLE (IntTy.u64).bytes v) }).mem posBlock =
        some (B.take off ++ encodeLE 8 v ++ B.drop (off + 8)) := by
  have hp : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      have : off ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  let s' : State := { s with mem := s.mem.write posBlock off (encodeLE (IntTy.u64).bytes v) }
  have hbs : (encodeLE (IntTy.u64).bytes v).length = 8 := by simp [encodeLE, IntTy.bytes, IntTy.u64]
  constructor
  · exact ExS.store hp hv hro (by
      change writeBytes s.mem posBlock off (encodeLE (IntTy.u64).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.bytes, IntTy.u64])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take off ++ encodeLE 8 v ++ B.drop (off + 8) by
      simpa [s', hbs, IntTy.u64, IntTy.bytes, encodeLE] using
        write_some2 posBlock off (encodeLE (IntTy.u64).bytes v) hpos]

/-! ## The statements of the `mmTail5` steps -/


end Shogi.C.Proofs
