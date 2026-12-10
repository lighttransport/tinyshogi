/-
  R5 fid 41: the first sub-block of `mmTail5`, the post-move `if (move.promote)`
  that rewrites `moving_piece` to its promoted form.  Split from the rest of
  `mmTail5` so the success, skip, and reject cases can be proved separately.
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

/-- `if (move.promote) { ... rewrite moving_piece ... }`. -/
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

/-- `next_hash ^^^= K.board[move.to][moving_piece]`. -/
def mmT5HashVal : Expr :=
  (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
    (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
      (.index (.index (.const (.ptr 8197 0))
        (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))))

def mmT5Hash : Stmt := (.set 8 mmT5HashVal)

def mmT5Board : Stmt :=
  (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 0)
    (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1) (.var 7))

def mmT5Type : Stmt := (.call (some 40) 2 [(.var 7)])

def mmT5KingCond : Expr :=
  (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 40))
    (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 8))))

def mmT5KingStore : Stmt :=
  (.ite mmT5KingCond
    (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 112) (.var 5) 1)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
    .skip)

def mmT5Side : Stmt :=
  (.store (.int ⟨32, false⟩) (.field (.var 0) 96)
    (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))))

def mmT5MoveNum : Stmt :=
  (.store (.int ⟨32, false⟩) (.field (.var 0) 100)
    (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100)))
      (.const (.int ⟨32, false⟩ 1)))))

def mmT5HashStore : Stmt :=
  (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 8))

/-! ## Value and execution lemmas for the steps -/

/-- The `mmTail5` board-key hash update. -/
theorem mmT5HashVal_concrete {s : State} {dst pc nh0 : Nat} {K : Keys} {B : Block}
    (hZ : ZobristIn s.mem K) (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst))
    (h7 : s.locals 7 = some (u8 pc))
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hdst81 : dst < 81) (hpc : pc < 32) (h64 : nh0 < 2 ^ 64) :
    EvE Gen.prog s mmT5HashVal
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) := by
  unfold mmT5HashVal
  have hbl : K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩ < 2 ^ 64 := hZ.1 _ _
  have hload : EvE Gen.prog s
      (.load (.int ⟨64, false⟩)
        (.index (.index (.const (.ptr 8197 0))
          (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8))
      (.int IntTy.u64 (K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) :=
    EvE.load (ev_boardkey_ptr2_gen (j := 7) hB hBl hdst h7 hdst81 hpc)
      (hZ.loadBoard ⟨dst, hdst81⟩ ⟨pc, hpc⟩)
  have hcastKey : EvE Gen.prog s
      (.cast ⟨64, false⟩
        (.load (.int ⟨64, false⟩)
          (.index (.index (.const (.ptr 8197 0))
            (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8)))
      (.int IntTy.u64 (K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) :=
    EvE.cast hload (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hbl])
  have hcast8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 8)) (.int IntTy.u64 nh0) :=
    EvE.cast (EvE.var h8) (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt h64])
  have hinner : EvE Gen.prog s
      (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
        (.cast ⟨64, false⟩
          (.load (.int ⟨64, false⟩)
            (.index (.index (.const (.ptr 8197 0))
              (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 256) (.var 7) 8))))
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) := by
    apply EvE.bin hcast8 hcastKey
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  exact EvE.cast hinner (by
    simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h64 hbl)])

theorem exec_mmT5Hash {s : State} {dst pc nh0 : Nat} {K : Keys} {B : Block}
    (hZ : ZobristIn s.mem K) (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst))
    (h7 : s.locals 7 = some (u8 pc))
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hdst81 : dst < 81) (hpc : pc < 32) (h64 : nh0 < 2 ^ 64) :
    ExS Gen.prog s mmT5Hash .normal
      { s with locals := s.locals.upd 8 (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨pc, hpc⟩)) } := by
  unfold mmT5Hash
  exact ExS.set (mmT5HashVal_concrete hZ hB hBl hdst h7 h8 hdst81 hpc h64)

theorem exec_mmT5Board {s : State} {posBlock dst v : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h7 : s.locals 7 = some (u8 v))
    (hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hfit : dst < B.length) :
    ExS Gen.prog s mmT5Board .normal
        { s with mem := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes v) }).mem posBlock =
        some (B.take dst ++ [UInt8.ofNat v] ++ B.drop (dst + 1)) := by
  have h := mm_store_u8_index_expr (s := s) (posBlock := posBlock) (off := 0) (o := dst)
    (v := v) (B := B) (ie := (.load (.int ⟨8, false⟩) (.field (.var 1) 1))) (ev := (.var 7))
    hl0 hdst rfl hro hpos (by omega) (EvE.var h7)
  simpa [mmT5Board] using h

theorem exec_mmT5Type {s : State} {q : Piece}
    (h7 : s.locals 7 = some (u8 q.code)) :
    ExS Gen.prog s mmT5Type .normal { s with locals := s.locals.upd 40 (u32 q.type.code) } :=
  callS (fn := Gen.shogi_piece_type) rfl pureS_type
    (by simp [Gen.shogi_piece_type]) (run_type q)
    (EvArgs.cons (EvE.var h7) EvArgs.nil)

/-- The king-position store when the moving piece is a king. -/
theorem exec_mmT5KingStore_store {s : State} {posBlock cidx dst : Nat} {B : Block}
    (h40 : s.locals 40 = some (u32 8))
    (h5 : s.locals 5 = some (u32 cidx))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hfit : 112 + cidx < B.length) :
    ExS Gen.prog s mmT5KingStore .normal
        { s with mem := s.mem.write posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst) } ∧
      ({ s with mem := s.mem.write posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst) }).mem posBlock =
        some (B.take (112 + cidx) ++ [UInt8.ofNat dst] ++ B.drop (112 + cidx + 1)) := by
  have hcond : EvE Gen.prog s mmT5KingCond (boolVal true) := by
    unfold mmT5KingCond
    simpa using ev_eq8u (s := s) (j := 40) (v := 8) (by simpa using h40) (by omega)
  have hstore := mm_store_u8_index_expr (s := s) (posBlock := posBlock) (off := 112)
    (o := cidx) (v := dst) (B := B) (ie := (.var 5))
    (ev := (.load (.int ⟨8, false⟩) (.field (.var 1) 1)))
    hl0 (EvE.var h5) rfl hro hpos hfit hdst
  refine ⟨?_, hstore.2⟩
  unfold mmT5KingStore
  exact ExS.ite (bc := true) hcond (truthy_boolVal true) hstore.1

/-- The king-position block is skipped when the moving piece is not a king. -/
theorem exec_mmT5KingStore_skip {s : State} {tc : Nat}
    (h40 : s.locals 40 = some (u32 tc)) (hlt : tc < 2 ^ 32) (htc : tc ≠ 8) :
    ExS Gen.prog s mmT5KingStore .normal s := by
  have hcond : EvE Gen.prog s mmT5KingCond (boolVal false) := by
    unfold mmT5KingCond
    simpa [htc] using ev_eq8u (s := s) (j := 40) (v := tc) h40 hlt
  unfold mmT5KingStore
  exact ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip

/-- The side-to-move store. -/
theorem exec_mmT5Side {s : State} {posBlock side : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 100 ≤ B.length)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side)) :
    ExS Gen.prog s mmT5Side .normal
        { s with mem := s.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) } ∧
      ({ s with mem := s.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) }).mem posBlock =
        some (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100) := by
  have hconst : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (u32 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, u32, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus,
      IntTy.toInt, show ¬ (2147483648 ≤ 1) by omega,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32)]
  have hloadcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (u32 side) := EvE.cast hload (by simp [evalCast, u32, IntTy.u32, IntTy.modulus,
        Nat.mod_eq_of_lt hside])
  have hxor : EvE Gen.prog s (.bin .bxor (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (u32 (side ^^^ 1)) := by
    apply EvE.bin hloadcast hconst
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal, hside, hside']
  have hev : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (u32 (side ^^^ 1)) :=
    EvE.cast hxor (by simp [evalCast, u32, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt hside'])
  simpa [mmT5Side, Nat.add_comm] using
    mm_store_u32_field (s := s) (posBlock := posBlock) (off := 96) (v := side ^^^ 1)
      (B := B) (ev := _) hl0 hro hpos (by omega) hev

/-- The move-number increment store. -/
theorem exec_mmT5MoveNum {s : State} {posBlock mn : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 104 ≤ B.length)
    (hmn : mn + 1 < 2 ^ 32)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    ExS Gen.prog s mmT5MoveNum .normal
        { s with mem := s.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) } ∧
      ({ s with mem := s.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) }).mem posBlock =
        some (B.take 100 ++ encodeLE 4 (mn + 1) ++ B.drop 104) := by
  have hmn0 : mn < 2 ^ 32 := by omega
  have hloadcast : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100))) (u32 mn) :=
    EvE.cast hload (by simp [evalCast, u32, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt hmn0])
  have hc1 : EvE Gen.prog s (.const (.int ⟨32, false⟩ 1)) (u32 1) := EvE.const _
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100)))
        (.const (.int ⟨32, false⟩ 1))) (u32 (mn + 1)) := by
    apply EvE.bin hloadcast hc1
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.u32, boolVal,
      IntTy.modulus, Nat.mod_eq_of_lt hmn]
  have hev : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 100)))
        (.const (.int ⟨32, false⟩ 1)))) (u32 (mn + 1)) :=
    EvE.cast hadd (by simp [evalCast, u32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hmn])
  simpa [mmT5MoveNum, Nat.add_comm] using
    mm_store_u32_field (s := s) (posBlock := posBlock) (off := 100) (v := mn + 1)
      (B := B) (ev := _) hl0 hro hpos (by omega) hev

/-- The hash field store. -/
theorem exec_mmT5HashStore {s : State} {posBlock nh : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 112 ≤ B.length)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh)) :
    ExS Gen.prog s mmT5HashStore .normal
        { s with mem := s.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes nh) } ∧
      ({ s with mem := s.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes nh) }).mem posBlock =
        some (B.take 104 ++ encodeLE 8 nh ++ B.drop 112) := by
  simpa [mmT5HashStore, Nat.add_comm] using
    mm_store_u64_field (s := s) (posBlock := posBlock) (off := 104) (v := nh)
      (B := B) (ev := (.var 8)) hl0 hro hpos (by omega) (EvE.var h8)

/-! ## Decomposition of `mmTail5` -/

def mmT5HistLen : Stmt :=
  (.seq (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)))
    (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080)
        (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1)))))
      (.set 41 (.var 42))))

def mmT5HistCheck : Stmt :=
  (.seq (.ite (.cast ⟨32, true⟩ (.var 2))
      (.seq (.call (some 43) 21 [(.var 0),
          (.load (.int ⟨32, false⟩) (.field (.var 0) 96))])
        (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43)))))
      (.set 44 (.const (.int ⟨32, true⟩ 0))))
    (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.var 41) 1)
      (.cast ⟨8, false⟩ (.cond (.var 44) (.const (.int ⟨32, true⟩ 1))
        (.const (.int ⟨32, true⟩ 0))))))

def mmT5HistBlock : Stmt :=
  (.seq mmT5HistLen
    (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8)
        (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
      (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1)
          (.cast ⟨8, false⟩ (.var 5)))
        mmT5HistCheck)))

def mmT5HistCond : Expr :=
  (.land (.cast ⟨32, true⟩ (.var 3))
    (.bin .lt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))))

def mmT5HistIte : Stmt := (.ite mmT5HistCond mmT5HistBlock .skip)

def mmT5Ret : Stmt :=
  (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
    (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))

def mmT5Rest : Stmt :=
  (.seq mmT5Hash (.seq mmT5Board (.seq (.seq mmT5Type mmT5KingStore)
    (.seq mmT5Side (.seq mmT5MoveNum (.seq mmT5HashStore
      (.seq mmT5HistIte mmT5Ret)))))))

theorem mmTail5_decomp : mmTail5 = .seq mmT5Promote mmT5Rest := rfl

/-! ## History-tail stores (index in local 41 as `u64`) -/

/-- Store one byte at `off + idx * elem` using the `u64` index in local 41. -/
theorem mm_store_u8_index_u64 {s : State} {posBlock off idx elem v : Nat} {B : Block}
    {ev : Expr}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : off + idx * elem + 1 ≤ B.length) (hv : EvE Gen.prog s ev (u8 v)) :
    ExS Gen.prog s (.store (.int ⟨8, false⟩) (.index (.field (.var 0) off) (.var 41) elem) ev)
        .normal { s with mem := s.mem.write posBlock (off + idx * elem) (encodeLE (IntTy.u8).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock (off + idx * elem) (encodeLE (IntTy.u8).bytes v) }).mem posBlock =
        some (B.take (off + idx * elem) ++ [UInt8.ofNat v] ++ B.drop (off + idx * elem + 1)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      have : off ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hpidx : EvE Gen.prog s (.index (.field (.var 0) off) (.var 41) elem)
      (.ptr posBlock (off + idx * elem)) := by
    refine EvE.index (pb := .ptr posBlock off) hp0 (EvE.var h41) ?_
    have hle : off + idx * elem ≤ B.length := by omega
    simp [ptrAddN, hpos, hle, IntTy.u64]
  let s' : State := { s with mem := (s.mem.write posBlock (off + idx * elem) (encodeLE (IntTy.u8).bytes v)) }
  have hbs : (encodeLE (IntTy.u8).bytes v).length = 1 := by simp [encodeLE, IntTy.bytes, IntTy.u8]
  constructor
  · exact ExS.store hpidx hv hro (by
      change writeBytes s.mem posBlock (off + idx * elem) (encodeLE (IntTy.u8).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u8, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take (off + idx * elem) ++ encodeLE 1 v ++
        B.drop (off + idx * elem + 1) by
      simpa [s', hbs, IntTy.u8, IntTy.bytes, encodeLE] using
        write_some2 posBlock (off + idx * elem) (encodeLE (IntTy.u8).bytes v) hpos]
    congr 1
    have hv' : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
      rw [← UInt8.toNat_inj]
      simp
    simpa [encodeLE] using hv'

/-- Store a `u64` word at `off + idx * elem` using the `u64` index in local 41. -/
theorem mm_store_u64_index_u64 {s : State} {posBlock off idx elem v : Nat} {B : Block}
    {ev : Expr}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : off + idx * elem + 8 ≤ B.length) (hv : EvE Gen.prog s ev (.int IntTy.u64 v)) :
    ExS Gen.prog s (.store (.int ⟨64, false⟩) (.index (.field (.var 0) off) (.var 41) elem) ev)
        .normal { s with mem := s.mem.write posBlock (off + idx * elem) (encodeLE (IntTy.u64).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock (off + idx * elem) (encodeLE (IntTy.u64).bytes v) }).mem posBlock =
        some (B.take (off + idx * elem) ++ encodeLE 8 v ++ B.drop (off + idx * elem + 8)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      have : off ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hpidx : EvE Gen.prog s (.index (.field (.var 0) off) (.var 41) elem)
      (.ptr posBlock (off + idx * elem)) := by
    refine EvE.index (pb := .ptr posBlock off) hp0 (EvE.var h41) ?_
    have hle : off + idx * elem ≤ B.length := by omega
    simp [ptrAddN, hpos, hle, IntTy.u64]
  let s' : State := { s with mem := (s.mem.write posBlock (off + idx * elem) (encodeLE (IntTy.u64).bytes v)) }
  have hbs : (encodeLE (IntTy.u64).bytes v).length = 8 := by simp [encodeLE, IntTy.bytes, IntTy.u64]
  constructor
  · exact ExS.store hpidx hv hro (by
      change writeBytes s.mem posBlock (off + idx * elem) (encodeLE (IntTy.u64).bytes v) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      rw [if_pos (by omega)]
      simp [s', Mem.write, hpos, IntTy.u64, IntTy.bytes])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take (off + idx * elem) ++ encodeLE 8 v ++
        B.drop (off + idx * elem + 8) by
      simpa [s', hbs, IntTy.u64, IntTy.bytes, encodeLE] using
        write_some2 posBlock (off + idx * elem) (encodeLE (IntTy.u64).bytes v) hpos]

/-- The state after the history-length increment. -/
def mmT5HistLenState (s : State) (posBlock hl : Nat) : State :=
  { locals := (s.locals.upd 42 (.int IntTy.u64 hl)).upd 41 (.int IntTy.u64 hl),
    mem := s.mem.write posBlock 41080 (encodeLE (IntTy.u64).bytes (hl + 1)),
    ro := s.ro }

/-- `history_length` read, increment and the `index` local update. -/
theorem exec_mmT5HistLen {s : State} {posBlock hl : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfit : 41088 ≤ B.length)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) :
    ExS Gen.prog s mmT5HistLen .normal (mmT5HistLenState s posBlock hl) ∧
      (mmT5HistLenState s posBlock hl).mem posBlock =
        some (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088) := by
  let s42 : State := { s with locals := s.locals.upd 42 (.int IntTy.u64 hl) }
  have hset42 : ExS Gen.prog s (.set 42 (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)))
      .normal s42 := ExS.set hload
  have hl42 : s42.locals 42 = some (.int IntTy.u64 hl) := by simp [s42, Locals.upd]
  have hload42 : EvE Gen.prog s42 (.cast ⟨64, false⟩ (.var 42)) (.int IntTy.u64 hl) :=
    EvE.cast (EvE.var hl42) (by simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : hl < 2 ^ 64)])
  have hc1 : EvE Gen.prog s42 (.const (.int ⟨64, false⟩ 1)) (.int IntTy.u64 1) := EvE.const _
  have hin : EvE Gen.prog s42 (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1)))
      (.int IntTy.u64 (hl + 1)) := by
    apply EvE.bin hload42 hc1
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, boolVal, IntTy.modulus,
      Nat.mod_eq_of_lt hhl]
  have hadd : EvE Gen.prog s42 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 42)) (.const (.int ⟨64, false⟩ 1)))) (.int IntTy.u64 (hl + 1)) :=
    EvE.cast hin (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hhl])
  have hstore := mm_store_u64_field (s := s42) (posBlock := posBlock) (off := 41080)
    (v := hl + 1) (B := B) (ev := _)
    (by simpa [s42, Locals.upd] using hl0) (by simpa [s42] using hro)
    (by simpa [s42] using hpos) (by omega) hadd
  let s42' : State := { s42 with mem := s42.mem.write posBlock 41080 (encodeLE (IntTy.u64).bytes (hl + 1)) }
  have hl42' : s42'.locals 42 = some (.int IntTy.u64 hl) := by simp [s42', s42, Locals.upd]
  have hset41 : ExS Gen.prog s42' (.set 41 (.var 42)) .normal
      { s42' with locals := s42'.locals.upd 41 (.int IntTy.u64 hl) } :=
    ExS.set (EvE.var hl42')
  refine ⟨?_, ?_⟩
  · have h := ExS.seq hset42 (ExS.seq hstore.1 hset41)
    simpa [mmT5HistLen, mmT5HistLenState, s42, s42'] using h
  · simpa [mmT5HistLenState, s42, s42'] using hstore.2

/-- The history hash entry store (`history[index] = position->hash`). -/
theorem exec_mmT5HistHash {s : State} {posBlock idx : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : 120 + idx * 8 + 8 ≤ B.length)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hlenhash : hashBytes.length = 8) :
    ExS Gen.prog s (.store (.int ⟨64, false⟩)
        (.index (.field (.var 0) 120) (.var 41) 8)
        (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) .normal
        { s with mem := s.mem.write posBlock (120 + idx * 8) hashBytes } ∧
      ({ s with mem := s.mem.write posBlock (120 + idx * 8) hashBytes }).mem posBlock =
        some (B.take (120 + idx * 8) ++ hashBytes ++ B.drop (120 + idx * 8 + 8)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 120) (.ptr posBlock 120) := by
    exact EvE.field (EvE.var hl0) (by
      have : 120 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hpidx : EvE Gen.prog s (.index (.field (.var 0) 120) (.var 41) 8)
      (.ptr posBlock (120 + idx * 8)) := by
    refine EvE.index (pb := .ptr posBlock 120) hp0 (EvE.var h41) ?_
    have hle : 120 + idx * 8 ≤ B.length := by omega
    simp [ptrAddN, hpos, hle, IntTy.u64]
  have hnth : 120 ≤ B.length := by omega
  have hpH : EvE Gen.prog s (.field (.var 0) 104) (.ptr posBlock 104) := by
    exact EvE.field (EvE.var hl0) (by
      have : 104 ≤ B.length := by omega
      simpa [ptrAddN, posPtr', hpos] using this)
  have hloadHash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 (decodeLE hashBytes)) := by
    apply EvE.load hpH
    simp [load, Ty.size, IntTy.bytes, IntTy.u64, hhash]
  let s' : State := { s with mem := s.mem.write posBlock (120 + idx * 8) hashBytes }
  have henc : encodeLE 8 (decodeLE hashBytes) = hashBytes := by
    rw [← hlenhash]
    exact encodeLE_decodeLE hashBytes
  constructor
  · exact ExS.store hpidx hloadHash hro (by
      change writeBytes s.mem posBlock (120 + idx * 8)
        (encodeLE (IntTy.u64).bytes (decodeLE hashBytes)) = .ok s'.mem
      unfold writeBytes
      rw [hpos]
      simp only
      have hlen8 : (encodeLE (IntTy.u64).bytes (decodeLE hashBytes)).length = 8 := by
        simp [encodeLE, IntTy.bytes, IntTy.u64]
      rw [if_pos (by rw [hlen8]; omega)]
      simp [s', Mem.write, hpos, IntTy.u64, IntTy.bytes, henc])
  · change s'.mem posBlock = _
    rw [show s'.mem posBlock = B.take (120 + idx * 8) ++ hashBytes ++
        B.drop (120 + idx * 8 + 8) by
      simpa [s', hlenhash] using
        write_some2 posBlock (120 + idx * 8) hashBytes hpos]

/-- `history_mover[index] = (uint8_t)color`. -/
theorem exec_mmT5HistMover {s : State} {posBlock idx v : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : 32888 + idx < B.length)
    (hv : EvE Gen.prog s (.cast ⟨8, false⟩ (.var 5)) (u8 v)) :
    ExS Gen.prog s (.store (.int ⟨8, false⟩)
        (.index (.field (.var 0) 32888) (.var 41) 1)
        (.cast ⟨8, false⟩ (.var 5))) .normal
        { s with mem := s.mem.write posBlock (32888 + idx) (encodeLE (IntTy.u8).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock (32888 + idx) (encodeLE (IntTy.u8).bytes v) }).mem posBlock =
        some (B.take (32888 + idx) ++ [UInt8.ofNat v] ++ B.drop (32888 + idx + 1)) := by
  have h := mm_store_u8_index_u64 (s := s) (posBlock := posBlock) (off := 32888)
    (idx := idx) (elem := 1) (v := v) (B := B) (ev := _) hl0 h41 hro hpos
    (by
      have hh : 32888 + idx * 1 < B.length := by simpa using hfit
      omega) hv
  simpa [Nat.mul_one] using h

/-- `history_check[index] = (uint8_t)check`. -/
theorem exec_mmT5HistCheck {s : State} {posBlock idx v : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : 36984 + idx < B.length)
    (hv : EvE Gen.prog s (.cast ⟨8, false⟩ (.cond (.var 44)
      (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (u8 v)) :
    ExS Gen.prog s (.store (.int ⟨8, false⟩)
        (.index (.field (.var 0) 36984) (.var 41) 1)
        (.cast ⟨8, false⟩ (.cond (.var 44)
          (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))) .normal
        { s with mem := s.mem.write posBlock (36984 + idx) (encodeLE (IntTy.u8).bytes v) } ∧
      ({ s with mem := s.mem.write posBlock (36984 + idx) (encodeLE (IntTy.u8).bytes v) }).mem posBlock =
        some (B.take (36984 + idx) ++ [UInt8.ofNat v] ++ B.drop (36984 + idx + 1)) := by
  have h := mm_store_u8_index_u64 (s := s) (posBlock := posBlock) (off := 36984)
    (idx := idx) (elem := 1) (v := v) (B := B) (ev := _) hl0 h41 hro hpos
    (by
      have hh : 36984 + idx * 1 < B.length := by simpa using hfit
      omega) hv
  simpa [Nat.mul_one] using h

/-- `EvE` transport for a field load across states with the same memory and the
    same base local. -/
theorem EvE_load_field_congr {s s' : State} {k w : Nat} {ty : Ty} {v : Val}
    (hmem : s'.mem = s.mem) (hloc : s'.locals k = s.locals k)
    (h : EvE Gen.prog s (.load ty (.field (.var k) w)) v) :
    EvE Gen.prog s' (.load ty (.field (.var k) w)) v := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K + 1, fun n hn => ?_⟩
  have hn' : K ≤ n := by omega
  have hKn := hK n hn'
  cases n with
  | zero => omega
  | succ m =>
      simp only [evalExpr] at hKn ⊢
      rw [evalExpr_field_agree hmem hloc, hmem]
      exact hKn

/-- The trailing `return true`. -/
theorem exec_mmT5Ret {s : State} :
    ExS Gen.prog s mmT5Ret (.ret (some true8)) s := by
  unfold mmT5Ret
  apply ExS.ret
  apply EvE_of_eval (n := 4)
  simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, isPtr, intOf, true8,
    IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, boolVal, Res.bind]

/-- With `append_history = 0` the history block is skipped. -/
theorem exec_mmT5HistSkip {s : State}
    (h3 : s.locals 3 = some (u32 0)) :
    ExS Gen.prog s mmT5HistIte .normal s := by
  have hleft : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 3)) (.int IntTy.i32 0) := by
    apply EvE.cast (EvE.var h3)
    simp [evalCast, u32, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hcond : EvE Gen.prog s mmT5HistCond (boolVal false) :=
    EvE.land_false (b := _) hleft truthy_i32_zero
  unfold mmT5HistIte
  exact ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip

/-- The `history_check` byte when the check call is disabled (`local 2 = 0`). -/
theorem exec_mmT5HistCheckIte_zero {s : State}
    (h2 : s.locals 2 = some (u32 0)) :
    ExS Gen.prog s
      (.ite (.cast ⟨32, true⟩ (.var 2))
        (.seq (.call (some 43) 21 [(.var 0),
            (.load (.int ⟨32, false⟩) (.field (.var 0) 96))])
          (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43)))))
        (.set 44 (.const (.int ⟨32, true⟩ 0))))
      .normal { s with locals := s.locals.upd 44 (.int IntTy.i32 0) } := by
  have h0 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 2)) (.int IntTy.i32 0) := by
    apply EvE.cast (EvE.var h2)
    simp [evalCast, u32, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  have hcond : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 2)) (boolVal false) := by
    simpa [boolVal] using h0
  apply ExS.ite (bc := false) hcond (truthy_boolVal false)
  apply ExS.set
  apply EvE_of_eval (n := 2)
  simp [evalExpr, IntTy.i32, IntTy.wrap, IntTy.modulus]

/-- The `(uint8_t)` value of `cond (local 44) 1 0` when local 44 is `0` or `1`. -/
theorem ev_cond44 {s : State} {d : Nat}
    (h44 : s.locals 44 = some (.int IntTy.i32 d)) (hd : d = 0 ∨ d = 1) :
    EvE Gen.prog s (.cast ⟨8, false⟩ (.cond (.var 44)
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
      (u8 (if d = 1 then 1 else 0)) := by
  rcases hd with rfl | rfl <;>
    (apply EvE_of_eval (n := 4)
     simp [evalExpr, h44, truthy, evalCast, u8, boolVal, IntTy.u8, IntTy.i32,
       IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind])

/-! ## Load transport across disjoint writes -/

/-- A `u32`/`u64` load at a fixed pointer is unchanged by a write to a
    disjoint window of the same block. -/
theorem load_ptr_write_disjoint {m : Mem} {b o off : Nat} {bs : Block} {B : Block}
    {ty : Ty} {v : Val}
    (hb : m b = some B) (hfit : o + bs.length ≤ B.length)
    (hdisj : off + ty.size ≤ o ∨ o + bs.length ≤ off)
    (h : load m ty (.ptr b off) = .ok v) :
    load (m.write b o bs) ty (.ptr b off) = .ok v := by
  simp only [load] at h ⊢
  cases hrb : readBytes m b off ty.size with
  | ok bytes =>
      have hrb' : readBytes (m.write b o bs) b off ty.size = .ok bytes := by
        rw [readBytes_write_disjoint hb hfit hdisj]; exact hrb
      simp only [hrb, hrb'] at h ⊢
      exact h
  | ub => simp [hrb] at h
  | timeout => simp [hrb] at h

/-- Recover the `load` fact from a field-load `EvE` whose base is local 0. -/
theorem EvE.load_field0_eq {s : State} {posBlock off : Nat} {ty : Ty} {v : Val}
    {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hoff : off ≤ B.length)
    (h : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    load s.mem ty (.ptr posBlock off) = .ok v := by
  obtain ⟨K, hK⟩ := h
  have hh := hK (K + 3) (by omega)
  have hfield : evalExpr Gen.prog (K + 2) s (.field (.var 0) off)
      = .ok (.ptr posBlock off) := by
    simp only [evalExpr, hl0, Res.bind_eq, Res.bind_ok, posPtr']
    simp [ptrAddN, hpos, posPtr', show off ≤ B.length from hoff]
  have hstep : evalExpr Gen.prog (K + 3) s (.load ty (.field (.var 0) off))
      = (evalExpr Gen.prog (K + 2) s (.field (.var 0) off)).bind
          (fun pa => load s.mem ty pa) := rfl
  rw [hstep, hfield] at hh
  simpa using hh

/-- Build a field-load `EvE` from a plain `load` fact. -/
theorem ev_load0_of_load {s : State} {posBlock off : Nat} {ty : Ty} {v : Val}
    {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hoff : off ≤ B.length)
    (hload : load s.mem ty (.ptr posBlock off) = .ok v) :
    EvE Gen.prog s (.load ty (.field (.var 0) off)) v := by
  have hp : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      simp [ptrAddN, hpos, posPtr', show off ≤ B.length from hoff])
  exact EvE.load hp hload

/-! ## Assembling the history block up to the check call -/

theorem take_append_drop_length {B : Block} {o k : Nat} {X : Block}
    (hX : X.length = k) (hk : o + k ≤ B.length) :
    (B.take o ++ X ++ B.drop (o + k)).length = B.length := by
  simp [List.length_append, List.length_take, hX, List.length_drop]
  omega

def mmT5HistHash : Stmt :=
  (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.var 41) 8)
    (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))

def mmT5HistMover : Stmt :=
  (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.var 41) 1)
    (.cast ⟨8, false⟩ (.var 5)))

/-- State after the history-length, hash and mover stores. -/
def mmT5HistPre (s : State) (posBlock hl cidx : Nat) (hashBytes : Block) : State :=
  { locals := (mmT5HistLenState s posBlock hl).locals,
    mem := ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes).write
             posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx),
    ro := s.ro }

/-- `mmT5HistLen` followed by the hash and mover stores and a continuation. -/
def mmT5HistPrefix (c : Stmt) : Stmt :=
  .seq mmT5HistLen (.seq mmT5HistHash (.seq mmT5HistMover c))

theorem exec_mmT5HistPrefix {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    {c : Stmt} {r : Outcome} {sF : State}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hidx : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (hcont : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes) c r sF) :
    ExS Gen.prog s (mmT5HistPrefix c) r sF ∧
      (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some
        (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
            hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
          [UInt8.ofNat cidx] ++
          ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
            hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)) := by
  have e1 := exec_mmT5HistLen (s := s) (posBlock := posBlock) (hl := hl) (B := B)
    hl0 hro hpos hBlen hload hhl
  obtain ⟨hstep1, hblk1⟩ := e1
  let s1 : State := mmT5HistLenState s posBlock hl
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by
    simp [s1, mmT5HistLenState, Locals.upd]; exact hl0
  have hros1 : s1.ro = false := by simpa [s1, mmT5HistLenState] using hro
  have hposs1 : s1.mem posBlock = some (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088) := by
    simpa [s1] using hblk1
  have hB1len : (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length = B.length := by
    have h8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
    have := take_append_drop_length (B := B) (o := 41080) (k := 8)
      (X := encodeLE 8 (hl + 1)) h8 (by omega)
    simpa using this
  have hhash1 : readBytes s1.mem posBlock 104 8 = .ok hashBytes := by
    change readBytes (s.mem.write posBlock 41080 (encodeLE (IntTy.u64).bytes (hl + 1)))
      posBlock 104 8 = .ok hashBytes
    have hb : s.mem posBlock = some B := hpos
    have hfit : 41080 + (encodeLE (IntTy.u64).bytes (hl + 1)).length ≤ B.length := by
      rw [show (encodeLE (IntTy.u64).bytes (hl + 1)).length = 8 by simp [encodeLE, IntTy.bytes, IntTy.u64]]
      omega
    have hdisj : 104 + 8 ≤ 41080 := by omega
    have hw := readBytes_write_disjoint (m := s.mem) (b := posBlock) (o := 41080)
      (bs := encodeLE (IntTy.u64).bytes (hl + 1)) (o' := 104) (n := 8) hb hfit (Or.inl hdisj)
    rw [hw]
    exact hhash
  have h41s1 : s1.locals 41 = some (.int IntTy.u64 hl) := by
    simp [s1, mmT5HistLenState, Locals.upd]
  have hfit2 : 120 + hl * 8 + 8 ≤ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length := by
    rw [hB1len]; omega
  have e2 := exec_mmT5HistHash (s := s1) (posBlock := posBlock) (idx := hl)
    (B := B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088) (hashBytes := hashBytes)
    hl0s1 h41s1 hros1 hposs1 hfit2 hhash1 hhlen
  obtain ⟨hstep2, hblk2⟩ := e2
  let s2 : State := { s1 with mem := s1.mem.write posBlock (120 + hl * 8) hashBytes }
  have hl0s2 : s2.locals 0 = some (posPtr' posBlock) := by simp [s2, s1]; exact hl0s1
  have hros2 : s2.ro = false := by simpa [s2, s1] using hros1
  have hposs2 : s2.mem posBlock = some
      ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)) := by
    simpa [s2, s1] using hblk2
  have hB2len : ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length
      = B.length := by
    have hk2 : 120 + hl * 8 + 8 ≤ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length := by
      rw [hB1len]
      have hm : hl * 8 ≤ 4095 * 8 := Nat.mul_le_mul_right 8 (by omega)
      omega
    have := take_append_drop_length (B := B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088)
      (o := 120 + hl * 8) (k := 8) (X := hashBytes) hhlen hk2
    rw [this, hB1len]
  have h41s2 : s2.locals 41 = some (.int IntTy.u64 hl) := by simp [s2, s1]; exact h41s1
  have h5s2 : s2.locals 5 = some (u32 cidx) := by
    simp [s2, s1, mmT5HistLenState, Locals.upd]; exact hl5
  have hvs2 : EvE Gen.prog s2 (.cast ⟨8, false⟩ (.var 5)) (u8 cidx) := by
    have hcast : evalCast IntTy.u8 (.int IntTy.u32 cidx) = .ok (u8 cidx) := by
      simp only [evalCast, u8, IntTy.u8, IntTy.u32, IntTy.modulus, Bool.false_eq_true,
        ↓reduceIte, Nat.reducePow, Nat.mod_eq_of_lt hcidx]
    exact EvE.cast (EvE.var h5s2) hcast
  have hfit3 : 32888 + hl < ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length := by
    rw [hB2len]; omega
  have e3 := exec_mmT5HistMover (s := s2) (posBlock := posBlock) (idx := hl) (v := cidx)
    (B := (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8))
    hl0s2 h41s2 hros2 hposs2 hfit3 hvs2
  obtain ⟨hstep3, hblk3⟩ := e3
  have hcont' : ExS Gen.prog { s2 with
      mem := s2.mem.write posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx) } c r sF :=
    hcont
  refine ⟨?_, ?_⟩
  · have h := ExS.seq hstep1 (ExS.seq hstep2 (ExS.seq hstep3 hcont'))
    simpa [mmT5HistPrefix, mmT5HistLen, mmT5HistHash, mmT5HistMover] using h
  · simpa [mmT5HistPre, s1, s2] using hblk3

/-- The `history_check` byte when the check call is enabled and returns `b`. -/
theorem exec_mmT5HistCheckIte_true {s : State} {r b : Nat}
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    {sc : State}
    (hcall : ExS Gen.prog s (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s
      (.ite (.cast ⟨32, true⟩ (.var 2))
        (.seq (.call (some 43) 21 [(.var 0),
            (.load (.int ⟨32, false⟩) (.field (.var 0) 96))])
          (.set 44 (.land (.const (.int ⟨32, true⟩ 1)) (.cast ⟨32, true⟩ (.var 43)))))
        (.set 44 (.const (.int ⟨32, true⟩ 0))))
      .normal { sc with locals := sc.locals.upd 44 (boolVal (b != 0)) } := by
  have hleft : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 2)) (.int IntTy.i32 r) := by
    apply EvE.cast (EvE.var h2)
    simp [evalCast, u32, IntTy.u32, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
      Nat.mod_eq_of_lt hr32]
  apply ExS.ite (vc := .int IntTy.i32 r) (bc := true) hleft (truthy_i32_pos hr)
  simp only [ite_true]
  have hc1 : EvE Gen.prog sc (.const (.int ⟨32, true⟩ 1)) (.int IntTy.i32 1) := EvE.const _
  have h43i : EvE Gen.prog sc (.cast ⟨32, true⟩ (.var 43)) (.int IntTy.i32 b) := by
    apply EvE.cast (EvE.var h43)
    simp [evalCast, u8, IntTy.u8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  have hright : truthy (.int IntTy.i32 b) = .ok (b != 0) := rfl
  have hland : EvE Gen.prog sc (.land (.const (.int ⟨32, true⟩ 1))
      (.cast ⟨32, true⟩ (.var 43))) (boolVal (b != 0)) :=
    EvE.land_true hc1 (by simp [truthy, IntTy.i32]) h43i hright
  exact ExS.seq hcall (ExS.set hland)

/-- The `history_check` entry when the check call is enabled: the call, the
    `u8` truncation, and the byte store. -/
theorem exec_mmT5HistCheck_full {s : State} {posBlock idx b r : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h41 : s.locals 41 = some (.int IntTy.u64 idx))
    (hro : s.ro = false) (hpos : s.mem posBlock = some B)
    (hfit : 36984 + idx < B.length)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    {sc : State}
    (hcall : ExS Gen.prog s (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = s.mem posBlock)
    (hl0c : sc.locals 0 = s.locals 0) (h41c : sc.locals 41 = s.locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5HistCheck .normal
        { sc with
          locals := sc.locals.upd 44 (boolVal (b != 0)),
          mem := sc.mem.write posBlock (36984 + idx)
            (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } ∧
      ({ sc with
          locals := sc.locals.upd 44 (boolVal (b != 0)),
          mem := sc.mem.write posBlock (36984 + idx)
            (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) }).mem posBlock =
        some (B.take (36984 + idx) ++ [UInt8.ofNat (if b != 0 then 1 else 0)] ++
          B.drop (36984 + idx + 1)) := by
  have hite := exec_mmT5HistCheckIte_true (s := s) (r := r) (b := b) h2 hr hr32 hcall h43 hb
  let sc' : State := { sc with locals := sc.locals.upd 44 (boolVal (b != 0)) }
  have h44 : sc'.locals 44 = some (.int IntTy.i32 (if b != 0 then 1 else 0)) := by
    simp [sc', Locals.upd, boolVal]
  have hd : (if b != 0 then 1 else 0) = 0 ∨ (if b != 0 then 1 else 0) = 1 := by
    cases h : b != 0 <;> simp [h]
  have hv : EvE Gen.prog sc' (.cast ⟨8, false⟩ (.cond (.var 44)
      (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
      (u8 (if b != 0 then 1 else 0)) := by
    have h := ev_cond44 h44 hd
    rcases hd with h0 | h1
    · rw [h0] at h ⊢; simpa [h0] using h
    · rw [h1] at h ⊢; simpa [h1] using h
  have hl0' : sc'.locals 0 = some (posPtr' posBlock) := by
    simp [sc', Locals.upd]; rw [hl0c]; exact hl0
  have h41' : sc'.locals 41 = some (.int IntTy.u64 idx) := by
    simp [sc', Locals.upd]; rw [h41c]; exact h41
  have hposc : sc'.mem posBlock = some B := by
    simp [sc']; rw [hmem]; exact hpos
  have hstore := exec_mmT5HistCheck (s := sc') (posBlock := posBlock) (idx := idx)
    (v := if b != 0 then 1 else 0) (B := B) hl0' h41' hroc hposc hfit hv
  refine ⟨?_, ?_⟩
  · exact ExS.seq hite hstore.1
  · simpa [sc'] using hstore.2

/-- Length of the block after the history-length, hash and mover stores. -/
theorem mmT5HistPre_block_length (B hashBytes : Block) (hl cidx : Nat)
    (hB : 41088 ≤ B.length) (hh : hashBytes.length = 8)
    (hidx : hl < 4096) (hcidx : cidx < 256) :
    (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
      [UInt8.ofNat cidx] ++
      ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)).length
    = B.length := by
  have h8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hB1 : (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length = B.length :=
    take_append_drop_length h8 (by omega)
  have hk1 : 120 + hl * 8 + 8 ≤ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).length := by
    rw [hB1]; omega
  have hB2 : ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length
      = B.length := by
    have := take_append_drop_length (B := B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088)
      (o := 120 + hl * 8) (k := 8) (X := hashBytes) hh hk1
    rw [this, hB1]
  have hk2 : 32888 + hl + 1 ≤ ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).length := by
    rw [hB2]; omega
  have := take_append_drop_length (B := ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
        hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)))
      (o := 32888 + hl) (k := 1) (X := [UInt8.ofNat cidx]) (by simp) hk2
  rw [this, hB2]

/-- The block after the history-length, hash and mover stores. -/
theorem mmT5HistPre_block {s : State} {posBlock hl cidx : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hidx : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8) :
    (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some
      (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
        [UInt8.ofNat cidx] ++
        ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)) :=
  (exec_mmT5HistPrefix (s := s) (posBlock := posBlock) (hl := hl) (cidx := cidx)
    (B := B) (hashBytes := hashBytes) (c := .skip)
    hl0 hro hpos hBlen hl5 hcidx hload hhl hidx hhash hhlen ExS.skip).2

/-- The whole history block, with the check call as a hypothesis. -/
theorem exec_mmT5HistBlock {s : State} {posBlock hl cidx b r : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hidx : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    {sc : State}
    (hcall : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5HistBlock .normal
      { sc with
        locals := sc.locals.upd 44 (boolVal (b != 0)),
        mem := sc.mem.write posBlock (36984 + hl)
          (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } := by
  have hblk := mmT5HistPre_block (s := s) (posBlock := posBlock) (hl := hl) (cidx := cidx)
    (B := B) (hashBytes := hashBytes) hl0 hro hpos hBlen hl5 hcidx hload hhl hidx hhash hhlen
  have hfitpre : 36984 + hl <
      (((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).take (32888 + hl) ++
        [UInt8.ofNat cidx] ++
        ((B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).take (120 + hl * 8) ++
          hashBytes ++ (B.take 41080 ++ encodeLE 8 (hl + 1) ++ B.drop 41088).drop (120 + hl * 8 + 8)).drop (32888 + hl + 1)).length := by
    rw [mmT5HistPre_block_length B hashBytes hl cidx hBlen hhlen hidx hcidx]
    omega
  have hblk0 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 0 = some (posPtr' posBlock) := by
    simp [mmT5HistPre, mmT5HistLenState, Locals.upd, hl0]
  have hblk41 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 41 =
      some (.int IntTy.u64 hl) := by
    simp [mmT5HistPre, mmT5HistLenState, Locals.upd]
  have hblkro : (mmT5HistPre s posBlock hl cidx hashBytes).ro = false := by
    simp [mmT5HistPre, mmT5HistLenState, hro]
  have hblk2 : (mmT5HistPre s posBlock hl cidx hashBytes).locals 2 = some (u32 r) := by
    simp [mmT5HistPre, mmT5HistLenState, Locals.upd, h2]
  have hcheck := exec_mmT5HistCheck_full (s := mmT5HistPre s posBlock hl cidx hashBytes)
    (posBlock := posBlock) (idx := hl) (b := b) (r := r) (B := _) hblk0 hblk41 hblkro
    hblk hfitpre hblk2 hr hr32 hcall hmem hl0c h41c hroc h43 hb
  exact (exec_mmT5HistPrefix (s := s) (posBlock := posBlock) (hl := hl) (cidx := cidx)
    (B := B) (hashBytes := hashBytes) (c := mmT5HistCheck) (r := .normal) (sF := _)
    hl0 hro hpos hBlen hl5 hcidx hload hhl hidx hhash hhlen hcheck.1).1

/-- The `if (append_history && history_length < SHOGI_MAX_HISTORY)` condition is
    true. -/
theorem mmT5HistCond_true {s : State} {posBlock hl : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hlt : hl < 4096) :
    EvE Gen.prog s mmT5HistCond (boolVal true) := by
  have hleft : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 3)) (.int IntTy.i32 a) := by
    apply EvE.cast (EvE.var h3)
    simp [evalCast, u32, IntTy.u32, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
      Nat.mod_eq_of_lt ha32]
  have hright : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))) (boolVal true) := by
    have hp : EvE Gen.prog s (.field (.var 0) 41080) (.ptr posBlock 41080) := by
      exact EvE.field (EvE.var hl0) (by
        simp [ptrAddN, posPtr', hpos, show 41080 ≤ B.length by omega])
    have hconst : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4096)))
        (.int IntTy.u64 4096) := by
      apply EvE_of_eval (n := 2)
      simp [evalExpr, evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, IntTy.wrap,
        IntTy.toInt, show ¬ (2147483648 ≤ 4096) by omega,
        Nat.mod_eq_of_lt (by omega : 4096 < 2 ^ 32)]
    apply EvE.bin hload hconst
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, boolVal, hlt]
  exact EvE.land_true hleft (truthy_i32_pos ha) hright (truthy_boolVal true)

/-- The history block runs when the condition holds. -/
theorem exec_mmT5HistIte_true {s : State} {posBlock hl cidx b r : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    {sc : State}
    (hcall : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5HistIte .normal
      { sc with
        locals := sc.locals.upd 44 (boolVal (b != 0)),
        mem := sc.mem.write posBlock (36984 + hl)
          (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } := by
  have hcond := mmT5HistCond_true hl0 h3 ha ha32 hpos hBlen hload hlt
  unfold mmT5HistIte
  apply ExS.ite (bc := true) hcond (truthy_boolVal true)
  exact exec_mmT5HistBlock hl0 hro hpos hBlen hl5 hcidx hload hhl hlt hhash hhlen
    h2 hr hr32 hcall hmem hl0c h41c hroc h43 hb

/-- The side, move-number and hash stores of `mmTail5`, from the state after the
    board/king stores. -/
theorem exec_mmT5SideMoveNumHash {s : State} {posBlock side mn nh : Nat} {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh))
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    ExS Gen.prog s (.seq mmT5Side (.seq mmT5MoveNum mmT5HashStore)) .normal
        { s with
          locals := s.locals,
          mem := ((s.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
            posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
            posBlock 104 (encodeLE (IntTy.u64).bytes nh) } ∧
      ((s.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
        posBlock 104 (encodeLE (IntTy.u64).bytes nh) posBlock =
        some (((B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 100 ++
          encodeLE 4 (mn + 1) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 104).take 104 ++
          encodeLE 8 nh ++
          ((B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 100 ++
            encodeLE 4 (mn + 1) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 104).drop 112) := by
  have e1 := exec_mmT5Side (s := s) (posBlock := posBlock) (side := side) (B := B)
    hl0 hro hpos (by omega) hside hside' hloadSide
  obtain ⟨hst1, hblk1⟩ := e1
  let s1 : State := { s with mem := s.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) }
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by simp [s1]; exact hl0
  have hros1 : s1.ro = false := by simpa [s1] using hro
  have h8s1 : s1.locals 8 = some (.int IntTy.u64 nh) := by simp [s1]; exact h8
  have hB1len : (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).length = B.length :=
    side_store_length B side (by omega)
  have hloadMn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hwlen : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  have hloadMn1 : load s1.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) := by
    have h := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := 96)
      (off := 100) (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) (B := B)
      (ty := .int ⟨32, false⟩) hpos (by omega) (Or.inr (by omega)) hloadMn0
    simpa [s1] using h
  have hloadMn1E : EvE Gen.prog s1 (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0s1 (by simpa [s1] using hblk1)
      (by rw [← List.append_assoc, hB1len]; omega) hloadMn1
  have e2 := exec_mmT5MoveNum (s := s1) (posBlock := posBlock) (mn := mn)
    (B := B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100)
    hl0s1 hros1 (by simpa [s1] using hblk1) (by rw [hB1len]; omega) hmn hloadMn1E
  obtain ⟨hst2, hblk2⟩ := e2
  let s2 : State := { s1 with mem := s1.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) }
  have hl0s2 : s2.locals 0 = some (posPtr' posBlock) := by simp [s2]; exact hl0s1
  have hros2 : s2.ro = false := by simpa [s2] using hros1
  have h8s2 : s2.locals 8 = some (.int IntTy.u64 nh) := by simp [s2]; exact h8s1
  have hB2len : ((B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 100 ++
      encodeLE 4 (mn + 1) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 104).length
      = B.length := by
    have := take_append_drop_length (B := B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100)
      (o := 100) (k := 4) (X := encodeLE 4 (mn + 1)) (by simp [encodeLE]) (by rw [hB1len]; omega)
    rw [this, hB1len]
  have e3 := exec_mmT5HashStore (s := s2) (posBlock := posBlock) (nh := nh)
    (B := (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 100 ++
      encodeLE 4 (mn + 1) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 104)
    hl0s2 hros2 (by simpa [s2] using hblk2) (by rw [hB2len]; omega) h8s2
  obtain ⟨hst3, hblk3⟩ := e3
  refine ⟨?_, ?_⟩
  · have h := ExS.seq hst1 (ExS.seq hst2 hst3)
    simpa [mmT5Side, mmT5MoveNum, mmT5HashStore, s1, s2] using h
  · simpa [s1, s2] using hblk3

/-- The board store, the moving-type call and the king-position store when the
    moving piece becomes a king. -/
theorem exec_mmT5BoardTypeKing_store {s : State} {posBlock moveBlock dst cidx : Nat}
    {B Bmove : Block} {q : Piece}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hking : q.type = .king) :
    ExS Gen.prog s (.seq mmT5Board (.seq mmT5Type mmT5KingStore)) .normal
        { s with
          locals := s.locals.upd 40 (u32 q.type.code),
          mem := ((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)).write
            posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)) } := by
  have hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega)
    rw [hdstVal] at h; exact h
  have e1 := exec_mmT5Board (s := s) (posBlock := posBlock) (dst := dst) (v := q.code)
    (B := B) hl0 h7 hdst hro hpos (by omega)
  obtain ⟨hst1, hblk1⟩ := e1
  let s1 : State := { s with mem := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code) }
  have h7s1 : s1.locals 7 = some (u8 q.code) := by simp [s1]; exact h7
  have hst2 := exec_mmT5Type (s := s1) (q := q) h7s1
  let s2 : State := { s1 with locals := s1.locals.upd 40 (u32 q.type.code) }
  have hl0s2 : s2.locals 0 = some (posPtr' posBlock) := by simp [s2, s1]; exact hl0
  have h5s2 : s2.locals 5 = some (u32 cidx) := by simp [s2, s1]; exact h5
  have hcode8 : q.type.code = 8 := by rw [hking]; rfl
  have h40s2 : s2.locals 40 = some (u32 8) := by
    simp [s2, s1, Locals.upd, hcode8]
  have hmove2 : s2.mem moveBlock = s.mem moveBlock := by
    show (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)) moveBlock = _
    rw [Mem.write_ne (Ne.symm hne)]
  have hl1s2 : s2.locals 1 = some (posPtr' moveBlock) := by simp [s2, s1]; exact hl1
  have hdst2 : EvE Gen.prog s2 (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1s2 (by rw [hmove2]; exact hmove) (by omega)
    rw [hdstVal] at h; exact h
  have hpos1 : s1.mem posBlock = some (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)) := hblk1
  have hB1len : (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).length = B.length := by
    have := take_append_drop_length (B := B) (o := dst) (k := 1)
      (X := [UInt8.ofNat q.code]) (by simp) (by omega)
    simpa using this
  have hros2 : s2.ro = false := by simp [s2, s1]; exact hro
  have hposs2 : s2.mem posBlock = some (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)) := by
    simpa [s2, s1] using hpos1
  have hfit2 : 112 + cidx < (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).length := by
    rw [hB1len]; omega
  have e3 := exec_mmT5KingStore_store (s := s2) (posBlock := posBlock) (cidx := cidx)
    (dst := dst) (B := B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1))
    h40s2 h5s2 hl0s2 hdst2 hros2 hposs2 hfit2
  have h := ExS.seq hst1 (ExS.seq hst2 e3.1)
  simpa [mmT5Board, mmT5Type, mmT5KingStore, s1, s2] using h

/-- The board store, the moving-type call and the skipped king store when the
    moving piece is not a king. -/
theorem exec_mmT5BoardTypeKing_skip {s : State} {posBlock moveBlock dst cidx : Nat}
    {B Bmove : Block} {q : Piece}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hnking : q.type ≠ .king) :
    ExS Gen.prog s (.seq mmT5Board (.seq mmT5Type mmT5KingStore)) .normal
        { s with
          locals := s.locals.upd 40 (u32 q.type.code),
          mem := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code) } := by
  have hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega)
    rw [hdstVal] at h; exact h
  have e1 := exec_mmT5Board (s := s) (posBlock := posBlock) (dst := dst) (v := q.code)
    (B := B) hl0 h7 hdst hro hpos (by omega)
  obtain ⟨hst1, hblk1⟩ := e1
  let s1 : State := { s with mem := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code) }
  have h7s1 : s1.locals 7 = some (u8 q.code) := by simp [s1]; exact h7
  have hst2 := exec_mmT5Type (s := s1) (q := q) h7s1
  let s2 : State := { s1 with locals := s1.locals.upd 40 (u32 q.type.code) }
  have h40s2 : s2.locals 40 = some (u32 q.type.code) := by simp [s2, Locals.upd]
  have htc : q.type.code ≠ 8 := by
    intro h
    exact hnking (eq_king_of_code h)
  have htc32 : q.type.code < 2 ^ 32 := by
    have := piece_code_lt q
    simp [Piece.code] at this
    have hle : q.type.code ≤ q.code := by cases q with
      | mk c t => simp [Piece.code]
    omega
  have e3 := exec_mmT5KingStore_skip (s := s2) (tc := q.type.code) h40s2 htc32 htc
  have h := ExS.seq hst1 (ExS.seq hst2 e3)
  simpa [mmT5Board, mmT5Type, mmT5KingStore, s1, s2] using h

/-- History block and `return true`, with the check call as a hypothesis. -/
theorem exec_mmT5HistRet_true {s : State} {posBlock hl cidx b r : Nat} {B hashBytes : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (hl5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl))
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hhash : readBytes s.mem posBlock 104 8 = .ok hashBytes)
    (hhlen : hashBytes.length = 8)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    {sc : State}
    (hcall : ExS Gen.prog (mmT5HistPre s posBlock hl cidx hashBytes)
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre s posBlock hl cidx hashBytes).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s (.seq mmT5HistIte mmT5Ret) (.ret (some true8))
      { sc with
        locals := sc.locals.upd 44 (boolVal (b != 0)),
        mem := sc.mem.write posBlock (36984 + hl)
          (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) } := by
  have hite := exec_mmT5HistIte_true hl0 hro hpos hBlen h3 ha ha32 hl5 hcidx hload hhl hlt
    hhash hhlen h2 hr hr32 hcall hmem hl0c h41c hroc h43 hb
  exact ExS.seq hite exec_mmT5Ret

/-- History block skipped and `return true`. -/
theorem exec_mmT5HistRet_skip {s : State} (h3 : s.locals 3 = some (u32 0)) :
    ExS Gen.prog s (.seq mmT5HistIte mmT5Ret) (.ret (some true8)) s :=
  ExS.seq (exec_mmT5HistSkip h3) exec_mmT5Ret

/-- The hash update followed by the board, type and king stores (king case). -/
theorem exec_mmT5HashBoardTypeKing_store {s : State} {posBlock moveBlock dst cidx nh0 : Nat}
    {B Bmove Bz : Block} {q : Piece} {K : Keys}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hking : q.type = .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64) :
    ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board (.seq mmT5Type mmT5KingStore))) .normal
        { s with
          locals := (s.locals.upd 8
            (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩))).upd
            40 (u32 q.type.code),
          mem := ((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)).write
            posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)) } := by
  have hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega)
    rw [hdstVal] at h; exact h
  have hstep := exec_mmT5Hash (s := s) (dst := dst) (pc := q.code) (nh0 := nh0) (K := K)
    (B := Bz) hZ hBz hBzl hdst h7 h8 hdst81 (pieceCode_lt32 q) h64
  let sH : State :=
    { s with
      locals := s.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) }
  have hstep' : ExS Gen.prog s mmT5Hash .normal sH := hstep
  have hBK := exec_mmT5BoardTypeKing_store (s := sH) (posBlock := posBlock)
    (moveBlock := moveBlock) (dst := dst) (cidx := cidx) (B := B) (Bmove := Bmove) (q := q)
    (by simp [sH]; exact hl0) (by simp [sH]; exact hl1) (by simp [sH]; exact h7)
    (by simp [sH]; exact h5) hcidx hmove hBmove hdstVal hdst81 hne
    (by simp [sH]; exact hro) hpos hBlen hking
  exact ExS.seq hstep' hBK

/-- The counters path of `mmTail5` for a promoting move that turns the moving
    piece into a king: hash, board, type, king, side, move number, hash store. -/
theorem exec_mmT5Counters_store {s : State} {posBlock moveBlock dst cidx side mn nh0 nh : Nat}
    {B Bmove Bz : Block} {q : Piece} {K : Keys}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hking : q.type = .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board (.seq (.seq mmT5Type mmT5KingStore)
      (.seq mmT5Side (.seq mmT5MoveNum mmT5HashStore))))) .normal
      { locals := (s.locals.upd 8 (.int IntTy.u64 nh)).upd 40 (u32 q.type.code),
        mem := ((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)).write
            posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
            posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
            posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
            posBlock 104 (encodeLE (IntTy.u64).bytes nh),
        ro := s.ro } := by
  have hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega)
    rw [hdstVal] at h; exact h
  have hbs1 : (encodeLE (IntTy.u8).bytes q.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hbs1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hsz32 : (Ty.int ⟨32, false⟩).size = 4 := rfl
  -- hash
  have hHash := exec_mmT5Hash (s := s) (dst := dst) (pc := q.code) (nh0 := nh0) (K := K)
    (B := Bz) hZ hBz hBzl hdst h7 h8 hdst81 (pieceCode_lt32 q) h64
  let sH : State :=
    { s with
      locals := s.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) }
  have hHash' : ExS Gen.prog s mmT5Hash .normal sH := hHash
  have hl0H : sH.locals 0 = some (posPtr' posBlock) := by simp [sH]; exact hl0
  have hl1H : sH.locals 1 = some (posPtr' moveBlock) := by simp [sH]; exact hl1
  have h7H : sH.locals 7 = some (u8 q.code) := by simp [sH]; exact h7
  have h8H : sH.locals 8 = some (.int IntTy.u64 nh) := by
    have hX : sH.locals 8 = some (.int IntTy.u64
      (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) := by simp [sH, Locals.upd]
    rw [hX, hnh]
  have hdstH : EvE Gen.prog sH (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
    EvE_load_field_congr (s := s) (s' := sH) (k := 1) rfl (by simp [sH, Locals.upd]) hdst
  -- board
  have hBoard := exec_mmT5Board (s := sH) (posBlock := posBlock) (dst := dst) (v := q.code)
    (B := B) hl0H h7H hdstH (by simp [sH]; exact hro) hpos (by omega)
  let sB : State :=
    { sH with mem := sH.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code) }
  have hBoard' : ExS Gen.prog sH mmT5Board .normal sB := hBoard.1
  have hB1 : sB.mem posBlock = some (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)) := by
    simpa [sB] using hBoard.2
  have hB1' : (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).length = B.length := by
    have := take_append_drop_length (B := B) (o := dst) (k := 1)
      (X := [UInt8.ofNat q.code]) (by simp) (by omega)
    simpa using this
  have h7B : sB.locals 7 = some (u8 q.code) := by simp [sB]; exact h7H
  -- type
  have hType := exec_mmT5Type (s := sB) (q := q) h7B
  let sK : State := { sB with locals := sB.locals.upd 40 (u32 q.type.code) }
  have hType' : ExS Gen.prog sB mmT5Type .normal sK := hType
  have hl0K : sK.locals 0 = some (posPtr' posBlock) := by simp [sK]; exact hl0H
  have h5K : sK.locals 5 = some (u32 cidx) := by simp [sK]; exact h5
  have h40K : sK.locals 40 = some (u32 8) := by
    have hcode8 : q.type.code = 8 := by rw [hking]; rfl
    simp [sK, Locals.upd, hcode8]
  have hl1K : sK.locals 1 = some (posPtr' moveBlock) := by simp [sK]; exact hl1H
  have hmoveK : sK.mem moveBlock = s.mem moveBlock := by
    show (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)) moveBlock = _
    rw [Mem.write_ne (Ne.symm hne)]
  have hdstK : EvE Gen.prog sK (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1K (by rw [hmoveK]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- king
  have hKing := exec_mmT5KingStore_store (s := sK) (posBlock := posBlock) (cidx := cidx)
    (dst := dst) (B := B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1))
    h40K h5K hl0K hdstK (by simp [sK]; exact hro) (by simpa [sK] using hB1)
    (by rw [hB1']; omega)
  let sKK : State :=
    { sK with mem := sK.mem.write posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst) }
  have hKing' : ExS Gen.prog sK mmT5KingStore .normal sKK := hKing.1
  have hB2 : sKK.mem posBlock = some
      ((B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).take (112 + cidx) ++
        [UInt8.ofNat dst] ++ (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).drop (112 + cidx + 1)) := by
    simpa [sKK] using hKing.2
  have hB2len : ((B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).take (112 + cidx) ++
        [UInt8.ofNat dst] ++ (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).drop (112 + cidx + 1)).length
      = B.length := by
    have := take_append_drop_length (B := B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1))
      (o := 112 + cidx) (k := 1) (X := [UInt8.ofNat dst]) (by simp) (by rw [hB1']; omega)
    rw [this, hB1']
  -- side load transported
  have hl0KK : sKK.locals 0 = some (posPtr' posBlock) := by simp [sKK]; exact hl0K
  have hside0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadSide
  have hside1 : load (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code))
      (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 96)
      (bs := encodeLE (IntTy.u8).bytes q.code) (B := B) (ty := .int ⟨32, false⟩)
      hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hside0
  have hside2 : load ((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)).write
      posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst))
      (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    load_ptr_write_disjoint (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code))
      (b := posBlock) (o := 112 + cidx) (off := 96)
      (bs := encodeLE (IntTy.u8).bytes dst)
      (B := B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1))
      (ty := .int ⟨32, false⟩) hB1 (by rw [hB1', hbs1d]; omega) (Or.inl (by rw [hsz32]; omega)) hside1
  have hloadSideKK : EvE Gen.prog sKK (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    ev_load0_of_load hl0KK hB2 (by rw [hB2len]; omega) hside2
  -- move number load transported
  have hmn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hmn1 : load (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code))
      (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 100)
      (bs := encodeLE (IntTy.u8).bytes q.code) (B := B) (ty := .int ⟨32, false⟩)
      hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hmn0
  have hmn2 : load ((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)).write
      posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst))
      (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    load_ptr_write_disjoint (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code))
      (b := posBlock) (o := 112 + cidx) (off := 100)
      (bs := encodeLE (IntTy.u8).bytes dst)
      (B := B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1))
      (ty := .int ⟨32, false⟩) hB1 (by rw [hB1', hbs1d]; omega) (Or.inl (by rw [hsz32]; omega)) hmn1
  have hloadMnKK : EvE Gen.prog sKK (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0KK hB2 (by rw [hB2len]; omega) hmn2
  -- side, move number, hash store
  have h8KK : sKK.locals 8 = some (.int IntTy.u64 nh) := by
    rw [hnh]; simp [sKK, sK, sB, sH, Locals.upd]
  have hRest := exec_mmT5SideMoveNumHash (s := sKK) (posBlock := posBlock) (side := side)
    (mn := mn) (nh := nh)
    (B := (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).take (112 + cidx) ++
      [UInt8.ofNat dst] ++ (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).drop (112 + cidx + 1))
    hl0KK (by simp [sKK]; exact hro) hB2 (by rw [hB2len]; exact hBlen) h8KK
    hside hside' hloadSideKK hmn hloadMnKK
  have hAll := ExS.seq hHash' (ExS.seq hBoard' (ExS.seq (ExS.seq hType' hKing') hRest.1))
  simpa [mmT5Hash, mmT5Board, mmT5Type, mmT5KingStore, mmT5Side, mmT5MoveNum,
    mmT5HashStore, sH, sB, sK, sKK, Locals.upd, hnh] using hAll

/-- The counters path of `mmTail5` when the moving piece is not a king: the
    king-square store is skipped. -/
theorem exec_mmT5Counters_skip {s : State} {posBlock moveBlock dst cidx side mn nh0 nh : Nat}
    {B Bmove Bz : Block} {q : Piece} {K : Keys}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hnking : q.type ≠ .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board (.seq (.seq mmT5Type mmT5KingStore)
      (.seq mmT5Side (.seq mmT5MoveNum mmT5HashStore))))) .normal
      { locals := (s.locals.upd 8 (.int IntTy.u64 nh)).upd 40 (u32 q.type.code),
        mem := (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code)).write
            posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
            posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
            posBlock 104 (encodeLE (IntTy.u64).bytes nh),
        ro := s.ro } := by
  have hdst : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega)
    rw [hdstVal] at h; exact h
  have hbs1 : (encodeLE (IntTy.u8).bytes q.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hsz32 : (Ty.int ⟨32, false⟩).size = 4 := rfl
  -- hash
  have hHash := exec_mmT5Hash (s := s) (dst := dst) (pc := q.code) (nh0 := nh0) (K := K)
    (B := Bz) hZ hBz hBzl hdst h7 h8 hdst81 (pieceCode_lt32 q) h64
  let sH : State :=
    { s with
      locals := s.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) }
  have hHash' : ExS Gen.prog s mmT5Hash .normal sH := hHash
  have hl0H : sH.locals 0 = some (posPtr' posBlock) := by simp [sH]; exact hl0
  have h7H : sH.locals 7 = some (u8 q.code) := by simp [sH]; exact h7
  have hdstH : EvE Gen.prog sH (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
    EvE_load_field_congr (s := s) (s' := sH) (k := 1) rfl (by simp [sH, Locals.upd]) hdst
  -- board
  have hBoard := exec_mmT5Board (s := sH) (posBlock := posBlock) (dst := dst) (v := q.code)
    (B := B) hl0H h7H hdstH (by simp [sH]; exact hro) hpos (by omega)
  let sB : State :=
    { sH with mem := sH.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code) }
  have hBoard' : ExS Gen.prog sH mmT5Board .normal sB := hBoard.1
  have hB1 : sB.mem posBlock = some (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)) := by
    simpa [sB] using hBoard.2
  have hB1' : (B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1)).length = B.length := by
    have := take_append_drop_length (B := B) (o := dst) (k := 1)
      (X := [UInt8.ofNat q.code]) (by simp) (by omega)
    simpa using this
  have h7B : sB.locals 7 = some (u8 q.code) := by simp [sB]; exact h7H
  -- type
  have hType := exec_mmT5Type (s := sB) (q := q) h7B
  let sK : State := { sB with locals := sB.locals.upd 40 (u32 q.type.code) }
  have hType' : ExS Gen.prog sB mmT5Type .normal sK := hType
  have hl0K : sK.locals 0 = some (posPtr' posBlock) := by simp [sK]; exact hl0H
  have h40K : sK.locals 40 = some (u32 q.type.code) := by simp [sK, Locals.upd]
  have htc : q.type.code ≠ 8 := fun h => hnking (eq_king_of_code h)
  have htc32 : q.type.code < 2 ^ 32 := by
    have hlt := piece_code_lt q
    have hle : q.type.code ≤ q.code := by cases q with
      | mk c t => simp [Piece.code]
    omega
  have hKing := exec_mmT5KingStore_skip (s := sK) (tc := q.type.code) h40K htc32 htc
  have hKing' : ExS Gen.prog sK mmT5KingStore .normal sK := hKing
  -- side load transported
  have hl0KK : sK.locals 0 = some (posPtr' posBlock) := hl0K
  have hside0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadSide
  have hside1 : load (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code))
      (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 96)
      (bs := encodeLE (IntTy.u8).bytes q.code) (B := B) (ty := .int ⟨32, false⟩)
      hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hside0
  have hloadSideKK : EvE Gen.prog sK (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    ev_load0_of_load hl0KK hB1 (by rw [hB1']; omega) hside1
  -- move number load transported
  have hmn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hmn1 : load (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q.code))
      (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 100)
      (bs := encodeLE (IntTy.u8).bytes q.code) (B := B) (ty := .int ⟨32, false⟩)
      hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hmn0
  have hloadMnKK : EvE Gen.prog sK (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0KK hB1 (by rw [hB1']; omega) hmn1
  -- side, move number, hash store
  have h8KK : sK.locals 8 = some (.int IntTy.u64 nh) := by
    rw [hnh]; simp [sK, sB, sH, Locals.upd]
  have hRest := exec_mmT5SideMoveNumHash (s := sK) (posBlock := posBlock) (side := side)
    (mn := mn) (nh := nh) (B := B.take dst ++ [UInt8.ofNat q.code] ++ B.drop (dst + 1))
    hl0KK (by simp [sK]; exact hro) hB1 (by rw [hB1']; exact hBlen) h8KK
    hside hside' hloadSideKK hmn hloadMnKK
  have hAll := ExS.seq hHash' (ExS.seq hBoard' (ExS.seq (ExS.seq hType' hKing') hRest.1))
  simpa [mmT5Hash, mmT5Board, mmT5Type, mmT5KingStore, mmT5Side, mmT5MoveNum,
    mmT5HashStore, sH, sB, sK, Locals.upd, hnh] using hAll

/-! ## The position block along the counters path -/

/-- `UInt8.ofNat` is idempotent modulo 256. -/
theorem u8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  rw [← UInt8.toNat_inj]; simp

/-- Block after `board[to] = moving_piece`. -/
def mmT5BA (B : Block) (dst qc : Nat) : Block :=
  B.take dst ++ [UInt8.ofNat qc] ++ B.drop (dst + 1)

/-- Block after the king-square store (king case). -/
def mmT5BB (B : Block) (dst qc cidx : Nat) : Block :=
  (mmT5BA B dst qc).take (112 + cidx) ++ [UInt8.ofNat dst] ++
    (mmT5BA B dst qc).drop (112 + cidx + 1)

/-- Block after the side store. -/
def mmT5B3 (B : Block) (side : Nat) : Block :=
  B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100

/-- Block after the move-number store. -/
def mmT5B4 (B : Block) (side mn : Nat) : Block :=
  (mmT5B3 B side).take 100 ++ encodeLE 4 (mn + 1) ++ (mmT5B3 B side).drop 104

/-- Block after the hash store. -/
def mmT5B5 (B : Block) (side mn nh : Nat) : Block :=
  (mmT5B4 B side mn).take 104 ++ encodeLE 8 nh ++ (mmT5B4 B side mn).drop 112

theorem mmT5BA_length {B : Block} {dst qc : Nat} (hdst : dst < B.length) :
    (mmT5BA B dst qc).length = B.length := by
  have := take_append_drop_length (B := B) (o := dst) (k := 1) (X := [UInt8.ofNat qc])
    (by simp) (by omega)
  simpa [mmT5BA] using this

theorem mmT5BB_length {B : Block} {dst qc cidx : Nat}
    (hdst : dst < B.length) (hfit : 112 + cidx + 1 ≤ B.length) :
    (mmT5BB B dst qc cidx).length = B.length := by
  have h1 := mmT5BA_length (B := B) (dst := dst) (qc := qc) hdst
  have := take_append_drop_length (B := mmT5BA B dst qc) (o := 112 + cidx) (k := 1)
    (X := [UInt8.ofNat dst]) (by simp) (by rw [h1]; omega)
  simpa [mmT5BB] using this.trans h1

theorem mmT5B3_length {B : Block} {side : Nat} (hB : 100 ≤ B.length) :
    (mmT5B3 B side).length = B.length := by
  have := take_append_drop_length (B := B) (o := 96) (k := 4)
    (X := encodeLE 4 (side ^^^ 1)) (by simp [encodeLE]) (by omega)
  simpa [mmT5B3] using this

theorem mmT5B4_length {B : Block} {side mn : Nat} (hB : 104 ≤ B.length) :
    (mmT5B4 B side mn).length = B.length := by
  have h1 := mmT5B3_length (B := B) (side := side) (by omega)
  have := take_append_drop_length (B := mmT5B3 B side) (o := 100) (k := 4)
    (X := encodeLE 4 (mn + 1)) (by simp [encodeLE]) (by rw [h1]; omega)
  simpa [mmT5B4] using this.trans h1

theorem mmT5B5_length {B : Block} {side mn nh : Nat} (hB : 112 ≤ B.length) :
    (mmT5B5 B side mn nh).length = B.length := by
  have h1 := mmT5B4_length (B := B) (side := side) (mn := mn) (by omega)
  have := take_append_drop_length (B := mmT5B4 B side mn) (o := 104) (k := 8)
    (X := encodeLE 8 nh) (by simp [encodeLE]) (by rw [h1]; omega)
  simpa [mmT5B5] using this.trans h1

/-- A read past a write that ends before it. -/
theorem readBytes_write_disjoint_ge {m : Mem} {b o : Nat} {bs : Block} {o' n : Nat}
    {r : List UInt8} (h : o + bs.length ≤ o')
    (hread : readBytes m b o' n = .ok r) :
    readBytes (m.write b o bs) b o' n = .ok r := by
  cases hb : m b with
  | none => simp [readBytes, hb] at hread
  | some blk =>
      have hfit : o + bs.length ≤ blk.length := by
        by_cases hc : o' + n ≤ blk.length
        · omega
        · simp [readBytes, hb, hc] at hread
      rw [readBytes_write_disjoint hb hfit (Or.inr h)]
      exact hread

/-- The position block after the counters path (king case). -/
theorem mmT5CountersBlock_store {s : State} {posBlock dst cidx side mn nh qc : Nat} {B : Block}
    (hpos : s.mem posBlock = some B) (hdst81 : dst < 81) (hcidx : cidx < 256)
    (hBlen : 41088 ≤ B.length) :
    let fin := ((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
        posBlock 104 (encodeLE (IntTy.u64).bytes nh)
    fin posBlock = some (mmT5B5 (mmT5BB B dst qc cidx) side mn nh) ∧
      readBytes fin posBlock 104 8 = .ok (encodeLE 8 nh) ∧
      readBytes fin posBlock 41080 8 = readBytes s.mem posBlock 41080 8 := by
  dsimp only
  have h1 : (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)) posBlock
      = some (mmT5BA B dst qc) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, u8_ofNat_mod, encodeLE, IntTy.bytes, IntTy.u8]
  have h2 : ((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
      posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)) posBlock
      = some (mmT5BB B dst qc cidx) := by
    rw [Mem.write_eq h1]
    simp [mmT5BB, u8_ofNat_mod, encodeLE, IntTy.bytes, IntTy.u8]
  have h3 : (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
      posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
      posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))) posBlock
      = some (mmT5B3 (mmT5BB B dst qc cidx) side) := by
    rw [Mem.write_eq h2]
    simp [mmT5B3, encodeLE, IntTy.bytes, IntTy.u32]
  have h4 : ((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
      posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
      posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
      posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))) posBlock
      = some (mmT5B4 (mmT5BB B dst qc cidx) side mn) := by
    rw [Mem.write_eq h3]
    simp [mmT5B4, encodeLE, IntTy.bytes, IntTy.u32]
  have hBB : (mmT5BB B dst qc cidx).length = B.length :=
    mmT5BB_length (by omega) (by omega)
  have hL1 : (encodeLE (IntTy.u8).bytes qc).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  have hL4m : (encodeLE (IntTy.u32).bytes (mn + 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  have hL8 : (encodeLE (IntTy.u64).bytes nh).length = 8 := by
    simp [encodeLE, IntTy.bytes, IntTy.u64]
  refine ⟨?_, ?_, ?_⟩
  · rw [Mem.write_eq h4]
    simp [mmT5B5, encodeLE, IntTy.bytes, IntTy.u64]
  · have hfit4 : 104 + (encodeLE (IntTy.u64).bytes nh).length
        ≤ (mmT5B4 (mmT5BB B dst qc cidx) side mn).length := by
      rw [mmT5B4_length (B := mmT5BB B dst qc cidx) (side := side) (mn := mn) (by rw [hBB]; omega)]
      rw [hL8]; omega
    rw [readBytes_write_window h4 hfit4 (by
      constructor
      · omega
      · rw [hL8]; omega)]
    have htake : List.take 8 (encodeLE IntTy.u64.bytes nh) = encodeLE 8 nh := by
      rw [List.take_of_length_le (by rw [hL8]; omega)]
      rw [show IntTy.u64.bytes = 8 by simp [IntTy.bytes, IntTy.u64]]
    rw [List.drop_zero, htake]
  · have hfit1 : dst + (encodeLE (IntTy.u8).bytes qc).length ≤ B.length := by
      rw [hL1]; omega
    have h1' : readBytes (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 :=
      readBytes_write_disjoint hpos hfit1 (Or.inr (by omega))
    have hfit2 : 112 + cidx + (encodeLE (IntTy.u8).bytes dst).length
        ≤ (mmT5BA B dst qc).length := by
      rw [mmT5BA_length (by omega), hL1d]; omega
    have h2' : readBytes (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst))) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 := by
      rw [readBytes_write_disjoint h1 hfit2 (Or.inr (by omega))]
      exact h1'
    have hfit3 : 96 + (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length ≤ (mmT5BB B dst qc cidx).length := by
      rw [hBB, hL4]; omega
    have h3' : readBytes ((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)))) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 := by
      rw [readBytes_write_disjoint h2 hfit3 (Or.inr (by omega))]
      exact h2'
    have hfit4' : 100 + (encodeLE (IntTy.u32).bytes (mn + 1)).length ≤ (mmT5B3 (mmT5BB B dst qc cidx) side).length := by
      rw [mmT5B3_length (by rw [hBB]; omega), hL4m]; omega
    have h4' : readBytes (((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)))) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 := by
      rw [readBytes_write_disjoint h3 hfit4' (Or.inr (by omega))]
      exact h3'
    have hfit5 : 104 + (encodeLE (IntTy.u64).bytes nh).length ≤ (mmT5B4 (mmT5BB B dst qc cidx) side mn).length := by
      rw [mmT5B4_length (B := mmT5BB B dst qc cidx) (side := side) (mn := mn) (by rw [hBB]; omega)]
      rw [hL8]; omega
    rw [readBytes_write_disjoint h4 hfit5 (Or.inr (by omega))]
    exact h4'

/-- The position block after the counters path (non-king case). -/
theorem mmT5CountersBlock_skip {s : State} {posBlock dst cidx side mn nh qc : Nat} {B : Block}
    (hpos : s.mem posBlock = some B) (hdst81 : dst < 81) (hBlen : 41088 ≤ B.length) :
    let fin := (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
        posBlock 104 (encodeLE (IntTy.u64).bytes nh)
    fin posBlock = some (mmT5B5 (mmT5BA B dst qc) side mn nh) ∧
      readBytes fin posBlock 104 8 = .ok (encodeLE 8 nh) ∧
      readBytes fin posBlock 41080 8 = readBytes s.mem posBlock 41080 8 := by
  dsimp only
  have h1 : (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)) posBlock
      = some (mmT5BA B dst qc) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, u8_ofNat_mod, encodeLE, IntTy.bytes, IntTy.u8]
  have h2 : ((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
      posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))) posBlock
      = some (mmT5B3 (mmT5BA B dst qc) side) := by
    rw [Mem.write_eq h1]
    simp [mmT5B3, encodeLE, IntTy.bytes, IntTy.u32]
  have h3 : (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
      posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
      posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))) posBlock
      = some (mmT5B4 (mmT5BA B dst qc) side mn) := by
    rw [Mem.write_eq h2]
    simp [mmT5B4, encodeLE, IntTy.bytes, IntTy.u32]
  have hL1 : (encodeLE (IntTy.u8).bytes qc).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  have hL4m : (encodeLE (IntTy.u32).bytes (mn + 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  have hL8 : (encodeLE (IntTy.u64).bytes nh).length = 8 := by
    simp [encodeLE, IntTy.bytes, IntTy.u64]
  have hA : (mmT5BA B dst qc).length = B.length := mmT5BA_length (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Mem.write_eq h3]
    simp [mmT5B5, encodeLE, IntTy.bytes, IntTy.u64]
  · have hfit4 : 104 + (encodeLE (IntTy.u64).bytes nh).length
        ≤ (mmT5B4 (mmT5BA B dst qc) side mn).length := by
      rw [mmT5B4_length (B := mmT5BA B dst qc) (side := side) (mn := mn) (by rw [hA]; omega)]
      rw [hL8]; omega
    rw [readBytes_write_window h3 hfit4 (by
      constructor
      · omega
      · rw [hL8]; omega)]
    have htake : List.take 8 (encodeLE IntTy.u64.bytes nh) = encodeLE 8 nh := by
      rw [List.take_of_length_le (by rw [hL8]; omega)]
      rw [show IntTy.u64.bytes = 8 by simp [IntTy.bytes, IntTy.u64]]
    rw [List.drop_zero, htake]
  · have hfit1 : dst + (encodeLE (IntTy.u8).bytes qc).length ≤ B.length := by
      rw [hL1]; omega
    have h1' : readBytes (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 :=
      readBytes_write_disjoint hpos hfit1 (Or.inr (by omega))
    have hfit2 : 96 + (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length ≤ (mmT5BA B dst qc).length := by
      rw [hA, hL4]; omega
    have h2' : readBytes (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)))) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 := by
      rw [readBytes_write_disjoint h1 hfit2 (Or.inr (by omega))]
      exact h1'
    have hfit3 : 100 + (encodeLE (IntTy.u32).bytes (mn + 1)).length ≤ (mmT5B3 (mmT5BA B dst qc) side).length := by
      rw [mmT5B3_length (by rw [hA]; omega), hL4m]; omega
    have h3' : readBytes ((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)))) posBlock 41080 8
        = readBytes s.mem posBlock 41080 8 := by
      rw [readBytes_write_disjoint h2 hfit3 (Or.inr (by omega))]
      exact h2'
    have hfit4' : 104 + (encodeLE (IntTy.u64).bytes nh).length ≤ (mmT5B4 (mmT5BA B dst qc) side mn).length := by
      rw [mmT5B4_length (B := mmT5BA B dst qc) (side := side) (mn := mn) (by rw [hA]; omega)]
      rw [hL8]; omega
    rw [readBytes_write_disjoint h3 hfit4' (Or.inr (by omega))]
    exact h3'

/-! ## The state at the end of the counters path -/

/-- State after the `mmTail5` counters path (king case). -/
def mmT5FS (s : State) (posBlock dst cidx side mn nh qc tc : Nat) : State :=
  { locals := (s.locals.upd 8 (.int IntTy.u64 nh)).upd 40 (u32 tc),
    mem := ((((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock (112 + cidx) (encodeLE (IntTy.u8).bytes dst)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
        posBlock 104 (encodeLE (IntTy.u64).bytes nh),
    ro := s.ro }

/-- State after the `mmTail5` counters path (non-king case). -/
def mmT5FS' (s : State) (posBlock dst side mn nh qc tc : Nat) : State :=
  { locals := (s.locals.upd 8 (.int IntTy.u64 nh)).upd 40 (u32 tc),
    mem := (((s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes qc)).write
        posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1))).write
        posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1))).write
        posBlock 104 (encodeLE (IntTy.u64).bytes nh),
    ro := s.ro }

theorem exec_mmT5Counters_store' {s : State} {posBlock moveBlock dst cidx side mn nh0 nh qc tc : Nat}
    {B Bmove Bz : Block} {q : Piece} {K : Keys}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hking : q.type = .king) (htc : tc = q.type.code)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board (.seq (.seq mmT5Type mmT5KingStore)
      (.seq mmT5Side (.seq mmT5MoveNum mmT5HashStore))))) .normal
      (mmT5FS s posBlock dst cidx side mn nh q.code tc) := by
  subst htc
  simpa [mmT5FS] using exec_mmT5Counters_store (q := q) hl0 hl1 h7 h5 hcidx hmove hBmove
    hdstVal hdst81 hne hro hpos hBlen hking h8 hZ hBz hBzl h64 hnh hside hside' hloadSide hmn hloadMn

theorem exec_mmT5Counters_skip' {s : State} {posBlock moveBlock dst cidx side mn nh0 nh qc tc : Nat}
    {B Bmove Bz : Block} {q : Piece} {K : Keys}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (h7 : s.locals 7 = some (u8 q.code))
    (h5 : s.locals 5 = some (u32 cidx)) (hcidx : cidx < 256)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hnking : q.type ≠ .king) (htc : tc = q.type.code)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board (.seq (.seq mmT5Type mmT5KingStore)
      (.seq mmT5Side (.seq mmT5MoveNum mmT5HashStore))))) .normal
      (mmT5FS' s posBlock dst side mn nh q.code tc) := by
  subst htc
  simpa [mmT5FS'] using exec_mmT5Counters_skip (q := q) hl0 hl1 h7 h5 hcidx hmove hBmove
    hdstVal hdst81 hne hro hpos hBlen hnking h8 hZ hBz hBzl h64 hnh hside hside' hloadSide hmn hloadMn




/-- Final state of the successful `mmTail5`: the history entry store. -/
def mmT5Final (sc : State) (posBlock hl b : Nat) : State :=
  { sc with
    locals := sc.locals.upd 44 (boolVal (b != 0)),
    mem := sc.mem.write posBlock (36984 + hl)
      (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) }

/-- The successful `mmTail5` when the promoted piece is a king. -/
theorem exec_mmTail5_success_king {s : State} {c : Color} {q : Piece}
    {posBlock moveBlock dst hl side mn nh0 nh b r a pr : Nat}
    {B Bmove Bz : Block} {K : Keys} {sc : State}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (hcp : q.type.canPromote = true)
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr))
    (hpr0 : pr ≠ 0)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hking : (⟨c, q.type.promote⟩ : Piece).type = .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨(⟨c, q.type.promote⟩ : Piece).code,
      pieceCode_lt32 ⟨c, q.type.promote⟩⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hcidxEq : cidx = c.idx)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hloadFS : EvE Gen.prog
      (mmT5FS (mmT5P6 s q.type c) posBlock dst cidx side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS (mmT5P6 s q.type c) posBlock dst cidx side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl cidx (encodeLE 8 nh))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS (mmT5P6 s q.type c) posBlock dst cidx side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl cidx (encodeLE 8 nh)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS (mmT5P6 s q.type c) posBlock dst cidx side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl cidx (encodeLE 8 nh)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS (mmT5P6 s q.type c) posBlock dst cidx side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl cidx (encodeLE 8 nh)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail5 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  subst cidx
  let q' : Piece := ⟨c, q.type.promote⟩
  have hnh' : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩ := by
    simpa [q'] using hnh
  have hking' : q'.type = .king := by simpa [q'] using hking
  have hci : c.idx < 2 := color_idx_lt c
  have hL1 : (encodeLE (IntTy.u8).bytes q'.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  -- promotion
  have hProm := exec_mmT5Promote_some (s := s) (q := q) (c := c) (pr := pr)
    h5 h7 hcp hprom hpr0
  let s1 : State := mmT5P6 s q.type c
  have hmems1 : s1.mem = s.mem := by simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1]
  have hros1 : s1.ro = false := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, hro]
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl0]
  have hl1s1 : s1.locals 1 = some (posPtr' moveBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl1]
  have h7s1 : s1.locals 7 = some (u8 q'.code) := by
    simp [s1, q', mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd]
  have h8s1 : s1.locals 8 = some (.int IntTy.u64 nh0) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, h8]
  have hdstS1 : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1s1 (by rw [hmems1]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- hash
  have hHash := exec_mmT5Hash (s := s1) (dst := dst) (pc := q'.code) (nh0 := nh0)
    (K := K) (B := Bz) hZ hBz hBzl hdstS1 h7s1 h8s1 hdst81 (pieceCode_lt32 q') h64
  let sH : State :=
    { s1 with
      locals := s1.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) }
  have h8H : sH.locals 8 = some (.int IntTy.u64 nh) := by
    have hX : sH.locals 8 = some (.int IntTy.u64
      (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) := by simp [sH, Locals.upd]
    rw [hX, hnh]
  have hl0H : sH.locals 0 = some (posPtr' posBlock) := by simp [sH, Locals.upd, hl0s1]
  have h7H : sH.locals 7 = some (u8 q'.code) := by simp [sH, Locals.upd, h7s1]
  have hmemsH : sH.mem = s.mem := by simp [sH]; exact hmems1
  have hdstH : EvE Gen.prog sH (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
    EvE_load_field_congr (s := s1) (s' := sH) (k := 1) rfl (by simp [sH, Locals.upd]) hdstS1
  -- board
  have hBoard := exec_mmT5Board (s := sH) (posBlock := posBlock) (dst := dst)
    (v := q'.code) (B := B) hl0H h7H hdstH (by simp [sH]; exact hros1) (by simp [sH]; exact hpos)
    (by omega)
  let sB : State := { sH with mem := sH.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code) }
  have hB1 : sB.mem posBlock = some (mmT5BA B dst q'.code) := by simpa [sB, mmT5BA] using hBoard.2
  have hB1len : (mmT5BA B dst q'.code).length = B.length := mmT5BA_length (by omega)
  have h7B : sB.locals 7 = some (u8 q'.code) := by simp [sB]; exact h7H
  -- type
  have hType := exec_mmT5Type (s := sB) (q := q') h7B
  let sK : State := { sB with locals := sB.locals.upd 40 (u32 q'.type.code) }
  have hl0K : sK.locals 0 = some (posPtr' posBlock) := by simp [sK]; exact hl0H
  have h5K : sK.locals 5 = some (u32 c.idx) := by
    simpa [sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd] using h5
  have h40K : sK.locals 40 = some (u32 8) := by
    have hcode8 : q'.type.code = 8 := by rw [hking']; rfl
    simp [sK, Locals.upd, hcode8]
  have hl1K : sK.locals 1 = some (posPtr' moveBlock) := by simp [sK]; exact hl1s1
  have hmoveK : sK.mem moveBlock = s.mem moveBlock := by
    show (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code)) moveBlock = _
    rw [Mem.write_ne (Ne.symm hne)]
  have hdstK : EvE Gen.prog sK (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1K (by rw [hmoveK]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- king
  have hKing := exec_mmT5KingStore_store (s := sK) (posBlock := posBlock) (cidx := c.idx)
    (dst := dst) (B := mmT5BA B dst q'.code)
    h40K h5K hl0K hdstK (by simp [sK]; exact hros1) (by simpa [sK] using hB1)
    (by have := color_idx_lt c; rw [hB1len]; omega)
  let sKK : State := { sK with mem := sK.mem.write posBlock (112 + c.idx) (encodeLE (IntTy.u8).bytes dst) }
  have hB2 : sKK.mem posBlock = some (mmT5BB B dst q'.code c.idx) := by
    simpa [sKK, mmT5BB] using hKing.2
  have hB2len : (mmT5BB B dst q'.code c.idx).length = B.length :=
    mmT5BB_length (by omega) (by omega)
  -- side
  have hl0KK : sKK.locals 0 = some (posPtr' posBlock) := by simp [sKK]; exact hl0K
  have hroKK : sKK.ro = false := by simp [sKK]; exact hros1
  have hside0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadSide
  have hbs1 : (encodeLE (IntTy.u8).bytes q'.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hbs1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hsz32 : (Ty.int ⟨32, false⟩).size = 4 := rfl
  have hside1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 96)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hside0
  have hside2 := load_ptr_write_disjoint
    (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code))
    (b := posBlock) (o := 112 + c.idx) (off := 96)
    (bs := encodeLE (IntTy.u8).bytes dst) (B := mmT5BA B dst q'.code)
    (ty := .int ⟨32, false⟩) hB1 (by rw [hB1len]; omega) (Or.inl (by rw [hsz32]; omega)) hside1
  have hloadSideKK : EvE Gen.prog sKK (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    ev_load0_of_load hl0KK hB2 (by rw [hB2len]; omega) hside2
  have hSide := exec_mmT5Side (s := sKK) (posBlock := posBlock) (side := side)
    (B := mmT5BB B dst q'.code c.idx) hl0KK hroKK hB2 (by rw [hB2len]; omega)
    hside hside' hloadSideKK
  let sS : State := { sKK with mem := sKK.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) }
  have hB3 : sS.mem posBlock = some (mmT5B3 (mmT5BB B dst q'.code c.idx) side) := by
    simpa [sS, mmT5B3] using hSide.2
  have hB3len : (mmT5B3 (mmT5BB B dst q'.code c.idx) side).length = B.length := by
    rw [mmT5B3_length (by rw [hB2len]; omega), hB2len]
  -- move number
  have hl0S : sS.locals 0 = some (posPtr' posBlock) := by simp [sS]; exact hl0KK
  have hroS : sS.ro = false := by simp [sS]; exact hroKK
  have hmn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hmn1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 100)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hmn0
  have hmn2 := load_ptr_write_disjoint
    (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code))
    (b := posBlock) (o := 112 + c.idx) (off := 100)
    (bs := encodeLE (IntTy.u8).bytes dst) (B := mmT5BA B dst q'.code)
    (ty := .int ⟨32, false⟩) hB1 (by rw [hB1len]; omega) (Or.inl (by rw [hsz32]; omega)) hmn1
  have hmn3 := load_ptr_write_disjoint
    (m := (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code)).write
      posBlock (112 + c.idx) (encodeLE (IntTy.u8).bytes dst))
    (b := posBlock) (o := 96) (off := 100)
    (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) (B := mmT5BB B dst q'.code c.idx)
    (ty := .int ⟨32, false⟩) hB2 (by rw [hB2len]; omega)
    (Or.inr (by rw [hL4]; omega)) hmn2
  have hloadMnS : EvE Gen.prog sS (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0S hB3 (by rw [hB3len]; omega) hmn3
  have hMoveNum := exec_mmT5MoveNum (s := sS) (posBlock := posBlock) (mn := mn)
    (B := mmT5B3 (mmT5BB B dst q'.code c.idx) side) hl0S hroS hB3 (by rw [hB3len]; omega)
    hmn hloadMnS
  let sMN : State := { sS with mem := sS.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) }
  have hB4 : sMN.mem posBlock = some (mmT5B4 (mmT5BB B dst q'.code c.idx) side mn) := by
    simpa [sMN, mmT5B4] using hMoveNum.2
  have hB4len : (mmT5B4 (mmT5BB B dst q'.code c.idx) side mn).length = B.length := by
    rw [mmT5B4_length (by rw [hB2len]; omega), hB2len]
  -- hash store
  have hl0MN : sMN.locals 0 = some (posPtr' posBlock) := by simp [sMN]; exact hl0S
  have hroMN : sMN.ro = false := by simp [sMN]; exact hroS
  have h8MN : sMN.locals 8 = some (.int IntTy.u64 nh) := by simp [sMN]; exact h8H
  have hHashStore := exec_mmT5HashStore (s := sMN) (posBlock := posBlock) (nh := nh)
    (B := mmT5B4 (mmT5BB B dst q'.code c.idx) side mn) hl0MN hroMN hB4 (by rw [hB4len]; omega) h8MN
  let sFS : State :=
    { sMN with mem := sMN.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes nh) }
  have hB5 : sFS.mem posBlock = some (mmT5B5 (mmT5BB B dst q'.code c.idx) side mn nh) := by
    simpa [sFS, mmT5B5] using hHashStore.2
  have hB5len : (mmT5B5 (mmT5BB B dst q'.code c.idx) side mn nh).length = B.length := by
    rw [mmT5B5_length (by rw [hB2len]; omega), hB2len]
  have hsFS : sFS = mmT5FS (mmT5P6 s q.type c) posBlock dst c.idx side mn nh q'.code q'.type.code := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5FS, mmT5P6, mmT5P5, mmT5P4, mmT5P3,
      mmT5P2, mmT5P1, Locals.upd, hros1, hnh']
  -- history
  have hl0FS : sFS.locals 0 = some (posPtr' posBlock) := by simp [sFS]; exact hl0MN
  have hroFS : sFS.ro = false := by simp [sFS]; exact hroMN
  have h3FS : sFS.locals 3 = some (u32 a) := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h3]
  have h2FS : sFS.locals 2 = some (u32 r) := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h2]
  have h5FS : sFS.locals 5 = some (u32 c.idx) := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h5]
  have hloadFS' : EvE Gen.prog sFS (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl) := by
    -- the FS state is the same as mmT5FS's
    rw [hsFS]
    exact hloadFS
  have hhashFS : readBytes sFS.mem posBlock 104 8 = .ok (encodeLE 8 nh) := by
    rw [hsFS]
    have hblk := mmT5CountersBlock_store (s := s1) (B := B) (dst := dst) (cidx := c.idx)
      (side := side) (mn := mn) (nh := nh) (qc := q'.code)
      (by rw [hmems1]; exact hpos) hdst81 (by have := color_idx_lt c; omega) hBlen
    exact hblk.2.1
  have hHash'' : ExS Gen.prog s1 mmT5Hash .normal sH := by simpa [sH] using hHash
  have hBoard'' : ExS Gen.prog sH mmT5Board .normal sB := by simpa [sB] using hBoard.1
  have hType'' : ExS Gen.prog sB mmT5Type .normal sK := by simpa [sK] using hType
  have hKing'' : ExS Gen.prog sK mmT5KingStore .normal sKK := by simpa [sKK] using hKing.1
  have hSide'' : ExS Gen.prog sKK mmT5Side .normal sS := by simpa [sS] using hSide.1
  have hMoveNum'' : ExS Gen.prog sS mmT5MoveNum .normal sMN := by simpa [sMN] using hMoveNum.1
  have hHashStore'' : ExS Gen.prog sMN mmT5HashStore .normal sFS := by simpa [sFS] using hHashStore.1
  rw [← hsFS] at hcall hmem hl0c h41c
  have hHist := exec_mmT5HistRet_true (s := sFS) (B := mmT5B5 (mmT5BB B dst q'.code c.idx) side mn nh)
    (hashBytes := encodeLE 8 nh) (hl := hl) (cidx := c.idx) (b := b) (r := r) (a := a)
    hl0FS hroFS hB5 (by rw [hB5len]; omega)
    h3FS ha ha32 h5FS (by have := color_idx_lt c; omega) hloadFS' hhl hlt hhashFS (by simp [encodeLE])
    h2FS hr hr32 hcall hmem hl0c h41c hroc h43 hb
  -- assembly
  have hAll : ExS Gen.prog s (.seq mmT5Promote (.seq mmT5Hash (.seq mmT5Board
      (.seq (.seq mmT5Type mmT5KingStore) (.seq mmT5Side (.seq mmT5MoveNum
        (.seq mmT5HashStore (.seq mmT5HistIte mmT5Ret))))))))
      (.ret (some true8)) (mmT5Final sc posBlock hl b) :=
    ExS.seq hProm (ExS.seq hHash'' (ExS.seq hBoard'' (ExS.seq (ExS.seq hType'' hKing'')
      (ExS.seq hSide'' (ExS.seq hMoveNum'' (ExS.seq hHashStore'' hHist))))))
  simpa [mmTail5_decomp, mmT5Rest, mmT5Final] using hAll





/-- The successful `mmTail5` when the promoted piece is not a king. -/
theorem exec_mmTail5_success_skip {s : State} {c : Color} {q : Piece}
    {posBlock moveBlock dst hl side mn nh0 nh b r a pr : Nat}
    {B Bmove Bz : Block} {K : Keys} {sc : State}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (hcp : q.type.canPromote = true)
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr))
    (hpr0 : pr ≠ 0)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hnking : (⟨c, q.type.promote⟩ : Piece).type ≠ .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨(⟨c, q.type.promote⟩ : Piece).code,
      pieceCode_lt32 ⟨c, q.type.promote⟩⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 s q.type c) posBlock dst side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 s q.type c) posBlock dst side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nh))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS' (mmT5P6 s q.type c) posBlock dst side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nh)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS' (mmT5P6 s q.type c) posBlock dst side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nh)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS' (mmT5P6 s q.type c) posBlock dst side mn nh
        (⟨c, q.type.promote⟩ : Piece).code (⟨c, q.type.promote⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nh)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail5 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  let q' : Piece := ⟨c, q.type.promote⟩
  have hnh' : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩ := by
    simpa [q'] using hnh
  have hnking' : q'.type ≠ .king := by simpa [q'] using hnking
  have hci : c.idx < 2 := color_idx_lt c
  have hL1 : (encodeLE (IntTy.u8).bytes q'.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  -- promotion
  have hProm := exec_mmT5Promote_some (s := s) (q := q) (c := c) (pr := pr)
    h5 h7 hcp hprom hpr0
  let s1 : State := mmT5P6 s q.type c
  have hmems1 : s1.mem = s.mem := by simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1]
  have hros1 : s1.ro = false := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, hro]
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl0]
  have hl1s1 : s1.locals 1 = some (posPtr' moveBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl1]
  have h7s1 : s1.locals 7 = some (u8 q'.code) := by
    simp [s1, q', mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd]
  have h8s1 : s1.locals 8 = some (.int IntTy.u64 nh0) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, h8]
  have hdstS1 : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1s1 (by rw [hmems1]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- hash
  have hHash := exec_mmT5Hash (s := s1) (dst := dst) (pc := q'.code) (nh0 := nh0)
    (K := K) (B := Bz) hZ hBz hBzl hdstS1 h7s1 h8s1 hdst81 (pieceCode_lt32 q') h64
  let sH : State :=
    { s1 with
      locals := s1.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) }
  have h8H : sH.locals 8 = some (.int IntTy.u64 nh) := by
    have hX : sH.locals 8 = some (.int IntTy.u64
      (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) := by simp [sH, Locals.upd]
    rw [hX, hnh]
  have hl0H : sH.locals 0 = some (posPtr' posBlock) := by simp [sH, Locals.upd, hl0s1]
  have h7H : sH.locals 7 = some (u8 q'.code) := by simp [sH, Locals.upd, h7s1]
  have hdstH : EvE Gen.prog sH (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
    EvE_load_field_congr (s := s1) (s' := sH) (k := 1) rfl (by simp [sH, Locals.upd]) hdstS1
  -- board
  have hBoard := exec_mmT5Board (s := sH) (posBlock := posBlock) (dst := dst)
    (v := q'.code) (B := B) hl0H h7H hdstH (by simp [sH]; exact hros1) (by simp [sH]; exact hpos)
    (by omega)
  let sB : State := { sH with mem := sH.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code) }
  have hB1 : sB.mem posBlock = some (mmT5BA B dst q'.code) := by simpa [sB, mmT5BA] using hBoard.2
  have hB1len : (mmT5BA B dst q'.code).length = B.length := mmT5BA_length (by omega)
  have h7B : sB.locals 7 = some (u8 q'.code) := by simp [sB]; exact h7H
  -- type
  have hType := exec_mmT5Type (s := sB) (q := q') h7B
  let sK : State := { sB with locals := sB.locals.upd 40 (u32 q'.type.code) }
  have hl0K : sK.locals 0 = some (posPtr' posBlock) := by simp [sK]; exact hl0H
  have h40K : sK.locals 40 = some (u32 q'.type.code) := by simp [sK, Locals.upd]
  have htc : q'.type.code ≠ 8 := fun h => hnking' (eq_king_of_code h)
  have htc32 : q'.type.code < 2 ^ 32 := by
    have hlt := piece_code_lt q'
    have hle : q'.type.code ≤ q'.code := by cases q' with
      | mk cc t => simp [Piece.code]
    omega
  have hKing := exec_mmT5KingStore_skip (s := sK) (tc := q'.type.code) h40K htc32 htc
  -- side
  have hl0KK : sK.locals 0 = some (posPtr' posBlock) := hl0K
  have hroKK : sK.ro = false := by simp [sK]; exact hros1
  have hside0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadSide
  have hside1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 96)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hL1]; omega) (Or.inr (by rw [hL1]; omega)) hside0
  have hloadSideKK : EvE Gen.prog sK (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    ev_load0_of_load hl0KK hB1 (by rw [hB1len]; omega) hside1
  have hSide := exec_mmT5Side (s := sK) (posBlock := posBlock) (side := side)
    (B := mmT5BA B dst q'.code) hl0KK hroKK hB1 (by rw [hB1len]; omega)
    hside hside' hloadSideKK
  let sS : State := { sK with mem := sK.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) }
  have hB3 : sS.mem posBlock = some (mmT5B3 (mmT5BA B dst q'.code) side) := by
    simpa [sS, mmT5B3] using hSide.2
  have hB3len : (mmT5B3 (mmT5BA B dst q'.code) side).length = B.length := by
    rw [mmT5B3_length (by rw [hB1len]; omega), hB1len]
  -- move number
  have hl0S : sS.locals 0 = some (posPtr' posBlock) := by simp [sS]; exact hl0KK
  have hroS : sS.ro = false := by simp [sS]; exact hroKK
  have hmn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hmn1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 100)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hL1]; omega) (Or.inr (by rw [hL1]; omega)) hmn0
  have hmn3 := load_ptr_write_disjoint
    (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code))
    (b := posBlock) (o := 96) (off := 100)
    (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) (B := mmT5BA B dst q'.code)
    (ty := .int ⟨32, false⟩) hB1 (by rw [hB1len]; omega)
    (Or.inr (by rw [hL4]; omega)) hmn1
  have hloadMnS : EvE Gen.prog sS (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0S hB3 (by rw [hB3len]; omega) hmn3
  have hMoveNum := exec_mmT5MoveNum (s := sS) (posBlock := posBlock) (mn := mn)
    (B := mmT5B3 (mmT5BA B dst q'.code) side) hl0S hroS hB3 (by rw [hB3len]; omega)
    hmn hloadMnS
  let sMN : State := { sS with mem := sS.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) }
  have hB4 : sMN.mem posBlock = some (mmT5B4 (mmT5BA B dst q'.code) side mn) := by
    simpa [sMN, mmT5B4] using hMoveNum.2
  have hB4len : (mmT5B4 (mmT5BA B dst q'.code) side mn).length = B.length := by
    rw [mmT5B4_length (by rw [hB1len]; omega), hB1len]
  -- hash store
  have hl0MN : sMN.locals 0 = some (posPtr' posBlock) := by simp [sMN]; exact hl0S
  have hroMN : sMN.ro = false := by simp [sMN]; exact hroS
  have h8MN : sMN.locals 8 = some (.int IntTy.u64 nh) := by simp [sMN]; exact h8H
  have hHashStore := exec_mmT5HashStore (s := sMN) (posBlock := posBlock) (nh := nh)
    (B := mmT5B4 (mmT5BA B dst q'.code) side mn) hl0MN hroMN hB4 (by rw [hB4len]; omega) h8MN
  let sFS : State :=
    { sMN with mem := sMN.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes nh) }
  have hB5 : sFS.mem posBlock = some (mmT5B5 (mmT5BA B dst q'.code) side mn nh) := by
    simpa [sFS, mmT5B5] using hHashStore.2
  have hB5len : (mmT5B5 (mmT5BA B dst q'.code) side mn nh).length = B.length := by
    rw [mmT5B5_length (by rw [hB1len]; omega), hB1len]
  have hsFS : sFS = mmT5FS' (mmT5P6 s q.type c) posBlock dst side mn nh q'.code q'.type.code := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5FS', mmT5P6, mmT5P5, mmT5P4, mmT5P3,
      mmT5P2, mmT5P1, Locals.upd, hros1, hnh']
  -- history
  have hl0FS : sFS.locals 0 = some (posPtr' posBlock) := by simp [sFS]; exact hl0MN
  have hroFS : sFS.ro = false := by simp [sFS]; exact hroMN
  have h3FS : sFS.locals 3 = some (u32 a) := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h3]
  have h2FS : sFS.locals 2 = some (u32 r) := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h2]
  have h5FS : sFS.locals 5 = some (u32 c.idx) := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h5]
  rw [← hsFS] at hcall hmem hl0c h41c
  have hloadFS' : EvE Gen.prog sFS (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl) := by
    rw [hsFS]
    exact hloadFS
  have hhashFS : readBytes sFS.mem posBlock 104 8 = .ok (encodeLE 8 nh) := by
    rw [hsFS]
    have hblk := mmT5CountersBlock_skip (s := s1) (B := B) (dst := dst) (cidx := c.idx)
      (side := side) (mn := mn) (nh := nh) (qc := q'.code)
      (by rw [hmems1]; exact hpos) hdst81 hBlen
    exact hblk.2.1
  have hHist := exec_mmT5HistRet_true (s := sFS) (B := mmT5B5 (mmT5BA B dst q'.code) side mn nh)
    (hashBytes := encodeLE 8 nh) (hl := hl) (cidx := c.idx) (b := b) (r := r) (a := a)
    hl0FS hroFS hB5 (by rw [hB5len]; omega)
    h3FS ha ha32 h5FS (by omega) hloadFS' hhl hlt hhashFS (by simp [encodeLE])
    h2FS hr hr32 hcall hmem hl0c h41c hroc h43 hb
  -- assembly
  have hAll : ExS Gen.prog s (.seq mmT5Promote (.seq mmT5Hash (.seq mmT5Board
      (.seq (.seq mmT5Type mmT5KingStore) (.seq mmT5Side (.seq mmT5MoveNum
        (.seq mmT5HashStore (.seq mmT5HistIte mmT5Ret))))))))
      (.ret (some true8)) (mmT5Final sc posBlock hl b) :=
    ExS.seq hProm (ExS.seq hHash (ExS.seq hBoard.1 (ExS.seq (ExS.seq hType hKing)
      (ExS.seq hSide.1 (ExS.seq hMoveNum.1 (ExS.seq hHashStore.1 hHist))))))
  simpa [mmTail5_decomp, mmT5Rest, mmT5Final] using hAll


/-! ## `mmTail4`: the branch selection with an arbitrary outcome -/

/-- Branch on `is_drop` for any outcome (generalizes `exec_mmBranch`). -/
theorem exec_mmBranch' {s : State} {isdrop : Nat} {o : Outcome} {s1 : State}
    (h6 : s.locals 6 = some (u8 isdrop))
    (hbranch : ExS Gen.prog s (if (isdrop != 0) then bDrop else bNormal) o s1) :
    ExS Gen.prog s (.ite (.var 6) bDrop bNormal) o s1 := by
  apply ExS.ite (vc := u8 isdrop) (bc := (isdrop != 0)) (EvE.var h6)
  · simp [truthy, u8]
  · simpa using hbranch

/-- A rejecting branch makes `mmTail4` return immediately. -/
theorem exec_mmTail4_ret {s : State} {isdrop : Nat} {s1 : State} {v : Val}
    (h6 : s.locals 6 = some (u8 isdrop))
    (hbranch : ExS Gen.prog s (if (isdrop != 0) then bDrop else bNormal) (.ret (some v)) s1) :
    ExS Gen.prog s mmTail4 (.ret (some v)) s1 := by
  rw [mmTail4_decomp]
  exact ExS.seq_ret (exec_mmBranch' h6 hbranch)

/-! ## Facts about the `bNormal` tail states -/

/-- Locals and memory of the non-capturing tail state. -/
theorem bNtNoCap_facts {s : State} {nh : Nat} {m' : Mem} :
    (bNtNoCap s nh m').locals 0 = s.locals 0 ∧
    (bNtNoCap s nh m').locals 2 = s.locals 2 ∧
    (bNtNoCap s nh m').locals 3 = s.locals 3 ∧
    (bNtNoCap s nh m').locals 5 = s.locals 5 ∧
    (bNtNoCap s nh m').locals 7 = s.locals 7 ∧
    (bNtNoCap s nh m').locals 8 = some (.int IntTy.u64 nh) ∧
    (bNtNoCap s nh m').mem = m' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtNoCap, bNtN3, bNtN2, bNtN1, Locals.upd]

/-- Locals and memory of the capturing tail state. -/
theorem bNtCap_facts {s : State} {rc : Nat} {r : Piece} {i : Fin 7}
    {nh1 nh2 lv nh3 : Nat} {m : Mem} :
    (bNtCap s rc r i nh1 nh2 lv nh3 m).locals 0 = s.locals 0 ∧
    (bNtCap s rc r i nh1 nh2 lv nh3 m).locals 2 = s.locals 2 ∧
    (bNtCap s rc r i nh1 nh2 lv nh3 m).locals 3 = s.locals 3 ∧
    (bNtCap s rc r i nh1 nh2 lv nh3 m).locals 5 = s.locals 5 ∧
    (bNtCap s rc r i nh1 nh2 lv nh3 m).locals 7 = s.locals 7 ∧
    (bNtCap s rc r i nh1 nh2 lv nh3 m).locals 8 = some (.int IntTy.u64 nh3) ∧
    (bNtCap s rc r i nh1 nh2 lv nh3 m).mem = m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1, bNormal9S5,
      bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, Locals.upd]

/-! ## Position-block facts after the `bNormal` tail stores -/

/-- A successful byte store through `store` rewrites the block at the stored
    offset. -/
theorem block_of_store_u8 {m : Mem} {b o v : Nat} {B : Block} {m' : Mem}
    (hpos : m b = some B) (ho : o < B.length)
    (hstore : store m (.int ⟨8, false⟩) (.ptr b o) (u8 v) = .ok m') :
    m' b = some (B.take o ++ [UInt8.ofNat v] ++ B.drop (o + 1)) := by
  have hw : writeBytes m b o (encodeLE (IntTy.u8).bytes v) = .ok m' := hstore
  have hfit : o + (encodeLE (IntTy.u8).bytes v).length ≤ B.length := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]; omega
  rw [writeBytes_ok hpos hfit] at hw
  have hm : m' = m.write b o (encodeLE (IntTy.u8).bytes v) := by
    have h := hw
    simp only [Res.ok.injEq] at h
    exact h.symm
  rw [hm, Mem.write_eq hpos]
  congr 1
  simp [encodeLE, IntTy.bytes, IntTy.u8, u8_ofNat_mod]

/-- A successful `u8` store is exactly a `Mem.write`. -/
theorem mem_of_store_u8 {m : Mem} {b o v : Nat} {m' : Mem}
    (hstore : store m (.int ⟨8, false⟩) (.ptr b o) (u8 v) = .ok m') :
    m' = m.write b o (encodeLE (IntTy.u8).bytes v) := by
  have hw : writeBytes m b o (encodeLE (IntTy.u8).bytes v) = .ok m' := hstore
  cases hb : m b with
  | none => simp [writeBytes, hb] at hw
  | some blk =>
      simp only [writeBytes, hb] at hw
      split at hw
      · simp only [Res.ok.injEq] at hw
        rw [← hw]
        simp [Mem.write, hb]
      · simp at hw

/-- The non-capturing tail's final block (`board[src] = 0`). -/
theorem bNtNoCap_block {s : State} {posBlock src : Nat} {B : Block} {m' : Mem}
    (hpos : s.mem posBlock = some B) (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m') :
    m' posBlock = some (B.take src ++ [UInt8.ofNat 0] ++ B.drop (src + 1)) :=
  block_of_store_u8 (o := src) (v := 0) hpos hsrc hstore

/-- The capturing tail's hand store. -/
theorem bNtCap_block2 {s : State} {posBlock hoff blk : Nat} {B : Block} {m2 : Mem}
    (hpos : s.mem posBlock = some B) (hfit : 81 + hoff < B.length)
    (hstore2 : store s.mem (.int ⟨8, false⟩) (.ptr posBlock (81 + hoff)) (u8 blk) = .ok m2) :
    m2 posBlock = some
      (B.take (81 + hoff) ++ [UInt8.ofNat blk] ++ B.drop (81 + hoff + 1)) :=
  block_of_store_u8 (o := 81 + hoff) (v := blk) hpos hfit hstore2

/-- The capturing tail's final block (`board[src] = 0`). -/
theorem bNtCap_block {s : State} {posBlock src : Nat} {B2 : Block} {m2 m3 : Mem}
    (hpos2 : m2 posBlock = some B2) (hsrc : src < B2.length)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m3) :
    m3 posBlock = some (B2.take src ++ [UInt8.ofNat 0] ++ B2.drop (src + 1)) :=
  block_of_store_u8 (o := src) (v := 0) hpos2 hsrc hstore3

/-! ## Loads surviving the `bNormal` tail writes -/

/-- A load survives two writes to windows disjoint from the read. -/
theorem load_write_two {m : Mem} {b o1 o2 off : Nat} {bs1 bs2 : Block} {ty : Ty} {v : Val}
    {B B1 : Block}
    (h : load m ty (.ptr b off) = .ok v)
    (hb : m b = some B) (hfit1 : o1 + bs1.length ≤ B.length)
    (hb1 : (m.write b o1 bs1) b = some B1) (hfit2 : o2 + bs2.length ≤ B1.length)
    (hdisj1 : off + ty.size ≤ o1 ∨ o1 + bs1.length ≤ off)
    (hdisj2 : off + ty.size ≤ o2 ∨ o2 + bs2.length ≤ off) :
    load ((m.write b o1 bs1).write b o2 bs2) ty (.ptr b off) = .ok v :=
  load_ptr_write_disjoint hb1 hfit2 hdisj2 (load_ptr_write_disjoint hb hfit1 hdisj1 h)

/-- A `u32`/`u64` field load at offset 96 or 100 survives the capturing tail's
    hand and `board[src]` writes. -/
theorem bNtCap_ev_load {s : State} {posBlock src hoff lv lvS rc nh1 nh2 nh3 : Nat}
    {r : Piece} {i : Fin 7} {B B2 : Block} {m2 m3 : Mem}
    {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hfit1 : 81 + hoff < B.length) (hhoff : hoff < 15)
    (hstore2 : store s.mem (.int ⟨8, false⟩) (.ptr posBlock (81 + hoff)) (u8 lvS) = .ok m2)
    (hB2len : (B.take (81 + hoff) ++ [UInt8.ofNat lvS] ++ B.drop (81 + hoff + 1)).length = B.length)
    (hsrc : src < B.length) (hsrc81 : src < 81)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m3)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (h : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (bNtCap s rc r i nh1 nh2 lv nh3 m3) (.load ty (.field (.var 0) off)) v := by
  have hb1 := bNtCap_block2 (hoff := hoff) hpos hfit1 hstore2
  have hm2 := mem_of_store_u8 (b := posBlock) (o := 81 + hoff) (v := lvS) hstore2
  have hm3 := mem_of_store_u8 (b := posBlock) (o := src) (v := 0) hstore3
  have hb2 := bNtCap_block (s := s)
    (B2 := B.take (81 + hoff) ++ [UInt8.ofNat lvS] ++ B.drop (81 + hoff + 1))
    hb1 (by rw [hB2len]; exact hsrc) hstore3
  rw [hm2] at hb1
  have hl0' : s.locals 0 = some (posPtr' posBlock) := hl0
  have h0 : load s.mem ty (.ptr posBlock off) = .ok v :=
    EvE.load_field0_eq hl0 hpos (by omega) h
  have h1 := load_ptr_write_disjoint (B := B) (m := s.mem) (b := posBlock)
    (o := 81 + hoff) (off := off) (bs := encodeLE (IntTy.u8).bytes lvS) (ty := ty) hpos
    (by simp [encodeLE, IntTy.bytes, IntTy.u8]; omega)
    (Or.inr (by rcases hOff with rfl | rfl <;> simp [encodeLE, IntTy.bytes, IntTy.u8] <;> omega)) h0
  have h2 := load_ptr_write_disjoint
    (B := B.take (81 + hoff) ++ [UInt8.ofNat lvS] ++ B.drop (81 + hoff + 1))
    (m := s.mem.write posBlock (81 + hoff) (encodeLE (IntTy.u8).bytes lvS))
    (b := posBlock) (o := src) (off := off) (bs := encodeLE (IntTy.u8).bytes 0) (ty := ty)
    hb1 (by rw [hB2len]; simp [encodeLE, IntTy.bytes, IntTy.u8]; omega)
    (Or.inr (by rcases hOff with rfl | rfl <;> simp [encodeLE, IntTy.bytes, IntTy.u8] <;> omega)) h1
  have hl0T : (bNtCap s rc r i nh1 nh2 lvS nh3 m3).locals 0 = some (posPtr' posBlock) := by
    rw [bNtCap_facts.1]; exact hl0'
  have hB3len : ((B.take (81 + hoff) ++ [UInt8.ofNat lvS] ++ B.drop (81 + hoff + 1)).take src ++
      [UInt8.ofNat 0] ++ (B.take (81 + hoff) ++ [UInt8.ofNat lvS] ++ B.drop (81 + hoff + 1)).drop (src + 1)).length
      = B.length := by
    have := take_append_drop_length (B := B.take (81 + hoff) ++ [UInt8.ofNat lvS] ++ B.drop (81 + hoff + 1))
      (o := src) (k := 1) (X := [UInt8.ofNat 0]) (by simp) (by rw [hB2len]; omega)
    rw [this, hB2len]
  rw [hm3] at hb2
  rw [hm2] at hb2
  rw [hm3, hm2]
  exact ev_load0_of_load hl0T hb2 (by rw [hB3len]; omega) h2

/-- The same load survives the non-capturing tail's `board[src]` write. -/
theorem bNtNoCap_ev_load {s : State} {posBlock src nh : Nat} {B : Block} {m' : Mem}
    {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length) (hsrc : src < B.length)
    (hsrc81 : src < 81)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m')
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (h : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (bNtNoCap s nh m') (.load ty (.field (.var 0) off)) v := by
  have hb := bNtNoCap_block hpos hsrc hstore
  have h0 : load s.mem ty (.ptr posBlock off) = .ok v :=
    EvE.load_field0_eq hl0 hpos (by omega) h
  have h1 := load_ptr_write_disjoint (B := B) (m := s.mem) (b := posBlock)
    (o := src) (off := off) (bs := encodeLE (IntTy.u8).bytes 0) (ty := ty) hpos
    (by simp [encodeLE, IntTy.bytes, IntTy.u8]; omega)
    (Or.inr (by rcases hOff with rfl | rfl <;> simp [encodeLE, IntTy.bytes, IntTy.u8] <;> omega)) h0
  have hl0T : (bNtNoCap s nh m').locals 0 = some (posPtr' posBlock) := by
    rw [bNtNoCap_facts.1]; exact hl0
  have hB3len : (B.take src ++ [UInt8.ofNat 0] ++ B.drop (src + 1)).length = B.length :=
    take_append_drop_length (B := B) (o := src) (k := 1) (X := [UInt8.ofNat 0]) (by simp) (by omega)
  have hm := mem_of_store_u8 hstore
  have hb' := hb
  rw [hm] at hb'
  rw [hm]
  exact ev_load0_of_load hl0T hb' (by rw [hB3len]; omega) h1

/-- Non-promoting move: the promotion sub-block is a no-op, so the rest of
    `mmTail5` runs from the entry state. -/
theorem exec_mmTail5_zero {s : State} {r : Outcome} {sF : State}
    (hprom0 : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0))
    (hrest : ExS Gen.prog s mmT5Rest r sF) :
    ExS Gen.prog s mmTail5 r sF := by
  rw [mmTail5_decomp]
  exact ExS.seq (exec_mmT5Promote_zero hprom0) hrest



theorem exec_mmT5Rest_skip {s : State} {c : Color} {q : Piece}
    {posBlock moveBlock dst hl side mn nh0 nh b r a pr : Nat}
    {B Bmove Bz : Block} {K : Keys} {sc : State}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hnking : q.type ≠ .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code,
      pieceCode_lt32 q⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hloadFS : EvE Gen.prog
      (mmT5FS' s posBlock dst side mn nh
        q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' s posBlock dst side mn nh
        q.code q.type.code)
        posBlock hl c.idx (encodeLE 8 nh))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS' s posBlock dst side mn nh
        q.code q.type.code)
        posBlock hl c.idx (encodeLE 8 nh)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS' s posBlock dst side mn nh
        q.code q.type.code)
        posBlock hl c.idx (encodeLE 8 nh)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS' s posBlock dst side mn nh
        q.code q.type.code)
        posBlock hl c.idx (encodeLE 8 nh)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5Rest (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  let q' : Piece := q
  have hnh' : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩ := hnh
  have hnking' : q'.type ≠ .king := hnking
  have hci : c.idx < 2 := color_idx_lt c
  have hL1 : (encodeLE (IntTy.u8).bytes q'.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  -- promotion
  let s1 : State := s
  have hmems1 : s1.mem = s.mem := by simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1]
  have hros1 : s1.ro = false := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, hro]
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl0]
  have hl1s1 : s1.locals 1 = some (posPtr' moveBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl1]
  have h7s1 : s1.locals 7 = some (u8 q'.code) := by
    simp [s1, q', Locals.upd, h7]
  have h8s1 : s1.locals 8 = some (.int IntTy.u64 nh0) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, h8]
  have hdstS1 : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1s1 (by rw [hmems1]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- hash
  have hHash := exec_mmT5Hash (s := s1) (dst := dst) (pc := q'.code) (nh0 := nh0)
    (K := K) (B := Bz) hZ hBz hBzl hdstS1 h7s1 h8s1 hdst81 (pieceCode_lt32 q') h64
  let sH : State :=
    { s1 with
      locals := s1.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) }
  have h8H : sH.locals 8 = some (.int IntTy.u64 nh) := by
    have hX : sH.locals 8 = some (.int IntTy.u64
      (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) := by simp [sH, Locals.upd]
    rw [hX, hnh]
  have hl0H : sH.locals 0 = some (posPtr' posBlock) := by simp [sH, Locals.upd, hl0s1]
  have h7H : sH.locals 7 = some (u8 q'.code) := by simp [sH, Locals.upd, h7s1]
  have hdstH : EvE Gen.prog sH (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
    EvE_load_field_congr (s := s1) (s' := sH) (k := 1) rfl (by simp [sH, Locals.upd]) hdstS1
  -- board
  have hBoard := exec_mmT5Board (s := sH) (posBlock := posBlock) (dst := dst)
    (v := q'.code) (B := B) hl0H h7H hdstH (by simp [sH]; exact hros1) (by simp [sH]; exact hpos)
    (by omega)
  let sB : State := { sH with mem := sH.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code) }
  have hB1 : sB.mem posBlock = some (mmT5BA B dst q'.code) := by simpa [sB, mmT5BA] using hBoard.2
  have hB1len : (mmT5BA B dst q'.code).length = B.length := mmT5BA_length (by omega)
  have h7B : sB.locals 7 = some (u8 q'.code) := by simp [sB]; exact h7H
  -- type
  have hType := exec_mmT5Type (s := sB) (q := q') h7B
  let sK : State := { sB with locals := sB.locals.upd 40 (u32 q'.type.code) }
  have hl0K : sK.locals 0 = some (posPtr' posBlock) := by simp [sK]; exact hl0H
  have h40K : sK.locals 40 = some (u32 q'.type.code) := by simp [sK, Locals.upd]
  have htc : q'.type.code ≠ 8 := fun h => hnking' (eq_king_of_code h)
  have htc32 : q'.type.code < 2 ^ 32 := by
    have hlt := piece_code_lt q'
    have hle : q'.type.code ≤ q'.code := by cases q' with
      | mk cc t => simp [Piece.code]
    omega
  have hKing := exec_mmT5KingStore_skip (s := sK) (tc := q'.type.code) h40K htc32 htc
  -- side
  have hl0KK : sK.locals 0 = some (posPtr' posBlock) := hl0K
  have hroKK : sK.ro = false := by simp [sK]; exact hros1
  have hside0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadSide
  have hside1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 96)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hL1]; omega) (Or.inr (by rw [hL1]; omega)) hside0
  have hloadSideKK : EvE Gen.prog sK (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    ev_load0_of_load hl0KK hB1 (by rw [hB1len]; omega) hside1
  have hSide := exec_mmT5Side (s := sK) (posBlock := posBlock) (side := side)
    (B := mmT5BA B dst q'.code) hl0KK hroKK hB1 (by rw [hB1len]; omega)
    hside hside' hloadSideKK
  let sS : State := { sK with mem := sK.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) }
  have hB3 : sS.mem posBlock = some (mmT5B3 (mmT5BA B dst q'.code) side) := by
    simpa [sS, mmT5B3] using hSide.2
  have hB3len : (mmT5B3 (mmT5BA B dst q'.code) side).length = B.length := by
    rw [mmT5B3_length (by rw [hB1len]; omega), hB1len]
  -- move number
  have hl0S : sS.locals 0 = some (posPtr' posBlock) := by simp [sS]; exact hl0KK
  have hroS : sS.ro = false := by simp [sS]; exact hroKK
  have hmn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hmn1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 100)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hL1]; omega) (Or.inr (by rw [hL1]; omega)) hmn0
  have hmn3 := load_ptr_write_disjoint
    (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code))
    (b := posBlock) (o := 96) (off := 100)
    (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) (B := mmT5BA B dst q'.code)
    (ty := .int ⟨32, false⟩) hB1 (by rw [hB1len]; omega)
    (Or.inr (by rw [hL4]; omega)) hmn1
  have hloadMnS : EvE Gen.prog sS (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0S hB3 (by rw [hB3len]; omega) hmn3
  have hMoveNum := exec_mmT5MoveNum (s := sS) (posBlock := posBlock) (mn := mn)
    (B := mmT5B3 (mmT5BA B dst q'.code) side) hl0S hroS hB3 (by rw [hB3len]; omega)
    hmn hloadMnS
  let sMN : State := { sS with mem := sS.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) }
  have hB4 : sMN.mem posBlock = some (mmT5B4 (mmT5BA B dst q'.code) side mn) := by
    simpa [sMN, mmT5B4] using hMoveNum.2
  have hB4len : (mmT5B4 (mmT5BA B dst q'.code) side mn).length = B.length := by
    rw [mmT5B4_length (by rw [hB1len]; omega), hB1len]
  -- hash store
  have hl0MN : sMN.locals 0 = some (posPtr' posBlock) := by simp [sMN]; exact hl0S
  have hroMN : sMN.ro = false := by simp [sMN]; exact hroS
  have h8MN : sMN.locals 8 = some (.int IntTy.u64 nh) := by simp [sMN]; exact h8H
  have hHashStore := exec_mmT5HashStore (s := sMN) (posBlock := posBlock) (nh := nh)
    (B := mmT5B4 (mmT5BA B dst q'.code) side mn) hl0MN hroMN hB4 (by rw [hB4len]; omega) h8MN
  let sFS : State :=
    { sMN with mem := sMN.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes nh) }
  have hB5 : sFS.mem posBlock = some (mmT5B5 (mmT5BA B dst q'.code) side mn nh) := by
    simpa [sFS, mmT5B5] using hHashStore.2
  have hB5len : (mmT5B5 (mmT5BA B dst q'.code) side mn nh).length = B.length := by
    rw [mmT5B5_length (by rw [hB1len]; omega), hB1len]
  have hsFS : sFS = mmT5FS' s posBlock dst side mn nh q'.code q'.type.code := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5FS', mmT5P6, mmT5P5, mmT5P4, mmT5P3,
      mmT5P2, mmT5P1, Locals.upd, hros1, hnh']
  rw [← hsFS] at hcall hmem hl0c h41c
  -- history
  have hl0FS : sFS.locals 0 = some (posPtr' posBlock) := by simp [sFS]; exact hl0MN
  have hroFS : sFS.ro = false := by simp [sFS]; exact hroMN
  have h3FS : sFS.locals 3 = some (u32 a) := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h3]
  have h2FS : sFS.locals 2 = some (u32 r) := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h2]
  have h5FS : sFS.locals 5 = some (u32 c.idx) := by
    simp [sFS, sMN, sS, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h5]
  have hloadFS' : EvE Gen.prog sFS (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl) := by
    rw [hsFS]
    exact hloadFS
  have hhashFS : readBytes sFS.mem posBlock 104 8 = .ok (encodeLE 8 nh) := by
    rw [hsFS]
    have hblk := mmT5CountersBlock_skip (s := s1) (B := B) (dst := dst) (cidx := c.idx)
      (side := side) (mn := mn) (nh := nh) (qc := q'.code)
      (by rw [hmems1]; exact hpos) hdst81 hBlen
    exact hblk.2.1
  have hHist := exec_mmT5HistRet_true (s := sFS) (B := mmT5B5 (mmT5BA B dst q'.code) side mn nh)
    (hashBytes := encodeLE 8 nh) (hl := hl) (cidx := c.idx) (b := b) (r := r) (a := a)
    hl0FS hroFS hB5 (by rw [hB5len]; omega)
    h3FS ha ha32 h5FS (by omega) hloadFS' hhl hlt hhashFS (by simp [encodeLE])
    h2FS hr hr32 hcall hmem hl0c h41c hroc h43 hb
  -- assembly
  have hAll : ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board
      (.seq (.seq mmT5Type mmT5KingStore) (.seq mmT5Side (.seq mmT5MoveNum
        (.seq mmT5HashStore (.seq mmT5HistIte mmT5Ret)))))))
      (.ret (some true8)) (mmT5Final sc posBlock hl b) :=
    ExS.seq hHash (ExS.seq hBoard.1 (ExS.seq (ExS.seq hType hKing)
      (ExS.seq hSide.1 (ExS.seq hMoveNum.1 (ExS.seq hHashStore.1 hHist)))))
  simpa [mmT5Rest, mmT5Final] using hAll






theorem exec_mmT5Rest_store {s : State} {c : Color} {q : Piece}
    {posBlock moveBlock dst hl side mn nh0 nh b r a pr : Nat}
    {B Bmove Bz : Block} {K : Keys} {sc : State}
    (h5 : s.locals 5 = some (u32 c.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 2 ≤ Bmove.length)
    (hdstVal : (Bmove.getD 1 0).toNat = dst) (hdst81 : dst < 81)
    (hne : posBlock ≠ moveBlock)
    (hro : s.ro = false) (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hking : q.type = .king)
    (h8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hZ : ZobristIn s.mem K) (hBz : s.mem 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (h64 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code,
      pieceCode_lt32 q⟩)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hcidxEq : cidx = c.idx)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hloadFS : EvE Gen.prog
      (mmT5FS s posBlock dst cidx side mn nh
        q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS s posBlock dst cidx side mn nh
        q.code q.type.code)
        posBlock hl cidx (encodeLE 8 nh))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS s posBlock dst cidx side mn nh
        q.code q.type.code)
        posBlock hl cidx (encodeLE 8 nh)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS s posBlock dst cidx side mn nh
        q.code q.type.code)
        posBlock hl cidx (encodeLE 8 nh)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS s posBlock dst cidx side mn nh
        q.code q.type.code)
        posBlock hl cidx (encodeLE 8 nh)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmT5Rest (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  subst cidx
  let q' : Piece := q
  have hnh' : nh = nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩ := hnh
  have hking' : q'.type = .king := hking
  have hci : c.idx < 2 := color_idx_lt c
  have hL1 : (encodeLE (IntTy.u8).bytes q'.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hL4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := by
    simp [encodeLE, IntTy.bytes, IntTy.u32]
  -- promotion
  let s1 : State := s
  have hmems1 : s1.mem = s.mem := by simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1]
  have hros1 : s1.ro = false := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, hro]
  have hl0s1 : s1.locals 0 = some (posPtr' posBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl0]
  have hl1s1 : s1.locals 1 = some (posPtr' moveBlock) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, hl1]
  have h7s1 : s1.locals 7 = some (u8 q'.code) := by
    simp [s1, q', Locals.upd, h7]
  have h8s1 : s1.locals 8 = some (.int IntTy.u64 nh0) := by
    simp [s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd, h8]
  have hdstS1 : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1s1 (by rw [hmems1]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- hash
  have hHash := exec_mmT5Hash (s := s1) (dst := dst) (pc := q'.code) (nh0 := nh0)
    (K := K) (B := Bz) hZ hBz hBzl hdstS1 h7s1 h8s1 hdst81 (pieceCode_lt32 q') h64
  let sH : State :=
    { s1 with
      locals := s1.locals.upd 8
        (.int IntTy.u64 (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) }
  have h8H : sH.locals 8 = some (.int IntTy.u64 nh) := by
    have hX : sH.locals 8 = some (.int IntTy.u64
      (nh0 ^^^ K.board ⟨dst, hdst81⟩ ⟨q'.code, pieceCode_lt32 q'⟩)) := by simp [sH, Locals.upd]
    rw [hX, hnh]
  have hl0H : sH.locals 0 = some (posPtr' posBlock) := by simp [sH, Locals.upd, hl0s1]
  have h7H : sH.locals 7 = some (u8 q'.code) := by simp [sH, Locals.upd, h7s1]
  have hmemsH : sH.mem = s.mem := by simp [sH]; exact hmems1
  have hdstH : EvE Gen.prog sH (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) :=
    EvE_load_field_congr (s := s1) (s' := sH) (k := 1) rfl (by simp [sH, Locals.upd]) hdstS1
  -- board
  have hBoard := exec_mmT5Board (s := sH) (posBlock := posBlock) (dst := dst)
    (v := q'.code) (B := B) hl0H h7H hdstH (by simp [sH]; exact hros1) (by simp [sH]; exact hpos)
    (by omega)
  let sB : State := { sH with mem := sH.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code) }
  have hB1 : sB.mem posBlock = some (mmT5BA B dst q'.code) := by simpa [sB, mmT5BA] using hBoard.2
  have hB1len : (mmT5BA B dst q'.code).length = B.length := mmT5BA_length (by omega)
  have h7B : sB.locals 7 = some (u8 q'.code) := by simp [sB]; exact h7H
  -- type
  have hType := exec_mmT5Type (s := sB) (q := q') h7B
  let sK : State := { sB with locals := sB.locals.upd 40 (u32 q'.type.code) }
  have hl0K : sK.locals 0 = some (posPtr' posBlock) := by simp [sK]; exact hl0H
  have h5K : sK.locals 5 = some (u32 c.idx) := by
    simpa [sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd] using h5
  have h40K : sK.locals 40 = some (u32 8) := by
    have hcode8 : q'.type.code = 8 := by rw [hking']; rfl
    simp [sK, Locals.upd, hcode8]
  have hl1K : sK.locals 1 = some (posPtr' moveBlock) := by simp [sK]; exact hl1s1
  have hmoveK : sK.mem moveBlock = s.mem moveBlock := by
    show (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code)) moveBlock = _
    rw [Mem.write_ne (Ne.symm hne)]
  have hdstK : EvE Gen.prog sK (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1K (by rw [hmoveK]; exact hmove) hBmove
    rw [hdstVal] at h; exact h
  -- king
  have hKing := exec_mmT5KingStore_store (s := sK) (posBlock := posBlock) (cidx := c.idx)
    (dst := dst) (B := mmT5BA B dst q'.code)
    h40K h5K hl0K hdstK (by simp [sK]; exact hros1) (by simpa [sK] using hB1)
    (by have := color_idx_lt c; rw [hB1len]; omega)
  let sKK : State := { sK with mem := sK.mem.write posBlock (112 + c.idx) (encodeLE (IntTy.u8).bytes dst) }
  have hB2 : sKK.mem posBlock = some (mmT5BB B dst q'.code c.idx) := by
    simpa [sKK, mmT5BB] using hKing.2
  have hB2len : (mmT5BB B dst q'.code c.idx).length = B.length :=
    mmT5BB_length (by omega) (by omega)
  -- side
  have hl0KK : sKK.locals 0 = some (posPtr' posBlock) := by simp [sKK]; exact hl0K
  have hroKK : sKK.ro = false := by simp [sKK]; exact hros1
  have hside0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 96) = .ok (u32 side) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadSide
  have hbs1 : (encodeLE (IntTy.u8).bytes q'.code).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hbs1d : (encodeLE (IntTy.u8).bytes dst).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  have hsz32 : (Ty.int ⟨32, false⟩).size = 4 := rfl
  have hside1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 96)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hside0
  have hside2 := load_ptr_write_disjoint
    (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code))
    (b := posBlock) (o := 112 + c.idx) (off := 96)
    (bs := encodeLE (IntTy.u8).bytes dst) (B := mmT5BA B dst q'.code)
    (ty := .int ⟨32, false⟩) hB1 (by rw [hB1len]; omega) (Or.inl (by rw [hsz32]; omega)) hside1
  have hloadSideKK : EvE Gen.prog sKK (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    ev_load0_of_load hl0KK hB2 (by rw [hB2len]; omega) hside2
  have hSide := exec_mmT5Side (s := sKK) (posBlock := posBlock) (side := side)
    (B := mmT5BB B dst q'.code c.idx) hl0KK hroKK hB2 (by rw [hB2len]; omega)
    hside hside' hloadSideKK
  let sS : State := { sKK with mem := sKK.mem.write posBlock 96 (encodeLE (IntTy.u32).bytes (side ^^^ 1)) }
  have hB3 : sS.mem posBlock = some (mmT5B3 (mmT5BB B dst q'.code c.idx) side) := by
    simpa [sS, mmT5B3] using hSide.2
  have hB3len : (mmT5B3 (mmT5BB B dst q'.code c.idx) side).length = B.length := by
    rw [mmT5B3_length (by rw [hB2len]; omega), hB2len]
  -- move number
  have hl0S : sS.locals 0 = some (posPtr' posBlock) := by simp [sS]; exact hl0KK
  have hroS : sS.ro = false := by simp [sS]; exact hroKK
  have hmn0 : load s.mem (.int ⟨32, false⟩) (.ptr posBlock 100) = .ok (u32 mn) :=
    EvE.load_field0_eq hl0 hpos (by omega) hloadMn
  have hmn1 := load_ptr_write_disjoint (m := s.mem) (b := posBlock) (o := dst) (off := 100)
    (bs := encodeLE (IntTy.u8).bytes q'.code) (B := B) (ty := .int ⟨32, false⟩)
    hpos (by rw [hbs1]; omega) (Or.inr (by rw [hbs1]; omega)) hmn0
  have hmn2 := load_ptr_write_disjoint
    (m := s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code))
    (b := posBlock) (o := 112 + c.idx) (off := 100)
    (bs := encodeLE (IntTy.u8).bytes dst) (B := mmT5BA B dst q'.code)
    (ty := .int ⟨32, false⟩) hB1 (by rw [hB1len]; omega) (Or.inl (by rw [hsz32]; omega)) hmn1
  have hmn3 := load_ptr_write_disjoint
    (m := (s.mem.write posBlock dst (encodeLE (IntTy.u8).bytes q'.code)).write
      posBlock (112 + c.idx) (encodeLE (IntTy.u8).bytes dst))
    (b := posBlock) (o := 96) (off := 100)
    (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) (B := mmT5BB B dst q'.code c.idx)
    (ty := .int ⟨32, false⟩) hB2 (by rw [hB2len]; omega)
    (Or.inr (by rw [hL4]; omega)) hmn2
  have hloadMnS : EvE Gen.prog sS (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    ev_load0_of_load hl0S hB3 (by rw [hB3len]; omega) hmn3
  have hMoveNum := exec_mmT5MoveNum (s := sS) (posBlock := posBlock) (mn := mn)
    (B := mmT5B3 (mmT5BB B dst q'.code c.idx) side) hl0S hroS hB3 (by rw [hB3len]; omega)
    hmn hloadMnS
  let sMN : State := { sS with mem := sS.mem.write posBlock 100 (encodeLE (IntTy.u32).bytes (mn + 1)) }
  have hB4 : sMN.mem posBlock = some (mmT5B4 (mmT5BB B dst q'.code c.idx) side mn) := by
    simpa [sMN, mmT5B4] using hMoveNum.2
  have hB4len : (mmT5B4 (mmT5BB B dst q'.code c.idx) side mn).length = B.length := by
    rw [mmT5B4_length (by rw [hB2len]; omega), hB2len]
  -- hash store
  have hl0MN : sMN.locals 0 = some (posPtr' posBlock) := by simp [sMN]; exact hl0S
  have hroMN : sMN.ro = false := by simp [sMN]; exact hroS
  have h8MN : sMN.locals 8 = some (.int IntTy.u64 nh) := by simp [sMN]; exact h8H
  have hHashStore := exec_mmT5HashStore (s := sMN) (posBlock := posBlock) (nh := nh)
    (B := mmT5B4 (mmT5BB B dst q'.code c.idx) side mn) hl0MN hroMN hB4 (by rw [hB4len]; omega) h8MN
  let sFS : State :=
    { sMN with mem := sMN.mem.write posBlock 104 (encodeLE (IntTy.u64).bytes nh) }
  have hB5 : sFS.mem posBlock = some (mmT5B5 (mmT5BB B dst q'.code c.idx) side mn nh) := by
    simpa [sFS, mmT5B5] using hHashStore.2
  have hB5len : (mmT5B5 (mmT5BB B dst q'.code c.idx) side mn nh).length = B.length := by
    rw [mmT5B5_length (by rw [hB2len]; omega), hB2len]
  have hsFS : sFS = mmT5FS s posBlock dst c.idx side mn nh q'.code q'.type.code := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5FS, mmT5P6, mmT5P5, mmT5P4, mmT5P3,
      mmT5P2, mmT5P1, Locals.upd, hros1, hnh']
  -- history
  have hl0FS : sFS.locals 0 = some (posPtr' posBlock) := by simp [sFS]; exact hl0MN
  have hroFS : sFS.ro = false := by simp [sFS]; exact hroMN
  have h3FS : sFS.locals 3 = some (u32 a) := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h3]
  have h2FS : sFS.locals 2 = some (u32 r) := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h2]
  have h5FS : sFS.locals 5 = some (u32 c.idx) := by
    simp [sFS, sMN, sS, sKK, sK, sB, sH, s1, mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1,
      Locals.upd, h5]
  have hloadFS' : EvE Gen.prog sFS (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl) := by
    -- the FS state is the same as mmT5FS's
    rw [hsFS]
    exact hloadFS
  have hhashFS : readBytes sFS.mem posBlock 104 8 = .ok (encodeLE 8 nh) := by
    rw [hsFS]
    have hblk := mmT5CountersBlock_store (s := s1) (B := B) (dst := dst) (cidx := c.idx)
      (side := side) (mn := mn) (nh := nh) (qc := q'.code)
      (by rw [hmems1]; exact hpos) hdst81 (by have := color_idx_lt c; omega) hBlen
    exact hblk.2.1
  have hHash'' : ExS Gen.prog s1 mmT5Hash .normal sH := by simpa [sH] using hHash
  have hBoard'' : ExS Gen.prog sH mmT5Board .normal sB := by simpa [sB] using hBoard.1
  have hType'' : ExS Gen.prog sB mmT5Type .normal sK := by simpa [sK] using hType
  have hKing'' : ExS Gen.prog sK mmT5KingStore .normal sKK := by simpa [sKK] using hKing.1
  have hSide'' : ExS Gen.prog sKK mmT5Side .normal sS := by simpa [sS] using hSide.1
  have hMoveNum'' : ExS Gen.prog sS mmT5MoveNum .normal sMN := by simpa [sMN] using hMoveNum.1
  have hHashStore'' : ExS Gen.prog sMN mmT5HashStore .normal sFS := by simpa [sFS] using hHashStore.1
  rw [← hsFS] at hcall hmem hl0c h41c
  have hHist := exec_mmT5HistRet_true (s := sFS) (B := mmT5B5 (mmT5BB B dst q'.code c.idx) side mn nh)
    (hashBytes := encodeLE 8 nh) (hl := hl) (cidx := c.idx) (b := b) (r := r) (a := a)
    hl0FS hroFS hB5 (by rw [hB5len]; omega)
    h3FS ha ha32 h5FS (by have := color_idx_lt c; omega) hloadFS' hhl hlt hhashFS (by simp [encodeLE])
    h2FS hr hr32 hcall hmem hl0c h41c hroc h43 hb
  -- assembly
  have hAll : ExS Gen.prog s (.seq mmT5Hash (.seq mmT5Board
      (.seq (.seq mmT5Type mmT5KingStore) (.seq mmT5Side (.seq mmT5MoveNum
        (.seq mmT5HashStore (.seq mmT5HistIte mmT5Ret)))))))
      (.ret (some true8)) (mmT5Final sc posBlock hl b) :=
    ExS.seq hHash'' (ExS.seq hBoard'' (ExS.seq (ExS.seq hType'' hKing'')
      (ExS.seq hSide'' (ExS.seq hMoveNum'' (ExS.seq hHashStore'' hHist)))))
  simpa [mmT5Rest, mmT5Final] using hAll



/-! ## Facts about the non-capturing, non-promoting normal state -/

/-- Locals and memory of `bNormalS8`. -/
theorem bNormalS8_facts {s : State} {pc : Nat} {q : Piece} {nh : Nat} {m' : Mem} :
    (bNormalS8 s pc q nh m').locals 0 = s.locals 0 ∧
    (bNormalS8 s pc q nh m').locals 2 = s.locals 2 ∧
    (bNormalS8 s pc q nh m').locals 3 = s.locals 3 ∧
    (bNormalS8 s pc q nh m').locals 5 = s.locals 5 ∧
    (bNormalS8 s pc q nh m').locals 7 = some (u8 pc) ∧
    (bNormalS8 s pc q nh m').locals 8 = some (.int IntTy.u64 nh) ∧
    (bNormalS8 s pc q nh m').mem = m' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
      bNormalS1, Locals.upd]

/-- A `bNormal` branch returning reaches `mmTail4` directly. -/
theorem exec_mmTail4_normal {s : State} {s1 : State} {r : Outcome} {sF : State}
    (h6 : s.locals 6 = some (u8 0))
    (hbranch : ExS Gen.prog s bNormal .normal s1)
    (hrest : ExS Gen.prog s1 mmTail5 r sF) :
    ExS Gen.prog s mmTail4 r sF := by
  have h := exec_mmTail4 (s := s) (isdrop := 0) h6 (by simpa using hbranch) hrest
  simpa using h

/-- The no-capture, no-promote normal case of `mmTail4`, with the `mmTail5`
    run from the resulting position as a hypothesis. -/
theorem exec_mmTail4_nocap_nopromote {s : State} {posBlock moveBlock : Nat}
    {Bmove B : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 : Nat}
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    {sF : State}
    (hTail : ExS Gen.prog
      (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) mmTail5 (.ret (some true8)) sF) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) sF :=
  exec_mmTail4_normal h6
    (exec_bNormal_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hsrc hdst hpiece0
      hpromote hdrop hsrc81 hdst81 hq hcap hZ hB hBl h8)
    hTail

/-- A field load at local 0 survives a write to a disjoint window of the same
    position block. -/
theorem EvE_load_field_mem_write {s s' : State} {posBlock off src : Nat} {B Bw : Block}
    {ty : Ty} {v : Val} {bs : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hpos : s.mem posBlock = some B)
    (hsrc : src + bs.length ≤ B.length) (hoff : off < B.length) (hdisj : src + bs.length ≤ off)
    (hbw : (s.mem.write posBlock src bs) posBlock = some Bw)
    (hBwlen : Bw.length = B.length)
    (hloc : s'.locals 0 = s.locals 0)
    (hmem : s'.mem = s.mem.write posBlock src bs)
    (h : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog s' (.load ty (.field (.var 0) off)) v := by
  have h0 : load s.mem ty (.ptr posBlock off) = .ok v :=
    EvE.load_field0_eq hl0 hpos (by omega) h
  have h1 : load (s.mem.write posBlock src bs) ty (.ptr posBlock off)
      = .ok v :=
    load_ptr_write_disjoint hpos hsrc
      (Or.inr hdisj) h0
  have h2 : load s'.mem ty (.ptr posBlock off) = .ok v := by rw [hmem]; exact h1
  have hp : EvE Gen.prog s' (.field (.var 0) off) (.ptr posBlock off) := by
    refine EvE.field (EvE.var (by rw [hloc]; exact hl0)) ?_
    have hle : off ≤ Bw.length := by rw [hBwlen]; omega
    simpa [ptrAddN, posPtr', hmem, hbw, Nat.zero_add] using hle
  exact EvE.load hp h2

/-- The promote byte is 0 after a non-promoting normal branch. -/
theorem bNormalS8_ev_promote {s : State} {posBlock moveBlock : Nat} {Bmove : Block}
    {pc : Nat} {q : Piece} {nh : Nat} {m' : Mem}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hwrite : m' = s.mem.write posBlock src (encodeLE 1 0))
    (hpromote : (Bmove.getD 3 0).toNat = 0) :
    EvE Gen.prog (bNormalS8 s pc q nh m')
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) := by
  have hl1' : (bNormalS8 s pc q nh m').locals 1 = s.locals 1 := by
    simp [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
      bNormalS1, Locals.upd]
  have hmove' : (bNormalS8 s pc q nh m').mem moveBlock = s.mem moveBlock := by
    show m' moveBlock = _
    rw [hwrite, Mem.write_ne (Ne.symm hne)]
  have h := ev_move_byte (s := bNormalS8 s pc q nh m') (off := 3)
    (by rw [hl1']; exact hl1) (by rw [hmove']; exact hmove) (by omega)
  rw [List.getD_eq_getElem?_getD] at hpromote
  simpa [hpromote, u8] using h

/-- The `side` field load at 96 survives the `board[src]` write of the
    non-capturing normal tail. -/
theorem bNormalS8_ev_side {s : State} {posBlock src : Nat} {B : Block} {pc : Nat}
    {q : Piece} {nh : Nat} {side : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hpos : s.mem posBlock = some B)
    (hBlen : 41088 ≤ B.length) (hsrc81 : src < 81)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side)) :
    EvE Gen.prog (bNormalS8 s pc q nh (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) := by
  have hbw : (s.mem.write posBlock src (encodeLE 1 0)) posBlock
      = some (mmT5BA B src 0) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, encodeLE, u8_ofNat_mod]
  have hBlen' : (mmT5BA B src 0).length = B.length := mmT5BA_length (by omega)
  exact EvE_load_field_mem_write (s := s)
    (s' := bNormalS8 s pc q nh (s.mem.write posBlock src (encodeLE 1 0)))
    (posBlock := posBlock) (off := 96) (src := src)
    (B := B) (Bw := mmT5BA B src 0) (ty := .int ⟨32, false⟩) (v := u32 side)
    (bs := encodeLE 1 0)
    hl0 hpos (by simp [encodeLE]; omega) (by omega) (by simp [encodeLE]; omega) hbw hBlen' bNormalS8_facts.1 rfl hload

/-- The `move_number` field load at 100 survives the `board[src]` write. -/
theorem bNormalS8_ev_moveNum {s : State} {posBlock src : Nat} {B : Block} {pc : Nat}
    {q : Piece} {nh : Nat} {mn : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hpos : s.mem posBlock = some B)
    (hBlen : 41088 ≤ B.length) (hsrc81 : src < 81)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    EvE Gen.prog (bNormalS8 s pc q nh (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) := by
  have hbw : (s.mem.write posBlock src (encodeLE 1 0)) posBlock
      = some (mmT5BA B src 0) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, encodeLE, u8_ofNat_mod]
  have hBlen' : (mmT5BA B src 0).length = B.length := mmT5BA_length (by omega)
  exact EvE_load_field_mem_write (s := s)
    (s' := bNormalS8 s pc q nh (s.mem.write posBlock src (encodeLE 1 0)))
    (posBlock := posBlock) (off := 100) (src := src)
    (B := B) (Bw := mmT5BA B src 0) (ty := .int ⟨32, false⟩) (v := u32 mn)
    (bs := encodeLE 1 0)
    hl0 hpos (by simp [encodeLE]; omega) (by omega) (by simp [encodeLE]; omega) hbw hBlen' bNormalS8_facts.1 rfl hload



/-- The no-capture, no-promote, non-king normal case of `mmTail4`, closed. -/
theorem exec_mmTail4_nocap_nopromote_full {s : State} {posBlock moveBlock : Nat}
    {Bmove B Bz : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hnking : q.type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have hS := bNormalS8_facts (s := s) (pc := q.code) (q := q)
    (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (m' := s.mem.write posBlock src (encodeLE 1 0))
  obtain ⟨h0S, h2S, h3S, h5S, h7S, h8S, hmS⟩ := hS
  have hl1S : (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).locals 1 = s.locals 1 := by
    simp [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
      bNormalS1, Locals.upd]
  have hwrite : (s.mem.write posBlock src (encodeLE 1 0)) = s.mem.write posBlock src (encodeLE 1 0) := rfl
  have hprom0 : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
    bNormalS8_ev_promote hl1 hmove hBlen hne hwrite hpromote
  have hbw : (s.mem.write posBlock src (encodeLE 1 0)) posBlock
      = some (mmT5BA (encodeW p w ++ T) src 0) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, encodeLE, u8_ofNat_mod]
  have hBlenA : (mmT5BA (encodeW p w ++ T) src 0).length = (encodeW p w ++ T).length :=
    mmT5BA_length (by omega)
  have hsideS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    bNormalS8_ev_side hl0 hpos (by omega) hsrc81 hloadSide
  have hmnS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    bNormalS8_ev_moveNum hl0 hpos (by omega) hsrc81 hloadMn
  have hnhlt : (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) < 2 ^ 64 :=
    Nat.xor_lt_two_pow h8 (hZ.1 _ _)
  have hZ' : ZobristIn (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).mem K := by
    apply ZobristIn.of_eq hZ
    intro b hb
    rw [hmS]
    rcases hb with rfl | rfl | rfl
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8198 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8199 ≠ posBlock)
  have hrest := exec_mmT5Rest_skip
    (s := bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
    (c := q.color) (q := q) (posBlock := posBlock) (moveBlock := moveBlock)
    (B := mmT5BA (encodeW p w ++ T) src 0) (Bmove := Bmove) (Bz := B) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := _) (nh := nhRest)
    (b := b) (r := r) (a := a) (pr := 0) (sc := sc)
    (by rw [h5S]; exact hl5) h7S (by rw [h0S]; exact hl0) (by rw [hl1S]; exact hl1)
    (by rw [hmS]; rw [hwrite, Mem.write_ne (Ne.symm hne)]; exact hmove) (by omega)
    hdst hdst81 hne hro (by rw [hmS]; exact hbw) (by rw [hBlenA]; omega)
    hnking h8S hZ' (by rw [hmS, Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
      (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)]; exact hB)
    hBl hnhlt hnhRest hside hside' hsideS hmn hmnS
    (by rw [h3S]; exact h3) ha ha32 (by rw [h2S]; exact h2) hr hr32 hhl hlt hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_nocap_nopromote hw h6 hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hsrc hdst
    hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hZ hB hBl h8 (exec_mmTail5_zero hprom0 hrest)


/-- Locals and memory of `bNormalS4`. -/
theorem bNormalS4_facts {s : State} {pc : Nat} {q : Piece} :
    (bNormalS4 s pc q).locals 0 = s.locals 0 ∧
    (bNormalS4 s pc q).locals 2 = s.locals 2 ∧
    (bNormalS4 s pc q).locals 3 = s.locals 3 ∧
    (bNormalS4 s pc q).locals 5 = s.locals 5 ∧
    (bNormalS4 s pc q).locals 7 = some (u8 pc) ∧
    (bNormalS4 s pc q).locals 8 = s.locals 8 ∧
    (bNormalS4 s pc q).mem = s.mem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]



theorem exec_mmTail4_nocap_nopromote_king {s : State} {posBlock moveBlock : Nat}
    {Bmove B Bz : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hking : q.type = .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have hS := bNormalS8_facts (s := s) (pc := q.code) (q := q)
    (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (m' := s.mem.write posBlock src (encodeLE 1 0))
  obtain ⟨h0S, h2S, h3S, h5S, h7S, h8S, hmS⟩ := hS
  have hl1S : (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).locals 1 = s.locals 1 := by
    simp [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
      bNormalS1, Locals.upd]
  have hwrite : (s.mem.write posBlock src (encodeLE 1 0)) = s.mem.write posBlock src (encodeLE 1 0) := rfl
  have hprom0 : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
    bNormalS8_ev_promote hl1 hmove hBlen hne hwrite hpromote
  have hbw : (s.mem.write posBlock src (encodeLE 1 0)) posBlock
      = some (mmT5BA (encodeW p w ++ T) src 0) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, encodeLE, u8_ofNat_mod]
  have hBlenA : (mmT5BA (encodeW p w ++ T) src 0).length = (encodeW p w ++ T).length :=
    mmT5BA_length (by omega)
  have hsideS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    bNormalS8_ev_side hl0 hpos (by omega) hsrc81 hloadSide
  have hmnS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    bNormalS8_ev_moveNum hl0 hpos (by omega) hsrc81 hloadMn
  have hnhlt : (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) < 2 ^ 64 :=
    Nat.xor_lt_two_pow h8 (hZ.1 _ _)
  have hZ' : ZobristIn (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).mem K := by
    apply ZobristIn.of_eq hZ
    intro b hb
    rw [hmS]
    rcases hb with rfl | rfl | rfl
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8198 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8199 ≠ posBlock)
  have hrest := exec_mmT5Rest_store
    (s := bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
    (c := q.color) (q := q) (posBlock := posBlock) (moveBlock := moveBlock)
    (B := mmT5BA (encodeW p w ++ T) src 0) (Bmove := Bmove) (Bz := B) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := _) (nh := nhRest)
    (b := b) (r := r) (a := a) (pr := 0) (sc := sc)
    (by rw [h5S]; exact hl5) h7S (by rw [h0S]; exact hl0) (by rw [hl1S]; exact hl1)
    (by rw [hmS]; rw [hwrite, Mem.write_ne (Ne.symm hne)]; exact hmove) (by omega)
    hdst hdst81 hne hro (by rw [hmS]; exact hbw) (by rw [hBlenA]; omega)
    hking h8S hZ' (by rw [hmS, Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
      (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)]; exact hB)
    hBl hnhlt hnhRest hside hside' hsideS hmn hmnS
    (by rw [h3S]; exact h3) ha ha32 (by rw [h2S]; exact h2) hr hr32 rfl hhl hlt hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_nocap_nopromote hw h6 hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hsrc hdst
    hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hZ hB hBl h8 (exec_mmTail5_zero hprom0 hrest)


/-- The promote byte is 0 at any state whose local 1 and move block agree with
    the entry state. -/
theorem ev_promote_at {s sN : State} {moveBlock : Nat} {Bmove : Block}
    (hl1 : sN.locals 1 = s.locals 1) (hl1s : s.locals 1 = some (posPtr' moveBlock))
    (hmove : sN.mem moveBlock = s.mem moveBlock)
    (hm : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) :
    EvE Gen.prog sN (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) := by
  have h := ev_move_byte (s := sN) (off := 3) (by rw [hl1]; exact hl1s)
    (by rw [hmove]; exact hm) (by omega)
  rw [List.getD_eq_getElem?_getD] at hpromote
  simpa [hpromote, u8] using h



theorem exec_mmTail5_nocap_nopromote_skip {s : State} {posBlock moveBlock : Nat}
    {Bmove B Bz : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hnking : q.type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog
      (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0)))
      mmTail5 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have hS := bNormalS8_facts (s := s) (pc := q.code) (q := q)
    (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (m' := s.mem.write posBlock src (encodeLE 1 0))
  obtain ⟨h0S, h2S, h3S, h5S, h7S, h8S, hmS⟩ := hS
  have hl1S : (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).locals 1 = s.locals 1 := by
    simp [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
      bNormalS1, Locals.upd]
  have hwrite : (s.mem.write posBlock src (encodeLE 1 0)) = s.mem.write posBlock src (encodeLE 1 0) := rfl
  have hprom0 : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
    bNormalS8_ev_promote hl1 hmove hBlen hne hwrite hpromote
  have hbw : (s.mem.write posBlock src (encodeLE 1 0)) posBlock
      = some (mmT5BA (encodeW p w ++ T) src 0) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, encodeLE, u8_ofNat_mod]
  have hBlenA : (mmT5BA (encodeW p w ++ T) src 0).length = (encodeW p w ++ T).length :=
    mmT5BA_length (by omega)
  have hsideS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    bNormalS8_ev_side hl0 hpos (by omega) hsrc81 hloadSide
  have hmnS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    bNormalS8_ev_moveNum hl0 hpos (by omega) hsrc81 hloadMn
  have hnhlt : (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) < 2 ^ 64 :=
    Nat.xor_lt_two_pow h8 (hZ.1 _ _)
  have hZ' : ZobristIn (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).mem K := by
    apply ZobristIn.of_eq hZ
    intro b hb
    rw [hmS]
    rcases hb with rfl | rfl | rfl
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8198 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8199 ≠ posBlock)
  have hrest := exec_mmT5Rest_skip
    (s := bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
    (c := q.color) (q := q) (posBlock := posBlock) (moveBlock := moveBlock)
    (B := mmT5BA (encodeW p w ++ T) src 0) (Bmove := Bmove) (Bz := B) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := _) (nh := nhRest)
    (b := b) (r := r) (a := a) (pr := 0) (sc := sc)
    (by rw [h5S]; exact hl5) h7S (by rw [h0S]; exact hl0) (by rw [hl1S]; exact hl1)
    (by rw [hmS]; rw [hwrite, Mem.write_ne (Ne.symm hne)]; exact hmove) (by omega)
    hdst hdst81 hne hro (by rw [hmS]; exact hbw) (by rw [hBlenA]; omega)
    hnking h8S hZ' (by rw [hmS, Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
      (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)]; exact hB)
    hBl hnhlt hnhRest hside hside' hsideS hmn hmnS
    (by rw [h3S]; exact h3) ha ha32 (by rw [h2S]; exact h2) hr hr32 hhl hlt hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail5_zero
    (s := bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))) hprom0 hrest





theorem exec_mmTail5_nocap_nopromote_store {s : State} {posBlock moveBlock : Nat}
    {Bmove B Bz : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hking : q.type = .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS
        (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (s.mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog
      (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (s.mem.write posBlock src (encodeLE 1 0)))
      mmTail5 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have hS := bNormalS8_facts (s := s) (pc := q.code) (q := q)
    (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (m' := s.mem.write posBlock src (encodeLE 1 0))
  obtain ⟨h0S, h2S, h3S, h5S, h7S, h8S, hmS⟩ := hS
  have hl1S : (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).locals 1 = s.locals 1 := by
    simp [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2,
      bNormalS1, Locals.upd]
  have hwrite : (s.mem.write posBlock src (encodeLE 1 0)) = s.mem.write posBlock src (encodeLE 1 0) := rfl
  have hprom0 : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
    bNormalS8_ev_promote hl1 hmove hBlen hne hwrite hpromote
  have hbw : (s.mem.write posBlock src (encodeLE 1 0)) posBlock
      = some (mmT5BA (encodeW p w ++ T) src 0) := by
    rw [Mem.write_eq hpos]
    simp [mmT5BA, encodeLE, u8_ofNat_mod]
  have hBlenA : (mmT5BA (encodeW p w ++ T) src 0).length = (encodeW p w ++ T).length :=
    mmT5BA_length (by omega)
  have hsideS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    bNormalS8_ev_side hl0 hpos (by omega) hsrc81 hloadSide
  have hmnS : EvE Gen.prog (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    bNormalS8_ev_moveNum hl0 hpos (by omega) hsrc81 hloadMn
  have hnhlt : (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) < 2 ^ 64 :=
    Nat.xor_lt_two_pow h8 (hZ.1 _ _)
  have hZ' : ZobristIn (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))).mem K := by
    apply ZobristIn.of_eq hZ
    intro b hb
    rw [hmS]
    rcases hb with rfl | rfl | rfl
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8198 ≠ posBlock)
    · exact Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
        (bs := encodeLE 1 0) (by omega : 8199 ≠ posBlock)
  have hrest := exec_mmT5Rest_store
    (s := bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0)))
    (c := q.color) (q := q) (posBlock := posBlock) (moveBlock := moveBlock)
    (B := mmT5BA (encodeW p w ++ T) src 0) (Bmove := Bmove) (Bz := B) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := _) (nh := nhRest)
    (b := b) (r := r) (a := a) (pr := 0) (sc := sc)
    (by rw [h5S]; exact hl5) h7S (by rw [h0S]; exact hl0) (by rw [hl1S]; exact hl1)
    (by rw [hmS]; rw [hwrite, Mem.write_ne (Ne.symm hne)]; exact hmove) (by omega)
    hdst hdst81 hne hro (by rw [hmS]; exact hbw) (by rw [hBlenA]; omega)
    hking h8S hZ' (by rw [hmS, Mem.write_ne (m := s.mem) (b := posBlock) (o := src)
      (bs := encodeLE 1 0) (by omega : 8197 ≠ posBlock)]; exact hB)
    hBl hnhlt hnhRest hside hside' hsideS hmn hmnS
    (by rw [h3S]; exact h3) ha ha32 (by rw [h2S]; exact h2) hr hr32 rfl hhl hlt hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail5_zero
    (s := bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      (s.mem.write posBlock src (encodeLE 1 0))) hprom0 hrest



/-- Locals and memory of the drop branch's final state. -/
theorem bDropS6_facts {s : State} {t : PieceType} {c : Color} {v nh : Nat} {m' : Mem} :
    (bDropS6 s t c v nh m').locals 0 = s.locals 0 ∧
    (bDropS6 s t c v nh m').locals 2 = s.locals 2 ∧
    (bDropS6 s t c v nh m').locals 3 = s.locals 3 ∧
    (bDropS6 s t c v nh m').locals 5 = s.locals 5 ∧
    (bDropS6 s t c v nh m').locals 7 = some (u8 (Piece.code ⟨c, t⟩)) ∧
    (bDropS6 s t c v nh m').locals 8 = some (.int IntTy.u64 nh) ∧
    (bDropS6 s t c v nh m').mem = m' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]



/-- The drop branch followed by `mmTail5` (non-king dropped piece), fully
    assembled. -/
theorem exec_mmTail5_drop_skip {s : State} {posBlock moveBlock : Nat} {Bmove B Bh : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {c : Color} {t : PieceType} {i : Fin 7}
    {to nh0 nb hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 c.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (hto : (Bmove.getD 1 0).toNat = to)
    (hti : t.handIndex = some i)
    (hZ : ZobristIn s.mem K)
    (hK : s.mem 8198 = some Bh) (hBl : 2 * 1064 ≤ Bh.length)
    (hto81 : to < 81)
    (hempty : pieceByte (p.pieceAt ⟨to, hto81⟩) = 0)
    (hnb : nb = (p.hand c i).toUInt8.toNat)
    (hcnt1 : 1 ≤ nb) (hcnt18 : nb ≤ 18)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hnking : (⟨c, t⟩ : Piece).type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (h64' : nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩) < 2 ^ 64)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩)) ^^^
      K.board ⟨to, hto81⟩ ⟨(⟨c, t⟩ : Piece).code, pieceCode_lt32 ⟨c, t⟩⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog
      (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
      mmTail5 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  let nhD := nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
    K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩)
  let m' := s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))
  have hbr := exec_bDrop_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hpromote hdt hto
    hti hZ hK hBl hto81 hempty hnb hcnt1 hcnt18 h8
  have hbr' : ExS Gen.prog s bDrop .normal (bDropS6 s t c nb nhD m') := hbr
  have hB' : m' posBlock = some ((encodeW p w ++ T).take (81 + 7 * c.idx + i.val) ++
      encodeLE 1 (nb - 1) ++ (encodeW p w ++ T).drop (81 + 7 * c.idx + i.val +
        (encodeLE 1 (nb - 1)).length)) := by
    simp only [m']
    rw [Mem.write_eq hpos]
  have hci : c.idx < 2 := color_idx_lt c
  have hiw : i.val < 7 := i.isLt
  have hlen1 : (encodeLE 1 (nb - 1)).length = 1 := by simp [encodeLE]
  have hB'len : ((encodeW p w ++ T).take (81 + 7 * c.idx + i.val) ++
      encodeLE 1 (nb - 1) ++ (encodeW p w ++ T).drop (81 + 7 * c.idx + i.val +
        (encodeLE 1 (nb - 1)).length)).length = (encodeW p w ++ T).length := by
    have := take_append_drop_length (B := encodeW p w ++ T) (o := 81 + 7 * c.idx + i.val)
      (k := (encodeLE 1 (nb - 1)).length) (X := encodeLE 1 (nb - 1)) rfl (by rw [hlen1]; omega)
    simpa using this
  have hmemD : (bDropS6 s t c nb nhD m').mem = s.mem.write posBlock (81 + 7 * c.idx + i.val)
      (encodeLE 1 (nb - 1)) := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, m']
  obtain ⟨hd0, hd2, hd3, hd5, hd7, hd8, hdm⟩ :=
    bDropS6_facts (s := s) (t := t) (c := c) (v := nb) (nh := nhD) (m' := m')
  have hloc0 : (bDropS6 s t c nb nhD m').locals 0 = s.locals 0 := hd0
  have hpromD : EvE Gen.prog (bDropS6 s t c nb nhD m')
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) := by
    have hl1N : (bDropS6 s t c nb nhD m').locals 1 = s.locals 1 := by
      simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]
    have hmvN : (bDropS6 s t c nb nhD m').mem moveBlock = s.mem moveBlock := by
      rw [hmemD, Mem.write_ne (Ne.symm hne)]
    have h := ev_move_byte (s := bDropS6 s t c nb nhD m') (moveBlock := moveBlock) (off := 3) (Bmove := Bmove) (by rw [hl1N]; exact hl1)
      (by
        show (s.mem.write posBlock (81 + 7 * c.idx + i.val)
          (encodeLE 1 (nb - 1))) moveBlock = some Bmove
        rw [Mem.write_ne (Ne.symm hne)]
        exact hmove) (by have := hBlen; omega)
    rw [List.getD_eq_getElem?_getD] at hpromote
    simpa [hpromote, u8] using h
  have hsideD : EvE Gen.prog (bDropS6 s t c nb nhD m')
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    EvE_load_field_mem_write (s := s) (s' := bDropS6 s t c nb nhD m')
      (off := 96) (src := 81 + 7 * c.idx + i.val) (bs := encodeLE 1 (nb - 1)) hl0 hpos (by rw [hlen1]; omega) (by omega)
      (by rw [hlen1]; omega)
      hB' hB'len hloc0 hmemD hloadSide
  have hmnD : EvE Gen.prog (bDropS6 s t c nb nhD m')
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    EvE_load_field_mem_write (s := s) (s' := bDropS6 s t c nb nhD m')
      (off := 100) (src := 81 + 7 * c.idx + i.val) (bs := encodeLE 1 (nb - 1)) hl0 hpos (by rw [hlen1]; omega) (by omega)
      (by rw [hlen1]; omega)
      hB' hB'len hloc0 hmemD hloadMn
  obtain ⟨Bz77, hBz77, hBz77l⟩ := hZ.2.2.2.1
  have hZ' : ZobristIn (bDropS6 s t c nb nhD m').mem K := by
    apply ZobristIn.of_eq hZ
    intro bb hbb
    rw [hmemD]
    rcases hbb with rfl | rfl | rfl
    · exact Mem.write_ne (by omega : 8197 ≠ posBlock)
    · exact Mem.write_ne (by omega : 8198 ≠ posBlock)
    · exact Mem.write_ne (by omega : 8199 ≠ posBlock)
  have hrest := exec_mmT5Rest_skip (s := bDropS6 s t c nb nhD m') (c := c) (q := ⟨c, t⟩)
    (posBlock := posBlock) (moveBlock := moveBlock) (B := _) (Bmove := Bmove)
    (K := K) (dst := to) (hl := hl) (side := side) (mn := mn)
    (nh0 := nhD) (nh := nhRest) (b := b) (r := r) (a := a) (pr := 0) (sc := sc)
    (by rw [hd5]; exact hl5)
    hd7 (by rw [hd0]; exact hl0)
    (by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl1)
    (by rw [hmemD, Mem.write_ne (Ne.symm hne)]; exact hmove) (by omega) hto hto81 hne
    (by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, hro])
    hB' (by rw [hB'len, hTlen]; omega) hnking hd8 hZ'
    (by rw [hmemD, Mem.write_ne (Ne.symm hglob.1)]; exact hBz77) hBz77l
    h64' hnhRest hside hside' hsideD hmn hmnD
    (by rw [hd3]; exact h3) ha ha32
    (by rw [hd2]; exact h2) hr hr32 hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail5_zero (s := bDropS6 s t c nb nhD m') hpromD hrest




/-- The `bNtCap` tail state of the capture, non-promoting path. -/
def bNtCapS (K : Keys) (p : Position) (s : State) (nh0 src dst : Nat)
    (hsrc81 : src < 81) (hdst81 : dst < 81) (q r : Piece) (i : Fin 7)
    (hlv18 : p.hand q.color i % 256 < 18) (m3 : Mem) : State :=
  bNtCap (bNormalS4 s q.code q) r.code r i
    (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (p.hand q.color i % 256)
    (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
      (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i
          ⟨p.hand q.color i % 256, by omega⟩ ^^^
        K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i
          ⟨p.hand q.color i % 256 + 1, by omega⟩))
    m3

theorem exec_bNormal_skip_capture_concrete' {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 : Nat}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    :
    ExS Gen.prog s bNormal .normal
      (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i
        (by rw [show p.hand q.color i % 256 = (p.hand q.color i).toUInt8.toNat from rfl]; exact hlv18)
        ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write
          posBlock src (encodeLE 1 0))) := by
  have h := exec_bNormal_skip_capture_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hne
    hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcol hhand hking hlv18 hZ hB hBl
    hBh hBhl h8
  simpa [bNtCapS] using h


/-- Locals and memory of the named capture tail state. -/
theorem bNtCapS_facts {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} :
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 0 = s.locals 0 ∧
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 2 = s.locals 2 ∧
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 3 = s.locals 3 ∧
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 5 = s.locals 5 ∧
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 7 = some (u8 q.code) ∧
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem = m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtCapS, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNormalS4, bNormalS3,
      bNormalS2, bNormalS1, Locals.upd]

/-- The promote byte at the named capture tail state is 0 (non-promoting move). -/
theorem bNtCapS_ev_promote {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} {moveBlock : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hm : m moveBlock = s.mem moveBlock)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) :
    EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
  ev_promote_at
    (by simp [bNtCapS, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNormalS4, bNormalS3,
      bNormalS2, bNormalS1, Locals.upd])
    hl1
    (by simp [bNtCapS, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNormalS4, bNormalS3,
      bNormalS2, bNormalS1]; exact hm)
    hmove hBmove hpromote

/-- The `side` load at the named capture tail state. -/
theorem bNtCapS_ev_side {K : Keys} {p : Position} {s : State} {nh0 src dst hoff : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m m2 : Mem} {B : Block} {side : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hfit1 : 81 + hoff < B.length) (hhoff : hoff < 15)
    (hstore2 : store s.mem (.int ⟨8, false⟩) (.ptr posBlock (81 + hoff))
      (u8 (p.hand q.color i % 256 + 1)) = .ok m2)
    (hB2len : (B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1)).length = B.length)
    (hsrc : src < B.length)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side)) :
    EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) := by
  obtain ⟨h40, h42, h43S, h45, h47, h48, h4m⟩ := bNormalS4_facts (s := s) (pc := q.code) (q := q)
  have hload' : EvE Gen.prog (bNormalS4 s q.code q)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side) :=
    EvE_load_field_congr (s := s) (s' := bNormalS4 s q.code q) (k := 0) (by rw [h4m]) (by rw [h40]) hload
  have h := bNtCap_ev_load (s := bNormalS4 s q.code q) (posBlock := posBlock) (src := src) (hoff := hoff)
    (lv := p.hand q.color i % 256) (lvS := p.hand q.color i % 256 + 1) (rc := r.code)
    (i := i) (r := r) (B2 := B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1))
    (nh1 := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) (nh2 := (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (nh3 := ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^ (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256, by omega⟩ ^^^ K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256 + 1, by omega⟩)))
    (by rw [h40]; exact hl0) (by rw [h4m]; exact hpos) hBlen hfit1 hhoff hstore2 hB2len hsrc
    hsrc81 hstore3 (off := 96) (ty := .int ⟨32, false⟩) (Or.inl rfl)
    (by simp [Ty.size, IntTy.bytes]) hload'
  simpa [bNtCapS] using h
/-- The `move_number` load at the named capture tail state. -/
theorem bNtCapS_ev_moveNum {K : Keys} {p : Position} {s : State} {nh0 src dst hoff : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m m2 : Mem} {B : Block} {mn : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hfit1 : 81 + hoff < B.length) (hhoff : hoff < 15)
    (hstore2 : store s.mem (.int ⟨8, false⟩) (.ptr posBlock (81 + hoff))
      (u8 (p.hand q.color i % 256 + 1)) = .ok m2)
    (hB2len : (B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1)).length = B.length)
    (hsrc : src < B.length)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn)) :
    EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) := by
  obtain ⟨h40, h42, h43S, h45, h47, h48, h4m⟩ := bNormalS4_facts (s := s) (pc := q.code) (q := q)
  have hload' : EvE Gen.prog (bNormalS4 s q.code q)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn) :=
    EvE_load_field_congr (s := s) (s' := bNormalS4 s q.code q) (k := 0) (by rw [h4m]) (by rw [h40]) hload
  have h := bNtCap_ev_load (s := bNormalS4 s q.code q) (posBlock := posBlock) (src := src) (hoff := hoff)
    (lv := p.hand q.color i % 256) (lvS := p.hand q.color i % 256 + 1) (rc := r.code)
    (i := i) (r := r) (B2 := B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1))
    (nh1 := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) (nh2 := (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (nh3 := ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^ (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256, by omega⟩ ^^^ K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256 + 1, by omega⟩)))
    (by rw [h40]; exact hl0) (by rw [h4m]; exact hpos) hBlen hfit1 hhoff hstore2 hB2len hsrc
    hsrc81 hstore3 (off := 100) (ty := .int ⟨32, false⟩) (Or.inr rfl)
    (by simp [Ty.size, IntTy.bytes]) hload'
  simpa [bNtCapS] using h

/-- Local 1 and the read-only flag at the named capture tail state. -/
theorem bNtCapS_locals1_ro {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} (hro : s.ro = false) :
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 1 = s.locals 1 ∧
    (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).ro = false := by
  constructor <;>
    simp [bNtCapS, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNormalS4, bNormalS3,
      bNormalS2, bNormalS1, Locals.upd, hro]

/-- The capture, non-promoting, non-king normal case: `mmTail4` returns true.
    The block, hash, load and history facts at the named capture tail state
    are hypotheses. -/
theorem exec_mmTail4_capture_full {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    (hnking : (⟨q.color, q.type⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = s.mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m) posBlock dst side mn
        nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZCap.2.2.2.1
  obtain ⟨hS0, hS2, hS3, hS5, hS7, _, _⟩ :=
    bNtCapS_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
      (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i)
      (hlv18 := hlv18) (m := m)
  obtain ⟨hl1S, hroS⟩ := bNtCapS_locals1_ro (K := K) (p := p) (s := s) (nh0 := nh0)
    (src := src) (dst := dst) (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r)
    (i := i) (hlv18 := hlv18) (m := m) hro
  have hprom : EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
    bNtCapS_ev_promote (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
      (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlv18)
      (m := m) (moveBlock := moveBlock) (Bmove := Bmove) hl1 hmv hmove (by omega) hpromote
  have hrest := exec_mmT5Rest_skip
    (s := bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
    (c := q.color) (q := q) (posBlock := posBlock) (moveBlock := moveBlock) (B := Bcap)
    (Bmove := Bmove) (Bz := Bz) (K := K) (dst := dst) (hl := hl) (side := side) (mn := mn)
    (nh0 := nh3) (nh := nhRest) (b := b) (r := r') (a := a) (pr := 0) (sc := sc)
    (by rw [hS5]; exact hl5)
    hS7
    (by rw [hS0]; exact hl0)
    (by rw [hl1S]; exact hl1)
    (by simp only [bNtCapS]; exact hmv.trans hmove) (by omega) hdst hdst81 hne hroS
    hposCap hBcapLen hnking h8Cap
    (by show ZobristIn m K; exact hZCap)
    hBz hBzl h64' hnhRest hside hside' hsideCap hmn hmnCap
    (by rw [hS3]; exact h3) ha ha32
    (by rw [hS2]; exact h2) hr hr32 hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_normal h6
    (exec_bNormal_skip_capture_concrete' hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hne
      hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcol hhand hking hlv18 hZ hB hBl
      hBh hBhl h8)
    (by
      simpa [hm] using
        exec_mmTail5_zero (s := bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
          hprom hrest)



theorem exec_mmTail4_capture_king {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    (hmking : (⟨q.color, q.type⟩ : Piece).type = .king)
    (hmv : m moveBlock = s.mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m) posBlock dst q.color.idx side mn
        nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS
        (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS
        (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS
        (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZCap.2.2.2.1
  obtain ⟨hS0, hS2, hS3, hS5, hS7, _, _⟩ :=
    bNtCapS_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
      (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i)
      (hlv18 := hlv18) (m := m)
  obtain ⟨hl1S, hroS⟩ := bNtCapS_locals1_ro (K := K) (p := p) (s := s) (nh0 := nh0)
    (src := src) (dst := dst) (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r)
    (i := i) (hlv18 := hlv18) (m := m) hro
  have hprom : EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) :=
    bNtCapS_ev_promote (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
      (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlv18)
      (m := m) (moveBlock := moveBlock) (Bmove := Bmove) hl1 hmv hmove (by omega) hpromote
  have hrest := exec_mmT5Rest_store
    (s := bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
    (c := q.color) (q := q) (posBlock := posBlock) (moveBlock := moveBlock) (B := Bcap)
    (Bmove := Bmove) (Bz := Bz) (K := K) (dst := dst) (hl := hl) (side := side) (mn := mn)
    (nh0 := nh3) (nh := nhRest) (b := b) (r := r') (a := a) (pr := 0) (sc := sc)
    (by rw [hS5]; exact hl5)
    hS7
    (by rw [hS0]; exact hl0)
    (by rw [hl1S]; exact hl1)
    (by simp only [bNtCapS]; exact hmv.trans hmove) (by omega) hdst hdst81 hne hroS
    hposCap hBcapLen hmking h8Cap
    (by show ZobristIn m K; exact hZCap)
    hBz hBzl h64' hnhRest hside hside' hsideCap hmn hmnCap
    (by rw [hS3]; exact h3) ha ha32
    (by rw [hS2]; exact h2) hr hr32 rfl hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_normal h6
    (exec_bNormal_skip_capture_concrete' hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove hBlen hne
      hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcol hhand hking hlv18 hZ hB hBl
      hBh hBhl h8)
    (by
      simpa [hm] using
        exec_mmTail5_zero (s := bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
          hprom hrest)





/-- The tail state of the promoting, non-capturing path when the source is in the zone. -/
def bNtNoCapS (K : Keys) (s : State) (nh0 src : Nat) (hsrc81 : src < 81) (q : Piece)
    (m' : Mem) : State :=
  bNtNoCap (bNPF6 (bNormalS3 s q.code q) q.type.canPromote (src / 9)
    (inZone q.color (src / 9)))
    (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) m'

theorem exec_bNormal_promote_from_nocap_concrete' {s : State}
    {posBlock moveBlock : Nat} {Bmove B : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q : Piece} {src dst nh0 pr : Nat}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hiz : inZone q.color (src / 9) = true)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64) :
    ExS Gen.prog s bNormal .normal
      (bNtNoCapS K s nh0 src hsrc81 q (s.mem.write posBlock src (encodeLE 1 0))) := by
  have h := exec_bNormal_promote_from_nocap_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
    hBlen hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hiz hZ hB hBl h8
  simpa [bNtNoCapS] using h


/-- A move-byte load at any state whose local 1 and move block agree with the
    entry state. -/
theorem ev_move_val_at {s sN : State} {moveBlock off val : Nat} {Bmove : Block}
    (hl1 : sN.locals 1 = s.locals 1) (hl1s : s.locals 1 = some (posPtr' moveBlock))
    (hmove : sN.mem moveBlock = s.mem moveBlock)
    (hm : s.mem moveBlock = some Bmove) (hBmove : off + 1 ≤ Bmove.length)
    (hval : (Bmove.getD off 0).toNat = val) :
    EvE Gen.prog sN (.load (.int ⟨8, false⟩) (.field (.var 1) off)) (u8 val) := by
  have h := ev_move_byte (s := sN) (moveBlock := moveBlock) (off := off)
    (Bmove := Bmove) (by rw [hl1]; exact hl1s) (by rw [hmove]; exact hm) hBmove
  rw [List.getD_eq_getElem?_getD] at hval
  simpa [hval, u8] using h

/-- Locals and memory of the promoting no-capture tail state. -/
theorem bNtNoCapS_facts {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m' : Mem} :
    (bNtNoCapS K s nh0 src hsrc81 q m').locals 0 = s.locals 0 ∧
    (bNtNoCapS K s nh0 src hsrc81 q m').locals 2 = s.locals 2 ∧
    (bNtNoCapS K s nh0 src hsrc81 q m').locals 3 = s.locals 3 ∧
    (bNtNoCapS K s nh0 src hsrc81 q m').locals 5 = s.locals 5 ∧
    (bNtNoCapS K s nh0 src hsrc81 q m').locals 7 = some (u8 q.code) ∧
    (bNtNoCapS K s nh0 src hsrc81 q m').locals 8
      = some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) ∧
    (bNtNoCapS K s nh0 src hsrc81 q m').mem = m' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPF6, bNPF5, bNPF4, bNPF3, bNPF2,
      bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]

/-- The promote byte at the promoting no-capture tail state. -/
theorem bNtNoCapS_ev_promote {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m : Mem} {moveBlock pr : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hm : m moveBlock = s.mem moveBlock)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = pr) :
    EvE Gen.prog (bNtNoCapS K s nh0 src hsrc81 q m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr) := by
  have hl1N : (bNtNoCapS K s nh0 src hsrc81 q m).locals 1 = s.locals 1 := by
    simp [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPF6, bNPF5, bNPF4, bNPF3, bNPF2,
      bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have hmN : (bNtNoCapS K s nh0 src hsrc81 q m).mem moveBlock = s.mem moveBlock := by
    simp [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1, Locals.upd]; exact hm
  exact ev_move_val_at hl1N hl1 hmN hmove (by omega) hpromote

/-- The promotion sub-block only changes locals 7 and 35-39. -/
theorem mmT5P6_facts {s : State} {t : PieceType} {c : Color} :
    (mmT5P6 s t c).locals 0 = s.locals 0 ∧
    (mmT5P6 s t c).locals 1 = s.locals 1 ∧
    (mmT5P6 s t c).locals 5 = s.locals 5 ∧
    (mmT5P6 s t c).locals 8 = s.locals 8 ∧
    (mmT5P6 s t c).mem = s.mem ∧
    (mmT5P6 s t c).ro = s.ro := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd]

/-- After the promotion sub-block, local 7 holds the promoted piece. -/
theorem mmT5P6_locals7 {s : State} {t : PieceType} {c : Color} :
    (mmT5P6 s t c).locals 7 = some (u8 (Piece.code ⟨c, t.promote⟩)) := by
  simp [mmT5P6, Locals.upd]

/-- Locals 2 and 3 are untouched by the promotion sub-block. -/
theorem mmT5P6_locals23 {s : State} {t : PieceType} {c : Color} :
    (mmT5P6 s t c).locals 2 = s.locals 2 ∧ (mmT5P6 s t c).locals 3 = s.locals 3 := by
  refine ⟨?_, ?_⟩ <;>
    simp [mmT5P6, mmT5P5, mmT5P4, mmT5P3, mmT5P2, mmT5P1, Locals.upd]

/-- A `u32`/`u64` field load at offset 96 or 100 survives the promoting
    no-capture tail's `board[src]` write. -/
theorem bNtNoCapS_ev_load {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m : Mem} {B : Block} {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (bNtNoCapS K s nh0 src hsrc81 q m) (.load ty (.field (.var 0) off)) v :=
  bNtNoCap_ev_load
    (s := bNPF6 (bNormalS3 s q.code q) q.type.canPromote (src / 9) (inZone q.color (src / 9)))
    (posBlock := posBlock) (src := src)
    (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) (m' := m)
    (off := off) (ty := ty) (v := v)
    (by
      simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1,
        Locals.upd]
      exact hl0)
    (by
      simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1]
      exact hpos)
    hBlen hsrc hsrc81 hstore hOff hsz
    (EvE_load_field_congr (s := s) (s' := bNPF6 (bNormalS3 s q.code q) q.type.canPromote
        (src / 9) (inZone q.color (src / 9))) (k := 0)
      (by
        simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1])
      (by
        simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1,
          Locals.upd])
      hload)

/-- The promoting, non-capturing, non-king normal case: `mmTail4` returns
    true. The tail hypotheses are stated at the post-promote state. -/
theorem exec_mmTail4_promote_from_nocap_full {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = s.mem.write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hiz : inZone q.color (src / 9) = true)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = s.mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZCap.2.2.2.1
  have hprom := bNtNoCapS_ev_promote (K := K) (s := s) (nh0 := nh0) (src := src)
    (hsrc81 := hsrc81) (q := q) (m := m) (moveBlock := moveBlock) (pr := pr)
    (Bmove := Bmove) hl1 hmv hmove (by omega) hpromote
  have hProm := exec_mmT5Promote_some (s := bNtNoCapS K s nh0 src hsrc81 q m)
    (q := q) (c := q.color) (pr := pr)
    (by rw [bNtNoCapS_facts.2.2.2.1]; exact hl5)
    (bNtNoCapS_facts (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
      (q := q) (m' := m)).2.2.2.2.1
    hcp hprom hpr0
  have hrest := exec_mmT5Rest_skip
    (s := mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
    (c := q.color) (q := ⟨q.color, q.type.promote⟩) (posBlock := posBlock)
    (moveBlock := moveBlock) (B := Bcap) (Bmove := Bmove) (Bz := Bz) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := nh3) (nh := nhRest)
    (b := b) (r := r') (a := a) (pr := 0) (sc := sc)
    (by rw [mmT5P6_facts.2.2.1, bNtNoCapS_facts.2.2.2.1]; exact hl5)
    (mmT5P6_locals7 (s := bNtNoCapS K s nh0 src hsrc81 q m) (t := q.type) (c := q.color))
    (by rw [mmT5P6_facts.1, bNtNoCapS_facts.1]; exact hl0)
    (by
      rw [mmT5P6_facts.2.1]
      simp [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPF6, bNPF5, bNPF4, bNPF3, bNPF2,
        bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
      exact hl1)
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hmv.trans hmove)
    (by omega) hdst hdst81 hne
    (by
      rw [mmT5P6_facts.2.2.2.2.2]
      simp [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPF6, bNPF5, bNPF4, bNPF3, bNPF2,
        bNPF1, bNormalS3, bNormalS2, bNormalS1, hro])
    hposCap hBcapLen hnking h8Cap
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hZCap)
    hBz hBzl h64' hnhRest hside hside' hsideCap hmn hmnCap
    (by
      rw [(mmT5P6_locals23 (s := bNtNoCapS K s nh0 src hsrc81 q m) (t := q.type)
        (c := q.color)).2, bNtNoCapS_facts.2.2.1]
      exact h3)
    ha ha32
    (by
      rw [(mmT5P6_locals23 (s := bNtNoCapS K s nh0 src hsrc81 q m) (t := q.type)
        (c := q.color)).1, bNtNoCapS_facts.2.1]
      exact h2)
    hr hr32 hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_normal h6
    (exec_bNormal_promote_from_nocap_concrete' hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
      hBlen hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hiz hZ hB hBl h8)
    (by
      simpa [hm, mmTail5_decomp] using ExS.seq hProm hrest)



/-- The tail state of the promoting, non-capturing path when only the
    destination is in the zone. -/
def bNtNoCapST (K : Keys) (s : State) (nh0 src : Nat) (hsrc81 : src < 81)
    (q : Piece) (dst : Nat) (m' : Mem) : State :=
  bNtNoCap (bNPT8 (bNormalS3 s q.code q) q.type.canPromote (src / 9)
    (inZone q.color (src / 9)) (dst / 9) (inZone q.color (dst / 9)))
    (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) m'

theorem exec_bNormal_promote_to_nocap_concrete' {s : State}
    {posBlock moveBlock : Nat} {Bmove B : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q : Piece} {src dst nh0 pr : Nat}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hizf : inZone q.color (src / 9) = false)
    (hizt : inZone q.color (dst / 9) = true)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64) :
    ExS Gen.prog s bNormal .normal
      (bNtNoCapST K s nh0 src hsrc81 q dst (s.mem.write posBlock src (encodeLE 1 0))) := by
  have h := exec_bNormal_promote_to_nocap_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
    hBlen hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hizf hizt
    hZ hB hBl h8
  simpa [bNtNoCapST] using h


/-- Locals and memory of the promoting to-zone no-capture tail state. -/
theorem bNtNoCapST_facts {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m' : Mem} :
    (bNtNoCapST K s nh0 src hsrc81 q dst m').locals 0 = s.locals 0 ∧
    (bNtNoCapST K s nh0 src hsrc81 q dst m').locals 2 = s.locals 2 ∧
    (bNtNoCapST K s nh0 src hsrc81 q dst m').locals 3 = s.locals 3 ∧
    (bNtNoCapST K s nh0 src hsrc81 q dst m').locals 5 = s.locals 5 ∧
    (bNtNoCapST K s nh0 src hsrc81 q dst m').locals 7 = some (u8 q.code) ∧
    (bNtNoCapST K s nh0 src hsrc81 q dst m').locals 8
      = some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) ∧
    (bNtNoCapST K s nh0 src hsrc81 q dst m').mem = m' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPT8, bNPT7, bNPT6, bNPT5, bNPT4,
      bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]

/-- A `u32`/`u64` field load at offset 96 or 100 survives the promoting
    to-zone no-capture tail's `board[src]` write. -/
theorem bNtNoCapST_ev_load {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} {B : Block} {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (bNtNoCapST K s nh0 src hsrc81 q dst m)
      (.load ty (.field (.var 0) off)) v :=
  bNtNoCap_ev_load
    (s := bNPT8 (bNormalS3 s q.code q) q.type.canPromote (src / 9)
      (inZone q.color (src / 9)) (dst / 9) (inZone q.color (dst / 9)))
    (posBlock := posBlock) (src := src)
    (nh := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) (m' := m)
    (off := off) (ty := ty) (v := v)
    (by
      simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2,
        bNormalS1, Locals.upd]
      exact hl0)
    (by
      simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2,
        bNormalS1]
      exact hpos)
    hBlen hsrc hsrc81 hstore hOff hsz
    (EvE_load_field_congr (s := s) (s' := bNPT8 (bNormalS3 s q.code q) q.type.canPromote
        (src / 9) (inZone q.color (src / 9)) (dst / 9) (inZone q.color (dst / 9))) (k := 0)
      (by
        simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2,
          bNormalS1])
      (by
        simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2,
          bNormalS1, Locals.upd])
      hload)

/-- The promote byte at the promoting to-zone no-capture tail state. -/
theorem bNtNoCapST_ev_promote {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} {moveBlock pr : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hm : m moveBlock = s.mem moveBlock)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = pr) :
    EvE Gen.prog (bNtNoCapST K s nh0 src hsrc81 q dst m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr) := by
  have hl1N : (bNtNoCapST K s nh0 src hsrc81 q dst m).locals 1 = s.locals 1 := by
    simp [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPT8, bNPT7, bNPT6, bNPT5, bNPT4,
      bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have hmN : (bNtNoCapST K s nh0 src hsrc81 q dst m).mem moveBlock = s.mem moveBlock := by
    simp [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1, Locals.upd]; exact hm
  exact ev_move_val_at hl1N hl1 hmN hmove (by omega) hpromote



theorem exec_mmTail4_promote_to_nocap_full {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = s.mem.write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hizf : inZone q.color (src / 9) = false)
    (hizt : inZone q.color (dst / 9) = true)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = s.mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZCap.2.2.2.1
  have hprom := bNtNoCapST_ev_promote (K := K) (s := s) (nh0 := nh0) (src := src)
    (hsrc81 := hsrc81) (q := q) (dst := dst) (m := m) (moveBlock := moveBlock) (pr := pr)
    (Bmove := Bmove) hl1 hmv hmove (by omega) hpromote
  have hProm := exec_mmT5Promote_some (s := bNtNoCapST K s nh0 src hsrc81 q dst m)
    (q := q) (c := q.color) (pr := pr)
    (by rw [bNtNoCapST_facts.2.2.2.1]; exact hl5)
    (bNtNoCapST_facts (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
      (q := q) (dst := dst) (m' := m)).2.2.2.2.1
    hcp hprom hpr0
  have hrest := exec_mmT5Rest_skip
    (s := mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
    (c := q.color) (q := ⟨q.color, q.type.promote⟩) (posBlock := posBlock)
    (moveBlock := moveBlock) (B := Bcap) (Bmove := Bmove) (Bz := Bz) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := nh3) (nh := nhRest)
    (b := b) (r := r') (a := a) (pr := 0) (sc := sc)
    (by rw [mmT5P6_facts.2.2.1, bNtNoCapST_facts.2.2.2.1]; exact hl5)
    (mmT5P6_locals7 (s := bNtNoCapST K s nh0 src hsrc81 q dst m) (t := q.type) (c := q.color))
    (by rw [mmT5P6_facts.1, bNtNoCapST_facts.1]; exact hl0)
    (by
      rw [mmT5P6_facts.2.1]
      simp [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPT8, bNPT7, bNPT6, bNPT5, bNPT4,
        bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
      exact hl1)
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hmv.trans hmove)
    (by omega) hdst hdst81 hne
    (by
      rw [mmT5P6_facts.2.2.2.2.2]
      simp [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1, bNPT8, bNPT7, bNPT6, bNPT5, bNPT4,
        bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, hro])
    hposCap hBcapLen hnking h8Cap
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hZCap)
    hBz hBzl h64' hnhRest hside hside' hsideCap hmn hmnCap
    (by
      rw [(mmT5P6_locals23 (s := bNtNoCapST K s nh0 src hsrc81 q dst m) (t := q.type)
        (c := q.color)).2, bNtNoCapST_facts.2.2.1]
      exact h3)
    ha ha32
    (by
      rw [(mmT5P6_locals23 (s := bNtNoCapST K s nh0 src hsrc81 q dst m) (t := q.type)
        (c := q.color)).1, bNtNoCapST_facts.2.1]
      exact h2)
    hr hr32 hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_normal h6
    (exec_bNormal_promote_to_nocap_concrete' hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
      hBlen hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hizf hizt hZ hB hBl h8)
    (by
      simpa [hm, mmTail5_decomp] using ExS.seq hProm hrest)




/-- The capture tail state of the promoting path (source in the zone). -/
def bNtCapSP (K : Keys) (p : Position) (s : State) (nh0 src dst : Nat)
    (hsrc81 : src < 81) (hdst81 : dst < 81) (q r : Piece) (i : Fin 7)
    (hlv18 : p.hand q.color i % 256 < 18) (m3 : Mem) : State :=
  bNtCap (bNPF6 (bNormalS3 s q.code q) q.type.canPromote (src / 9)
      (inZone q.color (src / 9))) r.code r i
    (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (p.hand q.color i % 256)
    (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
      (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256, by omega⟩ ^^^
        K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256 + 1, by omega⟩))
    m3

theorem exec_bNormal_promote_from_capture_concrete' {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 pr : Nat}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hiz : inZone q.color (src / 9) = true)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64) :
    ExS Gen.prog s bNormal .normal
      (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i
        hlv18
        ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write
          posBlock src (encodeLE 1 0))) := by
  have h := exec_bNormal_promote_from_capture_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
    hBlen hne hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hiz hcol
    hhand hking
    (by rw [show (p.hand q.color i).toUInt8.toNat = p.hand q.color i % 256 from rfl]; exact hlv18)
    hZ hB hBl hBh hBhl h8
  simpa [bNtCapSP] using h


/-- Locals and memory of the promoting capture tail state. -/
theorem bNtCapSP_facts {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} :
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 0 = s.locals 0 ∧
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 2 = s.locals 2 ∧
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 3 = s.locals 3 ∧
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 5 = s.locals 5 ∧
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 7 = some (u8 q.code) ∧
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem = m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPF6, bNPF5, bNPF4,
      bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]

/-- The promote byte at the promoting capture tail state. -/
theorem bNtCapSP_ev_promote {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} {moveBlock pr : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hm : m moveBlock = s.mem moveBlock)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = pr) :
    EvE Gen.prog (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr) := by
  have hl1N : (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 1 = s.locals 1 := by
    simp [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPF6, bNPF5, bNPF4,
      bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have hmN : (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem moveBlock
      = s.mem moveBlock := by
    simp [bNtCapSP]; exact hm
  exact ev_move_val_at hl1N hl1 hmN hmove (by omega) hpromote

/-- A field load at offset 96 or 100 survives the promoting capture tail's
    hand and `board[src]` writes. -/
theorem bNtCapSP_ev_load {K : Keys} {p : Position} {s : State} {nh0 src dst hoff : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m m2 : Mem} {B : Block}
    {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hfit1 : 81 + hoff < B.length) (hhoff : hoff < 15)
    (hstore2 : store s.mem (.int ⟨8, false⟩) (.ptr posBlock (81 + hoff))
      (u8 (p.hand q.color i % 256 + 1)) = .ok m2)
    (hB2len : (B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1)).length = B.length)
    (hsrc : src < B.length) (hsrc81 : src < 81)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load ty (.field (.var 0) off)) v :=
  bNtCap_ev_load
    (s := bNPF6 (bNormalS3 s q.code q) q.type.canPromote (src / 9) (inZone q.color (src / 9)))
    (posBlock := posBlock) (src := src) (hoff := hoff)
    (lv := p.hand q.color i % 256) (lvS := p.hand q.color i % 256 + 1)
    (rc := r.code)
    (nh1 := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (nh2 := (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (nh3 := ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
      (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256, by omega⟩ ^^^
        K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256 + 1, by omega⟩))
    (i := i) (r := r) (B2 := B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1))
    (by
      simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1,
        Locals.upd]
      exact hl0)
    (by
      simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1]
      exact hpos)
    hBlen hfit1 hhoff hstore2 hB2len hsrc hsrc81 hstore3 hOff hsz
    (EvE_load_field_congr (s := s) (s' := bNPF6 (bNormalS3 s q.code q) q.type.canPromote
        (src / 9) (inZone q.color (src / 9))) (k := 0)
      (by
        simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1])
      (by
        simp [bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1,
          Locals.upd])
      hload)

/-- Local 1 and the read-only flag at the promoting capture tail state. -/
theorem bNtCapSP_locals1_ro {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} (hro : s.ro = false) :
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 1 = s.locals 1 ∧
    (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).ro = false := by
  constructor <;>
    simp [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPF6, bNPF5, bNPF4,
      bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd, hro]

/-- Any successful promotion sub-block composes with the rest of `mmTail5`. -/
theorem exec_mmTail5_of_promote {s s1 : State} {r : Outcome} {sF : State}
    (hProm : ExS Gen.prog s mmT5Promote .normal s1)
    (hRest : ExS Gen.prog s1 mmT5Rest r sF) :
    ExS Gen.prog s mmTail5 r sF := by
  rw [mmTail5_decomp]
  exact ExS.seq hProm hRest



theorem exec_mmTail4_promote_from_capture_full {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = (s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hiz : inZone q.color (src / 9) = true)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : (p.hand q.color i).toUInt8.toNat < 18)
    (hlvm : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = s.mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZCap.2.2.2.1
  have hprom := bNtCapSP_ev_promote (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
    (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := by omega) (m := m) (moveBlock := moveBlock) (pr := pr)
    (Bmove := Bmove) hl1 hmv hmove (by omega) hpromote
  have hProm := exec_mmT5Promote_some (s := bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m)
    (q := q) (c := q.color) (pr := pr)
    (by rw [bNtCapSP_facts.2.2.2.1]; exact hl5)
    (bNtCapSP_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
      (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := by omega) (m := m)).2.2.2.2.1
    hcp hprom hpr0
  have hrest := exec_mmT5Rest_skip
    (s := mmT5P6 (bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
    (c := q.color) (q := ⟨q.color, q.type.promote⟩) (posBlock := posBlock)
    (moveBlock := moveBlock) (B := Bcap) (Bmove := Bmove) (Bz := Bz) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := nh3) (nh := nhRest)
    (b := b) (r := r') (a := a) (pr := 0) (sc := sc)
    (by rw [mmT5P6_facts.2.2.1, bNtCapSP_facts.2.2.2.1]; exact hl5)
    (mmT5P6_locals7 (s := bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) (t := q.type) (c := q.color))
    (by rw [mmT5P6_facts.1, bNtCapSP_facts.1]; exact hl0)
    (by
      rw [mmT5P6_facts.2.1]
      simp [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
        bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPF6, bNPF5, bNPF4,
        bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
      exact hl1)
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hmv.trans hmove)
    (by omega) hdst hdst81 hne
    (by
      rw [mmT5P6_facts.2.2.2.2.2]
      simp [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
        bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPF6, bNPF5, bNPF4,
        bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, hro])
    hposCap hBcapLen hnking h8Cap
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hZCap)
    hBz hBzl h64' hnhRest hside hside' hsideCap hmn hmnCap
    (by
      rw [(mmT5P6_locals23 (s := bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) (t := q.type)
        (c := q.color)).2, bNtCapSP_facts.2.2.1]
      exact h3)
    ha ha32
    (by
      rw [(mmT5P6_locals23 (s := bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) (t := q.type)
        (c := q.color)).1, bNtCapSP_facts.2.1]
      exact h2)
    hr hr32 hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_normal h6
    (exec_bNormal_promote_from_capture_concrete' hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
      hBlen hne hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hiz hcol hhand hking hlv18 hZ hB hBl hBh hBhl h8)
    (by
      simpa [hm, mmTail5_decomp] using exec_mmTail5_of_promote hProm hrest)




def bNtCapSPT (K : Keys) (p : Position) (s : State) (nh0 src dst : Nat)
    (hsrc81 : src < 81) (hdst81 : dst < 81) (q r : Piece) (i : Fin 7)
    (hlv18 : p.hand q.color i % 256 < 18) (m3 : Mem) : State :=
  bNtCap (bNPT8 (bNormalS3 s q.code q) q.type.canPromote (src / 9)
      (inZone q.color (src / 9)) (dst / 9) (inZone q.color (dst / 9))) r.code r i
    (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (p.hand q.color i % 256)
    (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
      (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256, by omega⟩ ^^^
        K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256 + 1, by omega⟩))
    m3

theorem exec_bNormal_promote_to_capture_concrete' {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 pr : Nat}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hizf : inZone q.color (src / 9) = false)
    (hizt : inZone q.color (dst / 9) = true)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64) :
    ExS Gen.prog s bNormal .normal
      (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i
        hlv18
        ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write
          posBlock src (encodeLE 1 0))) := by
  have h := exec_bNormal_promote_to_capture_concrete hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
    hBlen hne hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hizf hizt hcol
    hhand hking
    (by rw [show (p.hand q.color i).toUInt8.toNat = p.hand q.color i % 256 from rfl]; exact hlv18)
    hZ hB hBl hBh hBhl h8
  simpa [bNtCapSPT] using h


/-- Locals and memory of the promoting to-zone capture tail state. -/
theorem bNtCapSPT_facts {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} :
    (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 0 = s.locals 0 ∧
    (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 2 = s.locals 2 ∧
    (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 3 = s.locals 3 ∧
    (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 5 = s.locals 5 ∧
    (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 7 = some (u8 q.code) ∧
    (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem = m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bNtCapSPT, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPT8, bNPT7, bNPT6,
      bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]

theorem bNtCapSPT_ev_promote {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m : Mem} {moveBlock pr : Nat} {Bmove : Block}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hm : m moveBlock = s.mem moveBlock)
    (hmove : s.mem moveBlock = some Bmove) (hBmove : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = pr) :
    EvE Gen.prog (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 pr) := by
  have hl1N : (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 1 = s.locals 1 := by
    simp [bNtCapSPT, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
      bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPT8, bNPT7, bNPT6, bNPT5, bNPT4,
      bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have hmN : (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem moveBlock
      = s.mem moveBlock := by
    simp [bNtCapSPT]; exact hm
  exact ev_move_val_at hl1N hl1 hmN hmove (by omega) hpromote



theorem bNtCapSPT_ev_load {K : Keys} {p : Position} {s : State} {nh0 src dst hoff : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m m2 : Mem} {B : Block}
    {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hfit1 : 81 + hoff < B.length) (hhoff : hoff < 15)
    (hstore2 : store s.mem (.int ⟨8, false⟩) (.ptr posBlock (81 + hoff))
      (u8 (p.hand q.color i % 256 + 1)) = .ok m2)
    (hB2len : (B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1)).length = B.length)
    (hsrc : src < B.length) (hsrc81 : src < 81)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load ty (.field (.var 0) off)) v :=
  bNtCap_ev_load
    (s := bNPT8 (bNormalS3 s q.code q) q.type.canPromote (src / 9)
      (inZone q.color (src / 9)) (dst / 9) (inZone q.color (dst / 9)))
    (posBlock := posBlock) (src := src) (hoff := hoff)
    (lv := p.hand q.color i % 256) (lvS := p.hand q.color i % 256 + 1)
    (rc := r.code)
    (nh1 := nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (nh2 := (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (nh3 := ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
      (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256, by omega⟩ ^^^
        K.hand ⟨q.color.idx, color_idx_lt q.color⟩ i ⟨p.hand q.color i % 256 + 1, by omega⟩))
    (i := i) (r := r) (B2 := B.take (81 + hoff) ++ [UInt8.ofNat (p.hand q.color i % 256 + 1)] ++
      B.drop (81 + hoff + 1))
    (by
      simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2,
        bNormalS1, Locals.upd]
      exact hl0)
    (by
      simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2,
        bNormalS1]
      exact hpos)
    hBlen hfit1 hhoff hstore2 hB2len hsrc hsrc81 hstore3 hOff hsz
    (EvE_load_field_congr (s := s) (s' := bNPT8 (bNormalS3 s q.code q) q.type.canPromote
        (src / 9) (inZone q.color (src / 9)) (dst / 9) (inZone q.color (dst / 9))) (k := 0)
      (by
        simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1])
      (by
        simp [bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1,
          Locals.upd])
      hload)




theorem exec_mmTail4_promote_to_capture_full {s : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = (s.mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : s.locals 6 = some (u8 0))
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hizf : inZone q.color (src / 9) = false)
    (hizt : inZone q.color (dst / 9) = true)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : (p.hand q.color i).toUInt8.toNat < 18)
    (hlvm : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = s.mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZCap.2.2.2.1
  have hprom := bNtCapSPT_ev_promote (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
    (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm) (m := m) (moveBlock := moveBlock) (pr := pr)
    (Bmove := Bmove) hl1 hmv hmove (by omega) hpromote
  have hProm := exec_mmT5Promote_some (s := bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m)
    (q := q) (c := q.color) (pr := pr)
    (by
      rw [(bNtCapSPT_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
        (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm)
        (m := m)).2.2.2.1]
      exact hl5)
    (bNtCapSPT_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst)
      (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm)
      (m := m)).2.2.2.2.1
    hcp hprom hpr0
  have hrest := exec_mmT5Rest_skip
    (s := mmT5P6 (bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
    (c := q.color) (q := ⟨q.color, q.type.promote⟩) (posBlock := posBlock)
    (moveBlock := moveBlock) (B := Bcap) (Bmove := Bmove) (Bz := Bz) (K := K)
    (dst := dst) (hl := hl) (side := side) (mn := mn) (nh0 := nh3) (nh := nhRest)
    (b := b) (r := r') (a := a) (pr := 0) (sc := sc)
    (by rw [mmT5P6_facts.2.2.1, (bNtCapSPT_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst) (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm) (m := m)).2.2.2.1]; exact hl5)
    (mmT5P6_locals7 (s := bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) (t := q.type) (c := q.color))
    (by rw [mmT5P6_facts.1, (bNtCapSPT_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst) (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm) (m := m)).1]; exact hl0)
    (by
      rw [mmT5P6_facts.2.1]
      simp [bNtCapSPT, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
        bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPT8, bNPT7, bNPT6,
        bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
      exact hl1)
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hmv.trans hmove)
    (by omega) hdst hdst81 hne
    (by
      rw [mmT5P6_facts.2.2.2.2.2]
      simp [bNtCapSPT, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
        bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNPT8, bNPT7, bNPT6,
        bNPT5, bNPT4, bNPF3, bNPF2, bNPF1, bNormalS3, bNormalS2, bNormalS1, hro])
    hposCap hBcapLen hnking h8Cap
    (by rw [mmT5P6_facts.2.2.2.2.1]; exact hZCap)
    hBz hBzl h64' hnhRest hside hside' hsideCap hmn hmnCap
    (by
      rw [(mmT5P6_locals23 (s := bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) (t := q.type)
        (c := q.color)).2, (bNtCapSPT_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst) (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm) (m := m)).2.2.1]
      exact h3)
    ha ha32
    (by
      rw [(mmT5P6_locals23 (s := bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlvm m) (t := q.type)
        (c := q.color)).1, (bNtCapSPT_facts (K := K) (p := p) (s := s) (nh0 := nh0) (src := src) (dst := dst) (hsrc81 := hsrc81) (hdst81 := hdst81) (q := q) (r := r) (i := i) (hlv18 := hlvm) (m := m)).2.1]
      exact h2)
    hr hr32 hhl hlt
    hloadFS hcall hmem hl0c h41c hroc h43 hb
  exact exec_mmTail4_normal h6
    (exec_bNormal_promote_to_capture_concrete' hw hl0 hl1 hl5 hl8 hro hpos hTlen hmove
      hBlen hne hsrc hdst hpiece0 hpromote hdrop hsrc81 hdst81 hq hcap hcp hpr0 hpr32 hizf hizt hcol hhand hking hlv18 hZ hB hBl hBh hBhl h8)
    (by
      simpa [hm, mmTail5_decomp] using exec_mmTail5_of_promote hProm hrest)





theorem exec_mmTail4_drop {s : State} {posBlock moveBlock : Nat} {Bmove B Bh : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {c : Color} {t : PieceType} {i : Fin 7}
    {to nh0 nb hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 c.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (hto : (Bmove.getD 1 0).toNat = to)
    (hti : t.handIndex = some i)
    (hZ : ZobristIn s.mem K)
    (hK : s.mem 8198 = some Bh) (hBl : 2 * 1064 ≤ Bh.length)
    (hto81 : to < 81)
    (hempty : pieceByte (p.pieceAt ⟨to, hto81⟩) = 0)
    (hnb : nb = (p.hand c i).toUInt8.toNat)
    (hcnt1 : 1 ≤ nb) (hcnt18 : nb ≤ 18)
    (h8 : nh0 < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hnking : (⟨c, t⟩ : Piece).type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (h64' : nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩) < 2 ^ 64)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩)) ^^^
      K.board ⟨to, hto81⟩ ⟨(⟨c, t⟩ : Piece).code, pieceCode_lt32 ⟨c, t⟩⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) {d : Nat} (h6 : s.locals 6 = some (u8 d)) (hd : d ≠ 0) :
    ExS Gen.prog s mmTail4 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have htail := exec_mmTail5_drop_skip (B := Bh) (s := s) (p := p) (K := K) (c := c) (t := t) (i := i) (sc := sc) (hw := hw) (hl0 := hl0) (hl1 := hl1) (hl5 := hl5) (hl8 := hl8) (hro := hro) (hpos := hpos) (hTlen := hTlen) (hmove := hmove) (hBlen := hBlen) (hpromote := hpromote) (hdt := hdt) (hto := hto) (hti := hti) (hZ := hZ) (hK := hK) (hBl := hBl) (hto81 := hto81) (hempty := hempty) (hnb := hnb) (hcnt1 := hcnt1) (hcnt18 := hcnt18) (h8 := h8) (hne := hne) (hglob := hglob) (hnking := hnking) (hside := hside) (hside' := hside') (hloadSide := hloadSide) (hmn := hmn) (hloadMn := hloadMn) (h3 := h3) (ha := ha) (ha32 := ha32) (h2 := h2) (hr := hr) (hr32 := hr32) (h64' := h64') (hhl := hhl) (hlt := hlt) (hnhRest := hnhRest) (hloadFS := hloadFS) (hcall := hcall) (hmem := hmem) (hl0c := hl0c) (h41c := h41c) (hroc := hroc) (h43 := h43) (hb := hb)
  exact exec_mmTail4 (isdrop := d) h6 (by
    rw [if_pos (by simpa using hd)]
    exact exec_bDrop_concrete (s := s) (p := p) (K := K) (c := c) (t := t) (i := i) (hw := hw) (hl0 := hl0) (hl1 := hl1) (hl5 := hl5) (hl8 := hl8) (hro := hro) (hpos := hpos) (hTlen := hTlen) (hmove := hmove) (hBlen := hBlen) (hpromote := hpromote) (hdt := hdt) (hto := hto) (hti := hti) (hZ := hZ) (hK := hK) (hBl := hBl) (hto81 := hto81) (hempty := hempty) (hnb := hnb) (hcnt1 := hcnt1) (hcnt18 := hcnt18) (h8 := h8)) htail


/-! ## The hash step of `mmTail3` -/

/-- The hash step only changes local 8. -/
theorem mmHash_locals {s : State} {h g j : Nat} (hj : j ≠ 8) :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.locals j = s.locals j := by
  simp [Locals.upd, hj]

theorem mmHash_mem {s : State} {h g : Nat} :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.mem = s.mem := rfl

theorem mmHash_ro {s : State} {h g : Nat} :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.ro = s.ro := rfl

theorem mmHash_locals8 {s : State} {h g : Nat} :
    { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }.locals 8
      = some (.int IntTy.u64 (h ^^^ g)) := by
  simp [Locals.upd]

/-- The counters end state does not depend on the entry's local 8. -/
theorem mmT5FS'_upd8 {s : State} {h g : Nat} {posBlock dst side mn nh qc tc : Nat} :
    mmT5FS' { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }
        posBlock dst side mn nh qc tc
      = mmT5FS' s posBlock dst side mn nh qc tc := by
  simp only [mmT5FS']
  congr 2
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

/-- The counters end state does not depend on the entry's local 8 (structure
    literal form, for rewriting). -/
theorem mmT5FS'_upd8' {s : State} {h g : Nat} {posBlock dst side mn nh qc tc : Nat} :
    mmT5FS' { locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)), mem := s.mem, ro := s.ro }
        posBlock dst side mn nh qc tc
      = mmT5FS' s posBlock dst side mn nh qc tc :=
  mmT5FS'_upd8

/-- A field load at local 0 survives the `mmTail3` hash step. -/
theorem EvE_hash {s : State} {h g : Nat} {ty : Ty} {v : Val} {off : Nat}
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }
      (.load ty (.field (.var 0) off)) v :=
  EvE_load_field_congr (s := s) (s' := { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) })
    (k := 0) rfl (mmHash_locals (by decide)) hload

/-- The history-prefix state built from `mmT5FS'` does not depend on the
    entry's local 8. -/
theorem mmT5HistPre_FS_upd8 {s : State} {h g : Nat}
    {posBlock dst side mn nh qc tc hl cidx : Nat} {hashBytes : Block} :
    mmT5HistPre (mmT5FS' { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }
        posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes
      = mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes := by
  rw [mmT5FS'_upd8']

/-- `mmT5FS'` depends on the entry state only through locals other than 8,
    memory and the read-only flag. -/
theorem mmT5FS'_congr {s s' : State} {posBlock dst side mn nh qc tc : Nat}
    (hloc : ∀ j, j ≠ 8 → s'.locals j = s.locals j)
    (hmem : s'.mem = s.mem) (hro : s'.ro = s.ro) :
    mmT5FS' s' posBlock dst side mn nh qc tc = mmT5FS' s posBlock dst side mn nh qc tc := by
  simp only [mmT5FS']
  rw [hmem, hro]
  congr 1
  funext j
  simp only [Locals.upd]
  by_cases hj8 : j = 8
  · by_cases hj40 : j = 40 <;> simp [hj8, hj40]
  · by_cases hj40 : j = 40 <;> simp [hj8, hj40, hloc j hj8]

/-- A field load at the counters end state only depends on the entry's
    non-hash locals, memory and read-only flag. -/
theorem EvE_FS_congr {s s' : State} {posBlock dst side mn nh qc tc : Nat}
    {ty : Ty} {v : Val} {off : Nat}
    (hloc : ∀ j, j ≠ 8 → s'.locals j = s.locals j)
    (hmem : s'.mem = s.mem) (hro : s'.ro = s.ro)
    (h : EvE Gen.prog (mmT5FS' s posBlock dst side mn nh qc tc)
      (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (mmT5FS' s' posBlock dst side mn nh qc tc)
      (.load ty (.field (.var 0) off)) v := by
  refine EvE_load_field_congr (s := mmT5FS' s posBlock dst side mn nh qc tc)
    (s' := mmT5FS' s' posBlock dst side mn nh qc tc) (k := 0) ?_ ?_ h
  · simp only [mmT5FS']; rw [hmem]
  · simp only [mmT5FS', Locals.upd]
    rw [if_neg (by decide : (0:Nat) ≠ 40), if_neg (by decide : (0:Nat) ≠ 8)]
    exact hloc 0 (by decide)

/-- The history-prefix state built from `mmT5FS'` only depends on the entry's
    non-hash locals, memory and read-only flag. -/
theorem mmT5HistPre_FS_congr {s s' : State} {posBlock dst side mn nh qc tc hl cidx : Nat}
    {hashBytes : Block}
    (hloc : ∀ j, j ≠ 8 → s'.locals j = s.locals j)
    (hmem : s'.mem = s.mem) (hro : s'.ro = s.ro) :
    mmT5HistPre (mmT5FS' s' posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes
      = mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx hashBytes := by
  congr 1
  exact mmT5FS'_congr hloc hmem hro

/-- Local 8 of the counters end state is the rest's hash parameter. -/
theorem mmT5FS'_locals8 {s : State} {posBlock dst side mn nh qc tc : Nat} :
    (mmT5FS' s posBlock dst side mn nh qc tc).locals 8 = some (.int IntTy.u64 nh) := by
  simp [mmT5FS', Locals.upd]

/-- Local 8 of the history-prefix state is the entry's local 8. -/
theorem mmT5HistPre_locals8 {s : State} {posBlock hl cidx : Nat} {hashBytes : Block} :
    (mmT5HistPre s posBlock hl cidx hashBytes).locals 8 = s.locals 8 := by
  simp [mmT5HistPre, mmT5HistLenState, Locals.upd]


/-- The counters end state is independent of the drop hash value. -/
theorem mmT5FS_bDropS6_congr {s : State} {t : PieceType} {c : Color} {nb : Nat}
    {nhD nhD' : Nat} {m' : Mem} {posBlock dst side mn nh qc tc : Nat} :
    mmT5FS' (bDropS6 s t c nb nhD' m') posBlock dst side mn nh qc tc
      = mmT5FS' (bDropS6 s t c nb nhD m') posBlock dst side mn nh qc tc := by
  apply mmT5FS'_congr
  · intro j hj
    simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]
  · rfl
  · rfl

/-- The drop-branch state `bDropS6` is independent of the base state's local 8
    (it overwrites local 8 itself). -/
theorem bDropS6_upd8_eq {s : State} {t : PieceType} {c : Color} {v nh : Nat}
    {m' : Mem} {w : Val} :
    bDropS6 { s with locals := s.locals.upd 8 w } t c v nh m'
      = bDropS6 s t c v nh m' := by
  simp only [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

/-- `mmTail3` for the drop branch: the hash step followed by the drop
    composition of `mmTail4`. All tail hypotheses are stated at the entry
    state; the hash step only changes local 8 to `h ^^^ g`. -/
theorem exec_mmTail3_drop {s : State} {posBlock moveBlock : Nat} {Bmove B Bh : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {c : Color} {t : PieceType} {i : Fin 7}
    {to nh0 nb hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 c.idx))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (hto : (Bmove.getD 1 0).toNat = to)
    (hti : t.handIndex = some i)
    (hZ : ZobristIn s.mem K)
    (hK : s.mem 8198 = some Bh) (hBl : 2 * 1064 ≤ Bh.length)
    (hto81 : to < 81)
    (hempty : pieceByte (p.pieceAt ⟨to, hto81⟩) = 0)
    (hnb : nb = (p.hand c i).toUInt8.toNat)
    (hcnt1 : 1 ≤ nb) (hcnt18 : nb ≤ 18)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hnking : (⟨c, t⟩ : Piece).type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : s.locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : s.locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (h64' : (h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩) < 2 ^ 64)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩)) ^^^
      K.board ⟨to, hto81⟩ ⟨(⟨c, t⟩ : Piece).code, pieceCode_lt32 ⟨c, t⟩⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bDropS6 s t c nb
        ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bDropS6 s t c nb
        ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bDropS6 s t c nb
          ((h ^^^ g) ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
            K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
          (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1))))
        posBlock to side mn nhRest (⟨c, t⟩ : Piece).code (⟨c, t⟩ : Piece).type.code)
        posBlock hl c.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) {d : Nat} (h6 : s.locals 6 = some (u8 d)) (hd : d ≠ 0)
    (hhashS : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_drop (s := { s with locals := s.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) })
      (nh0 := h ^^^ g)
      (B := B)
      (p := by first | exact p | (rw [bDropS6_upd8_eq]; exact p) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact p) | (rw [mmHash_mem]; exact p) | (rw [mmHash_ro]; exact p) | exact EvE_hash p | (rw [mmT5HistPre_FS_upd8]; exact p) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) p | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact p) | (rw [mmT5FS_bDropS6_congr]; exact p))
      (K := by first | exact K | (rw [bDropS6_upd8_eq]; exact K) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact K) | (rw [mmHash_mem]; exact K) | (rw [mmHash_ro]; exact K) | exact EvE_hash K | (rw [mmT5HistPre_FS_upd8]; exact K) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) K | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact K) | (rw [mmT5FS_bDropS6_congr]; exact K))
      (c := by first | exact c | (rw [bDropS6_upd8_eq]; exact c) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact c) | (rw [mmHash_mem]; exact c) | (rw [mmHash_ro]; exact c) | exact EvE_hash c | (rw [mmT5HistPre_FS_upd8]; exact c) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) c | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact c) | (rw [mmT5FS_bDropS6_congr]; exact c))
      (t := by first | exact t | (rw [bDropS6_upd8_eq]; exact t) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact t) | (rw [mmHash_mem]; exact t) | (rw [mmHash_ro]; exact t) | exact EvE_hash t | (rw [mmT5HistPre_FS_upd8]; exact t) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) t | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact t) | (rw [mmT5FS_bDropS6_congr]; exact t))
      (i := by first | exact i | (rw [bDropS6_upd8_eq]; exact i) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact i) | (rw [mmHash_mem]; exact i) | (rw [mmHash_ro]; exact i) | exact EvE_hash i | (rw [mmT5HistPre_FS_upd8]; exact i) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) i | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact i) | (rw [mmT5FS_bDropS6_congr]; exact i))
      (sc := by first | exact sc | (rw [bDropS6_upd8_eq]; exact sc) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact sc) | (rw [mmHash_mem]; exact sc) | (rw [mmHash_ro]; exact sc) | exact EvE_hash sc | (rw [mmT5HistPre_FS_upd8]; exact sc) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) sc | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact sc) | (rw [mmT5FS_bDropS6_congr]; exact sc))
      (d := by first | exact d | (rw [bDropS6_upd8_eq]; exact d) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact d) | (rw [mmHash_mem]; exact d) | (rw [mmHash_ro]; exact d) | exact EvE_hash d | (rw [mmT5HistPre_FS_upd8]; exact d) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) d | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact d) | (rw [mmT5FS_bDropS6_congr]; exact d))
      (hw := by first | exact hw | (rw [bDropS6_upd8_eq]; exact hw) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hw) | (rw [mmHash_mem]; exact hw) | (rw [mmHash_ro]; exact hw) | exact EvE_hash hw | (rw [mmT5HistPre_FS_upd8]; exact hw) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hw | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hw) | (rw [mmT5FS_bDropS6_congr]; exact hw))
      (hl0 := by first | exact hl0 | (rw [bDropS6_upd8_eq]; exact hl0) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl0) | (rw [mmHash_mem]; exact hl0) | (rw [mmHash_ro]; exact hl0) | exact EvE_hash hl0 | (rw [mmT5HistPre_FS_upd8]; exact hl0) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl0 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl0) | (rw [mmT5FS_bDropS6_congr]; exact hl0))
      (hl1 := by first | exact hl1 | (rw [bDropS6_upd8_eq]; exact hl1) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl1) | (rw [mmHash_mem]; exact hl1) | (rw [mmHash_ro]; exact hl1) | exact EvE_hash hl1 | (rw [mmT5HistPre_FS_upd8]; exact hl1) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl1 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl1) | (rw [mmT5FS_bDropS6_congr]; exact hl1))
      (hl5 := by first | exact hl5 | (rw [bDropS6_upd8_eq]; exact hl5) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl5) | (rw [mmHash_mem]; exact hl5) | (rw [mmHash_ro]; exact hl5) | exact EvE_hash hl5 | (rw [mmT5HistPre_FS_upd8]; exact hl5) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl5 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl5) | (rw [mmT5FS_bDropS6_congr]; exact hl5))
      (hl8 := by rw [mmHash_locals8])
      (hro := by first | exact hro | (rw [bDropS6_upd8_eq]; exact hro) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hro) | (rw [mmHash_mem]; exact hro) | (rw [mmHash_ro]; exact hro) | exact EvE_hash hro | (rw [mmT5HistPre_FS_upd8]; exact hro) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hro | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hro) | (rw [mmT5FS_bDropS6_congr]; exact hro))
      (hpos := by first | exact hpos | (rw [bDropS6_upd8_eq]; exact hpos) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hpos) | (rw [mmHash_mem]; exact hpos) | (rw [mmHash_ro]; exact hpos) | exact EvE_hash hpos | (rw [mmT5HistPre_FS_upd8]; exact hpos) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hpos | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hpos) | (rw [mmT5FS_bDropS6_congr]; exact hpos))
      (hTlen := by first | exact hTlen | (rw [bDropS6_upd8_eq]; exact hTlen) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hTlen) | (rw [mmHash_mem]; exact hTlen) | (rw [mmHash_ro]; exact hTlen) | exact EvE_hash hTlen | (rw [mmT5HistPre_FS_upd8]; exact hTlen) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hTlen | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hTlen) | (rw [mmT5FS_bDropS6_congr]; exact hTlen))
      (hmove := by first | exact hmove | (rw [bDropS6_upd8_eq]; exact hmove) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hmove) | (rw [mmHash_mem]; exact hmove) | (rw [mmHash_ro]; exact hmove) | exact EvE_hash hmove | (rw [mmT5HistPre_FS_upd8]; exact hmove) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hmove | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hmove) | (rw [mmT5FS_bDropS6_congr]; exact hmove))
      (hBlen := by first | exact hBlen | (rw [bDropS6_upd8_eq]; exact hBlen) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hBlen) | (rw [mmHash_mem]; exact hBlen) | (rw [mmHash_ro]; exact hBlen) | exact EvE_hash hBlen | (rw [mmT5HistPre_FS_upd8]; exact hBlen) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hBlen | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hBlen) | (rw [mmT5FS_bDropS6_congr]; exact hBlen))
      (hpromote := by first | exact hpromote | (rw [bDropS6_upd8_eq]; exact hpromote) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hpromote) | (rw [mmHash_mem]; exact hpromote) | (rw [mmHash_ro]; exact hpromote) | exact EvE_hash hpromote | (rw [mmT5HistPre_FS_upd8]; exact hpromote) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hpromote | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hpromote) | (rw [mmT5FS_bDropS6_congr]; exact hpromote))
      (hdt := by first | exact hdt | (rw [bDropS6_upd8_eq]; exact hdt) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hdt) | (rw [mmHash_mem]; exact hdt) | (rw [mmHash_ro]; exact hdt) | exact EvE_hash hdt | (rw [mmT5HistPre_FS_upd8]; exact hdt) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hdt | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hdt) | (rw [mmT5FS_bDropS6_congr]; exact hdt))
      (hto := by first | exact hto | (rw [bDropS6_upd8_eq]; exact hto) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hto) | (rw [mmHash_mem]; exact hto) | (rw [mmHash_ro]; exact hto) | exact EvE_hash hto | (rw [mmT5HistPre_FS_upd8]; exact hto) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hto | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hto) | (rw [mmT5FS_bDropS6_congr]; exact hto))
      (hti := by first | exact hti | (rw [bDropS6_upd8_eq]; exact hti) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hti) | (rw [mmHash_mem]; exact hti) | (rw [mmHash_ro]; exact hti) | exact EvE_hash hti | (rw [mmT5HistPre_FS_upd8]; exact hti) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hti | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hti) | (rw [mmT5FS_bDropS6_congr]; exact hti))
      (hZ := by first | exact hZ | (rw [bDropS6_upd8_eq]; exact hZ) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hZ) | (rw [mmHash_mem]; exact hZ) | (rw [mmHash_ro]; exact hZ) | exact EvE_hash hZ | (rw [mmT5HistPre_FS_upd8]; exact hZ) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hZ | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hZ) | (rw [mmT5FS_bDropS6_congr]; exact hZ))
      (hK := by first | exact hK | (rw [bDropS6_upd8_eq]; exact hK) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hK) | (rw [mmHash_mem]; exact hK) | (rw [mmHash_ro]; exact hK) | exact EvE_hash hK | (rw [mmT5HistPre_FS_upd8]; exact hK) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hK | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hK) | (rw [mmT5FS_bDropS6_congr]; exact hK))
      (hBl := by first | exact hBl | (rw [bDropS6_upd8_eq]; exact hBl) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hBl) | (rw [mmHash_mem]; exact hBl) | (rw [mmHash_ro]; exact hBl) | exact EvE_hash hBl | (rw [mmT5HistPre_FS_upd8]; exact hBl) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hBl | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hBl) | (rw [mmT5FS_bDropS6_congr]; exact hBl))
      (hto81 := by first | exact hto81 | (rw [bDropS6_upd8_eq]; exact hto81) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hto81) | (rw [mmHash_mem]; exact hto81) | (rw [mmHash_ro]; exact hto81) | exact EvE_hash hto81 | (rw [mmT5HistPre_FS_upd8]; exact hto81) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hto81 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hto81) | (rw [mmT5FS_bDropS6_congr]; exact hto81))
      (hempty := by first | exact hempty | (rw [bDropS6_upd8_eq]; exact hempty) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hempty) | (rw [mmHash_mem]; exact hempty) | (rw [mmHash_ro]; exact hempty) | exact EvE_hash hempty | (rw [mmT5HistPre_FS_upd8]; exact hempty) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hempty | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hempty) | (rw [mmT5FS_bDropS6_congr]; exact hempty))
      (hnb := by first | exact hnb | (rw [bDropS6_upd8_eq]; exact hnb) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hnb) | (rw [mmHash_mem]; exact hnb) | (rw [mmHash_ro]; exact hnb) | exact EvE_hash hnb | (rw [mmT5HistPre_FS_upd8]; exact hnb) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hnb | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hnb) | (rw [mmT5FS_bDropS6_congr]; exact hnb))
      (hcnt1 := by first | exact hcnt1 | (rw [bDropS6_upd8_eq]; exact hcnt1) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hcnt1) | (rw [mmHash_mem]; exact hcnt1) | (rw [mmHash_ro]; exact hcnt1) | exact EvE_hash hcnt1 | (rw [mmT5HistPre_FS_upd8]; exact hcnt1) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hcnt1 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hcnt1) | (rw [mmT5FS_bDropS6_congr]; exact hcnt1))
      (hcnt18 := by first | exact hcnt18 | (rw [bDropS6_upd8_eq]; exact hcnt18) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hcnt18) | (rw [mmHash_mem]; exact hcnt18) | (rw [mmHash_ro]; exact hcnt18) | exact EvE_hash hcnt18 | (rw [mmT5HistPre_FS_upd8]; exact hcnt18) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hcnt18 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hcnt18) | (rw [mmT5FS_bDropS6_congr]; exact hcnt18))
      (h8 := by first | exact h8 | (rw [bDropS6_upd8_eq]; exact h8) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h8) | (rw [mmHash_mem]; exact h8) | (rw [mmHash_ro]; exact h8) | exact EvE_hash h8 | (rw [mmT5HistPre_FS_upd8]; exact h8) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h8 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h8) | (rw [mmT5FS_bDropS6_congr]; exact h8))
      (hne := by first | exact hne | (rw [bDropS6_upd8_eq]; exact hne) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hne) | (rw [mmHash_mem]; exact hne) | (rw [mmHash_ro]; exact hne) | exact EvE_hash hne | (rw [mmT5HistPre_FS_upd8]; exact hne) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hne | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hne) | (rw [mmT5FS_bDropS6_congr]; exact hne))
      (hglob := by first | exact hglob | (rw [bDropS6_upd8_eq]; exact hglob) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hglob) | (rw [mmHash_mem]; exact hglob) | (rw [mmHash_ro]; exact hglob) | exact EvE_hash hglob | (rw [mmT5HistPre_FS_upd8]; exact hglob) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hglob | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hglob) | (rw [mmT5FS_bDropS6_congr]; exact hglob))
      (hnking := by first | exact hnking | (rw [bDropS6_upd8_eq]; exact hnking) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hnking) | (rw [mmHash_mem]; exact hnking) | (rw [mmHash_ro]; exact hnking) | exact EvE_hash hnking | (rw [mmT5HistPre_FS_upd8]; exact hnking) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hnking | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hnking) | (rw [mmT5FS_bDropS6_congr]; exact hnking))
      (hside := by first | exact hside | (rw [bDropS6_upd8_eq]; exact hside) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hside) | (rw [mmHash_mem]; exact hside) | (rw [mmHash_ro]; exact hside) | exact EvE_hash hside | (rw [mmT5HistPre_FS_upd8]; exact hside) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hside | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hside) | (rw [mmT5FS_bDropS6_congr]; exact hside))
      (hside' := by first | exact hside' | (rw [bDropS6_upd8_eq]; exact hside') | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hside') | (rw [mmHash_mem]; exact hside') | (rw [mmHash_ro]; exact hside') | exact EvE_hash hside' | (rw [mmT5HistPre_FS_upd8]; exact hside') | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hside' | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hside') | (rw [mmT5FS_bDropS6_congr]; exact hside'))
      (hloadSide := by first | exact hloadSide | (rw [bDropS6_upd8_eq]; exact hloadSide) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hloadSide) | (rw [mmHash_mem]; exact hloadSide) | (rw [mmHash_ro]; exact hloadSide) | exact EvE_hash hloadSide | (rw [mmT5HistPre_FS_upd8]; exact hloadSide) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hloadSide | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hloadSide) | (rw [mmT5FS_bDropS6_congr]; exact hloadSide))
      (hmn := by first | exact hmn | (rw [bDropS6_upd8_eq]; exact hmn) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hmn) | (rw [mmHash_mem]; exact hmn) | (rw [mmHash_ro]; exact hmn) | exact EvE_hash hmn | (rw [mmT5HistPre_FS_upd8]; exact hmn) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hmn | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hmn) | (rw [mmT5FS_bDropS6_congr]; exact hmn))
      (hloadMn := by first | exact hloadMn | (rw [bDropS6_upd8_eq]; exact hloadMn) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hloadMn) | (rw [mmHash_mem]; exact hloadMn) | (rw [mmHash_ro]; exact hloadMn) | exact EvE_hash hloadMn | (rw [mmT5HistPre_FS_upd8]; exact hloadMn) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hloadMn | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hloadMn) | (rw [mmT5FS_bDropS6_congr]; exact hloadMn))
      (h3 := by first | exact h3 | (rw [bDropS6_upd8_eq]; exact h3) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h3) | (rw [mmHash_mem]; exact h3) | (rw [mmHash_ro]; exact h3) | exact EvE_hash h3 | (rw [mmT5HistPre_FS_upd8]; exact h3) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h3 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h3) | (rw [mmT5FS_bDropS6_congr]; exact h3))
      (ha := by first | exact ha | (rw [bDropS6_upd8_eq]; exact ha) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact ha) | (rw [mmHash_mem]; exact ha) | (rw [mmHash_ro]; exact ha) | exact EvE_hash ha | (rw [mmT5HistPre_FS_upd8]; exact ha) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) ha | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact ha) | (rw [mmT5FS_bDropS6_congr]; exact ha))
      (ha32 := by first | exact ha32 | (rw [bDropS6_upd8_eq]; exact ha32) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact ha32) | (rw [mmHash_mem]; exact ha32) | (rw [mmHash_ro]; exact ha32) | exact EvE_hash ha32 | (rw [mmT5HistPre_FS_upd8]; exact ha32) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) ha32 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact ha32) | (rw [mmT5FS_bDropS6_congr]; exact ha32))
      (h2 := by first | exact h2 | (rw [bDropS6_upd8_eq]; exact h2) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h2) | (rw [mmHash_mem]; exact h2) | (rw [mmHash_ro]; exact h2) | exact EvE_hash h2 | (rw [mmT5HistPre_FS_upd8]; exact h2) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h2 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h2) | (rw [mmT5FS_bDropS6_congr]; exact h2))
      (hr := by first | exact hr | (rw [bDropS6_upd8_eq]; exact hr) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hr) | (rw [mmHash_mem]; exact hr) | (rw [mmHash_ro]; exact hr) | exact EvE_hash hr | (rw [mmT5HistPre_FS_upd8]; exact hr) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hr | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hr) | (rw [mmT5FS_bDropS6_congr]; exact hr))
      (hr32 := by first | exact hr32 | (rw [bDropS6_upd8_eq]; exact hr32) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hr32) | (rw [mmHash_mem]; exact hr32) | (rw [mmHash_ro]; exact hr32) | exact EvE_hash hr32 | (rw [mmT5HistPre_FS_upd8]; exact hr32) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hr32 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hr32) | (rw [mmT5FS_bDropS6_congr]; exact hr32))
      (h64' := by first | exact h64' | (rw [bDropS6_upd8_eq]; exact h64') | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h64') | (rw [mmHash_mem]; exact h64') | (rw [mmHash_ro]; exact h64') | exact EvE_hash h64' | (rw [mmT5HistPre_FS_upd8]; exact h64') | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h64' | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h64') | (rw [mmT5FS_bDropS6_congr]; exact h64'))
      (hhl := by first | exact hhl | (rw [bDropS6_upd8_eq]; exact hhl) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hhl) | (rw [mmHash_mem]; exact hhl) | (rw [mmHash_ro]; exact hhl) | exact EvE_hash hhl | (rw [mmT5HistPre_FS_upd8]; exact hhl) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hhl | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hhl) | (rw [mmT5FS_bDropS6_congr]; exact hhl))
      (hlt := by first | exact hlt | (rw [bDropS6_upd8_eq]; exact hlt) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hlt) | (rw [mmHash_mem]; exact hlt) | (rw [mmHash_ro]; exact hlt) | exact EvE_hash hlt | (rw [mmT5HistPre_FS_upd8]; exact hlt) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hlt | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hlt) | (rw [mmT5FS_bDropS6_congr]; exact hlt))
      (hnhRest := by first | exact hnhRest | (rw [bDropS6_upd8_eq]; exact hnhRest) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hnhRest) | (rw [mmHash_mem]; exact hnhRest) | (rw [mmHash_ro]; exact hnhRest) | exact EvE_hash hnhRest | (rw [mmT5HistPre_FS_upd8]; exact hnhRest) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hnhRest | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hnhRest) | (rw [mmT5FS_bDropS6_congr]; exact hnhRest))
      (hloadFS := by first | exact hloadFS | (rw [bDropS6_upd8_eq]; exact hloadFS) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hloadFS) | (rw [mmHash_mem]; exact hloadFS) | (rw [mmHash_ro]; exact hloadFS) | exact EvE_hash hloadFS | (rw [mmT5HistPre_FS_upd8]; exact hloadFS) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hloadFS | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hloadFS) | (rw [mmT5FS_bDropS6_congr]; exact hloadFS))
      (hcall := by first | exact hcall | (rw [bDropS6_upd8_eq]; exact hcall) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hcall) | (rw [mmHash_mem]; exact hcall) | (rw [mmHash_ro]; exact hcall) | exact EvE_hash hcall | (rw [mmT5HistPre_FS_upd8]; exact hcall) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hcall | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hcall) | (rw [mmT5FS_bDropS6_congr]; exact hcall))
      (hmem := by first | exact hmem | (rw [bDropS6_upd8_eq]; exact hmem) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hmem) | (rw [mmHash_mem]; exact hmem) | (rw [mmHash_ro]; exact hmem) | exact EvE_hash hmem | (rw [mmT5HistPre_FS_upd8]; exact hmem) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hmem | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hmem) | (rw [mmT5FS_bDropS6_congr]; exact hmem))
      (hl0c := by first | exact hl0c | (rw [bDropS6_upd8_eq]; exact hl0c) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hl0c) | (rw [mmHash_mem]; exact hl0c) | (rw [mmHash_ro]; exact hl0c) | exact EvE_hash hl0c | (rw [mmT5HistPre_FS_upd8]; exact hl0c) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hl0c | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hl0c) | (rw [mmT5FS_bDropS6_congr]; exact hl0c))
      (h41c := by first | exact h41c | (rw [bDropS6_upd8_eq]; exact h41c) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h41c) | (rw [mmHash_mem]; exact h41c) | (rw [mmHash_ro]; exact h41c) | exact EvE_hash h41c | (rw [mmT5HistPre_FS_upd8]; exact h41c) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h41c | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h41c) | (rw [mmT5FS_bDropS6_congr]; exact h41c))
      (hroc := by first | exact hroc | (rw [bDropS6_upd8_eq]; exact hroc) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hroc) | (rw [mmHash_mem]; exact hroc) | (rw [mmHash_ro]; exact hroc) | exact EvE_hash hroc | (rw [mmT5HistPre_FS_upd8]; exact hroc) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hroc | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hroc) | (rw [mmT5FS_bDropS6_congr]; exact hroc))
      (h43 := by first | exact h43 | (rw [bDropS6_upd8_eq]; exact h43) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h43) | (rw [mmHash_mem]; exact h43) | (rw [mmHash_ro]; exact h43) | exact EvE_hash h43 | (rw [mmT5HistPre_FS_upd8]; exact h43) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h43 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h43) | (rw [mmT5FS_bDropS6_congr]; exact h43))
      (hb := by first | exact hb | (rw [bDropS6_upd8_eq]; exact hb) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hb) | (rw [mmHash_mem]; exact hb) | (rw [mmHash_ro]; exact hb) | exact EvE_hash hb | (rw [mmT5HistPre_FS_upd8]; exact hb) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hb | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hb) | (rw [mmT5FS_bDropS6_congr]; exact hb))
      (h6 := by first | exact h6 | (rw [bDropS6_upd8_eq]; exact h6) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact h6) | (rw [mmHash_mem]; exact h6) | (rw [mmHash_ro]; exact h6) | exact EvE_hash h6 | (rw [mmT5HistPre_FS_upd8]; exact h6) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) h6 | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact h6) | (rw [mmT5FS_bDropS6_congr]; exact h6))
      (hd := by first | exact hd | (rw [bDropS6_upd8_eq]; exact hd) | exact Nat.xor_lt_two_pow hhS hgS | exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hhS hgS) (Nat.xor_lt_two_pow (hZ.2.1 _ _ _) (hZ.2.1 _ _ _)) | (rw [mmHash_locals (by decide)]; exact hd) | (rw [mmHash_mem]; exact hd) | (rw [mmHash_ro]; exact hd) | exact EvE_hash hd | (rw [mmT5HistPre_FS_upd8]; exact hd) | exact EvE_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) hd | (rw [mmT5HistPre_FS_congr (hloc := by intro j hj; simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd, hj]) (hmem := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1]) (hro := by simp [bDropS6, bDropS5, bDropS4, bDropS3, bDropS2, bDropS1])]; exact hd) | (rw [mmT5FS_bDropS6_congr]; exact hd)))

/-! ## Independence of the tail states from the entry's local 8

The `mmTail3` hash step sets local 8 to `h ^^^ g`; every tail state below
overwrites local 8 itself, so it is unaffected by that entry change. -/

theorem bNormalS8_upd8_eq {s : State} {pc : Nat} {q : Piece} {nh : Nat} {m' : Mem} {w : Val} :
    bNormalS8 { s with locals := s.locals.upd 8 w } pc q nh m'
      = bNormalS8 s pc q nh m' := by
  simp only [bNormalS8, bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem mmT5FS_upd8_eq {s : State} {posBlock dst cidx side mn nh qc tc : Nat} {w : Val} :
    mmT5FS { s with locals := s.locals.upd 8 w } posBlock dst cidx side mn nh qc tc
      = mmT5FS s posBlock dst cidx side mn nh qc tc := by
  simp only [mmT5FS]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtCapS_upd8_eq {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m3 : Mem} {w : Val} :
    bNtCapS K p { s with locals := s.locals.upd 8 w } nh0 src dst hsrc81 hdst81 q r i hlv18 m3
      = bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m3 := by
  simp only [bNtCapS, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS4, bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtNoCapS_upd8_eq {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m' : Mem} {w : Val} :
    bNtNoCapS K { s with locals := s.locals.upd 8 w } nh0 src hsrc81 q m'
      = bNtNoCapS K s nh0 src hsrc81 q m' := by
  simp only [bNtNoCapS, bNtNoCap, bNtN3, bNtN2, bNtN1,
    bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtNoCapST_upd8_eq {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m' : Mem} {w : Val} :
    bNtNoCapST K { s with locals := s.locals.upd 8 w } nh0 src hsrc81 q dst m'
      = bNtNoCapST K s nh0 src hsrc81 q dst m' := by
  simp only [bNtNoCapST, bNtNoCap, bNtN3, bNtN2, bNtN1,
    bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtCapSP_upd8_eq {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m3 : Mem} {w : Val} :
    bNtCapSP K p { s with locals := s.locals.upd 8 w } nh0 src dst hsrc81 hdst81 q r i hlv18 m3
      = bNtCapSP K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m3 := by
  simp only [bNtCapSP, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
    bNPF6, bNPF5, bNPF4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

theorem bNtCapSPT_upd8_eq {K : Keys} {p : Position} {s : State} {nh0 src dst : Nat}
    {hsrc81 : src < 81} {hdst81 : dst < 81} {q r : Piece} {i : Fin 7}
    {hlv18 : p.hand q.color i % 256 < 18} {m3 : Mem} {w : Val} :
    bNtCapSPT K p { s with locals := s.locals.upd 8 w } nh0 src dst hsrc81 hdst81 q r i hlv18 m3
      = bNtCapSPT K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m3 := by
  simp only [bNtCapSPT, bNtCap, bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNtC2, bNtC1,
    bNPT8, bNPT7, bNPT6, bNPT5, bNPT4, bNPF3, bNPF2, bNPF1,
    bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
    bNormalS3, bNormalS2, bNormalS1]
  rw [State.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext j
  simp only [Locals.upd]
  by_cases hj : j = 8 <;> simp [hj]

/-- `mmTail3` for the `nocap_nopromote_full` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_nocap_nopromote_full {s0 : State} {posBlock moveBlock : Nat}
    {Bmove B Bz : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hnking : q.type ≠ .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_nocap_nopromote_full
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bz := Bz)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (src := src)
      (dst := dst)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (b := b)
      (r := r)
      (a := a)
      (sc := sc)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hZ := hZ)
      (hglob := hglob)
      (hB := hB)
      (hBl := hBl)
      (h8 := h8)
      (hne := hne)
      (hnking := hnking)
      (hside := hside)
      (hside' := hside')
      (hloadSide := hloadSide)
      (hmn := hmn)
      (hloadMn := hloadMn)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `nocap_nopromote_king` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_nocap_nopromote_king {s0 : State} {posBlock moveBlock : Nat}
    {Bmove B Bz : Block} {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 hl side mn nhRest b r a : Nat} {sc : State}
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hne : posBlock ≠ moveBlock)
    (hking : q.type = .king)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hloadSide : EvE Gen.prog ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hloadMn : EvE Gen.prog ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r)) (hr : r ≠ 0) (hr32 : r < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS
        (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS
        (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS
        (bNormalS8 ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) q.code q ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
          (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))) posBlock dst q.color.idx side mn nhRest q.code q.type.code)
        posBlock hl q.color.idx (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_nocap_nopromote_king
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bz := Bz)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (src := src)
      (dst := dst)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (b := b)
      (r := r)
      (a := a)
      (sc := sc)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hZ := hZ)
      (hglob := hglob)
      (hB := hB)
      (hBl := hBl)
      (h8 := h8)
      (hne := hne)
      (hking := hking)
      (hside := hside)
      (hside' := hside')
      (hloadSide := hloadSide)
      (hmn := hmn)
      (hloadMn := hloadMn)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `capture_full` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_capture_full {s0 : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = ((({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hnking : (⟨q.color, q.type⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m) posBlock dst side mn
        nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_capture_full
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bh := Bh)
      (Bcap := Bcap)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (r := r)
      (i := i)
      (src := src)
      (dst := dst)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (nh3 := nh3)
      (b := b)
      (r' := r')
      (a := a)
      (sc := sc)
      (m := m)
      (hm := hm)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hne := hne)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hcol := hcol)
      (hhand := hhand)
      (hking := hking)
      (hlv18 := hlv18)
      (hZ := hZ)
      (hB := hB)
      (hBl := hBl)
      (hBh := hBh)
      (hBhl := hBhl)
      (h8 := h8)
      (hnking := hnking)
      (hmv := hmv)
      (hposCap := hposCap)
      (hBcapLen := hBcapLen)
      (h8Cap := h8Cap)
      (h64' := h64')
      (hZCap := hZCap)
      (hside := hside)
      (hside' := hside')
      (hsideCap := hsideCap)
      (hmn := hmn)
      (hmnCap := hmnCap)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `capture_king` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_capture_king {s0 : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7}
    {src dst nh0 hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = ((({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hmking : (⟨q.color, q.type⟩ : Piece).type = .king)
    (hmv : m moveBlock = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m) posBlock dst q.color.idx side mn
        nhRest q.code q.type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS
        (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS
        (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS
        (bNtCapS K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlv18 m)
        posBlock dst q.color.idx side mn nhRest q.code q.type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_capture_king
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bh := Bh)
      (Bcap := Bcap)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (r := r)
      (i := i)
      (src := src)
      (dst := dst)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (nh3 := nh3)
      (b := b)
      (r' := r')
      (a := a)
      (sc := sc)
      (m := m)
      (hm := hm)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hne := hne)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hcol := hcol)
      (hhand := hhand)
      (hking := hking)
      (hlv18 := hlv18)
      (hZ := hZ)
      (hB := hB)
      (hBl := hBl)
      (hBh := hBh)
      (hBhl := hBhl)
      (h8 := h8)
      (hmking := hmking)
      (hmv := hmv)
      (hposCap := hposCap)
      (hBcapLen := hBcapLen)
      (h8Cap := h8Cap)
      (h64' := h64')
      (hZCap := hZCap)
      (hside := hside)
      (hside' := hside')
      (hsideCap := hsideCap)
      (hmn := hmn)
      (hmnCap := hmnCap)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `promote_from_nocap_full` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_promote_from_nocap_full {s0 : State}
    {posBlock moveBlock : Nat} {Bmove B Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hiz : inZone q.color (src / 9) = true)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapS K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_promote_from_nocap_full
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bcap := Bcap)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (src := src)
      (dst := dst)
      (pr := pr)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (nh3 := nh3)
      (b := b)
      (r' := r')
      (a := a)
      (sc := sc)
      (m := m)
      (hm := hm)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hne := hne)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hcp := hcp)
      (hpr0 := hpr0)
      (hpr32 := hpr32)
      (hiz := hiz)
      (hZ := hZ)
      (hB := hB)
      (hBl := hBl)
      (h8 := h8)
      (hnking := hnking)
      (hmv := hmv)
      (hposCap := hposCap)
      (hBcapLen := hBcapLen)
      (h8Cap := h8Cap)
      (h64' := h64')
      (hZCap := hZCap)
      (hside := hside)
      (hside' := hside')
      (hsideCap := hsideCap)
      (hmn := hmn)
      (hmnCap := hmnCap)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `promote_to_nocap_full` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_promote_to_nocap_full {s0 : State}
    {posBlock moveBlock : Nat} {Bmove B Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hizf : inZone q.color (src / 9) = false)
    (hizt : inZone q.color (dst / 9) = true)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtNoCapST K ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_promote_to_nocap_full
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bcap := Bcap)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (src := src)
      (dst := dst)
      (pr := pr)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (nh3 := nh3)
      (b := b)
      (r' := r')
      (a := a)
      (sc := sc)
      (m := m)
      (hm := hm)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hne := hne)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hcp := hcp)
      (hpr0 := hpr0)
      (hpr32 := hpr32)
      (hizf := hizf)
      (hizt := hizt)
      (hZ := hZ)
      (hB := hB)
      (hBl := hBl)
      (h8 := h8)
      (hnking := hnking)
      (hmv := hmv)
      (hposCap := hposCap)
      (hBcapLen := hBcapLen)
      (h8Cap := h8Cap)
      (h64' := h64')
      (hZCap := hZCap)
      (hside := hside)
      (hside' := hside')
      (hsideCap := hsideCap)
      (hmn := hmn)
      (hmnCap := hmnCap)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `promote_from_capture_full` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_promote_from_capture_full {s0 : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hiz : inZone q.color (src / 9) = true)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : (p.hand q.color i).toUInt8.toNat < 18)
    (hlvm : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSP K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_promote_from_capture_full
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bh := Bh)
      (Bcap := Bcap)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (r := r)
      (src := src)
      (dst := dst)
      (pr := pr)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (nh3 := nh3)
      (b := b)
      (r' := r')
      (a := a)
      (sc := sc)
      (m := m)
      (hm := hm)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hne := hne)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hcp := hcp)
      (hpr0 := hpr0)
      (hpr32 := hpr32)
      (hiz := hiz)
      (hcol := hcol)
      (hhand := hhand)
      (hking := hking)
      (hlv18 := hlv18)
      (hlvm := hlvm)
      (hZ := hZ)
      (hB := hB)
      (hBl := hBl)
      (hBh := hBh)
      (hBhl := hBhl)
      (h8 := h8)
      (hnking := hnking)
      (hmv := hmv)
      (hposCap := hposCap)
      (hBcapLen := hBcapLen)
      (h8Cap := h8Cap)
      (h64' := h64')
      (hZCap := hZCap)
      (hside := hside)
      (hside' := hside')
      (hsideCap := hsideCap)
      (hmn := hmn)
      (hmnCap := hmnCap)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-- `mmTail3` for the `promote_to_capture_full` branch: the hash step followed by the
    branch composition of `mmTail4` (tail facts at the post-hash state). -/
theorem exec_mmTail3_promote_to_capture_full {s0 : State}
    {posBlock moveBlock : Nat} {Bmove B Bh Bcap : Block} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece}
    {src dst nh0 pr hl side mn nhRest nh3 b r' a : Nat} {sc : State} {m : Mem}
    (hm : m = (({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem.write posBlock (81 + 7 * q.color.idx + i.val) (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0))
    (hw : w.length = 12)
    (h6 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 6 = some (u8 0))
    (hl0 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 0 = some (posPtr' posBlock))
    (hl1 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 1 = some (posPtr' moveBlock))
    (hl5 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 5 = some (u32 q.color.idx))
    (hl8 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 8 = some (.int IntTy.u64 nh0))
    (hro : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).ro = false)
    (hpos : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hne : posBlock ≠ moveBlock)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hpromote : (Bmove.getD 3 0).toNat = pr)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcp : q.type.canPromote = true)
    (hpr0 : pr ≠ 0) (hpr32 : pr < 2 ^ 32)
    (hizf : inZone q.color (src / 9) = false)
    (hizt : inZone q.color (dst / 9) = true)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv18 : (p.hand q.color i).toUInt8.toNat < 18)
    (hlvm : p.hand q.color i % 256 < 18)
    (hZ : ZobristIn ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem K)
    (hB : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : (h ^^^ g) < 2 ^ 64)
    (hnking : (⟨q.color, q.type.promote⟩ : Piece).type ≠ .king)
    (hmv : m moveBlock = ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).mem moveBlock)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (h8Cap : (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color).locals 8
      = some (.int IntTy.u64 nh3))
    (h64' : nh3 < 2 ^ 64)
    (hZCap : ZobristIn m K)
    (hside : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hsideCap : EvE Gen.prog (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hmn : mn + 1 < 2 ^ 32)
    (hmnCap : EvE Gen.prog (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (u32 mn))
    (h3 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 3 = some (u32 a)) (ha : a ≠ 0) (ha32 : a < 2 ^ 32)
    (h2 : ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }).locals 2 = some (u32 r')) (hr : r' ≠ 0) (hr32 : r' < 2 ^ 32)
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096)
    (hnhRest : nhRest = nh3 ^^^ K.board ⟨dst, hdst81⟩
      ⟨(⟨q.color, q.type.promote⟩ : Piece).code, pieceCode_lt32 _⟩)
    (hloadFS : EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl))
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmT5FS' (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmT5FS'
        (mmT5P6 (bNtCapSPT K p ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }) (h ^^^ g) src dst hsrc81 hdst81 q r i hlvm m) q.type q.color)
        posBlock dst side mn nhRest (⟨q.color, q.type.promote⟩ : Piece).code
        (⟨q.color, q.type.promote⟩ : Piece).type.code) posBlock hl q.color.idx
        (encodeLE 8 nhRest)).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256)
    (hhashS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ExS Gen.prog s0 mmTail3 (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  exact exec_mmTail3 hhashS hglobS hhS hgS
    (exec_mmTail4_promote_to_capture_full
      (s := ({ s0 with locals := s0.locals.upd 8 (.int IntTy.u64 (h ^^^ g)) }))
      (nh0 := h ^^^ g)
      (posBlock := posBlock)
      (moveBlock := moveBlock)
      (Bmove := Bmove)
      (B := B)
      (Bh := Bh)
      (Bcap := Bcap)
      (p := p)
      (w := w)
      (T := T)
      (K := K)
      (q := q)
      (r := r)
      (src := src)
      (dst := dst)
      (pr := pr)
      (hl := hl)
      (side := side)
      (mn := mn)
      (nhRest := nhRest)
      (nh3 := nh3)
      (b := b)
      (r' := r')
      (a := a)
      (sc := sc)
      (m := m)
      (hm := hm)
      (hw := hw)
      (h6 := h6)
      (hl0 := hl0)
      (hl1 := hl1)
      (hl5 := hl5)
      (hl8 := by simp [Locals.upd])
      (hro := hro)
      (hpos := hpos)
      (hTlen := hTlen)
      (hmove := hmove)
      (hBlen := hBlen)
      (hne := hne)
      (hsrc := hsrc)
      (hdst := hdst)
      (hpiece0 := hpiece0)
      (hpromote := hpromote)
      (hdrop := hdrop)
      (hsrc81 := hsrc81)
      (hdst81 := hdst81)
      (hq := hq)
      (hcap := hcap)
      (hcp := hcp)
      (hpr0 := hpr0)
      (hpr32 := hpr32)
      (hizf := hizf)
      (hizt := hizt)
      (hcol := hcol)
      (hhand := hhand)
      (hking := hking)
      (hlv18 := hlv18)
      (hlvm := hlvm)
      (hZ := hZ)
      (hB := hB)
      (hBl := hBl)
      (hBh := hBh)
      (hBhl := hBhl)
      (h8 := h8)
      (hnking := hnking)
      (hmv := hmv)
      (hposCap := hposCap)
      (hBcapLen := hBcapLen)
      (h8Cap := h8Cap)
      (h64' := h64')
      (hZCap := hZCap)
      (hside := hside)
      (hside' := hside')
      (hsideCap := hsideCap)
      (hmn := hmn)
      (hmnCap := hmnCap)
      (h3 := h3)
      (ha := ha)
      (ha32 := ha32)
      (h2 := h2)
      (hr := hr)
      (hr32 := hr32)
      (hhl := hhl)
      (hlt := hlt)
      (hnhRest := hnhRest)
      (hloadFS := hloadFS)
      (hcall := hcall)
      (hmem := hmem)
      (hl0c := hl0c)
      (h41c := h41c)
      (hroc := hroc)
      (h43 := h43)
      (hb := hb))

/-! ## The final state of `mmTail5`

`mmT5Final` only writes the game-result byte of local 8's block and
local 44; these accessors feed the `FullRel` packaging. -/

/-- The byte block of `mmT5Final`: only the result byte at
    `posBlock + 36984 + hl` changes. -/
theorem mmT5Final_block {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) :
    (mmT5Final sc posBlock hl b).mem posBlock =
      some (B.take (36984 + hl) ++ encodeLE 1 (if b != 0 then 1 else 0) ++
        B.drop (36984 + hl + 1)) := by
  unfold mmT5Final
  simp only
  exact write_some2 posBlock (36984 + hl) (encodeLE 1 (if b != 0 then 1 else 0)) hpos

/-- Reads outside the result byte are untouched by `mmT5Final`. -/
theorem mmT5Final_readBytes_disjoint {sc : State} {posBlock hl b o' n : Nat}
    {B : Block} (hpos : sc.mem posBlock = some B) (hfit : 36984 + hl + 1 ≤ B.length)
    (h : o' + n ≤ 36984 + hl ∨ 36984 + hl + 1 ≤ o') :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock o' n =
      readBytes sc.mem posBlock o' n := by
  unfold mmT5Final
  simp only
  exact readBytes_write_disjoint hpos hfit h

/-- A one-byte write is read back exactly at its own offset. -/
theorem readBytes_write_le1 {m : Mem} {b o : Nat} {blk : Block}
    (hb : m b = some blk) (hfit : o + 1 ≤ blk.length) (x : Nat) :
    readBytes (m.write b o (encodeLE 1 x)) b o 1 = .ok (encodeLE 1 x) := by
  have hbs : (encodeLE 1 x).length = 1 := by simp [encodeLE]
  have hw := readBytes_write_window (m := m) (b := b) (o := o) (bs := encodeLE 1 x)
    (blk := blk) (o' := o) (k := 1) hb (by simpa [hbs] using hfit) ⟨by omega, by rw [hbs]; omega⟩
  simpa [hbs, List.take_of_length_le] using hw

/-- The result byte is exactly the game-result byte. -/
theorem mmT5Final_check {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hfit : 36984 + hl + 1 ≤ B.length) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (36984 + hl) 1 =
      .ok (encodeLE 1 (if b != 0 then 1 else 0)) := by
  unfold mmT5Final
  simp only
  rw [show (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) =
      encodeLE 1 (if b != 0 then 1 else 0) from rfl]
  exact readBytes_write_le1 hpos (by simpa using hfit) _

/-- `mmT5Final` keeps the block in `encodeW` form. -/
theorem mmT5Final_encodeW {sc : State} {posBlock hl b : Nat} {p : Position} {w T : List UInt8}
    (hpos : sc.mem posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) :
    ∃ T', (mmT5Final sc posBlock hl b).mem posBlock = some (encodeW p w ++ T') := by
  have h114 : (encodeW p w).length = 114 := encodeW_length p hw
  refine ⟨T.take (36984 + hl - 114) ++ encodeLE 1 (if b != 0 then 1 else 0) ++
    T.drop (36984 + hl + 1 - 114), ?_⟩
  rw [mmT5Final_block hpos]
  have htake : (encodeW p w ++ T).take (36984 + hl) =
      encodeW p w ++ T.take (36984 + hl - 114) := by
    rw [List.take_append]
    rw [h114]
    rw [List.take_of_length_le (by omega)]
  have hdrop : (encodeW p w ++ T).drop (36984 + hl + 1) =
      T.drop (36984 + hl + 1 - 114) := by
    rw [List.drop_append]
    rw [h114]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  rw [htake, hdrop]
  simp [List.append_assoc]

/-- `mmT5Final` does not change any other memory block. -/
theorem mmT5Final_mem_ne {sc : State} {posBlock hl b b' : Nat} (h : b' ≠ posBlock) :
    (mmT5Final sc posBlock hl b).mem b' = sc.mem b' := by
  unfold mmT5Final
  simp only
  exact Mem.write_ne h

/-- `mmT5Final` does not change the read-only flag. -/
theorem mmT5Final_ro {sc : State} {posBlock hl b : Nat} :
    (mmT5Final sc posBlock hl b).ro = sc.ro := rfl

/-- `mmT5Final` sets local 44 to the game-result flag. -/
theorem mmT5Final_locals44 {sc : State} {posBlock hl b : Nat} :
    (mmT5Final sc posBlock hl b).locals 44 = boolVal (b != 0) := by
  simp [mmT5Final, Locals.upd]

/-- `mmT5Final` leaves every other local untouched. -/
theorem mmT5Final_locals_ne {sc : State} {posBlock hl b j : Nat} (hj : j ≠ 44) :
    (mmT5Final sc posBlock hl b).locals j = sc.locals j := by
  simp [mmT5Final, Locals.upd, hj]

theorem mmT5Final_histlen {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock Gen.off_history_length 8 =
      readBytes sc.mem posBlock Gen.off_history_length 8 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  right
  simp only [Gen.off_history_length]
  omega

theorem mmT5Final_hist_hash {sc : State} {posBlock hl b j : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096)
    (hj : j < maxHistory) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history + 8 * j) 8 =
      readBytes sc.mem posBlock (Gen.off_history + 8 * j) 8 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  left
  simp only [Gen.off_history, maxHistory] at *
  omega

theorem mmT5Final_hist_mover {sc : State} {posBlock hl b j : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096)
    (hj : j < maxHistory) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history_mover + j) 1 =
      readBytes sc.mem posBlock (Gen.off_history_mover + j) 1 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  left
  simp only [Gen.off_history_mover, maxHistory] at *
  omega

theorem mmT5Final_hist_check {sc : State} {posBlock hl b j : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096)
    (hj : j < hl) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history_check + j) 1 =
      readBytes sc.mem posBlock (Gen.off_history_check + j) 1 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  left
  simp only [Gen.off_history_check]
  omega

/-- The result byte of the entry just appended. -/
theorem mmT5Final_hist_check_new {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history_check + hl) 1 =
      .ok (encodeLE 1 (if b != 0 then 1 else 0)) := by
  have h := mmT5Final_check (sc := sc) (posBlock := posBlock) (hl := hl) (b := b)
    hpos (by omega)
  simpa [Gen.off_history_check] using h

/-- The last mile of the successful `shogi_make_move_internal`: if `sc` already
    holds the history of `g` plus the new entry `e` (hash and mover bytes) and
    the updated move number/hash of the played position, then the final
    result-byte store yields `FullRel` for the game with history
    `g.history ++ [e]`. -/
theorem fid41_fullRel_of_mmT5Final (K : Keys) {sc : State} {posBlock hl b : Nat}
    {B : Block} {p : Position} {w T : List UInt8} {g : Game} {e : Entry}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088)
    (hBenc : B = encodeW p w ++ T) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hmn : p.moveNumber < 2 ^ 32) (hh : Position.zobrist K p < 2 ^ 64)
    (hglen : g.history.length = hl)
    (hlen : readBytes sc.mem posBlock Gen.off_history_length 8 = .ok (encodeLE 8 (hl + 1)))
    (hhist : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key))))
    (hmover : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover)))
    (hcheck : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0)))
    (hhist_new : readBytes sc.mem posBlock (Gen.off_history + 8 * hl) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos e.key))))
    (hmover_new : readBytes sc.mem posBlock (Gen.off_history_mover + hl) 1 =
        .ok (encodeLE 1 (moverByte e.mover)))
    (hcheck_new : e.check = (b != 0))
    (hlt : hl < 4096) :
    FullRel (mmT5Final sc posBlock hl b).mem posBlock K ⟨p, g.history ++ [e]⟩ := by
  subst hl
  have hpos' : sc.mem posBlock = some (encodeW p w ++ T) := by rw [hBenc] at hpos; exact hpos
  have hlen' : (⟨p, g.history ++ [e]⟩ : Game).history.length = g.history.length + 1 := by
    simp
  have hmin : min (⟨p, g.history ++ [e]⟩ : Game).history.length maxHistory =
      g.history.length + 1 := by
    rw [hlen', maxHistory]; exact Nat.min_eq_left (by omega)
  refine FullRel.of_parts hmn hh ?_ ?_ ?_ ?_ ?_
  · obtain ⟨T', hT'⟩ := mmT5Final_encodeW (sc := sc) (posBlock := posBlock) (hl := g.history.length)
      (b := b) (p := p) (w := w) (T := T) hpos' hw
    exact ⟨T', by rw [← hwdef]; exact hT'⟩
  · rw [mmT5Final_histlen hpos hB hlt, hlen, hmin]
  · intro j hj1 hj2
    rw [mmT5Final_hist_hash hpos hB hlt hj2]
    by_cases hj : j < g.history.length
    · have hj1' : j < g.history.length := hj
      rw [hhist j hj1' hj2]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨j, hj1⟩ =
          g.history.get ⟨j, hj1'⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hj1'
      rw [hget]
    · have hje : j = g.history.length := by rw [hlen'] at hj1; omega
      subst j
      rw [hhist_new]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨g.history.length, hj1⟩ = e := by
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hget]
  · intro j hj1 hj2
    rw [mmT5Final_hist_mover hpos hB hlt hj2]
    by_cases hj : j < g.history.length
    · have hj1' : j < g.history.length := hj
      rw [hmover j hj1' hj2]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨j, hj1⟩ =
          g.history.get ⟨j, hj1'⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hj1'
      rw [hget]
    · have hje : j = g.history.length := by rw [hlen'] at hj1; omega
      subst j
      rw [hmover_new]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨g.history.length, hj1⟩ = e := by
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hget]
  · intro j hj1 hj2
    by_cases hj : j < g.history.length
    · rw [mmT5Final_hist_check hpos hB hlt hj, hcheck j hj hj2]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨j, hj1⟩ =
          g.history.get ⟨j, hj⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hj
      rw [hget]
    · have hje : j = g.history.length := by rw [hlen'] at hj1; omega
      subst j
      rw [mmT5Final_hist_check_new hpos hB hlt]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨g.history.length, hj1⟩ = e := by
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hget, hcheck_new]

theorem bNtNoCapS_P6_locals8 {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m : Mem} :
    (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color).locals 8
      = some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) := by
  rw [mmT5P6_facts.2.2.2.1]
  exact (bNtNoCapS_facts (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
    (q := q) (m' := m)).2.2.2.2.2.1

theorem bNtNoCapST_P6_locals8 {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} :
    (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).locals 8
      = some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) := by
  rw [mmT5P6_facts.2.2.2.1]
  exact (bNtNoCapST_facts (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
    (q := q) (dst := dst) (m' := m)).2.2.2.2.2.1

theorem bNtNoCapST_P6_ev_load {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} {B : Block} {off : Nat}
    {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      (.load ty (.field (.var 0) off)) v :=
  EvE_load_field_congr
    (s := bNtNoCapST K s nh0 src hsrc81 q dst m)
    (s' := mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color) (k := 0)
    (by rw [mmT5P6_facts.2.2.2.2.1])
    (by rw [mmT5P6_facts.1])
    (bNtNoCapST_ev_load (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
      (q := q) (dst := dst) (m := m) (off := off) (ty := ty) (v := v)
      hl0 hpos hBlen hsrc hstore hOff hsz hload)

theorem bNtNoCapS_P6_ev_load {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m : Mem} {B : Block} {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
      (.load ty (.field (.var 0) off)) v :=
  EvE_load_field_congr
    (s := bNtNoCapS K s nh0 src hsrc81 q m)
    (s' := mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color) (k := 0)
    (by rw [mmT5P6_facts.2.2.2.2.1])
    (by rw [mmT5P6_facts.1])
    (bNtNoCapS_ev_load (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
      (q := q) (m := m) (off := off) (ty := ty) (v := v)
      hl0 hpos hBlen hsrc hstore hOff hsz hload)

theorem mmT5FS'_locals0 {s : State} {dst side mn nh qc tc : Nat} :
    (mmT5FS' s posBlock dst side mn nh qc tc).locals 0 = s.locals 0 := by
  simp [mmT5FS', Locals.upd]

theorem write_block {m : Mem} {b o : Nat} {bs : Block} {B : Block} (h : m b = some B)
    (hfit : o + bs.length ≤ B.length) :
    ∃ B', (m.write b o bs) b = some B' ∧ B'.length = B.length := by
  refine ⟨B.take o ++ bs ++ B.drop (o + bs.length), write_some2 b o bs h, ?_⟩
  have hbs : bs.length = bs.length := rfl
  have := take_append_drop_length (B := B) (o := o) (k := bs.length) (X := bs) rfl hfit
  simpa using this

theorem mmT5FS'_block {s : State} {dst side mn nh qc tc : Nat} {B : Block}
    (hdst : dst < 81) (hpos : s.mem posBlock = some B) (hB : 112 ≤ B.length) :
    ∃ B', (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock = some B' ∧
      B'.length = B.length := by
  simp only [mmT5FS']
  have h1 : (encodeLE (IntTy.u8).bytes qc).length = 1 := rfl
  have h4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := rfl
  have h4' : (encodeLE (IntTy.u32).bytes (mn + 1)).length = 4 := rfl
  have h8 : (encodeLE (IntTy.u64).bytes nh).length = 8 := rfl
  obtain ⟨B1, hB1, hB1l⟩ := write_block (o := dst) (bs := encodeLE (IntTy.u8).bytes qc) hpos
    (by omega)
  obtain ⟨B2, hB2, hB2l⟩ := write_block (o := 96) (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) hB1
    (by rw [hB1l]; omega)
  obtain ⟨B3, hB3, hB3l⟩ := write_block (o := 100) (bs := encodeLE (IntTy.u32).bytes (mn + 1)) hB2
    (by rw [hB2l]; omega)
  obtain ⟨B4, hB4, hB4l⟩ := write_block (o := 104) (bs := encodeLE (IntTy.u64).bytes nh) hB3
    (by rw [hB3l]; omega)
  exact ⟨B4, hB4, by omega⟩

theorem mmT5FS'_readBytes_far {s : State} {dst side mn nh qc tc o n : Nat} {r : List UInt8}
    (hdst : dst < 81) (hread : readBytes s.mem posBlock o n = .ok r) (ho : 112 ≤ o) :
    readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock o n = .ok r := by
  simp only [mmT5FS']
  have h1 : (encodeLE (IntTy.u8).bytes qc).length = 1 := rfl
  have h4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := rfl
  have h4' : (encodeLE (IntTy.u32).bytes (mn + 1)).length = 4 := rfl
  have h8 : (encodeLE (IntTy.u64).bytes nh).length = 8 := rfl
  refine readBytes_write_disjoint_ge (o := 104) (bs := encodeLE (IntTy.u64).bytes nh) ?_ ?_
  · omega
  refine readBytes_write_disjoint_ge (o := 100) (bs := encodeLE (IntTy.u32).bytes (mn + 1)) ?_ ?_
  · omega
  refine readBytes_write_disjoint_ge (o := 96) (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) ?_ ?_
  · omega
  refine readBytes_write_disjoint_ge (o := dst) (bs := encodeLE (IntTy.u8).bytes qc) ?_ ?_
  · omega
  exact hread

/-- The history-length load at the counters-end state: all four stores are
    below offset 41080. -/
theorem ev_load_histlen_FS {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} {Bcap : Block} {side mn nhRest qc tc hl : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hdst : dst < 81)
    (hm : m = s.mem.write posBlock src (encodeLE 1 0)) (hsrc : src < 81)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (hread : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) (hhl : hl < 2 ^ 64) :
    EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest qc tc)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl) := by
  have hposCap' : (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).mem posBlock
      = some Bcap := by
    rw [mmT5P6_facts.2.2.2.2.1, bNtNoCapST_facts.2.2.2.2.2.2]
    exact hposCap
  have hl0' : (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      posBlock dst side mn nhRest qc tc).locals 0 = some (posPtr' posBlock) := by
    rw [mmT5FS'_locals0, mmT5P6_facts.1]
    exact hl0
  obtain ⟨B', hB', hB'l⟩ := mmT5FS'_block (s := mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m)
    q.type q.color) (dst := dst) hdst hposCap' (by omega)
  have hreadm : readBytes m posBlock 41080 8 = .ok (encodeLE 8 hl) := by
    rw [hm]
    exact readBytes_write_disjoint_ge (o := src) (bs := encodeLE 1 0)
      (by simp [encodeLE]; omega) hread
  have hreadP6 : readBytes (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).mem
      posBlock 41080 8 = .ok (encodeLE 8 hl) := by
    rw [mmT5P6_facts.2.2.2.2.1, bNtNoCapST_facts.2.2.2.2.2.2]
    exact hreadm
  have hread' : readBytes (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      posBlock dst side mn nhRest qc tc).mem posBlock 41080 8 = .ok (encodeLE 8 hl) :=
    mmT5FS'_readBytes_far hdst hreadP6 (by omega)
  apply ev_load0_of_load hl0' hB' (by omega)
  simp only [load, hB', hread', show 41080 + 8 ≤ B'.length by omega, ite_true, Ty.size,
    IntTy.bytes, IntTy.u64, Res.bind_eq, Res.bind_ok, Res.pure_eq]
  rw [decodeLE_encodeLE_8 hhl]

theorem board_map_pieceByte (p : Position) (hS : p.board.length = 81) :
    (List.finRange 81).map (fun s => pieceByte (p.pieceAt s)) = p.board.map pieceByte := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  by_cases h : i < 81
  · have h1 : i < (List.finRange 81).length := by simpa using h
    have h2 : i < p.board.length := by omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    have hv : ((List.finRange 81)[i]).val = i := by rw [List.getElem_finRange]; rfl
    simp only [Option.map_some, Position.pieceAt, List.getD_eq_getElem?_getD, h2,
      List.getElem?_eq_getElem, hv, Option.getD_some]
  · simp [h, hS]

theorem encode_set (p : Position) (d : Square) (v : Option Piece) (hS : p.board.length = 81)
    (hkb : kingByte { p with board := Position.setSq p.board d v } .black = kingByte p .black)
    (hkw : kingByte { p with board := Position.setSq p.board d v } .white = kingByte p .white) :
    encode { p with board := Position.setSq p.board d v } =
      (encode p).take d.val ++ [pieceByte v] ++ (encode p).drop (d.val + 1) := by
  have hd : d.val < 81 := d.isLt
  have hS' : (Position.setSq p.board d v).length = 81 := by simp [Position.setSq, hS]
  have hb : (List.finRange 81).map
      (fun s => pieceByte ({ p with board := Position.setSq p.board d v }.pieceAt s))
      = ((List.finRange 81).map (fun s => pieceByte (p.pieceAt s))).set d.val (pieceByte v) := by
    calc (List.finRange 81).map
          (fun s => pieceByte ({ p with board := Position.setSq p.board d v }.pieceAt s))
        = (Position.setSq p.board d v).map pieceByte := board_map_pieceByte _ hS'
      _ = (p.board.set d.val v).map pieceByte := rfl
      _ = (p.board.map pieceByte).set d.val (pieceByte v) := List.map_set
      _ = ((List.finRange 81).map (fun s => pieceByte (p.pieceAt s))).set d.val (pieceByte v) := by
          rw [board_map_pieceByte _ hS]
  have hhand : ({ p with board := Position.setSq p.board d v } : Position).hands = p.hands := rfl
  have hside : ({ p with board := Position.setSq p.board d v } : Position).side = p.side := rfl
  have hmn : ({ p with board := Position.setSq p.board d v } : Position).moveNumber = p.moveNumber := rfl
  have hrest : (encode { p with board := Position.setSq p.board d v }).drop 81 = (encode p).drop 81 := by
    simp [encode, Gen.off_side, Gen.off_king_square, le32, hkb, hkw, hS, hhand, hside, hmn, Position.hand]
  calc encode { p with board := Position.setSq p.board d v }
      = (List.finRange 81).map
          (fun s => pieceByte ({ p with board := Position.setSq p.board d v }.pieceAt s)) ++
          (encode { p with board := Position.setSq p.board d v }).drop 81 := by
        rw [← List.take_append_drop 81 (encode { p with board := Position.setSq p.board d v })]
        congr 1
    _ = ((List.finRange 81).map (fun s => pieceByte (p.pieceAt s))).set d.val (pieceByte v) ++
          (encode p).drop 81 := by rw [hb, hrest]
    _ = (encode p).take d.val ++ [pieceByte v] ++ (encode p).drop (d.val + 1) := by
        rw [List.set_eq_take_append_cons_drop, if_pos (by simp [hd])]
        have h81 : (encode p).take 81 =
            List.map (fun s => pieceByte (p.pieceAt s)) (List.finRange 81) := by
          simp [encode]
        have htake : (encode p).take d.val =
            (List.map (fun s => pieceByte (p.pieceAt s)) (List.finRange 81)).take d.val := by
          rw [← h81, List.take_take]
          rw [Nat.min_eq_left (by omega)]
        have hdrop : (encode p).drop (d.val + 1) =
            (List.map (fun s => pieceByte (p.pieceAt s)) (List.finRange 81)).drop (d.val + 1) ++
              (encode p).drop 81 := by
          rw [← List.take_append_drop 81 (encode p)]
          rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
          rw [h81]
          simp [List.drop_append_of_le_length, List.append_assoc]
        rw [htake, hdrop]
        simp [List.append_assoc]

theorem find?_congr {α : Type} {f g : α → Bool} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.find?_cons, List.find?_cons, h a (by simp)]
    cases g a with
    | true => rfl
    | false => simpa using ih (fun x hx => h x (by simp [hx]))

theorem kingSquare_setSq {p : Position} {d : Square} {v : Option Piece} {c : Color}
    (hS : p.board.length = 81)
    (hv : v ≠ some ⟨c, .king⟩) (hd : p.pieceAt d ≠ some ⟨c, .king⟩) :
    ({ p with board := Position.setSq p.board d v } : Position).kingSquare c = p.kingSquare c := by
  unfold Position.kingSquare
  apply find?_congr
  intro x _
  rw [pieceAt_setSq p p.board hS d v x]
  by_cases h : x = d
  · rw [if_pos h, h]
    rw [show (v == some ⟨c, .king⟩) = false by simp [hv],
      show (p.pieceAt d == some ⟨c, .king⟩) = false by simp [hd]]
  · rw [if_neg h]

theorem kingByte_setSq {p : Position} {d : Square} {v : Option Piece} {c : Color}
    (hS : p.board.length = 81)
    (hv : v ≠ some ⟨c, .king⟩) (hd : p.pieceAt d ≠ some ⟨c, .king⟩) :
    kingByte { p with board := Position.setSq p.board d v } c = kingByte p c := by
  unfold kingByte
  rw [kingSquare_setSq hS hv hd]

theorem take_100_append_singleton {α : Type} (P : List α) (x : α) (M : List α) (d : Nat)
    (hP : P.length = d) (hd : d < 100) :
    (P ++ [x] ++ M).take 100 = P ++ [x] ++ M.take (99 - d) := by
  rw [List.take_append, List.take_append]
  rw [List.take_of_length_le (by omega)]
  rw [List.take_of_length_le (by simp; omega)]
  rw [List.length_append, hP, List.length_cons, List.length_nil]
  rw [show 100 - (d + 1) = 99 - d by omega]

theorem encodeW_board {p : Position} {w T : List UInt8} {d : Square} {v : Option Piece}
    (hS : p.board.length = 81)
    (hkb : kingByte { p with board := Position.setSq p.board d v } .black = kingByte p .black)
    (hkw : kingByte { p with board := Position.setSq p.board d v } .white = kingByte p .white) :
    (encodeW p w ++ T).take d.val ++ [pieceByte v] ++ (encodeW p w ++ T).drop (d.val + 1)
      = encodeW { p with board := Position.setSq p.board d v } w ++ T := by
  have hd81 : d.val < 81 := d.isLt
  have hcore := encode_set p d v hS hkb hkw
  have h1 : (encodeW p w ++ T).take d.val = (encode p).take d.val := by
    rw [encodeW]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (encodeW p w ++ T).drop (d.val + 1) =
      ((encode p).drop (d.val + 1)).take (99 - d.val) ++ (w ++ ((encode p).drop 112 ++ T)) := by
    rw [encodeW]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_take]
    rw [show 100 - (d.val + 1) = 99 - d.val by omega]
    simp [List.append_assoc]
  have ht : (encode { p with board := Position.setSq p.board d v }).take 100 =
      (encode p).take d.val ++ [pieceByte v] ++ ((encode p).drop (d.val + 1)).take (99 - d.val) := by
    rw [hcore]
    exact take_100_append_singleton _ _ _ _ (by rw [List.length_take, encode_length,
      Nat.min_eq_left (by omega)]) (by omega)
  have hd : (encode { p with board := Position.setSq p.board d v }).drop 112 = (encode p).drop 112 := by
    rw [hcore]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
    rw [List.length_append, List.length_take, encode_length, Nat.min_eq_left (by omega)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [List.drop_drop]
    have harith : d.val + 1 + (112 - (d.val + 1)) = 112 := by omega
    rw [harith]
  rw [h1, h2, encodeW, ht, hd]
  simp [List.append_assoc]

theorem encodeW_board_of_ne_king {p : Position} {w T : List UInt8} {d : Square}
    {v : Option Piece} (hS : p.board.length = 81)
    (hv : ∀ c', v ≠ some ⟨c', .king⟩) (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) :
    (encodeW p w ++ T).take d.val ++ [pieceByte v] ++ (encodeW p w ++ T).drop (d.val + 1)
      = encodeW { p with board := Position.setSq p.board d v } w ++ T :=
  encodeW_board hS (kingByte_setSq hS (hv .black) (hd .black))
    (kingByte_setSq hS (hv .white) (hd .white))

/-- Clearing a square that does not hold a king keeps the `encodeW` shape. -/
theorem encodeW_clear {p : Position} {w T : List UInt8} {s : Square}
    (hS : p.board.length = 81) (hd : ∀ c', p.pieceAt s ≠ some ⟨c', .king⟩) :
    (encodeW p w ++ T).take s.val ++ [0] ++ (encodeW p w ++ T).drop (s.val + 1)
      = encodeW { p with board := Position.setSq p.board s none } w ++ T := by
  have h := encodeW_board_of_ne_king (p := p) (w := w) (T := T) (d := s) (v := none) hS
    (fun c' => by simp) hd
  simpa [pieceByte] using h

/-- Setting a square to a non-king piece keeps the `encodeW` shape. -/
theorem encodeW_set_piece {p : Position} {w T : List UInt8} {s : Square} {pc : Piece}
    (hS : p.board.length = 81) (hv : pc.type ≠ .king)
    (hd : ∀ c', p.pieceAt s ≠ some ⟨c', .king⟩) :
    (encodeW p w ++ T).take s.val ++ [pieceByte (some pc)] ++ (encodeW p w ++ T).drop (s.val + 1)
      = encodeW { p with board := Position.setSq p.board s (some pc) } w ++ T :=
  encodeW_board_of_ne_king hS
    (fun c' => by intro e; exact hv (congrArg Piece.type (Option.some.inj e)))
    hd

end Shogi.C.Proofs
