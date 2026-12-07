/-
  R5 fid 41: the drop branch of `shogi_make_move_internal`, threaded into a
  single `ExS` for `bDrop` from the per-statement lemmas.
-/
import Shogi.C.Proofs.MakeMoveBodyZobrist
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

/-- The `hand_index` call result, as the signed 32-bit local it is stored in. -/
def bDropHW (t : PieceType) : Int :=
  match t.handIndex with | some i => (i.val : Int) | none => -1

/-- State after `bDrop2` (`drop_type = move.drop`). -/
def bDropS1 (s : State) (t : PieceType) : State :=
  { s with locals := s.locals.upd 9 (u32 t.code) }

/-- State after `bDrop3` (`hand = hand_index(drop_type)`). -/
def bDropS2 (s : State) (t : PieceType) : State :=
  { bDropS1 s t with
    locals := ((bDropS1 s t).locals.upd 11 (i32 (bDropHW t))).upd 10 (i32 (bDropHW t)) }

/-- State after `bDrop5` (`moving_piece = shogi_piece(color, drop_type)`). -/
def bDropS3 (s : State) (t : PieceType) (c : Color) : State :=
  { bDropS2 s t with
    locals := ((bDropS2 s t).locals.upd 12 (u8 (Piece.code ⟨c, t⟩))).upd 7 (u8 (Piece.code ⟨c, t⟩)) }

/-- State after `bDrop6` (`before = hand[color][hand]`). -/
def bDropS4 (s : State) (t : PieceType) (c : Color) (v : Nat) : State :=
  { bDropS3 s t c with locals := (bDropS3 s t c).locals.upd 13 (u32 v) }

/-- State after `bDrop7` (hand-key hash update). -/
def bDropS5 (s : State) (t : PieceType) (c : Color) (v nh : Nat) : State :=
  { bDropS4 s t c v with locals := (bDropS4 s t c v).locals.upd 8 (.int IntTy.u64 nh) }

/-- State after `bDrop8` (hand count store). -/
def bDropS6 (s : State) (t : PieceType) (c : Color) (v nh : Nat) (m' : Mem) : State :=
  { bDropS5 s t c v nh with mem := m' }

/-- The full drop branch, from the per-statement value facts. -/
theorem exec_bDrop_full {s : State} {moveBlock posBlock off v nh : Nat} {Bmove : Block}
    {t : PieceType} {c : Color} {m' : Mem}
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 4 ≤ Bmove.length)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hBlen2 : 5 ≤ Bmove.length)
    (hdt : (Bmove.getD 4 0).toNat = t.code)
    (h5 : s.locals 5 = some (u32 c.idx))
    (hcond : EvE Gen.prog (bDropS2 s t) bDrop4Cond (boolVal false))
    (h6 : EvE Gen.prog (bDropS3 s t c)
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))
      (.int IntTy.u8 v))
    (hnb : v < 2 ^ 32)
    (h7 : EvE Gen.prog (bDropS4 s t c v) bDrop7Val (.int IntTy.u64 nh))
    (h8ptr : EvE Gen.prog (bDropS5 s t c v nh) bDrop8Idx (.ptr posBlock off))
    (h8val : EvE Gen.prog (bDropS5 s t c v nh) bDrop8Val (u8 (v - 1)))
    (hro : s.ro = false)
    (hstore : store (bDropS5 s t c v nh).mem (.int ⟨8, false⟩) (.ptr posBlock off) (u8 (v - 1))
      = .ok m') :
    ExS Gen.prog s bDrop .normal (bDropS6 s t c v nh m') := by
  rw [bDrop_decomp]
  have e1 : ExS Gen.prog s bDrop1 .normal s := exec_bDrop1 hl1 hmove hBlen hpromote
  have e2 := exec_bDrop2 hl1 hmove hBlen2
  rw [hdt] at e2
  have h9 : (bDropS1 s t).locals 9 = some (u32 t.code) := by simp [bDropS1, Locals.upd]
  have e3 : ExS Gen.prog (bDropS1 s t) bDrop3 .normal (bDropS2 s t) := exec_bDrop3 h9
  have e4 : ExS Gen.prog (bDropS2 s t) bDrop4 .normal (bDropS2 s t) := exec_bDrop4_skip hcond
  have h5' : (bDropS2 s t).locals 5 = some (u32 c.idx) := by
    simp [bDropS2, bDropS1, Locals.upd]; exact h5
  have h9' : (bDropS2 s t).locals 9 = some (u32 t.code) := by simp [bDropS2, bDropS1, Locals.upd]
  have e5 : ExS Gen.prog (bDropS2 s t) bDrop5 .normal (bDropS3 s t c) := exec_bDrop5 h5' h9'
  have e6 : ExS Gen.prog (bDropS3 s t c) bDrop6 .normal (bDropS4 s t c v) := exec_bDrop6 h6 hnb
  have hro' : (bDropS5 s t c v nh).ro = false := by simp [bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, hro]
  exact ExS.seq e1 (ExS.seq e2 (ExS.seq e3 (ExS.seq e4 (ExS.seq e5
    (exec_bDrop678 e6 h7 h8ptr h8val hro' hstore)))))
