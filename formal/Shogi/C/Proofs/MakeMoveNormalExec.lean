/-
  R5 fid 41: the normal (non-drop) branch of `shogi_make_move_internal`
  threaded into a single `ExS`, from per-statement value facts, for a
  non-capturing, non-promoting move into an empty square.
-/
import Shogi.C.Proofs.MakeMoveBodyNormal
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- State after `bNormal2` (`moving_piece = board[from]`). -/
def bNormalS1 (s : State) (pc : Nat) : State :=
  { s with locals := s.locals.upd 7 (u8 pc) }

/-- State after `bNormal3` (`moving_type = shogi_piece_type(moving_piece)`). -/
def bNormalS2 (s : State) (pc : Nat) (q : Piece) : State :=
  { bNormalS1 s pc with
    locals := ((bNormalS1 s pc).locals.upd 15 (u32 q.type.code)).upd 14 (u32 q.type.code) }

/-- State after `bNormal4` (piece consistency check succeeds). -/
def bNormalS3 (s : State) (pc : Nat) (q : Piece) : State :=
  { bNormalS2 s pc q with
    locals := ((bNormalS2 s pc q).locals.upd 16 (u8 q.code)).upd 17 (i32 0) }

/-- State after `bNormal6` (no promotion). -/
def bNormalS4 (s : State) (pc : Nat) (q : Piece) : State :=
  { bNormalS3 s pc q with locals := (bNormalS3 s pc q).locals.upd 25 (i32 0) }

/-- State after `bNormal7` (`captured = board[to] = 0`). -/
def bNormalS5 (s : State) (pc : Nat) (q : Piece) : State :=
  { bNormalS4 s pc q with locals := (bNormalS4 s pc q).locals.upd 26 (u8 0) }

/-- State after `bNormal8` (`captured_hand = -1`). -/
def bNormalS6 (s : State) (pc : Nat) (q : Piece) : State :=
  { bNormalS5 s pc q with locals := (bNormalS5 s pc q).locals.upd 27 (i32 (-1)) }

/-- State after `bNormal10` (board-key hash update). -/
def bNormalS7 (s : State) (pc : Nat) (q : Piece) (nh : Nat) : State :=
  { bNormalS6 s pc q with locals := (bNormalS6 s pc q).locals.upd 8 (.int IntTy.u64 nh) }

/-- State after `bNormal13` (`board[from] = 0`). -/
def bNormalS8 (s : State) (pc : Nat) (q : Piece) (nh : Nat) (m' : Mem) : State :=
  { bNormalS7 s pc q nh with mem := m' }

/-- The full normal branch for a non-capturing, non-promoting move whose
    destination is empty. -/
theorem exec_bNormal_full {s : State} {posBlock moveBlock : Nat} {Bmove B : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 nh : Nat} {m' : Mem}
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hstore : store (bNormalS7 s q.code q nh).mem (.int ⟨8, false⟩)
      (.ptr posBlock src) (u8 0) = .ok m') :
    ExS Gen.prog s bNormal .normal (bNormalS8 s q.code q nh m') := by
  subst hnh
  rw [bNormal_decomp]
  have hfrom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1 hmove (by omega : 1 ≤ Bmove.length)
    rw [hsrc] at h; exact h
  have hdstE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega : 2 ≤ Bmove.length)
    rw [hdst] at h; exact h
  have hdropE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 4)) (u8 0) := by
    have h := ev_move_byte hl1 hmove (off := 4) (by omega : 4 + 1 ≤ Bmove.length)
    rw [hdrop] at h; exact h
  have hpieceE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 2)) (u8 q.code) := by
    have h := ev_move_byte hl1 hmove (off := 2) (by omega : 2 + 1 ≤ Bmove.length)
    rw [hpiece0] at h; exact h
  have hpromE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) := by
    have h := ev_move_byte hl1 hmove (off := 3) (by omega : 3 + 1 ≤ Bmove.length)
    rw [hpromote] at h; exact h
  have e1 : ExS Gen.prog s bNormal1 .normal s :=
    exec_bNormal1_skip (bNormal1Cond_false hfrom hdropE hsrc81)
  have h2read : EvE Gen.prog s bNormal2Val (u8 q.code) := by
    have h := ev_board_byte_from hw hl0 hfrom hpos hTlen hsrc81
    rw [hq] at h; exact h
  have e2 : ExS Gen.prog s bNormal2 .normal (bNormalS1 s q.code) := exec_bNormal2 h2read
  have hl1S1 : (bNormalS1 s q.code).locals 1 = some (posPtr' moveBlock) := by
    simp [bNormalS1, Locals.upd]; exact hl1
  have h7S1 : (bNormalS1 s q.code).locals 7 = some (u8 q.code) := by
    simp [bNormalS1, Locals.upd]
  have e3 : ExS Gen.prog (bNormalS1 s q.code) bNormal3 .normal (bNormalS2 s q.code q) :=
    exec_bNormal3 (s := bNormalS1 s q.code) h7S1
  have hl1S2 : (bNormalS2 s q.code q).locals 1 = some (posPtr' moveBlock) := by
    simp [bNormalS2, bNormalS1, Locals.upd]; exact hl1
  have h5S2 : (bNormalS2 s q.code q).locals 5 = some (u32 q.color.idx) := by
    simp [bNormalS2, bNormalS1, Locals.upd]; exact hl5
  have h7S2 : (bNormalS2 s q.code q).locals 7 = some (u8 q.code) := by
    simp [bNormalS2, bNormalS1, Locals.upd]
  have h14S2 : (bNormalS2 s q.code q).locals 14 = some (u32 q.type.code) := by
    simp [bNormalS2, bNormalS1, Locals.upd]
  have e4 : ExS Gen.prog (bNormalS2 s q.code q) bNormal4 .normal (bNormalS3 s q.code q) :=
    exec_bNormal4_skip (s := bNormalS2 s q.code q) h5S2 h7S2 h14S2
  have hl1S3 : (bNormalS3 s q.code q).locals 1 = some (posPtr' moveBlock) := by
    simp [bNormalS3, bNormalS2, bNormalS1, Locals.upd]; exact hl1
  have hpieceS3 : EvE Gen.prog (bNormalS3 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 2)) (.int IntTy.u8 q.code) := by
    have h := ev_move_byte (s := bNormalS3 s q.code q) hl1S3 hmove (off := 2) (by omega)
    rw [hpiece0] at h; exact h
  have h7S3 : (bNormalS3 s q.code q).locals 7 = some (u8 q.code) := by
    simp [bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have e5 : ExS Gen.prog (bNormalS3 s q.code q) bNormal5 .normal (bNormalS3 s q.code q) :=
    exec_bNormal5_skip_piece hpieceS3 (by have := pieceCode_lt32 q; omega) h7S3
  have hpromS3 : EvE Gen.prog (bNormalS3 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.int IntTy.u8 0) := by
    have h := ev_move_byte (s := bNormalS3 s q.code q) hl1S3 hmove (off := 3) (by omega)
    rw [hpromote] at h; exact h
  have e6 : ExS Gen.prog (bNormalS3 s q.code q) bNormal6 .normal (bNormalS4 s q.code q) :=
    exec_bNormal6_skip hpromS3
  have hl0S4 : (bNormalS4 s q.code q).locals 0 = some (posPtr' posBlock) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]; exact hl0
  have hl1S4 : (bNormalS4 s q.code q).locals 1 = some (posPtr' moveBlock) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]; exact hl1
  have hdstS4 : EvE Gen.prog (bNormalS4 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to (s := bNormalS4 s q.code q) hl1S4 hmove (by omega)
    rw [hdst] at h; exact h
  have hcapE : EvE Gen.prog (bNormalS4 s q.code q) bNormal7Val (u8 0) := by
    have h := ev_board_byte_to hw hl0S4 hdstS4 hpos hTlen hdst81
    rw [hcap] at h; exact h
  have e7 : ExS Gen.prog (bNormalS4 s q.code q) bNormal7 .normal (bNormalS5 s q.code q) :=
    exec_bNormal7 hcapE
  have e8 : ExS Gen.prog (bNormalS5 s q.code q) bNormal8 .normal (bNormalS6 s q.code q) :=
    exec_bNormal8
  have h26S6 : (bNormalS6 s q.code q).locals 26 = some (u8 0) := by
    simp [bNormalS6, bNormalS5, Locals.upd]
  have e9 : ExS Gen.prog (bNormalS6 s q.code q) bNormal9 .normal (bNormalS6 s q.code q) :=
    exec_bNormal9_skip h26S6
  have hl1S6 : (bNormalS6 s q.code q).locals 1 = some (posPtr' moveBlock) := by
    simp [bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
    exact hl1
  have h7S6 : (bNormalS6 s q.code q).locals 7 = some (u8 q.code) := by
    simp [bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have h8S6 : (bNormalS6 s q.code q).locals 8 = some (.int IntTy.u64 nh0) := by
    simp [bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
    exact hl8
  have hsrcS6 : EvE Gen.prog (bNormalS6 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from (s := bNormalS6 s q.code q) hl1S6 hmove (by omega)
    rw [hsrc] at h; exact h
  have h10 : EvE Gen.prog (bNormalS6 s q.code q) bNormal10Val
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    bNormal10Val_concrete (s := bNormalS6 s q.code q) hZ hB hBl hsrcS6 h7S6 h8S6 hsrc81 (pieceCode_lt32 q) h8
  have e10 : ExS Gen.prog (bNormalS6 s q.code q) bNormal10 .normal
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal10 h10
  have h26S7 : (bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 26 = some (u8 0) := by
    simp [bNormalS7, bNormalS6, bNormalS5, Locals.upd]
  have e11 : ExS Gen.prog
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal11 .normal
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal11_skip h26S7
  have e12 : ExS Gen.prog
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal12 .normal
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal12_skip h26S7
  have hl0S7 : (bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 0 =
      some (posPtr' posBlock) := by
    simp [bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1,
      Locals.upd]
    exact hl0
  have hl1S7 : (bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 1 =
      some (posPtr' moveBlock) := by
    simp [bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1,
      Locals.upd]
    exact hl1
  have hsrcS7 : EvE Gen.prog
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from (s := bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) hl1S7 hmove (by omega)
    rw [hsrc] at h; exact h
  have hidx : EvE Gen.prog
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal13Idx (.ptr posBlock src) :=
    bNormal13Idx_concrete hw hl0S7 hsrcS7 hpos hTlen hsrc81
  have hval13 : EvE Gen.prog
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal13Val (u8 0) := bNormal13Val_concrete
  have hroS7 : (bNormalS7 s q.code q
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).ro = false := by
    simp [bNormalS7, bNormalS6, bNormalS5, bNormalS4, bNormalS3, bNormalS2, bNormalS1, hro]
  have e13 : ExS Gen.prog
      (bNormalS7 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal13 .normal
      (bNormalS8 s q.code q (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) m') :=
    exec_bNormal13 hidx hval13 hroS7 hstore
  exact ExS.seq e1 (ExS.seq e2 (ExS.seq e3 (ExS.seq e4 (ExS.seq e5 (ExS.seq e6
    (ExS.seq e7 (ExS.seq e8 (ExS.seq e9 (ExS.seq e10 (ExS.seq e11
      (ExS.seq e12 e13)))))))))))

end Shogi.C.Proofs
