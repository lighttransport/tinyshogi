/-
  R5 fid 41: assembly of the normal (non-drop) branch.  The prefix
  `bNormal1..bNormal5` is independent of the move's promote/capture bytes, so
  it is proved once; each success case then supplies the `bNormal6` step and
  the `bNormalTail` step.
-/
import Shogi.C.Proofs.MakeMoveNormalExec
import Shogi.C.Proofs.MakeMoveBodyPromote
import Shogi.C.Proofs.MakeMoveNormalTail
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- `bNormal1` through `bNormal5`, followed by an arbitrary continuation
    that starts at `bNormalS3`: bounds check, `moving_piece`, `moving_type`,
    the consistency check, and the `move.piece` check, all of which skip for
    a well-formed non-drop move of a board piece. -/
theorem exec_bNormal_prefix_seq {s : State} {posBlock moveBlock : Nat}
    {Bmove : Block} {p : Position} {w T : List UInt8} {q : Piece} {src : Nat}
    {c : Stmt} {o : Outcome} {sF : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcont : ExS Gen.prog (bNormalS3 s q.code q) c o sF) :
    ExS Gen.prog s
      (.seq bNormal1 (.seq bNormal2 (.seq bNormal3 (.seq bNormal4 (.seq bNormal5 c)))))
      o sF := by
  have hfrom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1 hmove (by omega : 1 ≤ Bmove.length)
    rw [hsrc] at h; exact h
  have hdropE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 4)) (u8 0) := by
    have h := ev_move_byte hl1 hmove (off := 4) (by omega : 4 + 1 ≤ Bmove.length)
    rw [hdrop] at h; exact h
  have e1 : ExS Gen.prog s bNormal1 .normal s :=
    exec_bNormal1_skip (bNormal1Cond_false hfrom hdropE hsrc81)
  have h2read : EvE Gen.prog s bNormal2Val (u8 q.code) := by
    have h := ev_board_byte_from hw hl0 hfrom hpos hTlen hsrc81
    rw [hq] at h; exact h
  have e2 : ExS Gen.prog s bNormal2 .normal (bNormalS1 s q.code) := exec_bNormal2 h2read
  have h7S1 : (bNormalS1 s q.code).locals 7 = some (u8 q.code) := by
    simp [bNormalS1, Locals.upd]
  have e3 : ExS Gen.prog (bNormalS1 s q.code) bNormal3 .normal (bNormalS2 s q.code q) :=
    exec_bNormal3 (s := bNormalS1 s q.code) h7S1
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
      (.load (.int ⟨8, false⟩) (.field (.var 1) 2)) (.int IntTy.u8 0) := by
    have h := ev_move_byte (s := bNormalS3 s q.code q) hl1S3 hmove (off := 2) (by omega)
    rw [hpiece0] at h; exact h
  have e5 : ExS Gen.prog (bNormalS3 s q.code q) bNormal5 .normal (bNormalS3 s q.code q) :=
    exec_bNormal5_skip hpieceS3
  exact ExS.seq e1 (ExS.seq e2 (ExS.seq e3 (ExS.seq e4 (ExS.seq e5 hcont))))

/-- Assemble the normal branch from a `bNormal6` step and a tail step. -/
theorem exec_bNormal_of_parts {s : State} {posBlock moveBlock : Nat} {Bmove : Block}
    {p : Position} {w T : List UInt8} {q : Piece} {src : Nat} {s4 sF : State}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 q.color.idx))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hpiece0 : (Bmove.getD 2 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (h6 : ExS Gen.prog (bNormalS3 s q.code q) bNormal6 .normal s4)
    (ht : ExS Gen.prog s4 bNormalTail .normal sF) :
    ExS Gen.prog s bNormal .normal sF := by
  rw [bNormal_decomp_tail]
  exact exec_bNormal_prefix_seq hw hl0 hl1 hl5 hpos hTlen hmove hBlen hsrc hpiece0 hdrop
    hsrc81 hq (ExS.seq h6 ht)

/-- The normal branch for a **non-promoting capturing** move: `promote = 0`
    and the destination holds `r`. -/
theorem exec_bNormal_skip_capture {s : State} {posBlock moveBlock : Nat}
    {Bmove B Bh : Block} {p : Position} {w T : List UInt8} {K : Keys}
    {q r : Piece} {i : Fin 7} {src dst nh0 nh : Nat} {lv : Nat}
    {nh1 nh2 nh3 : Nat} {m2 m3 : Mem} {blk2 : Block}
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
    (hpromote : (Bmove.getD 3 0).toNat = 0)
    (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hq : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = q.color.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv : lv = (p.hand q.color i).toUInt8.toNat)
    (hlv18 : lv < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    (hnh1 : nh1 = nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hnh2 : nh2 = nh1 ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (hnh3 : nh3 = nh2 ^^^
      (K.hand ⟨q.color.idx, color_idx_lt q.color⟩ ⟨i.val, i.isLt⟩ ⟨lv, by omega⟩ ^^^
        K.hand ⟨q.color.idx, color_idx_lt q.color⟩ ⟨i.val, i.isLt⟩ ⟨lv + 1, by omega⟩))
    (hstore2 : store s.mem (.int ⟨8, false⟩)
      (.ptr posBlock (81 + 7 * q.color.idx + i.val)) (u8 (lv + 1)) = .ok m2)
    (hpos2 : m2 posBlock = some blk2) (hsrc2 : src < blk2.length)
    (hmove2 : m2 moveBlock = some Bmove)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m3) :
    ExS Gen.prog s bNormal .normal
      (bNtCap (bNormalS4 s q.code q) r.code r i nh1 nh2 lv nh3 m3) := by
  -- `bNormal6` skips: `promote = 0`
  have hpromE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (u8 0) := by
    have h := ev_move_byte hl1 hmove (off := 3) (by omega : 3 + 1 ≤ Bmove.length)
    rw [hpromote] at h; exact h
  have hpromS3 : EvE Gen.prog (bNormalS3 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 3)) (.int IntTy.u8 0) :=
    EvE.load_field_agree (s := s) (s' := bNormalS3 s q.code q) (k := 1) (w := 3) (v := 0)
      (by simp [bNormalS3, bNormalS2, bNormalS1])
      (by simpa [bNormalS3, bNormalS2, bNormalS1, Locals.upd] using hl1) hpromE
  have h6 : ExS Gen.prog (bNormalS3 s q.code q) bNormal6 .normal (bNormalS4 s q.code q) :=
    exec_bNormal6_skip hpromS3
  -- tail facts from `bNormalS4` (only local 25 changes)
  have hl1S4 : (bNormalS4 s q.code q).locals 1 = some (posPtr' moveBlock) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]; exact hl1
  have hl0S4 : (bNormalS4 s q.code q).locals 0 = some (posPtr' posBlock) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]; exact hl0
  have hl5S4 : (bNormalS4 s q.code q).locals 5 = some (u32 q.color.idx) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]; exact hl5
  have hl7S4 : (bNormalS4 s q.code q).locals 7 = some (u8 q.code) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd]
  have hl8S4 : (bNormalS4 s q.code q).locals 8 = some (.int IntTy.u64 nh0) := by
    simpa [bNormalS4, bNormalS3, bNormalS2, bNormalS1, Locals.upd] using hl8
  have hroS4 : (bNormalS4 s q.code q).ro = false := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, hro]
  have hposS4 : (bNormalS4 s q.code q).mem posBlock = some (encodeW p w ++ T) := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, hpos]
  have hmoveS4 : (bNormalS4 s q.code q).mem moveBlock = some Bmove := by
    simp [bNormalS4, bNormalS3, bNormalS2, bNormalS1, hmove]
  have hsrcS4 : EvE Gen.prog (bNormalS4 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1S4 hmoveS4 (by omega)
    rw [hsrc] at h; exact h
  have hdstS4 : EvE Gen.prog (bNormalS4 s q.code q)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1S4 hmoveS4 (by omega)
    rw [hdst] at h; exact h
  have hZ4 : ZobristIn (bNormalS4 s q.code q).mem K := by
    simpa [bNormalS4, bNormalS3, bNormalS2, bNormalS1] using hZ
  have hB4 : (bNormalS4 s q.code q).mem 8197 = some B := by
    simpa [bNormalS4, bNormalS3, bNormalS2, bNormalS1] using hB
  have hBh4 : (bNormalS4 s q.code q).mem 8198 = some Bh := by
    simpa [bNormalS4, bNormalS3, bNormalS2, bNormalS1] using hBh
  have hstore2' : store (bNormalS4 s q.code q).mem (.int ⟨8, false⟩)
      (.ptr posBlock (81 + 7 * q.color.idx + i.val)) (u8 (lv + 1)) = .ok m2 := by
    simpa [bNormalS4, bNormalS3, bNormalS2, bNormalS1] using hstore2
  have ht := exec_bNormal_tail_cap (s := bNormalS4 s q.code q)
    hw hl0S4 hl1S4 hl5S4 hl7S4 hl8S4 hroS4 hposS4 hTlen hmoveS4 (by omega) hsrc hdst
    hsrc81 hdst81 hcap hcol hhand hking hlv hlv18 hZ4 hB4 hBl hBh4 hBhl h8
    hnh1 hnh2 hnh3 hstore2' hpos2 hsrc2 hmove2 hstore3
  exact exec_bNormal_of_parts hw hl0 hl1 hl5 hpos hTlen hmove hBlen hsrc hpiece0 hdrop
    hsrc81 hq h6 ht

end Shogi.C.Proofs
