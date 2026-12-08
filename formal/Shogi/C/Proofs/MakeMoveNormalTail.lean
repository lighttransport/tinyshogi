/-
  R5 fid 41: the tail of the normal (non-drop) branch after `bNormal6`:
  `bNormal7` through `bNormal13`.  Two lemmas, one for a non-capturing move
  and one for a capture, both parametric in the state that leaves `bNormal6`
  (so they can be combined with the promote = 0 skip and either promotion
  success path).
-/
import Shogi.C.Proofs.MakeMoveBodyCapture
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-! ## Generic indexed hand-byte reads (slot in local 27) -/

/-- Pointer arithmetic for `hand[color][idx]` with the slot in arbitrary local
    `j` (the capture path uses local 27, drops use local 10). -/
theorem ev_hand_index_at {s : State} {posBlock cidx iw j : Nat}
    {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl5 : s.locals 5 = some (u32 cidx))
    (hlj : s.locals j = some (.int IntTy.i32 iw))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hc : cidx < 2) (hi : iw < 7) :
    EvE Gen.prog s (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var j) 1)
      (.ptr posBlock (81 + 7 * cidx + iw)) := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 81) (.ptr posBlock 81) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  have hp1 : EvE Gen.prog s (.index (.field (.var 0) 81) (.var 5) 7)
      (.ptr posBlock (81 + cidx * 7)) := by
    apply EvE.index (pb := .ptr posBlock 81) hp0 (EvE.var hl5)
    simp [ptrAdd, ptrAddN, IntTy.u32, IntTy.toInt, hpos, hTlen,
      show 81 + cidx * 7 ≤ 41088 by omega, Nat.zero_add]
  apply EvE.index (pb := .ptr posBlock (81 + cidx * 7)) hp1 (EvE.var hlj)
  rw [if_pos (show IntTy.i32.signed = true from rfl)]
  rw [i32_toInt_of_lt (by omega : iw < 2 ^ 31)]
  simp only [Int.mul_one, ptrAdd]
  rw [hpos]
  simp only
  rw [if_pos]
  · congr 1
    congr 1
    have hnn : (0 : Int) ≤ (↑(81 + cidx * 7) : Int) + ↑iw * ↑1 := by omega
    have h1 : ((↑(81 + cidx * 7) : Int) + ↑iw * ↑1) = ((81 + 7 * cidx + iw : Nat) : Int) := by
      omega
    apply Int.natCast_inj.mp
    exact (Int.toNat_of_nonneg (a := (↑(81 + cidx * 7) : Int) + ↑iw * ↑1) hnn).trans h1
  · simp only [hTlen]; omega

/-- Reading `hand[color][idx]` with the slot in arbitrary local `j`. -/
theorem ev_hand_byte_at {s : State} {posBlock cidx iw j : Nat}
    {p : Position} {w T : List UInt8}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl5 : s.locals 5 = some (u32 cidx))
    (hlj : s.locals j = some (.int IntTy.i32 iw))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hc : cidx < 2) (hi : iw < 7) (c : Color) (i : Fin 7)
    (hcidx : cidx = c.idx) (hiw : iw = i.val) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var j) 1))
      (.int IntTy.u8 ((p.hand c i).toUInt8).toNat) := by
  have hp := ev_hand_index_at hw hl0 hl5 hlj hpos hTlen hc hi
  apply EvE.load hp
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hoff : 81 + 7 * cidx + iw < (encodeW p w).length := by rw [hlen]; omega
  have hr : readBytes s.mem posBlock (81 + 7 * cidx + iw) 1 = .ok [(p.hand c i).toUInt8] := by
    unfold readBytes
    rw [hpos]; simp only
    rw [if_pos (by rw [hTlen]; omega)]
    rw [show (encodeW p w ++ T).drop (81 + 7 * cidx + iw) =
        (encodeW p w).drop (81 + 7 * cidx + iw) ++ T by
      rw [List.drop_append_of_le_length (i := 81 + 7 * cidx + iw) (by rw [hlen]; omega)]]
    rw [List.take_append_of_le_length (i := 1) (by rw [List.length_drop]; rw [hlen]; omega)]
    rw [List.drop_eq_getElem_cons hoff]
    simp only [List.take_succ_cons, List.take_zero, List.nil_append]
    congr 1
    rw [show (encodeW p w)[81 + 7 * cidx + iw] = (p.hand c i).toUInt8 by
      have h := encodeW_getD_hand (w := w) p c i
      rw [← hcidx, ← hiw] at h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some] at h
      exact h]
  simp [load, Ty.size, IntTy.bytes, IntTy.u8, hr, decodeLE, Nat.add_zero, Nat.mul_zero]

/-! ## A `bNormal13` board index from an arbitrary block -/

/-- `bNormal13Idx` points at `board[src]`, given only that the position block
    is long enough (so it applies after an earlier store in the same block). -/
theorem ev_board_idx_gen {s : State} {posBlock src : Nat} {blk : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hf : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src))
    (hpos : s.mem posBlock = some blk) (hsrc : src < blk.length) :
    EvE Gen.prog s bNormal13Idx (.ptr posBlock src) := by
  unfold bNormal13Idx
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr posBlock 0) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos])
  apply EvE.index (pb := .ptr posBlock 0) hp0 hf
  simp [ptrAddN, IntTy.u8, hpos, Nat.zero_add]
  omega

/-- Length of a block after `Mem.write`. -/
theorem mem_write_block_length {blk : Block} {o : Nat} {bs : List UInt8}
    (h : o + bs.length ≤ blk.length) :
    (blk.take o ++ bs ++ blk.drop (o + bs.length)).length = blk.length := by
  simp [List.length_take, List.length_drop, List.length_append]
  omega

/-! ## The tail statement -/

/-- `bNormal7` through `bNormal13` (the normal branch after the promotion
    block). -/
def bNormalTail : Stmt :=
  (.seq bNormal7 (.seq bNormal8 (.seq bNormal9 (.seq bNormal10
    (.seq bNormal11 (.seq bNormal12 bNormal13))))))

theorem bNormal_decomp_tail :
    bNormal = .seq bNormal1 (.seq bNormal2 (.seq bNormal3 (.seq bNormal4
      (.seq bNormal5 (.seq bNormal6 bNormalTail))))) := rfl

/-! ## Tail states -/

/-- Non-capturing tail: after `bNormal7` (`captured = 0`). -/
def bNtN1 (s : State) : State :=
  { s with locals := s.locals.upd 26 (u8 0) }

/-- Non-capturing tail: after `bNormal8` (`captured_hand = -1`). -/
def bNtN2 (s : State) : State :=
  { bNtN1 s with locals := (bNtN1 s).locals.upd 27 (i32 (-1)) }

/-- Non-capturing tail: after `bNormal10` (hash update). -/
def bNtN3 (s : State) (nh : Nat) : State :=
  { bNtN2 s with locals := (bNtN2 s).locals.upd 8 (.int IntTy.u64 nh) }

/-- Final non-capturing tail state (`bNormal13` stores `board[src] = 0`). -/
def bNtNoCap (s : State) (nh : Nat) (m : Mem) : State :=
  { bNtN3 s nh with mem := m }

/-- Capturing tail: after `bNormal7` (`captured = rc`). -/
def bNtC1 (s : State) (rc : Nat) : State :=
  { s with locals := s.locals.upd 26 (u8 rc) }

/-- Capturing tail: after `bNormal8` (`captured_hand = -1`). -/
def bNtC2 (s : State) (rc : Nat) : State :=
  { bNtC1 s rc with locals := (bNtC1 s rc).locals.upd 27 (i32 (-1)) }

/-- Capturing tail: after `bNormal9` (capture legality). -/
def bNtC3 (s : State) (rc : Nat) (r : Piece) (i : Fin 7) : State :=
  bNormal9S5 (bNtC2 s rc) r i

/-- Capturing tail: after `bNormal10` (moving-piece hash update). -/
def bNtC4 (s : State) (rc : Nat) (r : Piece) (i : Fin 7) (nh : Nat) : State :=
  { bNtC3 s rc r i with locals := (bNtC3 s rc r i).locals.upd 8 (.int IntTy.u64 nh) }

/-- Capturing tail: after `bNormal11` (captured-piece hash update). -/
def bNtC5 (s : State) (rc : Nat) (r : Piece) (i : Fin 7) (nh1 nh2 : Nat) : State :=
  { bNtC4 s rc r i nh1 with locals := (bNtC4 s rc r i nh1).locals.upd 8 (.int IntTy.u64 nh2) }

/-- Capturing tail: after the `before` load of `bNormal12`. -/
def bNtC6 (s : State) (rc : Nat) (r : Piece) (i : Fin 7) (nh1 nh2 lv : Nat) : State :=
  { bNtC5 s rc r i nh1 nh2 with locals := (bNtC5 s rc r i nh1 nh2).locals.upd 34 (u32 lv) }

/-- Capturing tail: after the hand-key hash update of `bNormal12`. -/
def bNtC7 (s : State) (rc : Nat) (r : Piece) (i : Fin 7) (nh1 nh2 lv nh3 : Nat) : State :=
  { bNtC6 s rc r i nh1 nh2 lv with
    locals := (bNtC6 s rc r i nh1 nh2 lv).locals.upd 8 (.int IntTy.u64 nh3) }

/-- Capturing tail: after the hand-count store of `bNormal12`. -/
def bNtC8 (s : State) (rc : Nat) (r : Piece) (i : Fin 7) (nh1 nh2 lv nh3 : Nat)
    (m : Mem) : State :=
  { bNtC7 s rc r i nh1 nh2 lv nh3 with mem := m }

/-- Final capturing tail state (`bNormal13` stores `board[src] = 0`). -/
def bNtCap (s : State) (rc : Nat) (r : Piece) (i : Fin 7) (nh1 nh2 lv nh3 : Nat)
    (m : Mem) : State :=
  bNtC8 s rc r i nh1 nh2 lv nh3 m

/-! ## The non-capturing tail -/

theorem exec_bNormal_tail_nocap {s : State} {posBlock moveBlock : Nat} {Bmove B : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {q : Piece}
    {src dst nh0 nh : Nat} {m' : Mem}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl7 : s.locals 7 = some (u8 q.code))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 2 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (h8 : nh0 < 2 ^ 64)
    (hnh : nh = nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m') :
    ExS Gen.prog s bNormalTail .normal (bNtNoCap s nh m') := by
  subst hnh
  have hdstE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega : 2 ≤ Bmove.length)
    rw [hdst] at h; exact h
  have hsrcE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1 hmove (by omega : 1 ≤ Bmove.length)
    rw [hsrc] at h; exact h
  have hcapE : EvE Gen.prog s bNormal7Val (u8 0) := by
    have h := ev_board_byte_to hw hl0 hdstE hpos hTlen hdst81
    rw [hcap] at h; exact h
  have e7 : ExS Gen.prog s bNormal7 .normal (bNtN1 s) := exec_bNormal7 hcapE
  have h26N1 : (bNtN1 s).locals 26 = some (u8 0) := by
    simp [bNtN1, Locals.upd]
  have e8 : ExS Gen.prog (bNtN1 s) bNormal8 .normal (bNtN2 s) := exec_bNormal8
  have e9 : ExS Gen.prog (bNtN2 s) bNormal9 .normal (bNtN2 s) :=
    exec_bNormal9_skip h26N1
  have hl1N2 : (bNtN2 s).locals 1 = some (posPtr' moveBlock) := by
    simp [bNtN2, bNtN1, Locals.upd]; exact hl1
  have hl0N2 : (bNtN2 s).locals 0 = some (posPtr' posBlock) := by
    simp [bNtN2, bNtN1, Locals.upd]; exact hl0
  have hl7N2 : (bNtN2 s).locals 7 = some (u8 q.code) := by
    simp [bNtN2, bNtN1, Locals.upd]; exact hl7
  have hl8N2 : (bNtN2 s).locals 8 = some (.int IntTy.u64 nh0) := by
    simp [bNtN2, bNtN1, Locals.upd]; exact hl8
  have hsrcN2 : EvE Gen.prog (bNtN2 s)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1N2 hmove (by omega)
    rw [hsrc] at h; exact h
  have h10 : EvE Gen.prog (bNtN2 s) bNormal10Val
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    bNormal10Val_concrete (s := bNtN2 s) hZ hB hBl hsrcN2 hl7N2 hl8N2 hsrc81
      (pieceCode_lt32 q) h8
  have e10 : ExS Gen.prog (bNtN2 s) bNormal10 .normal
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal10 h10
  have h26N3 : (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 26 =
      some (u8 0) := by
    simp [bNtN3, bNtN2, bNtN1, Locals.upd]
  have e11 : ExS Gen.prog
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal11 .normal
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal11_skip h26N3
  have e12 : ExS Gen.prog
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal12 .normal
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal12_skip h26N3
  have hl0N3 : (bNtN3 s
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 0 =
      some (posPtr' posBlock) := by
    simp [bNtN3, bNtN2, bNtN1, Locals.upd]; exact hl0
  have hl1N3 : (bNtN3 s
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 1 =
      some (posPtr' moveBlock) := by
    simp [bNtN3, bNtN2, bNtN1, Locals.upd]; exact hl1
  have hsrcN3 : EvE Gen.prog
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1N3 hmove (by omega)
    rw [hsrc] at h; exact h
  have hidx : EvE Gen.prog
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal13Idx (.ptr posBlock src) :=
    bNormal13Idx_concrete hw hl0N3 hsrcN3 hpos hTlen hsrc81
  have hroN3 : (bNtN3 s
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).ro = false := by
    simp [bNtN3, bNtN2, bNtN1, hro]
  have e13 : ExS Gen.prog
      (bNtN3 s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      bNormal13 .normal
      (bNtNoCap s (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) m') :=
    exec_bNormal13 hidx (bNormal13Val_concrete) hroN3 hstore
  unfold bNormalTail
  exact ExS.seq e7 (ExS.seq e8 (ExS.seq e9 (ExS.seq e10
    (ExS.seq e11 (ExS.seq e12 e13)))))

/-! ## The capturing tail -/

theorem exec_bNormal_tail_cap {s : State} {posBlock moveBlock : Nat}
    {Bmove B Bh : Block} {p : Position} {w T : List UInt8} {K : Keys}
    {c : Color} {q r : Piece} {i : Fin 7}
    {src dst nh0 nh1 nh2 nh3 lv : Nat} {m2 m3 : Mem} {blk2 : Block}
    (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hl5 : s.locals 5 = some (u32 c.idx))
    (hl7 : s.locals 7 = some (u8 q.code))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hmove : s.mem moveBlock = some Bmove) (hBlen : 2 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src)
    (hdst : (Bmove.getD 1 0).toNat = dst)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hcap : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = r.code)
    (hcol : r.color = c.opp)
    (hhand : r.type.unpromote.handIndex = some i)
    (hking : r.type ≠ .king)
    (hlv : lv = (p.hand c i).toUInt8.toNat)
    (hlv18 : lv < 18)
    (hZ : ZobristIn s.mem K)
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hBh : s.mem 8198 = some Bh) (hBhl : 2 * 1064 ≤ Bh.length)
    (h8 : nh0 < 2 ^ 64)
    (hnh1 : nh1 = nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (hnh2 : nh2 = nh1 ^^^ K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
    (hnh3 : nh3 = nh2 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨lv, by omega⟩ ^^^
        K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨lv + 1, by omega⟩))
    (hstore2 : store s.mem (.int ⟨8, false⟩)
      (.ptr posBlock (81 + 7 * c.idx + i.val)) (u8 (lv + 1)) = .ok m2)
    (hpos2 : m2 posBlock = some blk2) (hsrc2 : src < blk2.length)
    (hmove2 : m2 moveBlock = some Bmove)
    (hstore3 : store m2 (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m3) :
    ExS Gen.prog s bNormalTail .normal (bNtCap s r.code r i nh1 nh2 lv nh3 m3) := by
  subst hnh1; subst hnh2; subst hnh3; subst hlv
  have hiw : i.val < 7 := i.isLt
  have hci : c.idx < 2 := color_idx_lt c
  have hrc0 : r.code ≠ 0 := Nat.ne_of_gt (piece_code_pos r)
  have hrc256 : r.code < 256 := piece_code_lt r
  have hrc32 : r.code < 2 ^ 31 := by omega
  have hlvlt : (p.hand c i).toUInt8.toNat < 18 := hlv18
  have hdstE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to hl1 hmove (by omega : 2 ≤ Bmove.length)
    rw [hdst] at h; exact h
  have hsrcE : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from hl1 hmove (by omega : 1 ≤ Bmove.length)
    rw [hsrc] at h; exact h
  have hcapE : EvE Gen.prog s bNormal7Val (u8 r.code) := by
    have h := ev_board_byte_to hw hl0 hdstE hpos hTlen hdst81
    rw [hcap] at h; exact h
  have e7 : ExS Gen.prog s bNormal7 .normal (bNtC1 s r.code) := exec_bNormal7 hcapE
  have e8 : ExS Gen.prog (bNtC1 s r.code) bNormal8 .normal (bNtC2 s r.code) := exec_bNormal8
  -- facts at `bNtC2`
  have h26C2 : (bNtC2 s r.code).locals 26 = some (u8 r.code) := by
    simp [bNtC2, bNtC1, Locals.upd]
  have h5C2 : (bNtC2 s r.code).locals 5 = some (u32 c.idx) := by
    simp [bNtC2, bNtC1, Locals.upd]; exact hl5
  -- facts at `bNtC3` (after the capture checks)
  have h0C3 : (bNtC3 s r.code r i).locals 0 = some (posPtr' posBlock) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]; exact hl0
  have h5C3 : (bNtC3 s r.code r i).locals 5 = some (u32 c.idx) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]; exact hl5
  have h1C3 : (bNtC3 s r.code r i).locals 1 = some (posPtr' moveBlock) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]; exact hl1
  have h7C3 : (bNtC3 s r.code r i).locals 7 = some (u8 q.code) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]; exact hl7
  have h8C3 : (bNtC3 s r.code r i).locals 8 = some (.int IntTy.u64 nh0) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]; exact hl8
  have h27C3 : (bNtC3 s r.code r i).locals 27 = some (.int IntTy.i32 i.val) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd, i32_natCast_of_lt (by omega : i.val < 2 ^ 31)]
  have hposC3 : (bNtC3 s r.code r i).mem posBlock = some (encodeW p w ++ T) := by
    simp [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, hpos]
  have hbyteC3 : EvE Gen.prog (bNtC3 s r.code r i)
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7)
        (.var 27) 1)) (.int IntTy.u8 ((p.hand c i).toUInt8).toNat) :=
    ev_hand_byte_at hw h0C3 h5C3 h27C3 hposC3 hTlen hci hiw c i rfl rfl
  have e9 : ExS Gen.prog (bNtC2 s r.code) bNormal9 .normal (bNtC3 s r.code r i) :=
    exec_bNormal9_capture h26C2 h5C2 hcol hhand hking hbyteC3 hlvlt
  -- bNormal10
  have hZ3 : ZobristIn (bNtC3 s r.code r i).mem K := by
    simpa [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1] using hZ
  have hB3 : (bNtC3 s r.code r i).mem 8197 = some B := by
    simpa [bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1] using hB
  have hsrcC3 : EvE Gen.prog (bNtC3 s r.code r i)
      (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from h1C3 hmove (by omega)
    rw [hsrc] at h; exact h
  have h10 : EvE Gen.prog (bNtC3 s r.code r i) bNormal10Val
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    bNormal10Val_concrete (s := bNtC3 s r.code r i) hZ3 hB3 hBl hsrcC3 h7C3 h8C3
      hsrc81 (pieceCode_lt32 q) h8
  have e10 : ExS Gen.prog (bNtC3 s r.code r i) bNormal10 .normal
      (bNtC4 s r.code r i (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) :=
    exec_bNormal10 h10
  -- facts at `bNtC4`
  have h26C4 : (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 26 =
      some (u8 r.code) := by
    simp [bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]
  have h1C4 : (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 1 =
      some (posPtr' moveBlock) := by
    simp [bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1, Locals.upd]; exact hl1
  have h8C4 : (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).locals 8 =
      some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) := by
    simp [bNtC4, Locals.upd]
  have hZ4 : ZobristIn (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).mem K := by
    simpa [bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1] using hZ
  have hB4 : (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)).mem 8197 = some B := by
    simpa [bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1,
      bNtC2, bNtC1] using hB
  have hdstC4 : EvE Gen.prog (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) (u8 dst) := by
    have h := ev_move_to h1C4 hmove (by omega)
    rw [hdst] at h; exact h
  have h64nh1 : (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) < 2 ^ 64 :=
    Nat.xor_lt_two_pow h8 (hZ.1 _ _)
  have h11val : EvE Gen.prog (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) bNormal11Val
      (.int IntTy.u64 ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) :=
    bNormal11Val_concrete (s := bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))
      hZ4 hB4 hBl hdstC4 h26C4 h8C4 hdst81 (pieceCode_lt32 r) h64nh1
  have e11 : ExS Gen.prog (bNtC4 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) bNormal11 .normal
      (bNtC5 s r.code r i (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
          K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) :=
    exec_bNormal11_capture (nh0 := nh0) h26C4 hrc0 hrc32 h11val
  -- facts at `bNtC5`
  have h5C5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).locals 5 =
      some (u32 c.idx) := by
    simp [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1, Locals.upd]; exact hl5
  have h0C5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).locals 0 =
      some (posPtr' posBlock) := by
    simp [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1, Locals.upd]; exact hl0
  have h27C5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).locals 27 =
      some (.int IntTy.i32 i.val) := by
    simp [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1, Locals.upd,
      i32_natCast_of_lt (by omega : i.val < 2 ^ 31)]
  have h26C5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).locals 26 =
      some (u8 r.code) := by
    simp [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1, Locals.upd]
  have h8C5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).locals 8 =
      some (.int IntTy.u64 ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) := by
    simp [bNtC5, Locals.upd]
  have hZ5 : ZobristIn (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).mem K := by
    simpa [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1] using hZ
  have hBh5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).mem 8198 = some Bh := by
    simpa [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1] using hBh
  have hro5 : (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)).ro = false := by
    simp [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
      bNormal9S1, bNtC2, bNtC1, hro]
  have h64nh2 : ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
      K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) < 2 ^ 64 :=
    Nat.xor_lt_two_pow h64nh1 (hZ.1 _ _)
  -- conditions of `bNormal12`
  have hcond12 : EvE Gen.prog (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) bNormal12Cond (boolVal true) :=
    bNormalCaptureCond_true rfl h26C5 hrc0 hrc32
  have hAC5 : EvE Gen.prog (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) bNormal12A (u32 (p.hand c i).toUInt8.toNat) := by
    apply bNormal12A_concrete (lv := (p.hand c i).toUInt8.toNat)
    · exact ev_hand_byte_at hw h0C5 h5C5 h27C5 (by
        simpa [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2,
          bNormal9S1, bNtC2, bNtC1] using hpos) hTlen hci hiw c i rfl rfl
    · omega
  have hBval : EvE Gen.prog (bNormal12S1 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat) bNormal12Val
      (.int IntTy.u64 (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))) := by
    refine bNormal12Val_concrete (s := bNormal12S1 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat)
      hZ5 hBh5 hBhl ?_ ?_ ?_ ?_ hci hiw (by omega) h64nh2
    · simpa [bNormal12S1, Locals.upd] using h5C5
    · simpa [bNormal12S1, Locals.upd] using h27C5
    · simp [bNormal12S1, Locals.upd]
    · simpa [bNormal12S1, Locals.upd] using h8C5
  have hptr : EvE Gen.prog (bNormal12S2 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩)))
      bNormal12Idx (.ptr posBlock (81 + 7 * c.idx + i.val)) := by
    apply ev_hand_index_at (s := bNormal12S2 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩)))
      hw
    · simpa [bNormal12S2, bNormal12S1, Locals.upd] using h0C5
    · simpa [bNormal12S2, bNormal12S1, Locals.upd] using h5C5
    · simpa [bNormal12S2, bNormal12S1, Locals.upd] using h27C5
    · simpa [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNtC2, bNtC1, bNormal12S2, bNormal12S1] using hpos
    · exact hTlen
    · exact hci
    · exact hiw
  have hval12 : EvE Gen.prog (bNormal12S2 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩)))
      bNormal12StoreVal (u8 ((p.hand c i).toUInt8.toNat + 1)) := by
    apply bNormal12StoreVal_concrete (s := bNormal12S2 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩)))
    · exact ev_hand_byte_at hw (by
        simpa [bNormal12S2, bNormal12S1, Locals.upd] using h0C5)
        (by simpa [bNormal12S2, bNormal12S1, Locals.upd] using h5C5)
        (by simpa [bNormal12S2, bNormal12S1, Locals.upd] using h27C5)
        (by simpa [bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4, bNormal9S3, bNormal9S2, bNormal9S1, bNtC2, bNtC1, bNormal12S2, bNormal12S1] using hpos) hTlen hci hiw c i rfl rfl
    · omega
    · omega
  have hstore12 : store (bNormal12S2 (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) (p.hand c i).toUInt8.toNat
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))).mem
      (.int ⟨8, false⟩) (.ptr posBlock (81 + 7 * c.idx + i.val))
      (u8 ((p.hand c i).toUInt8.toNat + 1)) = .ok m2 := by
    simpa [bNormal12S2, bNormal12S1, bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4,
      bNormal9S3, bNormal9S2, bNormal9S1, bNtC2, bNtC1] using hstore2
  have e12 : ExS Gen.prog (bNtC5 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)) bNormal12 .normal
      (bNtC8 s r.code r i (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
          K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
        ((p.hand c i).toUInt8.toNat)
        (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
          K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
          (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
            K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
        m2) :=
    exec_bNormal12_capture (nh0 := nh0) hcond12 hAC5 hBval hptr hval12 hro5 hstore12
  -- bNormal13
  have h0C8 : (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2).locals 0 = some (posPtr' posBlock) := by
    simp [bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4,
      bNormal9S3, bNormal9S2, bNormal9S1, bNtC2, bNtC1, Locals.upd]; exact hl0
  have h1C8 : (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2).locals 1 = some (posPtr' moveBlock) := by
    simp [bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4,
      bNormal9S3, bNormal9S2, bNormal9S1, bNtC2, bNtC1, Locals.upd]; exact hl1
  have hroC8 : (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2).ro = false := by
    simp [bNtC8, bNtC7, bNtC6, bNtC5, bNtC4, bNtC3, bNormal9S5, bNormal9S4,
      bNormal9S3, bNormal9S2, bNormal9S1, bNtC2, bNtC1, hro]
  have hsrcC8 : EvE Gen.prog (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src) := by
    have h := ev_move_from h1C8 hmove2 (by omega)
    rw [hsrc] at h; exact h
  have hidx13 : EvE Gen.prog (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2) bNormal13Idx (.ptr posBlock src) :=
    ev_board_idx_gen h0C8 hsrcC8 (by simpa [bNtC8] using hpos2) hsrc2
  have hstore13 : store (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2).mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m3 := by
    simpa [bNtC8] using hstore3
  have e13 : ExS Gen.prog (bNtC8 s r.code r i
      (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
      ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
      ((p.hand c i).toUInt8.toNat)
      (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
        K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
      m2) bNormal13 .normal
      (bNtCap s r.code r i (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)
        ((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
          K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩)
        ((p.hand c i).toUInt8.toNat)
        (((nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩) ^^^
          K.board ⟨dst, hdst81⟩ ⟨r.code, pieceCode_lt32 r⟩) ^^^
          (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, by omega⟩ ^^^
            K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat + 1, by omega⟩))
        m3) :=
    exec_bNormal13 hidx13 bNormal13Val_concrete hroC8 hstore13
  unfold bNormalTail
  exact ExS.seq e7 (ExS.seq e8 (ExS.seq e9 (ExS.seq e10
    (ExS.seq e11 (ExS.seq e12 e13)))))

end Shogi.C.Proofs
