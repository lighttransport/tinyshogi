/-
  R5 fid 41: normal-branch entry, nocap/nopromote and drop-tail entry.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Tail5
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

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





end Shogi.C.Proofs
