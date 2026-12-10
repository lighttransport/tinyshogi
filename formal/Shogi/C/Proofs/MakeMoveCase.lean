/-
  R5 fid 41: the `mmTail3` execution for the non-capturing, non-promoting
  normal move at the canonical tail-start state.
-/
import Shogi.C.Proofs.MakeMoveNamed
import Shogi.C.Proofs.MakeMoveTail5Call
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem exec_mmTail3_nocap_nopromote_at {K : Keys} {M : Mem} {posBlock moveBlock n src dst : Nat}
    {Bmove B Bh Bz : Block} {p : Position} {w T : List UInt8} {q : Piece}
    {h g hl b : Nat} {sc : State}
    (hposM : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hS : p.Shaped) (hpc : p.pieceAt ⟨src, hsrc81⟩ = some q)
    (hpd : p.pieceAt ⟨dst, hdst81⟩ = none)
    (hcol : q.color = p.side) (hnking : q.type ≠ .king)
    (hnsd : (⟨src, hsrc81⟩ : Square) ≠ ⟨dst, hdst81⟩)
    (hqc : q.code = (pieceByte (some (movedPiece p.side q false))).toNat)
    (hfresh : Fresh M n) (hBmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src) (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece : (Bmove.getD 2 0).toNat = q.code)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hreadM : readBytes M posBlock 41080 8 = .ok (encodeLE 8 hl))
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096) (hmn : p.moveNumber + 1 < 2 ^ 32)
    (hZ : ZobristIn M K) (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hBz : M 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (hTables : TablesIn M)
    (hhashS : EvE Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx))
      (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64)
    (hcall : ExS Gen.prog
      (mmT5HistPre (mmFS posBlock moveBlock n src (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) dst (p.moveNumber) M Bmove (q.color.idx)
        ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g) posBlock hl (q.color.idx)
        (encodeLE 8 ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)))
      (.call (some 43) 21 [(.var 0),
        (.load (.int ⟨32, false⟩) (.field (.var 0) 96))]) .normal sc)
    (hmem : sc.mem posBlock = (mmT5HistPre (mmFS posBlock moveBlock n src (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) dst (p.moveNumber) M Bmove
        (q.color.idx) ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g) posBlock hl (q.color.idx)
        (encodeLE 8 ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩))).mem posBlock)
    (hl0c : sc.locals 0 = (mmT5HistPre (mmFS posBlock moveBlock n src (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) dst (p.moveNumber) M Bmove
        (q.color.idx) ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g) posBlock hl (q.color.idx)
        (encodeLE 8 ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩))).locals 0)
    (h41c : sc.locals 41 = (mmT5HistPre (mmFS posBlock moveBlock n src (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) dst (p.moveNumber) M Bmove
        (q.color.idx) ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) q h g) posBlock hl (q.color.idx)
        (encodeLE 8 ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
          K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩))).locals 41)
    (hroc : sc.ro = false)
    (h43 : sc.locals 43 = some (u8 b)) (hb : b < 256) :
    ExS Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx)) mmTail3
      (.ret (some true8)) (mmT5Final sc posBlock hl b) := by
  have hpos0 := mmPrologueEnd_posBlock_ne_zero hfresh hposM hw
  have hposSP : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem posBlock =
      some (encodeW p w ++ T) :=
    (mmPostHash_mem_block (moveBlock := moveBlock) (Bmove := Bmove) (sv := (q.color.idx))
      (h := h) (g := g) hpos0 (mmPrologueEnd_posBlock_ne_n hfresh hposM)).trans hposM
  have hposSPn : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem n =
      some (Bmove.take 5) := by
    rw [mmPostHash_mem]
    exact mmPrologueEnd_mem hBlen
  have hposSM : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem posBlock =
      M posBlock := mmPostHash_mem_block
      (mmPrologueEnd_posBlock_ne_zero hfresh hposM hw)
      (mmPrologueEnd_posBlock_ne_n hfresh hposM)
  have hZ' : ZobristIn (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem K :=
    mmPostHash_zobristIn hZ hfresh
  obtain ⟨Bz', hBz', hBzl'⟩ := hZ'.2.2.2.1
  have hne : posBlock ≠ n := mmPrologueEnd_posBlock_ne_n hfresh hposM
  have hcap0 : (pieceByte (p.pieceAt ⟨dst, hdst81⟩)).toNat = 0 := by rw [hpd]; rfl
  have hq0 : (pieceByte (p.pieceAt ⟨src, hsrc81⟩)).toNat = q.code := by
    rw [hpc]
    simpa using pieceByte_toNat (some q)
  have hside1 : EvE Gen.prog (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 (q.color.idx)) := by
    have h := mmPostHash_ev_side (moveBlock := moveBlock) (Bmove := Bmove) (sv := (q.color.idx)) (h := h) (g := g) hfresh hposM hw hTlen
    simpa [hcol] using h
  have hloadMn' : EvE Gen.prog (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (.int IntTy.u32 (p.moveNumber)) :=
    mmPostHash_ev_mn (moveBlock := moveBlock) (Bmove := Bmove) (sv := (q.color.idx)) (h := h) (g := g) hfresh hposM hw hwdef hTlen
      (by omega)
  have hloadFS0 := mmFS_ev_histlen (K := K) (sv := (q.color.idx)) (bh := (((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩))) (mn := p.moveNumber)
    (nh := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩) (h := h) (g := g)
    hposM hw hTlen hsrc81 hdst81 hS hpc hpd hcol hnking hnsd hqc hfresh hBmove hBlen hreadM
    (by omega)
  have hne255 : ¬ ((Bmove[0]?.getD 0).toNat = 255) := by
    have h : (Bmove[0]?.getD 0).toNat = src := by
      show (Bmove.getD 0 0).toNat = src
      exact hsrc
    omega
  have hs6 : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).locals 6 = some (u8 0) := by
    simpa [hne255, List.getD_eq_getElem?_getD] using (mmPostHash_locals6 (posBlock := posBlock) (moveBlock := moveBlock)
      (n := n) (M := M) (Bmove := Bmove) (sv := (q.color.idx)) (h := h) (g := g))
  exact exec_mmTail3_nocap_nopromote_full
    (s0 := mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx))
    (nh0 := h ^^^ g) (mn := p.moveNumber) (side := q.color.idx) (r := 1) (a := 1)
    (nhRest := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^
      K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)
    (B := Bz') (Bz := Bz')
    (hw := hw) (h6 := hs6) (hl0 := mmPostHash_locals0) (hl1 := mmPostHash_locals1)
    (hl5 := mmPostHash_locals5) (hl8 := by simp [Locals.upd])
    (hro := mmPostHash_ro) (hpos := hposSP) (hTlen := hTlen) (hmove := hposSPn)
    (hBlen := by rw [List.length_take]; omega)
    (hsrc := by rw [take5_getD hBlen (by omega)]; exact hsrc)
    (hdst := by rw [take5_getD hBlen (by omega)]; exact hdst)
    (hpiece0 := by rw [take5_getD hBlen (by omega)]; exact hpiece)
    (hpromote := by rw [take5_getD hBlen (by omega)]; exact hpromote)
    (hdrop := by rw [take5_getD hBlen (by omega)]; exact hdrop)
    (hsrc81 := hsrc81) (hdst81 := hdst81) (hq := hq0) (hcap := hcap0)
    (hZ := hZ') (hglob := hglob) (hB := hBz') (hBl := hBzl')
    (h8 := Nat.xor_lt_two_pow hhS hgS) (hne := hne) (hnking := hnking)
    (hside := by rw [hcol]; exact side_idx_lt p) (hside' := by rw [hcol]; exact side_idx_xor_lt p) (hloadSide := hside1)
    (hmn := hmn) (hloadMn := hloadMn')
    (h3 := mmPostHash_locals3) (ha := by decide) (ha32 := by decide)
    (h2 := mmPostHash_locals2) (hr := by decide) (hr32 := by decide)
    (hhl := hhl) (hlt := hlt) (hnhRest := rfl) (hloadFS := hloadFS0)
    (hcall := hcall) (hmem := hmem) (hl0c := hl0c) (h41c := h41c) (hroc := hroc)
    (h43 := h43) (hb := hb) (hhashS := hhashS) (hglobS := hglobS) (hhS := hhS) (hgS := hgS)

/-- The nocap-nopromote tail, with the in-check call discharged by
    `exec_mmT5HistPre_call`. -/
theorem exec_mmTail3_nocap_nopromote_call {K : Keys} {M : Mem}
    {posBlock moveBlock n src dst : Nat} {Bmove B Bh Bz : Block}
    {p : Position} {w T : List UInt8} {q : Piece} {h g hl : Nat}
    (hposM : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088)
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hS : p.Shaped) (hpc : p.pieceAt ⟨src, hsrc81⟩ = some q)
    (hpd : p.pieceAt ⟨dst, hdst81⟩ = none)
    (hcol : q.color = p.side) (hnking : q.type ≠ .king)
    (hnsd : (⟨src, hsrc81⟩ : Square) ≠ ⟨dst, hdst81⟩)
    (hqc : q.code = (pieceByte (some (movedPiece p.side q false))).toNat)
    (hfresh : Fresh M n) (hBmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hsrc : (Bmove.getD 0 0).toNat = src) (hdst : (Bmove.getD 1 0).toNat = dst)
    (hpiece : (Bmove.getD 2 0).toNat = q.code)
    (hpromote : (Bmove.getD 3 0).toNat = 0) (hdrop : (Bmove.getD 4 0).toNat = 0)
    (hreadM : readBytes M posBlock 41080 8 = .ok (encodeLE 8 hl))
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hhl : hl + 1 < 2 ^ 64) (hlt : hl < 4096) (hmn : p.moveNumber + 1 < 2 ^ 32)
    (hZ : ZobristIn M K) (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    (hBz : M 8197 = some Bz) (hBzl : 81 * 256 ≤ Bz.length)
    (hTables : TablesIn M) (hn1 : n + 1 < 2 ^ 64)
    (hhashS : EvE Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 h))
    (hglobS : EvE Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx))
      (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))) (.int IntTy.u64 g))
    (hhS : h < 2 ^ 64) (hgS : g < 2 ^ 64) :
    ∃ sc T', ExS Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove (q.color.idx)) mmTail3
      (.ret (some true8))
      (mmT5Final sc posBlock hl
        (if (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false)).inCheck
          (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false)).side then 1 else 0)) ∧
      sc.mem posBlock = some (encodeW (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
        (encodeLE 4 (p.moveNumber + 1) ++ encodeLE 8 ((h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩ ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩)) ++ T') := by
  let bh : Nat := (h ^^^ g) ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩
  let nhR : Nat := bh ^^^ K.board ⟨dst, hdst81⟩ ⟨q.code, pieceCode_lt32 q⟩
  have hpos0 : posBlock ≠ 0 := mmPrologueEnd_posBlock_ne_zero hfresh hposM hw
  have hpn1 : posBlock ≠ n + 1 := by
    intro e
    rw [e] at hposM
    rw [hfresh.2.2 (n + 1) (by omega)] at hposM
    cases hposM
  have hTlen' : 114 + T.length = 41088 := by
    have h := hTlen
    rw [List.length_append, encodeW_length p hw] at h
    exact h
  have hpb := posBlock_not_tablesW hw hposM hTlen' hTables
  have hTpost : TablesIn (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem :=
    mmPostHash_tablesIn hTables hfresh
  have hApost : AllocAt (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem
      (n + 1) := mmPostHash_allocAt hfresh hn1
  have hmemPost0 : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem 0 =
      some (encodeLE 8 (n + 1)) := hApost.1
  have hmemPostFree : (mmPostHash posBlock moveBlock n M Bmove (q.color.idx) h g).mem (n + 1) = none :=
    hApost.2.2.2
  have hTbr : TablesIn (mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g).mem :=
    TablesIn.write_at hTpost hpb
  have hTpre : TablesIn (mmT5HistPre (mmFS posBlock moveBlock n src bh dst p.moveNumber M Bmove
      (q.color.idx) nhR q h g) posBlock hl (q.color.idx) (encodeLE 8 nhR)).mem :=
    tablesIn_mmT5HistPre' (s := mmBranch posBlock moveBlock n src bh M Bmove (q.color.idx) q h g)
      (dst := dst) (cidx := (q.color.idx)) (hl := hl) (side := (q.color.idx))
      (mn := p.moveNumber) (nh := nhR) (qc := q.code) (tc := q.type.code)
      (hashBytes := encodeLE 8 nhR) hTbr hpb
  have hApre : AllocAt (mmT5HistPre (mmFS posBlock moveBlock n src bh dst p.moveNumber M Bmove
      (q.color.idx) nhR q h g) posBlock hl (q.color.idx) (encodeLE 8 nhR)).mem (n + 1) := by
    dsimp only [mmT5HistPre, mmT5HistLenState, mmFS, mmT5FS', mmBranch]
    repeat (first | refine AllocAt.write ?_ hpos0 hpn1 | exact hApost)
  obtain ⟨Tp, hposPre⟩ := mmT5HistPre_encodeW
    (s := mmFS posBlock moveBlock n src bh dst p.moveNumber M Bmove (q.color.idx) nhR q h g)
    (hl := hl) (cidx := (q.color.idx)) (hashBytes := encodeLE 8 nhR) (p := p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
    (w := encodeLE 4 (p.moveNumber + 1) ++ encodeLE 8 nhR) (T := T)
    (mmFS_encodeW_nocap_T (K := K) (mn := p.moveNumber) (sv := (q.color.idx)) (bh := bh) (nh := nhR) (h := h) (g := g)
      hposM hw hTlen hsrc81 hdst81 hS hpc hpd hcol hnking hnsd hqc hfresh hBmove hBlen)
    (by simp [encodeLE])
  obtain ⟨sc, hcall, hmem, hl0c, h41c, hroc, h43⟩ :=
    exec_mmT5HistPre_call (s := mmFS posBlock moveBlock n src bh dst p.moveNumber M Bmove (q.color.idx)
      nhR q h g)
      (posBlock := posBlock) (hl := hl) (cidx := (q.color.idx)) (hashBytes := encodeLE 8 nhR)
      (q := p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
      (wq := encodeLE 4 (p.moveNumber + 1) ++ encodeLE 8 nhR) (T := Tp) (n := n + 1)
      (by rw [mmT5HistPre_locals0]; exact mmFS_locals0)
      (by rw [mmT5HistPre_ro]; exact mmFS_ro)
      hposPre (by simp [encodeLE])
      hTpre hApre
  have htail := exec_mmTail3_nocap_nopromote_at (K := K) (src := src) (dst := dst)
    (B := Bz) (Bh := Bz) (h := h) (g := g) (hl := hl)
    (b := (if (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false)).inCheck
      (p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false)).side then 1 else 0))
    hposM hw hTlen hsrc81 hdst81 hS hpc hpd hcol hnking hnsd hqc hfresh hBmove hBlen
    hsrc hdst hpiece hpromote hdrop hreadM hwdef hhl hlt hmn hZ hglob hBz hBzl hTables
    hhashS hglobS hhS hgS hcall hmem hl0c h41c hroc h43 (by split <;> omega)
  exact ⟨sc, Tp, htail, by rw [hmem]; exact hposPre⟩

/-- The history prefix preserves the live block's length. -/
theorem mmT5HistPre_length {s : State} {posBlock hl cidx : Nat} {hashBytes B : Block}
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096) :
    ∃ B', (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some B' ∧
      B'.length = B.length := by
  have hlen8 : (encodeLE 8 (hl + 1)).length = 8 := by simp [encodeLE]
  have hlenm : (encodeLE (IntTy.u8).bytes cidx).length = 1 := by
    simp [encodeLE, IntTy.bytes, IntTy.u8]
  let B1 : Block := B.take 41080 ++ encodeLE 8 (hl + 1) ++
    B.drop (41080 + (encodeLE 8 (hl + 1)).length)
  let B2 : Block := B1.take (120 + hl * 8) ++ hashBytes ++
    B1.drop (120 + hl * 8 + hashBytes.length)
  have hb1 : (mmT5HistLenState s posBlock hl).mem posBlock = some B1 := by
    show (s.mem.write posBlock 41080 (encodeLE 8 (hl + 1))) posBlock = some B1
    rw [write_some2 posBlock 41080 (encodeLE 8 (hl + 1)) hpos]
  have hlenB1 : B1.length = B.length := by
    rw [show B1 = B.take 41080 ++ encodeLE 8 (hl + 1) ++
      B.drop (41080 + (encodeLE 8 (hl + 1)).length) from rfl]
    exact hlen2 (by rw [hlen8]; omega)
  have hfit2 : 120 + hl * 8 + hashBytes.length ≤ B1.length := by rw [hlenB1]; omega
  have hb2 : ((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes)
      posBlock = some B2 := by
    rw [write_some2 posBlock (120 + hl * 8) hashBytes hb1]
  have hlenB2 : B2.length = B1.length := by
    rw [show B2 = B1.take (120 + hl * 8) ++ hashBytes ++
      B1.drop (120 + hl * 8 + hashBytes.length) from rfl]
    exact hlen2 hfit2
  have hfit3 : 32888 + hl + (encodeLE (IntTy.u8).bytes cidx).length ≤ B2.length := by
    rw [hlenm, hlenB2, hlenB1]; omega
  refine ⟨B2.take (32888 + hl) ++ (encodeLE (IntTy.u8).bytes cidx) ++
      B2.drop (32888 + hl + (encodeLE (IntTy.u8).bytes cidx).length), ?_, ?_⟩
  · show (((mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes).write
      posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx)) posBlock = _
    exact write_some2 posBlock (32888 + hl) (encodeLE (IntTy.u8).bytes cidx) hb2
  · rw [hlen2 hfit3, hlenB2, hlenB1]

/-- The nocap-nopromote fid 41 capstone, given the history facts at the
    post-call state. -/
theorem fid41_nocap_nopromote_of_hist {K : Keys} {M : Mem} {posBlock moveBlock n : Nat}
    {Bmove : Block} {q' : Position} {w' T : List UInt8} {g : Game} {e : Entry}
    {hl b sv : Nat} {sc : State}
    (hmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0) (hpos0 : posBlock ≠ 0) (hpn : posBlock ≠ n)
    (hfresh : Fresh M n) (h64 : n < 2 ^ 64)
    (hcond : EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) makeMoveEarlyCond
      (boolVal false))
    (hside : EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 sv))
    (htail : ExS Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove sv) mmTail3
      (.ret (some true8)) (mmT5Final sc posBlock hl b))
    (hpos : sc.mem posBlock = some (encodeW q' w' ++ T))
    (hBl : (encodeW q' w' ++ T).length = 41088)
    (hw' : w'.length = 12)
    (hwdef : w' = encodeLE 4 q'.moveNumber ++ encodeLE 8 (Position.zobrist K q'))
    (hmn' : q'.moveNumber < 2 ^ 32) (hh' : Position.zobrist K q' < 2 ^ 64)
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
    (hcheck_new : e.check = (b != 0)) (hlt : hl < 4096) :
    ∃ sF, ExS Gen.prog (mmEntry posBlock moveBlock M) Gen.shogi_make_move_internal.body
      (.ret (some (u8 1))) sF ∧ FullRel sF.mem posBlock K ⟨q', g.history ++ [e]⟩ := by
  exact make_move_success_of_tail (K := K)
    (B := encodeW q' w' ++ T) (p := q') (w := w') (T := T)
    (sc := sc) (hl := hl) (b := b) (sv := sv) (g := g) (e := e)
    hmove hBlen hmove0 hpos0 hpn hfresh h64 hcond hside htail
    hpos hBl rfl hw' hwdef hmn' hh' hglen hlen hhist hmover hcheck hhist_new hmover_new
    hcheck_new hlt

/-- fid 41 for a nocap-nopromote normal move, connected to `Game.play`. -/
theorem fid41_nocap_nopromote_game {K : Keys} {M : Mem} {posBlock moveBlock n : Nat}
    {Bmove : Block} {p q' : Position} {w' T : List UInt8} {q : Piece}
    {g g' : Game} {e : Entry} {hl b sv : Nat} {sc : State} {src dst : Nat}
    (hsrc81 : src < 81) (hdst81 : dst < 81)
    (hplay : g.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false) = some g')
    (hgpos : g.pos = p)
    (hq' : q' = p.play (.normal ⟨src, hsrc81⟩ ⟨dst, hdst81⟩ false))
    (hmove : M moveBlock = some Bmove) (hBlen : 5 ≤ Bmove.length)
    (hmove0 : moveBlock ≠ 0) (hpos0 : posBlock ≠ 0) (hpn : posBlock ≠ n)
    (hfresh : Fresh M n) (h64 : n < 2 ^ 64)
    (hcond : EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove) makeMoveEarlyCond
      (boolVal false))
    (hside : EvE Gen.prog (mmPrologueEnd posBlock moveBlock n M Bmove)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 sv))
    (htail : ExS Gen.prog (mmTailStart2 posBlock moveBlock n M Bmove sv) mmTail3
      (.ret (some true8)) (mmT5Final sc posBlock hl b))
    (hpos : sc.mem posBlock = some (encodeW q' w' ++ T))
    (hBl : (encodeW q' w' ++ T).length = 41088)
    (hw' : w'.length = 12)
    (hwdef : w' = encodeLE 4 q'.moveNumber ++ encodeLE 8 (Position.zobrist K q'))
    (hmn' : q'.moveNumber < 2 ^ 32) (hh' : Position.zobrist K q' < 2 ^ 64)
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
    (he : e = ⟨q'.key, some p.side, q'.inCheck q'.side⟩)
    (hcheck_new : e.check = (b != 0)) (hlt : hl < 4096) :
    ∃ sF, ExS Gen.prog (mmEntry posBlock moveBlock M) Gen.shogi_make_move_internal.body
      (.ret (some (u8 1))) sF ∧ FullRel sF.mem posBlock K g' := by
  obtain ⟨-, -, hg'⟩ := game_play_some hplay
  have hglen' : g.history.length < maxHistory := by rw [hglen, maxHistory]; omega
  have hg'' : g' = ⟨q', g.history ++ [e]⟩ := by
    rw [hg', hgpos, he, if_pos hglen']
    rw [hq']
  obtain ⟨sF, hex, hrel⟩ := fid41_nocap_nopromote_of_hist (K := K) (M := M)
    (posBlock := posBlock) (moveBlock := moveBlock) (n := n) (Bmove := Bmove)
    (q' := q') (w' := w') (T := T) (g := g) (e := e)
    (hl := hl) (b := b) (sv := sv) (sc := sc)
    hmove hBlen hmove0 hpos0 hpn hfresh h64 hcond hside htail hpos hBl hw' hwdef
    hmn' hh' hglen hlen hhist hmover hcheck hhist_new hmover_new hcheck_new hlt
  exact ⟨sF, hex, by rw [hg'']; exact hrel⟩

/-- All the history-prefix facts the final `FullRel` packaging needs, from the
    counters block with the *same* tail. -/
theorem mmT5HistPre_facts {s : State} {posBlock hl cidx : Nat} {q' : Position}
    {w' T : List UInt8} {nhR : Nat}
    (hpos : s.mem posBlock = some (encodeW q' w' ++ T)) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088) (hlt : hl < 4096) :
    readBytes (mmT5HistPre s posBlock hl cidx (encodeLE 8 nhR)).mem posBlock 41080 8 =
        .ok (encodeLE 8 (hl + 1)) ∧
      readBytes (mmT5HistPre s posBlock hl cidx (encodeLE 8 nhR)).mem posBlock
          (120 + hl * 8) 8 = .ok (encodeLE 8 nhR) ∧
      readBytes (mmT5HistPre s posBlock hl cidx (encodeLE 8 nhR)).mem posBlock
          (32888 + hl) 1 = .ok (encodeLE (IntTy.u8).bytes cidx) := by
  have hhlen : (encodeLE 8 nhR).length = 8 := by simp [encodeLE]
  have hBlen : 41088 ≤ (encodeW q' w' ++ T).length := by
    rw [List.length_append, encodeW_length q' hw']; omega
  refine ⟨?_, ?_, ?_⟩
  · exact readBytes_mmT5HistPre_histlen hpos hBlen hhlen hlt
  · exact readBytes_mmT5HistPre_hash_new hpos hBlen hhlen hlt
  · exact readBytes_mmT5HistPre_mover_new hpos hBlen hhlen hlt

theorem wr1_length' {B : List UInt8} {src : Nat} {b : UInt8} (h : src < B.length) :
    (wr1 B src b).length = B.length := by
  unfold wr1
  rw [List.length_append, List.length_append, List.length_singleton,
    List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  omega

theorem wr1_drop_above {B : List UInt8} {src o : Nat} (h : src < B.length) (ho : src + 1 ≤ o) :
    (wr1 B src (0 : UInt8)).drop o = B.drop o := by
  unfold wr1
  have hX : (B.take src ++ [(0 : UInt8)]).length = src + 1 := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
    simp
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hX]; exact ho)]
  rw [List.nil_append, List.drop_drop]
  congr 1
  omega

/-- A read above the `wr1` origin byte is the same as on the unmodified block. -/
theorem readBytes_wr1_above {m1 M : Mem} {b o n src : Nat} {B : List UInt8}
    (h1 : m1 b = some (wr1 B src (0 : UInt8))) (hM : M b = some B)
    (hlen : src < B.length) (ho : src + 1 ≤ o) (hfit : o + n ≤ B.length) :
    readBytes m1 b o n = readBytes M b o n := by
  rw [MiniC.readBytes.eq_def, h1, MiniC.readBytes.eq_def, hM]
  simp only
  rw [wr1_length' hlen, if_pos hfit, if_pos hfit, wr1_drop_above hlen ho]

/-- Old history entries read the same at the post-call state as in the input
    memory (the counters block and the input block share the tail `T`). -/
theorem readBytes_mmT5HistPre_old_full {s : State} {M : Mem}
    {posBlock dst cidx hl side mn nh qc tc : Nat} {p q : Position}
    {w w' T hashBytes : List UInt8} {o n : Nat}
    (hposFS : (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hposM : M posBlock = some (encodeW p w ++ T))
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096)
    (ho : 114 ≤ o) (h1 : o + n ≤ 41080)
    (h2 : o + n ≤ 120 + hl * 8 ∨ 120 + hl * 8 + 8 ≤ o)
    (h3 : o + n ≤ 32888 + hl ∨ 32888 + hl + 1 ≤ o) :
    readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
        hashBytes).mem posBlock o n = readBytes M posBlock o n := by
  have hBlenFS : 41088 ≤ (encodeW q w' ++ T).length := by
    rw [List.length_append, encodeW_length q hw']; omega
  have hhist : readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl
        cidx hashBytes).mem posBlock o n
      = readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock o n :=
    readBytes_mmT5HistPre_disjoint hposFS hBlenFS hhlen hlt (Or.inl h1) h2 h3
  rw [hhist, readBytes_encodeW_above hposFS hw' ho (by rw [hTlen]; omega),
    ← readBytes_encodeW_above hposM hw ho (by rw [hTlen]; omega)]

/-- The three old-entry history read families at the post-call state, from the
    input `FullRel`. -/
theorem mmT5HistPre_old_families {s : State} {M : Mem} {K : Keys}
    {posBlock dst cidx hl side mn nh qc tc : Nat} {p q : Position}
    {w w' T hashBytes : List UInt8} {g : Game}
    (hposFS : (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hposM : M posBlock = some (encodeW p w ++ T))
    (hFull : FullRel M posBlock K g)
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096) (hglen : g.history.length = hl) :
    (∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
          hashBytes).mem posBlock (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key)))) ∧
    (∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
          hashBytes).mem posBlock (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover))) ∧
    (∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes (mmT5HistPre (mmT5FS' s posBlock dst side mn nh qc tc) posBlock hl cidx
          hashBytes).mem posBlock (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0))) := by
  have h140 : Gen.off_history = 120 := rfl
  have hMv : Gen.off_history_mover = 32888 := rfl
  have hCk : Gen.off_history_check = 36984 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2
    rw [h140]
    rw [readBytes_mmT5HistPre_old_full hposFS hposM hw hw' hTlen hhlen hlt
      (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hFull.2.2.2.2.1 j hj1 hj2
  · intro j hj1 hj2
    rw [hMv]
    rw [readBytes_mmT5HistPre_old_full hposFS hposM hw hw' hTlen hhlen hlt
      (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
    exact hFull.2.2.2.2.2.1 j hj1 hj2
  · intro j hj1 hj2
    rw [hCk]
    rw [readBytes_mmT5HistPre_old_full hposFS hposM hw hw' hTlen hhlen hlt
      (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))]
    exact hFull.2.2.2.2.2.2 j hj1 hj2

/-- The live block of a `FullRel` game, in the `encodeW` shape with the
    implementation bytes written out. -/
theorem fullRel_block {M : Mem} {posBlock : Nat} {K : Keys} {g : Game} {p : Position}
    (hFull : FullRel M posBlock K g) (hgpos : g.pos = p) :
    ∃ T, M posBlock = some (encodeW p
      (encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p)) ++ T) := by
  obtain ⟨T, hT⟩ := hFull.2.2.1
  exact ⟨T, by rw [← hgpos]; exact hT⟩

/-- The history-length read of a `FullRel` game, when the history is not full. -/
theorem fullRel_readM {M : Mem} {posBlock : Nat} {K : Keys} {g : Game}
    (hFull : FullRel M posBlock K g) (hlt : g.history.length < maxHistory) :
    readBytes M posBlock 41080 8 = .ok (encodeLE 8 g.history.length) := by
  have h := hFull.2.2.2.1
  simp only [Gen.off_history_length] at h
  rw [maxHistory] at hlt
  rw [show min g.history.length maxHistory = g.history.length by
    rw [maxHistory]; omega] at h
  exact h

/-- The Zobrist delta of a non-capturing, non-promoting normal move. -/
theorem zobristDelta_nocap {K : Keys} {p : Position} {s d : Square} {pc : Piece}
    (hpc : p.pieceAt s = some pc) (hd : p.pieceAt d = none) :
    Position.zobristDelta K p (.normal s d false) =
      Position.pieceKey K s (some pc) ^^^ Position.pieceKey K d (some ⟨p.side, pc.type⟩) ^^^ K.side := by
  simp [Position.zobristDelta, hpc, hd]

theorem zobrist_play_nocap {K : Keys} {p : Position} {s d : Square} {pc : Piece}
    (hS : p.Shaped) (hmat : p.materialOk = true)
    (hpc : p.pieceAt s = some pc) (hcol : pc.color = p.side) (hd : p.pieceAt d = none)
    (hnsd : s ≠ d) :
    Position.zobrist K (p.play (.normal s d false)) =
      Position.zobrist K p ^^^ Position.pieceKey K s (some pc) ^^^
        Position.pieceKey K d (some ⟨p.side, pc.type⟩) ^^^ K.side := by
  rw [Position.zobrist_play_normal K p hS hmat hpc hcol hnsd
    (fun hq _ => by rw [hd] at hq; cases hq),
    zobristDelta_nocap hpc hd]
  simp only [Nat.xor_assoc]

/-- The post-call block has length 41088. -/
theorem mmT5HistPre_sc_length {s : State} {posBlock hl cidx : Nat} {q' : Position}
    {w' T : List UInt8} {hashBytes B : Block}
    (hposFS : s.mem posBlock = some B) (hB : B.length = 41088)
    (hhlen : hashBytes.length = 8) (hlt : hl < 4096)
    (hsc : (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock = some (encodeW q' w' ++ T)) :
    (encodeW q' w' ++ T).length = 41088 := by
  obtain ⟨B', hB', hlen⟩ := mmT5HistPre_length hposFS (by omega) hhlen hlt
  have hB'eq : B' = encodeW q' w' ++ T := by
    rw [hsc] at hB'
    exact (Option.some.inj hB').symm
  rw [hB'eq] at hlen
  exact hlen.trans hB

end Shogi.C.Proofs
