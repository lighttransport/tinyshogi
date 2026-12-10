/-
  R5 fid 41: capture and promotion cases of the normal branch.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Normal
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (h2 : s.locals 2 = some (u8 r')) (hr : r' ≠ 0) (hr32 : r' < 256)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (h2 : s.locals 2 = some (u8 r')) (hr : r' ≠ 0) (hr32 : r' < 256)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (h2 : s.locals 2 = some (u8 r')) (hr : r' ≠ 0) (hr32 : r' < 256)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (h2 : s.locals 2 = some (u8 r')) (hr : r' ≠ 0) (hr32 : r' < 256)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (h2 : s.locals 2 = some (u8 r')) (hr : r' ≠ 0) (hr32 : r' < 256)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (hpiece0 : (Bmove.getD 2 0).toNat = q.code)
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
    (h3 : s.locals 3 = some (u8 a)) (ha : a ≠ 0) (ha32 : a < 256)
    (h2 : s.locals 2 = some (u8 r')) (hr : r' ≠ 0) (hr32 : r' < 256)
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






end Shogi.C.Proofs
