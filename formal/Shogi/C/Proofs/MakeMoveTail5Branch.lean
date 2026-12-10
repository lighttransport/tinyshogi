/-
  R5 fid 41: loads at 96/100 on the branch-result (`bNtCapS`) state.

  The capturing branch writes the hand byte at `81 + 7*c + i <= 94` and clears
  `src < 81`; both are disjoint from the side/move-number windows at 96 and
  100, so the loads see the same bytes as the entry block.
-/
import Shogi.C.Proofs.MakeMoveTail5Load
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem readBytes_write_two {m : Mem} {posBlock o' n' hand src : Nat} {bs1 bs2 : List UInt8}
    {B : Block} (hpos : m posBlock = some B) (hfit1 : hand + bs1.length ≤ B.length)
    (hdisj1 : o' + n' ≤ hand ∨ hand + bs1.length ≤ o')
    (hfit2 : src + bs2.length ≤ (B.take hand ++ bs1 ++ B.drop (hand + bs1.length)).length)
    (hdisj2 : o' + n' ≤ src ∨ src + bs2.length ≤ o') :
    readBytes ((m.write posBlock hand bs1).write posBlock src bs2) posBlock o' n'
      = readBytes m posBlock o' n' := by
  rw [readBytes_write_disjoint
    (m := m.write posBlock hand bs1)
    (hb := write_some2 posBlock hand bs1 hpos) hfit2 hdisj2]
  rw [readBytes_write_disjoint (hb := hpos) hfit1 hdisj1]

/-- The block after the two branch stores, and its length. -/
theorem branchCap_block {m : Mem} {posBlock hand src : Nat} {bs1 bs2 : List UInt8} {B : Block}
    (hpos : m posBlock = some B) (hfit1 : hand + bs1.length ≤ B.length)
    (hfit2 : src + bs2.length ≤ B.length) :
    ∃ B2, ((m.write posBlock hand bs1).write posBlock src bs2) posBlock = some B2 ∧
      B2.length = B.length := by
  refine ⟨_, write_some2 posBlock src bs2 (write_some2 posBlock hand bs1 hpos), ?_⟩
  rw [hlen2 (by rw [hlen2 hfit1]; exact hfit2)]
  exact hlen2 hfit1

/-- A `u32` field load at `o ≥ 96` on the capturing-branch state (`bNtCapS`): the
    two branch stores (hand byte below 96, `src` clear below 81) are disjoint
    from the read window. -/
theorem ev_load_u32_bNtCapS {s : State} {posBlock nh0 src dst o v : Nat} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7} {m : Mem}
    (hsrc81 : src < 81) (hdst81 : dst < 81) (hlv18 : p.hand q.color i % 256 < 18)
    (hm : m = ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val)
      (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hl0 : (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 0 =
      some (posPtr' posBlock))
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (ho : 96 ≤ o) (hoB : o + 4 ≤ 41088)
    (hread : readBytes s.mem posBlock o 4 = .ok (encodeLE 4 v))
    (hv : v < 2 ^ 32) :
    EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) o)) (.int IntTy.u32 v) := by
  have hci : q.color.idx < 2 := color_idx_lt q.color
  let hand := 81 + 7 * q.color.idx + i.val
  let bs1 := encodeLE 1 (p.hand q.color i % 256 + 1)
  let bs2 := encodeLE 1 0
  have hlen1 : bs1.length = 1 := by simp [bs1, encodeLE]
  have hbs2len : bs2.length = 1 := by simp [bs2, encodeLE]
  have hfit1 : hand + bs1.length ≤ (encodeW p w ++ T).length := by
    simp only [hand, hlen1]; rw [hTlen]; omega
  have hfit2 : src + bs2.length ≤ (encodeW p w ++ T).length := by
    simp only [hbs2len]; rw [hTlen]; omega
  obtain ⟨B2, hb2, hlenB2⟩ := branchCap_block (m := s.mem) (posBlock := posBlock)
    (hand := hand) (src := src) (bs1 := bs1) (bs2 := bs2)
    (B := encodeW p w ++ T) hpos hfit1 hfit2
  have hmem : (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem =
      (s.mem.write posBlock hand bs1).write posBlock src bs2 := by
    change m = (s.mem.write posBlock hand bs1).write posBlock src bs2
    rw [hm]
  have hreadB : readBytes (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).mem
      posBlock o 4 = .ok (encodeLE 4 v) := by
    rw [hmem]
    rw [readBytes_write_two (m := s.mem) (posBlock := posBlock) (o' := o) (n' := 4)
      (hand := hand) (src := src) (bs1 := bs1) (bs2 := bs2) (B := encodeW p w ++ T)
      hpos hfit1 (Or.inr (by simp only [hand, hlen1]; omega))
      (by rw [hlen2 hfit1]; exact hfit2) (Or.inr (by simp only [hbs2len]; omega))]
    exact hread
  have hB2 : B2.length = 41088 := by rw [hlenB2, hTlen]
  refine ev_load0_of_load_null (B := B2) hl0 ?_ (by omega) ?_
  · rw [hmem]; exact hb2
  · simp only [load, Ty.size, IntTy.bytes, IntTy.u32]
    rw [hreadB]
    simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
    rw [decodeLE_encodeLE_4 hv]

/-- The side load at 96 on `bNtCapS`. -/
theorem ev_load_side_bNtCapS {s : State} {posBlock nh0 src dst : Nat} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7} {m : Mem}
    (hsrc81 : src < 81) (hdst81 : dst < 81) (hlv18 : p.hand q.color i % 256 < 18)
    (hm : m = ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val)
      (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hl0 : (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 0 =
      some (posPtr' posBlock))
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (hread : readBytes s.mem posBlock 96 4 = .ok (encodeLE 4 p.side.idx)) :
    EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 p.side.idx) :=
  ev_load_u32_bNtCapS hsrc81 hdst81 hlv18 hm hl0 hpos hTlen (by omega) (by omega) hread
    (side_idx_lt p)

/-- The move-number load at 100 on `bNtCapS`. -/
theorem ev_load_mn_bNtCapS {s : State} {posBlock nh0 src dst : Nat} {p : Position}
    {w T : List UInt8} {K : Keys} {q r : Piece} {i : Fin 7} {m : Mem}
    (hsrc81 : src < 81) (hdst81 : dst < 81) (hlv18 : p.hand q.color i % 256 < 18)
    (hm : m = ((s.mem.write posBlock (81 + 7 * q.color.idx + i.val)
      (encodeLE 1 (p.hand q.color i % 256 + 1))).write posBlock src (encodeLE 1 0)))
    (hl0 : (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m).locals 0 =
      some (posPtr' posBlock))
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (hread : readBytes s.mem posBlock 100 4 = .ok (encodeLE 4 p.moveNumber))
    (hmn32 : p.moveNumber < 2 ^ 32) :
    EvE Gen.prog (bNtCapS K p s nh0 src dst hsrc81 hdst81 q r i hlv18 m)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (.int IntTy.u32 p.moveNumber) :=
  ev_load_u32_bNtCapS hsrc81 hdst81 hlv18 hm hl0 hpos hTlen (by omega) (by omega) hread hmn32

theorem readBytes_mn_encodeW {m : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (hpos : m posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) :
    readBytes m posBlock 100 4 = .ok (w.take 4) := by
  have hd : (encodeW p w ++ T).drop 100 = w ++ ((encode p).drop 112 ++ T) := by
    rw [encodeW]
    rw [List.drop_append_of_le_length (by simp [encode_length, hw])]
    rw [List.drop_append_of_le_length (by simp [encode_length])]
    rw [List.drop_append_of_le_length (by simp [encode_length])]
    simp
  rw [MiniC.readBytes.eq_def, hpos]
  simp only
  rw [show (encodeW p w ++ T).length = 114 + T.length by
    rw [List.length_append, encodeW_length p hw]]
  rw [if_pos (by omega), hd]
  rw [List.take_append_of_le_length (by rw [hw]; omega)]

/-- A `u32` field load at `o ≥ 96` on a state whose block is the entry block
    (no board writes, e.g. a drop move). -/
theorem ev_load_u32_same {s sB : State} {posBlock o v : Nat} {p : Position} {w T : List UInt8}
    (hBmem : sB.mem = s.mem) (hl0 : sB.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (hoB : o + 4 ≤ 41088)
    (hread : readBytes s.mem posBlock o 4 = .ok (encodeLE 4 v)) (hv : v < 2 ^ 32) :
    EvE Gen.prog sB (.load (.int ⟨32, false⟩) (.field (.var 0) o)) (.int IntTy.u32 v) := by
  have hreadB : readBytes sB.mem posBlock o 4 = .ok (encodeLE 4 v) := by
    rw [hBmem]; exact hread
  refine ev_load0_of_load_null (B := encodeW p w ++ T) hl0 ?_ (by rw [hTlen]; omega) ?_
  · rw [hBmem]; exact hpos
  · simp only [load, Ty.size, IntTy.bytes, IntTy.u32]
    rw [hreadB]
    simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
    rw [decodeLE_encodeLE_4 hv]

/-- A `u32` field load at `o ≥ 96` after one store below 96 (e.g. the `src`
    clear of a non-capturing move). -/
theorem ev_load_u32_branch1 {s sB : State} {posBlock o v src : Nat} {p : Position}
    {w T : List UInt8} {bs : List UInt8}
    (hBmem : sB.mem = s.mem.write posBlock src bs) (hl0 : sB.locals 0 = some (posPtr' posBlock))
    (srcb : src + bs.length ≤ 96)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (ho : 96 ≤ o) (hoB : o + 4 ≤ 41088)
    (hread : readBytes s.mem posBlock o 4 = .ok (encodeLE 4 v)) (hv : v < 2 ^ 32) :
    EvE Gen.prog sB (.load (.int ⟨32, false⟩) (.field (.var 0) o)) (.int IntTy.u32 v) := by
  have hfit : src + bs.length ≤ (encodeW p w ++ T).length := by rw [hTlen]; omega
  have hreadB : readBytes sB.mem posBlock o 4 = .ok (encodeLE 4 v) := by
    rw [hBmem]
    rw [readBytes_write_disjoint (hb := hpos) hfit (Or.inr (by omega))]
    exact hread
  refine ev_load0_of_load_null (B := (encodeW p w ++ T).take src ++ bs ++
    (encodeW p w ++ T).drop (src + bs.length)) hl0 ?_ (by
      rw [show ((encodeW p w ++ T).take src ++ bs ++
        (encodeW p w ++ T).drop (src + bs.length)).length = (encodeW p w ++ T).length by
          exact hlen2 hfit, hTlen]; omega) ?_
  · rw [hBmem]; exact write_some2 posBlock src bs hpos
  · simp only [load, Ty.size, IntTy.bytes, IntTy.u32]
    rw [hreadB]
    simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
    rw [decodeLE_encodeLE_4 hv]

/-- A `u32` field load at `o ≥ 96` after the two capturing-branch stores. -/
theorem ev_load_u32_branch2 {s sB : State} {posBlock o v hand src : Nat} {p : Position}
    {w T : List UInt8} {bs1 bs2 : List UInt8}
    (hBmem : sB.mem = (s.mem.write posBlock hand bs1).write posBlock src bs2)
    (hl0 : sB.locals 0 = some (posPtr' posBlock))
    (handb : hand + bs1.length ≤ 96) (srcb : src + bs2.length ≤ 96)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (ho : 96 ≤ o) (hoB : o + 4 ≤ 41088)
    (hread : readBytes s.mem posBlock o 4 = .ok (encodeLE 4 v)) (hv : v < 2 ^ 32) :
    EvE Gen.prog sB (.load (.int ⟨32, false⟩) (.field (.var 0) o)) (.int IntTy.u32 v) := by
  have hfit1 : hand + bs1.length ≤ (encodeW p w ++ T).length := by rw [hTlen]; omega
  have hfit2 : src + bs2.length ≤ (encodeW p w ++ T).length := by rw [hTlen]; omega
  obtain ⟨B2, hb2, hlenB2⟩ := branchCap_block (m := s.mem) (posBlock := posBlock)
    (hand := hand) (src := src) (bs1 := bs1) (bs2 := bs2)
    (B := encodeW p w ++ T) hpos hfit1 hfit2
  have hreadB : readBytes sB.mem posBlock o 4 = .ok (encodeLE 4 v) := by
    rw [hBmem]
    rw [readBytes_write_two (m := s.mem) (posBlock := posBlock) (o' := o) (n' := 4)
      (hand := hand) (src := src) (bs1 := bs1) (bs2 := bs2) (B := encodeW p w ++ T)
      hpos hfit1 (Or.inr (by omega))
      (by rw [hlen2 hfit1]; exact hfit2) (Or.inr (by omega))]
    exact hread
  have hB2 : B2.length = 41088 := by rw [hlenB2, hTlen]
  refine ev_load0_of_load_null (B := B2) hl0 ?_ (by omega) ?_
  · rw [hBmem]; exact hb2
  · simp only [load, Ty.size, IntTy.bytes, IntTy.u32]
    rw [hreadB]
    simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
    rw [decodeLE_encodeLE_4 hv]

/-- The side load at 96 on any branch state with the two capturing stores. -/
theorem ev_load_side_branch2 {s sB : State} {posBlock hand src : Nat} {p : Position}
    {w T : List UInt8} {bs1 bs2 : List UInt8}
    (hBmem : sB.mem = (s.mem.write posBlock hand bs1).write posBlock src bs2)
    (hl0 : sB.locals 0 = some (posPtr' posBlock))
    (handb : hand + bs1.length ≤ 96) (srcb : src + bs2.length ≤ 96)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (hread : readBytes s.mem posBlock 96 4 = .ok (encodeLE 4 p.side.idx)) :
    EvE Gen.prog sB (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (.int IntTy.u32 p.side.idx) :=
  ev_load_u32_branch2 hBmem hl0 handb srcb hpos hTlen (by omega) (by omega) hread (side_idx_lt p)

/-- The move-number load at 100 on any branch state with the two capturing
    stores. -/
theorem ev_load_mn_branch2 {s sB : State} {posBlock hand src : Nat} {p : Position}
    {w T : List UInt8} {bs1 bs2 : List UInt8}
    (hBmem : sB.mem = (s.mem.write posBlock hand bs1).write posBlock src bs2)
    (hl0 : sB.locals 0 = some (posPtr' posBlock))
    (handb : hand + bs1.length ≤ 96) (srcb : src + bs2.length ≤ 96)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hTlen : (encodeW p w ++ T).length = 41088)
    (hread : readBytes s.mem posBlock 100 4 = .ok (encodeLE 4 p.moveNumber))
    (hmn32 : p.moveNumber < 2 ^ 32) :
    EvE Gen.prog sB (.load (.int ⟨32, false⟩) (.field (.var 0) 100)) (.int IntTy.u32 p.moveNumber) :=
  ev_load_u32_branch2 hBmem hl0 handb srcb hpos hTlen (by omega) (by omega) hread hmn32

/-- The whole `mmTail`: side read, `is_drop`, `next_hash`, then the branch. -/
theorem exec_mmTail_all {s : State} {sv : Nat} {moveBlock : Nat} {Bmove : Block}
    {r : Outcome} {sF : State}
    (hside : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 sv))
    (hl1 : s.locals 1 = some (posPtr' moveBlock))
    (hmove : s.mem moveBlock = some Bmove) (hlen : 1 ≤ Bmove.length)
    (hrest : ExS Gen.prog
      { { s with locals := s.locals.upd 5 (u32 sv) } with
        locals := ({ s with locals := s.locals.upd 5 (u32 sv) }).locals.upd 6
          (u8 (if (Bmove.getD 0 0).toNat = 255 then 1 else 0)) } mmTail3 r sF) :
    ExS Gen.prog s mmTail r sF := by
  apply exec_mmTail_side (sv := sv) hside
  apply exec_mmTail2 (moveBlock := moveBlock) (Bmove := Bmove) (hlen := hlen)
  · simp [Locals.upd]; exact hl1
  · simpa using hmove
  · simpa using hrest

end Shogi.C.Proofs
