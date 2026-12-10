/-
  R5 fid 41: mmT5FS states, counters end, mmTail5 success, branch helpers.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Counters
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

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


end Shogi.C.Proofs
