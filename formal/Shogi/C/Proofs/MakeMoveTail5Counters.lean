/-
  R5 fid 41: side/move-number/hash, board/type/king and counters paths.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Hist
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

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


end Shogi.C.Proofs
