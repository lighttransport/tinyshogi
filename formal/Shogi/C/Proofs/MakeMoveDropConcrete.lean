/-
  R5 fid 41: the drop branch instantiated on a live encoded position, so the
  `bDrop` `ExS` has no remaining value hypotheses.
-/
import Shogi.C.Proofs.MakeMoveDropExec
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

theorem i32_natCast_of_lt {n : Nat} (h : n < 2 ^ 31) : i32 (n : Int) = .int IntTy.i32 n := by
  unfold i32
  simp only [IntTy.wrap, IntTy.i32, IntTy.modulus]
  have h0 : (0 : Int) ≤ (n : Int) := by omega
  have h1 : (n : Int) < ↑(2 ^ 32) := by omega
  have hgoal : (↑n : Int) % ↑(2 ^ 32) = ↑n := Int.emod_eq_of_lt h0 h1
  exact (congrArg (fun z => Val.int IntTy.i32 z.toNat) hgoal).trans
    (congrArg (Val.int IntTy.i32) (Int.toNat_natCast n))

theorem color_idx_lt (c : Color) : c.idx < 2 := by cases c <;> decide

/-- The drop branch of `shogi_make_move_internal`, fully concrete: the drop is
    a non-promoting move of a piece type with a hand index, the hand count is
    in `1..18`, and the destination square is empty. -/
theorem exec_bDrop_concrete {s : State} {posBlock moveBlock : Nat} {Bmove B : Block}
    {p : Position} {w T : List UInt8} {K : Keys} {c : Color} {t : PieceType} {i : Fin 7}
    {to nh0 nb : Nat}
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
    (hK : s.mem 8198 = some B) (hBl : 2 * 1064 ≤ B.length)
    (hto81 : to < 81)
    (hempty : pieceByte (p.pieceAt ⟨to, hto81⟩) = 0)
    (hnb : nb = (p.hand c i).toUInt8.toNat)
    (hcnt1 : 1 ≤ nb) (hcnt18 : nb ≤ 18)
    (h8 : nh0 < 2 ^ 64) :
    ExS Gen.prog s bDrop .normal
      (bDropS6 s t c nb
        (nh0 ^^^ (K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb, by omega⟩ ^^^
          K.hand ⟨c.idx, color_idx_lt c⟩ ⟨i.val, i.isLt⟩ ⟨nb - 1, by omega⟩))
        (s.mem.write posBlock (81 + 7 * c.idx + i.val) (encodeLE 1 (nb - 1)))) := by
  subst hnb
  have hiw : i.val < 7 := i.isLt
  have hci : c.idx < 2 := color_idx_lt c
  have hnb19 : (p.hand c i).toUInt8.toNat < 19 := by omega
  have hnb256 : (p.hand c i).toUInt8.toNat < 256 := by omega
  have hnb32 : (p.hand c i).toUInt8.toNat < 2 ^ 32 := by omega
  have hwi : i32 (i.val : Int) = .int IntTy.i32 i.val := i32_natCast_of_lt (by omega)
  have hl10_2 : (bDropS2 s t).locals 10 = some (.int IntTy.i32 i.val) := by
    simp [bDropS2, bDropS1, bDropHW, hti, Locals.upd, hwi]
  have hl5_2 : (bDropS2 s t).locals 5 = some (u32 c.idx) := by
    simp [bDropS2, bDropS1, Locals.upd]; exact hl5
  have hl0_2 : (bDropS2 s t).locals 0 = some (posPtr' posBlock) := by
    simp [bDropS2, bDropS1, Locals.upd]; exact hl0
  have hl1_2 : (bDropS2 s t).locals 1 = some (posPtr' moveBlock) := by
    simp [bDropS2, bDropS1, Locals.upd]; exact hl1
  have hhand_2 : EvE Gen.prog (bDropS2 s t)
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))
      (.int IntTy.u8 ((p.hand c i).toUInt8).toNat) :=
    ev_hand_byte hw hl0_2 hl5_2 hl10_2 hpos hTlen hci hiw c i rfl rfl
  have hto_2 : EvE Gen.prog (bDropS2 s t) (.load (.int ⟨8, false⟩) (.field (.var 1) 1))
      (u8 to) := by
    have h := ev_move_to (s := bDropS2 s t) hl1_2 hmove (by omega : 2 ≤ Bmove.length)
    rw [hto] at h
    exact h
  have hboard_2 : EvE Gen.prog (bDropS2 s t)
      (.load (.int ⟨8, false⟩)
        (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 1)) 1))
      (.int IntTy.u8 0) := by
    have h := ev_board_byte_to hw hl0_2 hto_2 hpos hTlen hto81
    rw [hempty] at h
    exact h
  have hcond : EvE Gen.prog (bDropS2 s t) bDrop4Cond (boolVal false) :=
    bDrop4Cond_false hl10_2 (by omega : i.val < 2 ^ 31) hhand_2 (by omega) (by omega) hboard_2
  have hl0_3 : (bDropS3 s t c).locals 0 = some (posPtr' posBlock) := by
    simp [bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl0
  have hl5_3 : (bDropS3 s t c).locals 5 = some (u32 c.idx) := by
    simp [bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl5
  have hl10_3 : (bDropS3 s t c).locals 10 = some (.int IntTy.i32 i.val) := by
    simp [bDropS3, bDropS2, bDropS1, bDropHW, hti, Locals.upd, hwi]
  have h6 : EvE Gen.prog (bDropS3 s t c)
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))
      (.int IntTy.u8 ((p.hand c i).toUInt8).toNat) :=
    ev_hand_byte hw hl0_3 hl5_3 hl10_3 hpos hTlen hci hiw c i rfl rfl
  have hl0_4 : (bDropS4 s t c ((p.hand c i).toUInt8).toNat).locals 0 = some (posPtr' posBlock) := by
    simp [bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl0
  have hl5_4 : (bDropS4 s t c ((p.hand c i).toUInt8).toNat).locals 5 = some (u32 c.idx) := by
    simp [bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl5
  have hl10_4 : (bDropS4 s t c ((p.hand c i).toUInt8).toNat).locals 10 = some (.int IntTy.i32 i.val) := by
    simp [bDropS4, bDropS3, bDropS2, bDropS1, bDropHW, hti, Locals.upd, hwi]
  have hl13_4 : (bDropS4 s t c ((p.hand c i).toUInt8).toNat).locals 13 =
      some (u32 ((p.hand c i).toUInt8).toNat) := by
    simp [bDropS4, bDropS3, Locals.upd]
  have hl8_4 : (bDropS4 s t c ((p.hand c i).toUInt8).toNat).locals 8 = some (.int IntTy.u64 nh0) := by
    simp [bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl8
  have h7 : EvE Gen.prog (bDropS4 s t c ((p.hand c i).toUInt8).toNat) bDrop7Val
      (.int IntTy.u64 (nh0 ^^^
        (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
          K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))) :=
    bDrop7Val_concrete (s := bDropS4 s t c ((p.hand c i).toUInt8).toNat) hZ hK hBl hl5_4 hl10_4 hl13_4 hl8_4 hci hiw (by omega) hnb19 h8
  have hl0_5 : (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))).locals 0 = some (posPtr' posBlock) := by
    simp [bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl0
  have hl5_5 : (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))).locals 5 = some (u32 c.idx) := by
    simp [bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, Locals.upd]; exact hl5
  have hl10_5 : (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))).locals 10 = some (.int IntTy.i32 i.val) := by
    simp [bDropS5, bDropS4, bDropS3, bDropS2, bDropS1, bDropHW, hti, Locals.upd, hwi]
  have h8ptr : EvE Gen.prog (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))) bDrop8Idx
      (.ptr posBlock (81 + 7 * c.idx + i.val)) :=
    ev_hand_index hw hl0_5 hl5_5 hl10_5 hpos hTlen hci hiw
  have hhand_5 : EvE Gen.prog (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩)))
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 0) 81) (.var 5) 7) (.var 10) 1))
      (.int IntTy.u8 ((p.hand c i).toUInt8).toNat) :=
    ev_hand_byte hw hl0_5 hl5_5 hl10_5 hpos hTlen hci hiw c i rfl rfl
  have h8val : EvE Gen.prog (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))) bDrop8Val
      (u8 ((p.hand c i).toUInt8.toNat - 1)) :=
    bDrop8Val_concrete (s := bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^ K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))) hhand_5 (by omega) hnb256
  have hstore : store (bDropS5 s t c ((p.hand c i).toUInt8).toNat (nh0 ^^^ (K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat, hnb19⟩ ^^^
        K.hand ⟨c.idx, hci⟩ ⟨i.val, hiw⟩ ⟨(p.hand c i).toUInt8.toNat - 1, by omega⟩))).mem (.int ⟨8, false⟩)
      (.ptr posBlock (81 + 7 * c.idx + i.val)) (u8 ((p.hand c i).toUInt8.toNat - 1)) =
      .ok (s.mem.write posBlock (81 + 7 * c.idx + i.val)
        (encodeLE 1 ((p.hand c i).toUInt8.toNat - 1))) :=
    bDrop8_store hpos (by rw [hTlen]; omega)
  exact exec_bDrop_full hl1 hmove (by omega) hpromote hBlen hdt hl5 hcond h6 hnb32 h7
    h8ptr h8val hro hstore
