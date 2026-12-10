/-
  R5 fid 41: ground facts for the normal (non-drop) branch of
  `shogi_make_move_internal`.  These discharge the early rejects on the
  success path: the from/to bounds, the `moving_piece`/colour consistency
  check, an optional promotion, and an absent capture.
-/
import Shogi.C.Proofs.MakeMoveBodyZobrist
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem piece_code_pos (q : Piece) : 0 < q.code := by
  rcases q with ⟨c, t⟩; cases c <;> cases t <;> decide

theorem piece_type_code_le (q : Piece) : q.type.code ≤ 14 := by
  cases q.type <;> decide

/-- `bNormal1` is false when `from < 81` and the move is not a drop. -/
theorem bNormal1Cond_false {s : State} {src : Nat}
    (hfrom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0))
      (.int IntTy.u8 src))
    (hdrop : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 4))
      (.int IntTy.u8 0))
    (hfrom81 : src < 81) :
    EvE Gen.prog s bNormal1Cond (boolVal false) := by
  have hcastF : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
      (.int IntTy.i32 src) :=
    EvE.cast hfrom (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : src < 2 ^ 32)])
  have hA : EvE Gen.prog s
      (.bin .ge (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 0)))
        (.const (.int ⟨32, true⟩ 81))) (boolVal false) := by
    apply EvE.bin hcastF (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ src) by omega,
      show ¬ ((↑src : Int) ≥ 81) by omega]
  have hcastD : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))
      (.int IntTy.i32 0) :=
    EvE.cast hdrop (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hB : EvE Gen.prog s
      (.bin .ne (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 4)))
        (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    apply EvE.bin hcastD (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal]
  unfold bNormal1Cond
  exact EvE.lor_false hA (truthy_boolVal false) hB (truthy_boolVal false)

/-- The `bNormal4` moving-piece consistency condition. -/
def bNormal4Cond : Expr :=
  (.lor
    (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 0)))
    (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))))

/-- `bNormal4` is false for a real piece (`moving_piece != EMPTY`,
    `moving_type <= DRAGON`). -/
theorem bNormal4Cond_false {s : State} {q : Piece}
    (h7 : EvE Gen.prog s (.var 7) (.int IntTy.u8 q.code))
    (h14 : EvE Gen.prog s (.var 14) (.int IntTy.u32 q.type.code)) :
    EvE Gen.prog s bNormal4Cond (boolVal false) := by
  have hcode0 : q.code ≠ 0 := Nat.ne_of_gt (piece_code_pos q)
  have hcode14 : q.type.code ≤ 14 := piece_type_code_le q
  have hcode256 : q.code < 256 := piece_code_lt q
  have hcast7 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 7)) (.int IntTy.i32 q.code) :=
    EvE.cast h7 (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : q.code < 2 ^ 32)])
  have hA : EvE Gen.prog s
      (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
        (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    apply EvE.bin hcast7 (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ q.code) by omega, hcode0]
  have hcast14 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 14)) (.int IntTy.u32 q.type.code) :=
    EvE.cast h14 (by simp [evalCast, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : q.type.code < 2 ^ 32)])
  have hB : EvE Gen.prog s
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))) (boolVal false) := by
    have hcast14' : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))
        (.int IntTy.u32 14) :=
      EvE.cast (EvE.const _) (by simp [evalCast, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus])
    apply EvE.bin hcast14 hcast14'
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, boolVal,
      show ¬ (q.type.code > 14) by omega]
  unfold bNormal4Cond
  exact EvE.lor_false hA (truthy_boolVal false) hB (truthy_boolVal false)

/-- `bNormal4` skips on the success path: `moving_piece` is a real piece of
    the side to move, so the consistency call agrees and local 17 is 0. -/
theorem exec_bNormal4_skip {s : State} {q : Piece}
    (h5 : s.locals 5 = some (u32 q.color.idx))
    (h7 : s.locals 7 = some (u8 q.code))
    (h14 : s.locals 14 = some (u32 q.type.code)) :
    ExS Gen.prog s bNormal4 .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } := by
  rw [bNormal4_decomp]
  have hcond : EvE Gen.prog s
      (.lor
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.const (.int ⟨32, true⟩ 0)))
        (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))) (boolVal false) :=
    bNormal4Cond_false (EvE.var h7) (EvE.var h14)
  have hcall : ExS Gen.prog s (.call (some 16) 0 [(.var 5), (.var 14)]) .normal
      { s with locals := s.locals.upd 16 (u8 q.code) } :=
    callS (fn := Gen.shogi_piece) rfl pureS_piece (by simp [Gen.shogi_piece])
      (by simpa [Gen.fid_shogi_piece, Piece.code] using run_piece q.color q.type)
      (EvArgs.cons (EvE.var h5) (EvArgs.cons (EvE.var h14) EvArgs.nil))
  have h16 : ({ s with locals := s.locals.upd 16 (u8 q.code) } : State).locals 7 =
      some (u8 q.code) := by simp [Locals.upd, h7]
  have h16' : ({ s with locals := s.locals.upd 16 (u8 q.code) } : State).locals 16 =
      some (u8 q.code) := by simp [Locals.upd]
  have hcastL : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.cast ⟨32, true⟩ (.var 7)) (.int IntTy.i32 q.code) :=
    EvE.cast (EvE.var h16) (by
      have : q.code < 256 := piece_code_lt q
      simp [u8, evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : q.code < 2 ^ 32)])
  have hcastR : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.cast ⟨32, true⟩ (.var 16)) (.int IntTy.i32 q.code) :=
    EvE.cast (EvE.var h16') (by
      have : q.code < 256 := piece_code_lt q
      simp [u8, evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : q.code < 2 ^ 32)])
  have hne : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
        (.cast ⟨32, true⟩ (.var 16))) (boolVal false) := by
    apply EvE.bin hcastL hcastR
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
      show ¬ (2147483648 ≤ q.code) by have : q.code < 256 := piece_code_lt q; omega]
  have hval : EvE Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.lor (.const (.int ⟨32, true⟩ 0))
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.cast ⟨32, true⟩ (.var 16)))) (boolVal false) :=
    EvE.lor_false (EvE.const _) (truthy_boolVal false) hne (truthy_boolVal false)
  have hset : ExS Gen.prog { s with locals := s.locals.upd 16 (u8 q.code) }
      (.set 17 (.lor (.const (.int ⟨32, true⟩ 0))
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
          (.cast ⟨32, true⟩ (.var 16))))) .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } :=
    ExS.set hval
  have hA : ExS Gen.prog s
      (.ite
        (.lor
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
            (.const (.int ⟨32, true⟩ 0)))
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14)))))
        (.set 17 (.const (.int ⟨32, true⟩ 1)))
        (.seq (.call (some 16) 0 [(.var 5), (.var 14)]) (.set 17 (.lor
          (.const (.int ⟨32, true⟩ 0))
          (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
            (.cast ⟨32, true⟩ (.var 16))))))) .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } :=
    ExS.ite (bc := false) hcond (truthy_boolVal false) (ExS.seq hcall hset)
  have h17 : ({ s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } : State).locals 17 =
      some (i32 0) := by simp [Locals.upd]
  have hB : ExS Gen.prog { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) }
      (.ite (.var 17)
        (.ret (some (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 0))))))
        .skip) .normal
      { s with locals := (s.locals.upd 16 (u8 q.code)).upd 17 (i32 0) } := by
    apply ExS.ite (vc := i32 0) (bc := false) (EvE.var h17)
    · simp [truthy, i32, IntTy.i32, IntTy.wrap, IntTy.modulus]
    · exact ExS.skip
  exact ExS.seq hA hB

/-- `bNormal6` skips when the move does not promote. -/
theorem exec_bNormal6_skip {s : State}
    (hprom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 3))
      (.int IntTy.u8 0)) :
    ExS Gen.prog s bNormal6 .normal { s with locals := s.locals.upd 25 (i32 0) } := by
  have hcond : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 3))) (boolVal false) := by
    simpa [boolVal] using
      EvE.cast hprom (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hset : ExS Gen.prog s (.set 25 (.const (.int ⟨32, true⟩ 0))) .normal
      { s with locals := s.locals.upd 25 (i32 0) } := ExS.set (EvE.const _)
  have h25 : ({ s with locals := s.locals.upd 25 (i32 0) } : State).locals 25 =
      some (i32 0) := by simp [Locals.upd]
  rw [bNormal6_decomp]
  refine ExS.seq (s1 := { s with locals := s.locals.upd 25 (i32 0) }) ?_ ?_
  · exact ExS.ite (bc := false) hcond (truthy_boolVal false) hset
  · apply ExS.ite (vc := i32 0) (bc := false) (EvE.var h25)
    · simp [truthy, i32, IntTy.i32, IntTy.wrap, IntTy.modulus]
    · exact ExS.skip

/-- The shared `captured == 0` skip condition of `bNormal9/11/12`. -/
theorem bNormalCaptureCond_false {s : State} {e : Expr}
    (heq : e = (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 26))
      (.const (.int ⟨32, true⟩ 0))))
    (h26 : s.locals 26 = some (u8 0)) :
    EvE Gen.prog s e (boolVal false) := by
  subst heq
  have hcast : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 26)) (.int IntTy.i32 0) :=
    EvE.cast (EvE.var h26) (by simp [u8, evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  apply EvE.bin hcast (EvE.const _)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal]

/-- `bNormal9` skips when there is no capture. -/
theorem exec_bNormal9_skip {s : State}
    (h26 : s.locals 26 = some (u8 0)) :
    ExS Gen.prog s bNormal9 .normal s := by
  rw [bNormal9_decomp]
  apply ExS.ite (bc := false)
    (bNormalCaptureCond_false rfl h26) (truthy_boolVal false)
  exact ExS.skip

/-- `bNormal11` skips when there is no capture. -/
theorem exec_bNormal11_skip {s : State}
    (h26 : s.locals 26 = some (u8 0)) :
    ExS Gen.prog s bNormal11 .normal s := by
  rw [bNormal11_decomp]
  apply ExS.ite (bc := false)
    (bNormalCaptureCond_false rfl h26) (truthy_boolVal false)
  exact ExS.skip

/-- `bNormal12` skips when there is no capture. -/
theorem exec_bNormal12_skip {s : State}
    (h26 : s.locals 26 = some (u8 0)) :
    ExS Gen.prog s bNormal12 .normal s := by
  rw [bNormal12_decomp]
  apply ExS.ite (bc := false)
    (bNormalCaptureCond_false rfl h26) (truthy_boolVal false)
  exact ExS.skip

/-- `bNormal5` skips when the move carries no origin piece (`move.piece = 0`). -/
theorem exec_bNormal5_skip {s : State}
    (hpiece : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 2))
      (.int IntTy.u8 0)) :
    ExS Gen.prog s bNormal5 .normal s := by
  rw [bNormal5_decomp]
  have hcast : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2)))
      (.int IntTy.i32 0) :=
    EvE.cast hpiece (by simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus])
  have hA : EvE Gen.prog s
      (.bin .ne (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2)))
        (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    apply EvE.bin hcast (EvE.const _)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal]
  apply ExS.ite (bc := false) (EvE.land_false hA (truthy_boolVal false))
    (truthy_boolVal false)
  exact ExS.skip

/-- `bNormal5` skips when the move's `piece` byte equals the moving piece
    (`local 7`): the second test `moving_piece != piece` is false. -/
theorem exec_bNormal5_skip_piece {s : State} {pc : Nat}
    (hpiece : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 2))
      (.int IntTy.u8 pc))
    (hpc : pc < 256) (h7 : s.locals 7 = some (.int IntTy.u8 pc)) :
    ExS Gen.prog s bNormal5 .normal s := by
  rw [bNormal5_decomp]
  unfold bNormal5Cond
  have hcastM : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2)))
      (.int IntTy.i32 pc) :=
    EvE.cast hpiece (by
      simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)])
  have hcast7 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 7)) (.int IntTy.i32 pc) :=
    EvE.cast (EvE.var h7) (by
      simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)])
  have hB : EvE Gen.prog s
      (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2))))
      (boolVal false) := by
    apply EvE.bin hcast7 hcastM
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal]
  by_cases hpc0 : pc = 0
  · subst hpc0
    exact exec_bNormal5_skip hpiece
  · have hA : EvE Gen.prog s
        (.bin .ne (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 1) 2)))
          (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
      apply EvE.bin hcastM (EvE.const _)
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, boolVal,
        show ¬ (pc = 0) from hpc0, show ¬ (2147483648 ≤ pc) by omega]
    exact ExS.ite (bc := false) (EvE.land_true hA (truthy_boolVal true) hB (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip

/-- `board[from]` byte read from the live position block. -/
theorem ev_board_byte_from {s : State} {p : Position} {w T : List UInt8} {posBlock i : Nat}
    (hw : w.length = 12) (hl0 : s.locals 0 = some (posPtr' posBlock))
    (he : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 i))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088) (hi : i < 81) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1))
      (u8 (pieceByte (p.pieceAt ⟨i, hi⟩)).toNat) := by
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr posBlock 0) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  have hpi : EvE Gen.prog s
      (.index (.field (.var 0) 0) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 1)
      (.ptr posBlock i) := by
    apply EvE.index (pb := .ptr posBlock 0) hp0 he
    simp [ptrAddN, IntTy.u8, hpos, hTlen, Nat.zero_add]
    omega
  apply EvE.load hpi
  have hoff : i < (encodeW p w).length := by rw [hlen]; omega
  have hr : readBytes s.mem posBlock i 1 = .ok [pieceByte (p.pieceAt ⟨i, hi⟩)] := by
    unfold readBytes
    rw [hpos]; simp only
    rw [if_pos (by rw [hTlen]; omega)]
    rw [show (encodeW p w ++ T).drop i = (encodeW p w).drop i ++ T by
      rw [List.drop_append_of_le_length (i := i) (by rw [hlen]; omega)]]
    rw [List.take_append_of_le_length (i := 1) (by rw [List.length_drop]; rw [hlen]; omega)]
    rw [List.drop_eq_getElem_cons hoff]
    simp only [List.take_succ_cons, List.take_zero]
    congr 1
    rw [show (encodeW p w)[i] = pieceByte (p.pieceAt ⟨i, hi⟩) by
      have h := encodeW_getD_board (w := w) p ⟨i, hi⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some] at h
      exact h]
  simp [load, Ty.size, IntTy.bytes, hr, decodeLE, Nat.add_zero, Nat.mul_zero]
  rfl

/-- The two-level Zobrist board-key pointer `&K.board[src][pc]`. -/
theorem ev_boardkey_ptr2 {s : State} {src pc : Nat} {B : Block}
    (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hf : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src))
    (hl7 : s.locals 7 = some (u8 pc))
    (hfrom : src < 81) (hpc : pc < 32) :
    EvE Gen.prog s
      (.index (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256)
        (.var 7) 8)
      (.ptr 8197 (src * 256 + pc * 8)) := by
  have hp0 : EvE Gen.prog s (.const (.ptr 8197 0)) (.ptr 8197 0) := EvE.const _
  have hp1 : EvE Gen.prog s
      (.index (.const (.ptr 8197 0)) (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256)
      (.ptr 8197 (src * 256)) := by
    apply EvE.index (pb := .ptr 8197 0) hp0 hf
    simp [ptrAddN, IntTy.u8, hB, Nat.zero_add]
    omega
  apply EvE.index (pb := .ptr 8197 (src * 256)) hp1 (EvE.var hl7)
  simp only [IntTy.u8, Bool.false_eq_true, ↓reduceIte, ptrAddN]
  rw [hB]
  simp only
  have hfit : src * 256 + pc * 8 ≤ B.length := by
    calc src * 256 + pc * 8 ≤ 80 * 256 + 31 * 8 :=
          Nat.add_le_add (Nat.mul_le_mul_right 256 (by omega))
            (Nat.mul_le_mul_right 8 (by omega))
      _ ≤ 81 * 256 := by decide
      _ ≤ B.length := hBl
  exact if_pos hfit

/-- The `bNormal10` hash update `next_hash ^^^= K.board[src][moving_piece]`. -/
theorem bNormal10Val_concrete {s : State} {src pc nh0 : Nat} {K : Keys} {B : Block}
    (hZ : ZobristIn s.mem K) (hB : s.mem 8197 = some B) (hBl : 81 * 256 ≤ B.length)
    (hfrom : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src))
    (hl7 : s.locals 7 = some (u8 pc))
    (hl8 : s.locals 8 = some (.int IntTy.u64 nh0))
    (hfi : src < 81) (hpc : pc < 32) (h8 : nh0 < 2 ^ 64) :
    EvE Gen.prog s bNormal10Val
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hfi⟩ ⟨pc, hpc⟩)) := by
  unfold bNormal10Val
  have hbl : K.board ⟨src, hfi⟩ ⟨pc, hpc⟩ < 2 ^ 64 := hZ.1 _ _
  have hload : EvE Gen.prog s
      (.load (.int ⟨64, false⟩)
        (.index (.index (.const (.ptr 8197 0))
          (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8))
      (.int IntTy.u64 (K.board ⟨src, hfi⟩ ⟨pc, hpc⟩)) :=
    EvE.load (ev_boardkey_ptr2 hB hBl hfrom hl7 hfi hpc)
      (hZ.loadBoard ⟨src, hfi⟩ ⟨pc, hpc⟩)
  have hcastKey : EvE Gen.prog s
      (.cast ⟨64, false⟩
        (.load (.int ⟨64, false⟩)
          (.index (.index (.const (.ptr 8197 0))
            (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8)))
      (.int IntTy.u64 (K.board ⟨src, hfi⟩ ⟨pc, hpc⟩)) :=
    EvE.cast hload (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hbl])
  have hcast8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 8)) (.int IntTy.u64 nh0) :=
    EvE.cast (EvE.var hl8) (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt h8])
  have hinner : EvE Gen.prog s
      (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8))
        (.cast ⟨64, false⟩
          (.load (.int ⟨64, false⟩)
            (.index (.index (.const (.ptr 8197 0))
              (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) 256) (.var 7) 8))))
      (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hfi⟩ ⟨pc, hpc⟩)) := by
    apply EvE.bin hcast8 hcastKey
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  exact EvE.cast hinner (by
    simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h8 hbl)])

/-- The `bNormal13` board-store pointer `&board[src]`. -/
theorem bNormal13Idx_concrete {s : State} {p : Position} {w T : List UInt8}
    {posBlock src : Nat}
    (hw : w.length = 12) (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hf : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 1) 0)) (u8 src))
    (hpos : s.mem posBlock = some (encodeW p w ++ T))
    (hTlen : (encodeW p w ++ T).length = 41088) (hfrom : src < 81) :
    EvE Gen.prog s bNormal13Idx (.ptr posBlock src) := by
  unfold bNormal13Idx
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr posBlock 0) :=
    EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hTlen])
  apply EvE.index (pb := .ptr posBlock 0) hp0 hf
  simp [ptrAddN, IntTy.u8, hpos, hTlen, Nat.zero_add]
  omega

/-- `bNormal13` stores `board[src] = 0` (the piece has moved away). -/
theorem bNormal13Val_concrete {s : State} :
    EvE Gen.prog s bNormal13Val (u8 0) := by
  unfold bNormal13Val
  exact EvE.cast (EvE.const _)
    (by simp [evalCast, u8, IntTy.u8, IntTy.toInt, IntTy.wrap, IntTy.modulus])

end Shogi.C.Proofs
