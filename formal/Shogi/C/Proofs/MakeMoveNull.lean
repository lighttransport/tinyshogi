/-
  R5 fid 47: the successful `shogi_search_null_move` run, with the exact
  shape of the position block afterwards (only bytes 96..112 change).
-/
import Shogi.C.Proofs.MakeMoveTail
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

theorem search_null_move_block {s : State} {posBlock side hash key : Nat} {B : List UInt8}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hfitS : 100 ≤ B.length) (hfitH : 104 + 8 ≤ B.length)
    (hside0 : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hhash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 hash)) (hhashlt : hash < 2 ^ 64) (hnew : hash ^^^ key < 2 ^ 64)
    (hkey : load s.mem (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 key))
    (hkeylt : key < 2 ^ 64)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hglob : posBlock ≠ 8199) :
    ∃ sF, ExS Gen.prog s Gen.shogi_search_null_move.body .normal sF ∧
      sF.mem posBlock = some ((B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 104 ++
        encodeLE 8 (hash ^^^ key) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 112) ∧
      readBytes sF.mem posBlock 96 4 = .ok (encodeLE 4 (side ^^^ 1)) ∧
      readBytes sF.mem posBlock 104 8 = .ok (encodeLE 8 (hash ^^^ key)) := by
  have hcond : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalBin, MiniC.ptrEq, MiniC.isPtr, hl0, boolVal, posPtr']
  have hskip : ExS Gen.prog s (.ite (.bin .eq none (.var 0) (.const .null)) (.ret none) .skip)
      .normal s := by
    apply ExS.ite (bc := false) hcond (by simp [truthy, boolVal])
    exact ExS.skip
  let s1 := Classical.choose (makeMove_side_store hl0 hro hpos hfitS hside0 hside' hloadSide)
  have hs1 := Classical.choose_spec (makeMove_side_store hl0 hro hpos hfitS hside0 hside' hloadSide)
  have hstS : ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 0) 96)
      (.cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .normal s1 := hs1.1
  have hblockS : s1.mem posBlock = some (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100) := by
    exact hs1.2.1
  have hl0S : s1.locals 0 = s.locals 0 := by exact hs1.2.2.1
  have hroS : s1.ro = s.ro := by exact hs1.2.2.2.1
  have hframeS : ∀ x, x ≠ posBlock → s1.mem x = s.mem x := by exact hs1.2.2.2.2
  have hlenNew : (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).length = B.length := by
    have hbs4 : (encodeLE 4 (side ^^^ 1)).length = 4 := by simp [encodeLE]
    simp [List.length_append, hbs4]
    omega
  have hpH : EvE Gen.prog s1 (.field (.var 0) 104) (.ptr posBlock 104) := by
    exact EvE.field (EvE.var (hl0S.trans hl0)) (by
      have : 104 ≤ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).length := by
        rw [hlenNew]; omega
      simpa [ptrAddN, posPtr', hblockS] using this)
  have hloadEq : load s.mem (.int ⟨64, false⟩) (.ptr posBlock 104) =
      .ok (.int IntTy.u64 hash) := by
    obtain ⟨K0, hK0⟩ := hhash
    have hh := hK0 (K0 + 10) (by omega)
    have hh' := hh
    simp [evalExpr, hl0, posPtr', ptrAddN, Res.bind_eq, Res.bind_ok, hpos, hfitH] at hh'
    rw [if_pos (by omega : 104 ≤ B.length)] at hh'
    simpa [Res.bind_eq, Res.bind_ok] using hh'
  have hdrop104 := drop104_of_side_store B side hfitS
  have hread1 : readBytes s1.mem posBlock 104 8 = readBytes s.mem posBlock 104 8 := by
    simp only [readBytes, hblockS, hpos]
    rw [if_pos (by rw [hlenNew]; omega)]
    rw [if_pos hfitH]
    rw [hdrop104]
  have hloadHash1 : EvE Gen.prog s1 (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 hash) := by
    apply EvE.load hpH
    simp [load, Ty.size, IntTy.bytes, IntTy.u64]
    rw [hread1]
    exact hloadEq
  have hkey1 : load s1.mem (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 key) := by
    rw [load, readBytes, hframeS 8199 (Ne.symm hglob)]
    exact hkey
  let s2 := Classical.choose (makeMove_hash_xor_store (hl0S.trans hl0) (hroS.trans hro) hblockS
    (by rw [hlenNew]; exact hfitH) hloadHash1 hhashlt hkeylt hnew hkey1)
  have hs2 := Classical.choose_spec (makeMove_hash_xor_store (hl0S.trans hl0) (hroS.trans hro) hblockS
    (by rw [hlenNew]; exact hfitH) hloadHash1 hhashlt hkeylt hnew hkey1)
  have hstH : ExS Gen.prog s1 (.store (.int ⟨64, false⟩) (.field (.var 0) 104)
      (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))) .normal s2 := hs2.1
  have hblockH : s2.mem posBlock = some ((B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 104 ++
      encodeLE 8 (hash ^^^ key) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 112) := by
    exact hs2.2.1
  have hread96H : readBytes s2.mem posBlock 96 4 = readBytes s1.mem posBlock 96 4 := by
    exact hs2.2.2.1
  have hread104H : readBytes s2.mem posBlock 104 8 = .ok (encodeLE 8 (hash ^^^ key)) := by
    exact hs2.2.2.2.1
  refine ⟨s2, ?_, hblockH, ?_, ?_⟩
  · simpa [Gen.shogi_search_null_move, evalCast, u32, IntTy.u32, IntTy.u64] using
      (ExS.seq hskip (ExS.seq hstS hstH))
  · rw [hread96H]
    unfold readBytes
    rw [hblockS]
    simp only
    rw [if_pos (by rw [hlenNew]; omega)]
    exact congrArg Res.ok (read96_after_side B side hfitS)
  · exact hread104H

theorem le32_length (n : Nat) : (le32 n).length = 4 := by
  simp [le32]

theorem encode_take96 (q : Position) : (encode q).take 96 =
    List.map (fun s => pieceByte (q.pieceAt s)) (List.finRange 81) ++
      (List.map (fun i => (q.hand .black i).toUInt8) (List.finRange 7) ++
        List.map (fun i => (q.hand .white i).toUInt8) (List.finRange 7)) ++ [0] := by
  simp only [encode, Gen.off_side, Gen.off_king_square]
  simp only [List.take_append, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil, le32_length, List.length_replicate,
    List.take_of_length_le, List.take_length, List.take_succ_cons, List.take_zero,
    List.nil_append, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
    List.take_of_length_le (by simp)]
  simp

theorem encode_drop96_take4 (q : Position) : ((encode q).drop 96).take 4 = le32 q.side.idx := by
  simp only [encode, Gen.off_side, Gen.off_king_square]
  simp only [List.drop_append, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil, le32_length, List.length_replicate,
    List.drop_eq_nil_of_le, List.drop_length, List.nil_append, List.take_append,
    List.take_of_length_le, List.take_length, List.drop_succ_cons, List.drop_zero,
    Nat.sub_self, Nat.reduceAdd, Nat.reduceSub]
  simp [List.drop_eq_nil_of_le, List.take_of_length_le, le32_length]

theorem encode_drop100 (q : Position) : (encode q).drop 100 =
    List.replicate 12 0 ++ [kingByte q .black, kingByte q .white] := by
  simp only [encode, Gen.off_side, Gen.off_king_square]
  simp only [List.drop_append, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil, le32_length, List.length_replicate,
    List.drop_eq_nil_of_le, List.drop_length, List.nil_append, List.drop_succ_cons,
    List.drop_zero, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub]
  rfl

theorem encode_side (p : Position) (c : Color) :
    encode { p with side := c } = (encode p).take 96 ++ le32 c.idx ++ (encode p).drop 100 := by
  have h1 : (encode { p with side := c }).take 96 = (encode p).take 96 := by
    rw [encode_take96, encode_take96]
    rfl
  have h2 : ((encode { p with side := c }).drop 96).take 4 = le32 c.idx :=
    encode_drop96_take4 _
  have h3 : (encode { p with side := c }).drop 100 = (encode p).drop 100 := by
    rw [encode_drop100, encode_drop100]
    rfl
  calc encode { p with side := c }
      = (encode { p with side := c }).take 96 ++
          ((encode { p with side := c }).drop 96).take 4 ++
          (encode { p with side := c }).drop 100 := by
        rw [← List.take_append_drop 96 (encode { p with side := c })]
        conv => lhs; rw [← List.take_append_drop 4 ((encode { p with side := c }).drop 96)]
        rw [List.drop_drop]
        simp [List.append_assoc]
    _ = (encode p).take 96 ++ le32 c.idx ++ (encode p).drop 100 := by rw [h1, h2, h3]

theorem le32_eq_encodeLE (n : Nat) : le32 n = encodeLE 4 n := by
  simp only [le32, encodeLE, Nat.reduceAdd, Nat.zero_add]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

theorem side_opp_idx (c : Color) : c.opp.idx = c.idx ^^^ 1 := by
  cases c <;> decide

/-- Reading across the two stores of the null move: `A` is 96 and `X` 4 bytes
    long, and only the first 16 bytes of `A ++ (X ++ Y)` are touched. -/
theorem null_take_drop (A X Y Z : List UInt8) (hA : A.length = 96) (hX : X.length = 4)
    (hY : 12 ≤ Y.length) :
    List.take 104 (A ++ (X ++ Y)) ++ (Z ++ List.drop 112 (A ++ (X ++ Y)))
      = A ++ (X ++ (Y.take 4 ++ (Z ++ Y.drop 12))) := by
  have hL : List.take 104 (A ++ (X ++ Y)) = A ++ (X ++ Y.take 4) := by
    simp only [List.take_append, List.length_append, hA, hX, Nat.reduceSub, Nat.reduceAdd,
      Nat.reduceLeDiff, List.take_of_length_le]
  have hD : List.drop 112 (A ++ (X ++ Y)) = Y.drop 12 := by
    simp only [List.drop_append, List.length_append, hA, hX, Nat.reduceSub, Nat.reduceAdd,
      Nat.reduceLeDiff, List.drop_eq_nil_of_le]
    simp
  rw [hL, hD]
  simp [List.append_assoc]

/-- A hundred-byte prefix of `A ++ (X ++ D)` is `A ++ X`. -/
theorem null_prefix (A X D : List UInt8) (hA : A.length = 96) (hX : X.length = 4) :
    List.take 100 (A ++ (X ++ D)) = A ++ X := by
  simp only [List.take_append, List.length_append, hA, hX, Nat.reduceSub, Nat.reduceAdd,
    Nat.reduceLeDiff, List.take_of_length_le, List.take_zero]
  simp

theorem null_block_shape {K : Keys} {p : Position} {w T : List UInt8} {B : Block}
    (hB : B = encodeW p w ++ T) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p)) :
    (B.take 96 ++ encodeLE 4 (p.side.idx ^^^ 1) ++ B.drop 100).take 104 ++
        encodeLE 8 (Position.zobrist K p ^^^ K.side) ++
        (B.take 96 ++ encodeLE 4 (p.side.idx ^^^ 1) ++ B.drop 100).drop 112
      = encodeW { p with side := p.side.opp }
          (encodeLE 4 p.moveNumber ++
            encodeLE 8 (Position.zobrist K { p with side := p.side.opp })) ++ T := by
  subst hB
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hT1 : (encodeW p w ++ T).take 96 = (encode p).take 96 := by
    simp [encodeW, encode_length, List.take_append_of_le_length, List.take_take]
  have hT2 : (encodeW p w ++ T).drop 100 = w ++ ((encode p).drop 112 ++ T) := by
    simp [encodeW, encode_length, List.drop_append, List.drop_eq_nil_of_le]
  rw [Position.zobrist_side_flip]
  rw [hT1, hT2]
  rw [encodeW, encode_side p p.side.opp, side_opp_idx, le32_eq_encodeLE]
  simp only [List.append_assoc] at ⊢
  generalize hAeq : List.take 96 (encode p) = A at ⊢
  generalize hXeq : encodeLE 4 (p.side.idx ^^^ 1) = X at ⊢
  generalize hWeq : w = W at ⊢
  generalize hZeq : encodeLE 8 (Position.zobrist K p ^^^ K.side) = Z at ⊢
  have hA : A.length = 96 := by rw [← hAeq]; simp [encode_length]
  have hX : X.length = 4 := by rw [← hXeq]; simp [encodeLE]
  have hW : W.length = 12 := by rw [← hWeq]; exact hw
  have hW4 : W.take 4 = encodeLE 4 p.moveNumber := by
    rw [← hWeq, hwdef]; simp [encodeLE]
  generalize hYeq : W ++ (List.drop 112 (encode p) ++ T) = Y at ⊢
  have hY : 12 ≤ Y.length := by rw [← hYeq]; simp [hW]
  have hY4 : Y.take 4 = encodeLE 4 p.moveNumber := by
    rw [← hYeq, List.take_append_of_le_length (by simp [hW]), hW4]
  have hYd : Y.drop 12 = List.drop 112 (encode p) ++ T := by
    rw [← hYeq]
    simp [List.drop_append, hW]
  calc List.take 104 (A ++ (X ++ Y)) ++ (Z ++ List.drop 112 (A ++ (X ++ Y)))
      = A ++ (X ++ (Y.take 4 ++ (Z ++ Y.drop 12))) := null_take_drop A X Y Z hA hX hY
    _ = A ++ (X ++ (encodeLE 4 p.moveNumber ++ (Z ++ Y.drop 12))) := by rw [hY4]
    _ = A ++ (X ++ (encodeLE 4 p.moveNumber ++ (Z ++ (List.drop 112 (encode p) ++ T)))) := by
          rw [hYd]
    _ = List.take 100 (A ++ (X ++ List.drop 100 (encode p))) ++
          (encodeLE 4 p.moveNumber ++ (Z ++ (List.drop 112 (A ++ (X ++ List.drop 100 (encode p))) ++ T))) := by
          rw [null_prefix A X (List.drop 100 (encode p)) hA hX]
          rw [List.drop_append, List.drop_append]
          simp only [List.length_append, hA, hX, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff,
            List.drop_eq_nil_of_le, List.nil_append, List.drop_drop]
          rw [List.append_assoc]

/-- A successful read forces the block to be long enough. -/
theorem le_length_of_readBytes {M : Mem} {b o n : Nat} {B : Block} {bytes : List UInt8}
    (hb : M b = some B) (h : readBytes M b o n = .ok bytes) : o + n ≤ B.length := by
  simp only [readBytes, hb] at h
  by_cases hle : o + n ≤ B.length
  · exact hle
  · rw [if_neg hle] at h
    cases h

/-- Reassociate the block after the null move's two stores. -/
theorem null_block_reassoc {B X Z : Block} (hX : X.length = 4) (hB : 96 ≤ B.length) :
    (B.take 96 ++ X ++ B.drop 100).take 104 ++ Z ++ (B.take 96 ++ X ++ B.drop 100).drop 112
      = B.take 96 ++ (X ++ ((B.drop 100).take 4 ++ Z)) ++ B.drop 112 := by
  have hL : (B.take 96 ++ X ++ B.drop 100).take 104 =
      B.take 96 ++ (X ++ (B.drop 100).take 4) := by
    simp only [List.take_append, List.length_append, List.length_take, hX, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceLeDiff, List.take_of_length_le, Nat.min_eq_left hB]
    rw [List.append_assoc]
  have hD : (B.take 96 ++ X ++ B.drop 100).drop 112 = B.drop 112 := by
    simp only [List.drop_append, List.length_append, List.length_take, hX, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceLeDiff, List.drop_eq_nil_of_le, Nat.min_eq_left hB]
    rw [List.drop_drop]
    congr 1
  rw [hL, hD]
  simp [List.append_assoc]

/-- The 16 bytes written by the null move start at 96, so every drop from 112
    on is unchanged. -/
theorem drop_null_block {B X : Block} {o : Nat} (hX : X.length = 16) (hB : 96 ≤ B.length)
    (ho : 112 ≤ o) :
    (B.take 96 ++ X ++ B.drop 112).drop o = B.drop o := by
  have h1 : B.drop o = (B.drop 112).drop (o - 112) := by
    rw [List.drop_drop, show 112 + (o - 112) = o by omega]
  rw [h1, List.drop_append, List.drop_append]
  rw [List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
  rw [List.drop_eq_nil_of_le (by simp [hX]; omega)]
  rw [show (List.take 96 B ++ X).length = 112 by
    rw [List.length_append, List.length_take, hX, Nat.min_eq_left hB]]
  simp

/-- Reads past the null move's two stores see the same bytes. -/
theorem readBytes_null_block {M M' : Mem} {b o n : Nat} {B C X : Block}
    (hb : M b = some B) (hb' : M' b = some C) (hC : C = B.take 96 ++ X ++ B.drop 112)
    (hX : X.length = 16) (ho : 112 ≤ o) (hfit : o + n ≤ B.length) :
    readBytes M' b o n = readBytes M b o n := by
  subst hC
  have hlen : (B.take 96 ++ X ++ B.drop 112).length = B.length := by
    simp [hX]
    omega
  have h : o + n ≤ (B.take 96 ++ X ++ B.drop 112).length := by rw [hlen]; exact hfit
  simp only [readBytes, hb', hb, h, hfit, ite_true]
  rw [drop_null_block hX (by omega) ho]

/-- **`shogi_search_null_move` preserves `FullRel`**: it flips the side and
    the cached hash, which is exactly `Position.zobrist` of the side-flipped
    position; the history is untouched. -/
theorem search_null_move_fullRel (K : Keys) {s : State} {posBlock side hash key : Nat}
    {B : Block} {p : Position} {w T : List UInt8} {g : Game}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hB : B = encodeW p w ++ T) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hFull : FullRel s.mem posBlock K ⟨p, g.history⟩)
    (hsidev : side = p.side.idx) (hhashv : hash = Position.zobrist K p)
    (hside0 : side < 2 ^ 32) (hside' : side ^^^ 1 < 2 ^ 32)
    (hhash : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int IntTy.u64 hash))
    (hhashlt : hash < 2 ^ 64) (hnew : hash ^^^ key < 2 ^ 64)
    (hkey : load s.mem (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 key))
    (hkeylt : key < 2 ^ 64) (hkeyv : key = K.side)
    (hloadSide : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 side))
    (hglob : posBlock ≠ 8199) :
    ∃ sF, ExS Gen.prog s Gen.shogi_search_null_move.body .normal sF ∧
      FullRel sF.mem posBlock K ⟨{ p with side := p.side.opp }, g.history⟩ := by
  have hBl : 41088 ≤ B.length := by
    simpa [Gen.off_history_length] using le_length_of_readBytes hpos hFull.2.2.2.1
  obtain ⟨sF, hrun, hblock, _, _⟩ := search_null_move_block hl0 hro hpos
    (by omega) (by omega) hside0 hside' hhash hhashlt hnew hkey hkeylt hloadSide hglob
  have hB96 : 96 ≤ B.length := by omega
  have hX4 : (encodeLE 4 (side ^^^ 1)).length = 4 := by simp [encodeLE]
  have hX16 : (encodeLE 4 (side ^^^ 1) ++ ((B.drop 100).take 4 ++
      encodeLE 8 (hash ^^^ key))).length = 16 := by
    rw [List.length_append, List.length_append, hX4]
    simp only [List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega)]
    simp [encodeLE]
  have hC : (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).take 104 ++
      encodeLE 8 (hash ^^^ key) ++ (B.take 96 ++ encodeLE 4 (side ^^^ 1) ++ B.drop 100).drop 112
      = B.take 96 ++ (encodeLE 4 (side ^^^ 1) ++ ((B.drop 100).take 4 ++
        encodeLE 8 (hash ^^^ key))) ++ B.drop 112 :=
    null_block_reassoc hX4 hB96
  have hh : Position.zobrist K p < 2 ^ 64 := hFull.2.1
  refine ⟨sF, hrun, FullRel.of_parts hFull.1 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Position.zobrist_side_flip]
    exact Nat.xor_lt_two_pow hh (by rw [← hkeyv]; exact hkeylt)
  · have hs := null_block_shape (K := K) hB hw hwdef
    rw [← hsidev, ← hhashv, ← hkeyv] at hs
    exact ⟨T, by rw [hblock]; exact congrArg some hs⟩
  · rw [readBytes_null_block hpos hblock hC hX16 (by simp only [Gen.off_history_length]; omega)
      (le_length_of_readBytes hpos hFull.2.2.2.1)]
    exact hFull.2.2.2.1
  · intro j hj1 hj2
    rw [readBytes_null_block hpos hblock hC hX16 (by simp only [Gen.off_history]; omega)
      (le_length_of_readBytes hpos (hFull.2.2.2.2.1 j hj1 hj2))]
    exact hFull.2.2.2.2.1 j hj1 hj2
  · intro j hj1 hj2
    rw [readBytes_null_block hpos hblock hC hX16 (by simp only [Gen.off_history_mover]; omega)
      (le_length_of_readBytes hpos (hFull.2.2.2.2.2.1 j hj1 hj2))]
    exact hFull.2.2.2.2.2.1 j hj1 hj2
  · intro j hj1 hj2
    rw [readBytes_null_block hpos hblock hC hX16 (by simp only [Gen.off_history_check]; omega)
      (le_length_of_readBytes hpos (hFull.2.2.2.2.2.2 j hj1 hj2))]
    exact hFull.2.2.2.2.2.2 j hj1 hj2

theorem add_mod_mul (n m : Nat) (hm : 0 < m) :
    n % 256 + 256 * (n / 256 % m) = n % (256 * m) := by
  have h : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
  conv => rhs; rw [h]
  have h1 := Nat.mod_lt n (by omega : 0 < 256)
  have h2 := Nat.mod_lt (n / 256) hm
  have h3 : 256 * (n / 256 % m) + n % 256 < 256 * m := by omega
  rw [Nat.add_mod, Nat.mul_mod_mul_left]
  rw [Nat.mod_eq_of_lt (by omega : n % 256 < 256 * m)]
  rw [Nat.mod_eq_of_lt h3]
  omega

theorem decodeLE_encodeLE (k n : Nat) : decodeLE (encodeLE k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [encodeLE, decodeLE, Nat.mod_one]
  | succ k ih =>
    rw [encodeLE, decodeLE, ih]
    have hrn : (n % 256).toUInt8.toNat = n % 256 := by simp
    rw [hrn]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256]
    exact add_mod_mul n (256 ^ k) (Nat.pow_pos (by omega : 0 < 256))

theorem decodeLE_encodeLE_4 {x : Nat} (hx : x < 2 ^ 32) : decodeLE (encodeLE 4 x) = x := by
  rw [decodeLE_encodeLE]
  rw [show 256 ^ 4 = 2 ^ 32 by decide]
  exact Nat.mod_eq_of_lt hx

theorem decodeLE_encodeLE_8 {x : Nat} (hx : x < 2 ^ 64) : decodeLE (encodeLE 8 x) = x := by
  rw [decodeLE_encodeLE]
  rw [show 256 ^ 8 = 2 ^ 64 by decide]
  exact Nat.mod_eq_of_lt hx

theorem side_idx_lt (p : Position) : p.side.idx < 2 ^ 32 := by
  have h : p.side.idx < 2 := by cases p.side <;> decide
  omega

theorem side_idx_xor_lt (p : Position) : p.side.idx ^^^ 1 < 2 ^ 32 := by
  cases p.side <;> decide

/-- A field load at local 0 from a plain `load` fact. -/
theorem ev_load0_of_load_null {s : State} {posBlock off : Nat} {ty : Ty} {v : Val}
    {B : Block}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hoff : off ≤ B.length)
    (hload : load s.mem ty (.ptr posBlock off) = .ok v) :
    EvE Gen.prog s (.load ty (.field (.var 0) off)) v := by
  have hp : EvE Gen.prog s (.field (.var 0) off) (.ptr posBlock off) := by
    exact EvE.field (EvE.var hl0) (by
      simp [ptrAddN, hpos, posPtr', show off ≤ B.length from hoff])
  exact EvE.load hp hload

/-- The cached hash load at 104. -/
theorem ev_load_hash {s : State} {posBlock : Nat} {B : Block} {p : Position}
    {K : Keys} {g : Game}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 104 + 8 ≤ B.length)
    (hFull : FullRel s.mem posBlock K ⟨p, g.history⟩) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 104))
      (.int IntTy.u64 (Position.zobrist K p)) := by
  apply ev_load0_of_load_null hl0 hpos (by omega)
  have hh := FullRel.hash hFull
  simp only [Gen.off_hash] at hh
  simp only [load, hpos, show 104 + 8 ≤ B.length by omega, ite_true, Ty.size, IntTy.bytes,
    IntTy.u64]
  rw [hh]
  simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
  rw [decodeLE_encodeLE_8 hFull.2.1]

/-- The side bytes of a full position block. -/
theorem readBytes_side {M : Mem} {posBlock : Nat} {B : Block} {p : Position}
    {w T : List UInt8} (hpos : M posBlock = some B) (hB : B = encodeW p w ++ T)
    (hw : w.length = 12) :
    readBytes M posBlock 96 4 = .ok (encodeLE 4 p.side.idx) := by
  rw [hB] at hpos
  have hl : (encodeW p w).length = 114 := encodeW_length p hw
  have hlen : 96 + 4 ≤ (encodeW p w ++ T).length := by rw [List.length_append, hl]; omega
  simp only [readBytes, hpos, hlen, ite_true]
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp [hl])]
  rw [← le32_eq_encodeLE]
  have hEW : (encodeW p w).drop 96 = ((encode p).drop 96).take 4 ++ (w ++ (encode p).drop 112) := by
    simp only [encodeW]
    rw [List.drop_append_of_le_length (by
      simp only [List.length_append, List.length_take, encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length])]
    rw [List.drop_take]
    simp
  rw [hEW, List.take_append_of_le_length (by
    simp only [List.length_append, List.length_take, List.length_drop, encode_length]; omega)]
  exact congrArg Res.ok (encode_drop96_take4 p)

/-- The side load at 96. -/
theorem ev_load_side {s : State} {posBlock : Nat} {B : Block} {p : Position}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 96 + 4 ≤ B.length)
    (hs : readBytes s.mem posBlock 96 4 = .ok (encodeLE 4 p.side.idx)) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 96)) (u32 p.side.idx) := by
  apply ev_load0_of_load_null hl0 hpos (by omega)
  simp only [load, hpos, show 96 + 4 ≤ B.length by omega, ite_true, Ty.size, IntTy.bytes,
    IntTy.u32]
  rw [hs]
  simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
  rw [decodeLE_encodeLE_4 (by cases p.side <;> decide)]
  rfl

/-- The side key load at 8199. -/
theorem load_side_key {M : Mem} {K : Keys} (hZ : ZobristIn M K) :
    load M (.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int IntTy.u64 K.side) := by
  obtain ⟨Bz, hBz, hBzl⟩ := hZ.2.2.2.2.2.1
  have h8 : Bz.take 8 = encodeLE 8 K.side := by
    have h := hZ.2.2.2.2.2.2.2.2
    simp only [readBytes, hBz, show 0 + 8 ≤ Bz.length by omega, ite_true, Nat.sub_zero,
      List.drop_zero] at h
    exact Res.ok.inj h
  simp only [load, readBytes, hBz, show 0 + 64 / 8 ≤ Bz.length by omega, ite_true, Nat.sub_zero,
    List.drop_zero, Ty.size, IntTy.bytes, IntTy.u64]
  simp only [show (64 : Nat) / 8 = 8 by rfl]
  rw [h8]
  simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
  rw [decodeLE_encodeLE_8 hZ.2.2.1]

/-- **`shogi_search_null_move` preserves `FullRel`**, with every load
    discharged from the block and the key memory. -/
theorem search_null_move_fullRel' (K : Keys) {s : State} {posBlock : Nat} {B : Block}
    {p : Position} {w T : List UInt8} {g : Game}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some B) (hB : B = encodeW p w ++ T) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hFull : FullRel s.mem posBlock K ⟨p, g.history⟩) (hZ : ZobristIn s.mem K)
    (hglob : posBlock ≠ 8199) :
    ∃ sF, ExS Gen.prog s Gen.shogi_search_null_move.body .normal sF ∧
      FullRel sF.mem posBlock K ⟨{ p with side := p.side.opp }, g.history⟩ := by
  have hlenB : 114 ≤ B.length := by rw [hB, List.length_append, encodeW_length p hw]; omega
  have hhash := ev_load_hash (s := s) (posBlock := posBlock) (B := B) (p := p) (K := K)
    (g := g) hl0 hpos (by omega) hFull
  have hloadSide := ev_load_side (s := s) (posBlock := posBlock) (B := B) (p := p)
    hl0 hpos (by omega) (readBytes_side hpos hB hw)
  exact search_null_move_fullRel K hl0 hro hpos hB hw hwdef hFull rfl rfl
    (side_idx_lt p) (side_idx_xor_lt p) hhash hFull.2.1
    (Nat.xor_lt_two_pow hFull.2.1 hZ.2.2.1)
    (load_side_key hZ) hZ.2.2.1 rfl hloadSide hglob

theorem encodeW_side (p : Position) (w T : List UInt8) (c : Color) :
    (encodeW p w ++ T).take 96 ++ le32 c.idx ++ (encodeW p w ++ T).drop 100
      = encodeW { p with side := c } w ++ T := by
  have h1 : (encodeW p w ++ T).take 96 = (encode p).take 96 := by
    simp [encodeW, encode_length, List.take_append_of_le_length, List.take_take]
  have h2 : (encodeW p w ++ T).drop 100 = w ++ ((encode p).drop 112 ++ T) := by
    simp [encodeW, encode_length, List.drop_append, List.drop_eq_nil_of_le]
  rw [h1, h2]
  conv => rhs; rw [encodeW, encode_side]
  simp only [List.append_assoc, List.take_append, List.drop_append, List.length_append,
    List.length_take, encode_length, le32_length, Nat.reduceSub, Nat.reduceAdd, show min 96 114 = 96 by decide,
    Nat.reduceLeDiff, List.take_of_length_le, List.drop_eq_nil_of_le, List.nil_append,
    List.drop_drop, List.take_take, List.take_zero, Nat.sub_self, List.drop_zero,
    show min 100 96 = 96 by decide]

theorem encodeW_mn_hash (p : Position) (w T : List UInt8) (hw : w.length = 12) (mn hash : Nat) :
    (encodeW p w ++ T).take 100 ++ encodeLE 4 mn ++ encodeLE 8 hash ++ (encodeW p w ++ T).drop 112
      = encodeW p (encodeLE 4 mn ++ encodeLE 8 hash) ++ T := by
  have h1 : (encodeW p w ++ T).take 100 = (encode p).take 100 := by
    simp [encodeW, encode_length, List.take_append_of_le_length, List.take_take]
  have h2 : (encodeW p w ++ T).drop 112 = (encode p).drop 112 ++ T := by
    simp [encodeW, encode_length, hw, List.drop_append, List.drop_eq_nil_of_le]
  rw [h1, h2, encodeW]
  simp [List.append_assoc]

theorem write_above_block {B T bytes : Block} {o : Nat} (ho : B.length ≤ o) :
    (B ++ T).take o ++ bytes ++ (B ++ T).drop (o + bytes.length)
      = B ++ (T.take (o - B.length) ++ bytes ++ T.drop (o + bytes.length - B.length)) := by
  rw [List.take_append, List.take_of_length_le (by omega)]
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp only [List.nil_append, List.append_assoc]

theorem write_above_encodeW {M : Mem} {posBlock o : Nat} {bytes : Block} {q : Position}
    {wq Tq : List UInt8} (h : M posBlock = some (encodeW q wq ++ Tq)) (hwq : wq.length = 12)
    (ho : 114 ≤ o) :
    ∃ Tq', (M.write posBlock o bytes) posBlock = some (encodeW q wq ++ Tq') := by
  refine ⟨Tq.take (o - 114) ++ bytes ++ Tq.drop (o + bytes.length - 114), ?_⟩
  rw [write_some2 posBlock o bytes h]
  rw [write_above_block (B := encodeW q wq) (T := Tq) (bytes := bytes) (o := o)
    (by rw [encodeW_length q hwq]; exact ho)]
  simp [List.append_assoc, encodeW_length q hwq]

end Shogi.C.Proofs
