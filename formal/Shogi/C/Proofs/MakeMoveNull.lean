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

end Shogi.C.Proofs
