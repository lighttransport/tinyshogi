/-
  List-level facts for the tail of `reset_history`: the five tail writes
  preserve the 114-byte encoded prefix. Axiom-clean.
-/
import Shogi.C.Proofs.FullRel
import Shogi.C.Proofs.ResetScan
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

theorem take114_write_ge' {B bs : List UInt8} {o k : Nat} (hB : o + k ≤ B.length) (ho : 114 ≤ o) :
    (B.take o ++ bs ++ B.drop (o + k)).take 114 = B.take 114 := by
  have hoB : o ≤ B.length := by omega
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (l₁ := B.take o) (l₂ := bs ++ B.drop (o+k)) (i := 114)
    (by simp [List.length_take, hoB]; omega)]
  rw [List.take_take]
  simp [Nat.min_eq_left ho]

theorem take114_hash_write (p : Position) {w T : List UInt8} (hw : w.length = 12) (hash : Nat)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 hash) (hWlen : (encodeW p w ++ T).length = 41088) :
    ((encodeW p w ++ T).take 104 ++ encodeLE 8 hash ++ (encodeW p w ++ T).drop 112).take 114
      = encodeW p w := by
  have hdrop2 : ((encodeW p w ++ T).drop 112).take 2 = [kingByte p .black, kingByte p .white] := by
    simp [encodeW, encode_drop112]
    rw [List.drop_append]
    rw [show 112 - ((encode p).take 100).length = 12 by simp [Shogi.C.encode_length p]]
    rw [List.drop_append_of_le_length (i := 12) (by simp [hw])]
    rw [show List.drop 12 w = [] by rw [← hw]; exact List.drop_length]
    rw [List.drop_eq_nil_of_le (by simp [Shogi.C.encode_length p] : ((encode p).take 100).length ≤ 112)]
    simp
  simp only [List.append_assoc]
  rw [List.take_append (i := 114) (l₁ := (encodeW p w ++ T).take 104)
    (l₂ := encodeLE 8 hash ++ (encodeW p w ++ T).drop 112)]
  rw [show 114 - ((encodeW p w ++ T).take 104).length = 10 by simp [List.length_take, hWlen]]
  rw [List.take_append (i := 10) (l₁ := encodeLE 8 hash) (l₂ := (encodeW p w ++ T).drop 112)]
  rw [show 10 - (encodeLE 8 hash).length = 2 by simp [encodeLE]]
  rw [List.take_of_length_le (by simp [List.length_take, hWlen] : ((encodeW p w ++ T).take 104).length ≤ 114)]
  rw [List.take_of_length_le (by simp [encodeLE] : (encodeLE 8 hash).length ≤ 10)]
  rw [hdrop2]
  simp [encodeW, hwdef, encode_drop112, List.take_append, hw, encodeLE, Shogi.C.encode_length p]
  rw [List.take_of_length_le (by simp [Shogi.C.encode_length p] : ((encode p).take 100).length ≤ 104)]

theorem tailPrefix (p : Position) {w T : List UInt8} (hw : w.length = 12) (hash : Nat)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 hash)
    (hWlen : (encodeW p w ++ T).length = 41088) :
    (resetTailBlock (encodeW p w ++ T) hash).take 114 = encodeW p w := by
  let B0 := encodeW p w ++ T
  let B1 := B0.take 104 ++ encodeLE 8 hash ++ B0.drop (104 + 8)
  let B2 := B1.take 41080 ++ encodeLE 8 1 ++ B1.drop (41080 + 8)
  let B3 := B2.take 120 ++ encodeLE 8 hash ++ B2.drop (120 + 8)
  let B4 := B3.take 32888 ++ encodeLE 1 2 ++ B3.drop (32888 + 1)
  have hlenB0 : B0.length = 41088 := by simpa [B0] using hWlen
  have hfitB1 : 104 + (encodeLE 8 hash).length ≤ B0.length := by
    rw [hlenB0]; simp [encodeLE]
  have hlenB1 : B1.length = 41088 := by
    have ht := hlen2 (blk := B0) (o := 104) (bs := encodeLE 8 hash) hfitB1
    rw [show (encodeLE 8 hash).length = 8 by simp [encodeLE]] at ht
    simpa [B1, hlenB0] using ht
  have hfitB2 : 41080 + (encodeLE 8 1).length ≤ B1.length := by
    rw [hlenB1]; simp [encodeLE]
  have hlenB2 : B2.length = 41088 := by
    have ht := hlen2 (blk := B1) (o := 41080) (bs := encodeLE 8 1) hfitB2
    rw [show (encodeLE 8 1).length = 8 by simp [encodeLE]] at ht
    simpa [B2, hlenB1] using ht
  have hfitB3 : 120 + (encodeLE 8 hash).length ≤ B2.length := by
    rw [hlenB2]; simp [encodeLE]
  have hlenB3 : B3.length = 41088 := by
    have ht := hlen2 (blk := B2) (o := 120) (bs := encodeLE 8 hash) hfitB3
    rw [show (encodeLE 8 hash).length = 8 by simp [encodeLE]] at ht
    simpa [B3, hlenB2] using ht
  have hfitB4 : 32888 + (encodeLE 1 2).length ≤ B3.length := by
    rw [hlenB3]; simp [encodeLE]
  have hlenB4 : B4.length = 41088 := by
    have ht := hlen2 (blk := B3) (o := 32888) (bs := encodeLE 1 2) hfitB4
    rw [show (encodeLE 1 2).length = 1 by simp [encodeLE]] at ht
    simpa [B4, hlenB3] using ht
  have htailEq : resetTailBlock B0 hash = B4.take 36984 ++ encodeLE 1 0 ++ B4.drop (36984 + 1) := by
    rfl
  rw [show resetTailBlock (encodeW p w ++ T) hash = B4.take 36984 ++ encodeLE 1 0 ++ B4.drop (36984+1) by
    simpa [B0] using htailEq]
  rw [take114_write_ge' (B := B4) (o := 36984) (k := 1) (by rw [hlenB4]; omega) (by omega)]
  rw [take114_write_ge' (B := B3) (o := 32888) (k := 1)
    (by rw [hlenB3]; simp [encodeLE]) (by omega)]
  rw [take114_write_ge' (B := B2) (o := 120) (k := 8)
    (by rw [hlenB2]; simp [encodeLE]) (by omega)]
  rw [take114_write_ge' (B := B1) (o := 41080) (k := 8)
    (by rw [hlenB1]; simp [encodeLE]) (by omega)]
  rw [show B1.take 114 = encodeW p w by
    dsimp [B1, B0]
    -- use the hash-write lemma; import it from final40 scratch by copying below
    exact take114_hash_write p hw hash hwdef hWlen]
