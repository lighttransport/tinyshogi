/-
  R4: the relation between a full `ShogiPosition` block and a spec `Game`.

  `ZobristIn` records that the three Zobrist global blocks hold the bytes of
  an abstract key array `K`; the key values are never assumed, so all proofs
  are parametric in `K`. `FullRel` states the live fields of a 41088-byte
  position block through `readBytes` facts, never as one huge list equality.
-/
import Shogi.C.Model
import Shogi.Zobrist
import Shogi.Game
import Shogi.C.Proofs.R2Reads

namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

/-- Turn a repetition key into a position (the move number is irrelevant). -/
def keyPos (k : Key) : Position := ⟨k.board, k.hands, k.side, 0⟩

/-- The three Zobrist globals hold the little-endian bytes of `K`. -/
def ZobristIn (M : Mem) (K : Keys) : Prop :=
  (∀ (s : Square) (pc : Fin 32),
    readBytes M 8197 (s.val * 256 + pc.val * 8) 8 = .ok (encodeLE 8 (K.board s pc))) ∧
  (∀ (c : Fin 2) (t : Fin 7) (n : Fin 19),
    readBytes M 8198 (c.val * 1064 + t.val * 152 + n.val * 8) 8 =
      .ok (encodeLE 8 (K.hand c t n))) ∧
  readBytes M 8199 0 8 = .ok (encodeLE 8 K.side)

/-- The mover byte for a history entry (`HISTORY_MOVER_NONE` = 2). -/
def moverByte : Option Color → Nat
  | none => 2
  | some .black => 0
  | some .white => 1

/-- A full 41088-byte block representing a spec game. -/
def FullRel (M : Mem) (b : Nat) (K : Keys) (g : Game) : Prop :=
  g.pos.moveNumber < 2 ^ 32 ∧
  Position.zobrist K g.pos < 2 ^ 64 ∧
  (∃ T, M b = some (encodeW g.pos
    (encodeLE 4 g.pos.moveNumber ++ encodeLE 8 (Position.zobrist K g.pos)) ++ T)) ∧
  readBytes M b Gen.off_history_length 8 =
    .ok (encodeLE 8 (min g.history.length maxHistory)) ∧
  (∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
    readBytes M b (Gen.off_history + 8 * j) 8 =
      .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key)))) ∧
  (∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
    readBytes M b (Gen.off_history_mover + j) 1 =
      .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover))) ∧
  (∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
    readBytes M b (Gen.off_history_check + j) 1 =
      .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0)))

/-- `FullRel` gives the 114-byte `IsPos` view of the live position. -/
theorem FullRel.isPos {M : Mem} {b : Nat} {K : Keys} {g : Game} (h : FullRel M b K g) :
    IsPos M b g.pos := by
  rcases h with ⟨_, _, ⟨T, hT⟩, _⟩
  exact ⟨encodeLE 4 g.pos.moveNumber ++ encodeLE 8 (Position.zobrist K g.pos), T, by
    simp [encodeLE], hT⟩

/-- The cached hash field agrees with the spec hash. -/
theorem FullRel.hash {M : Mem} {b : Nat} {K : Keys} {g : Game} (h : FullRel M b K g) :
    readBytes M b Gen.off_hash 8 = .ok (encodeLE 8 (Position.zobrist K g.pos)) := by
  rcases h with ⟨_, _, hpos, _⟩
  rcases hpos with ⟨T, hT⟩
  simp only [readBytes, hT]
  have h4 : (encodeLE 4 g.pos.moveNumber).length = 4 := by simp [encodeLE]
  have h8 : (encodeLE 8 (Position.zobrist K g.pos)).length = 8 := by simp [encodeLE]
  simp [encodeW, blockW, Gen.off_hash, Gen.off_move_number, Shogi.C.encode_length, h4, h8,
    List.drop_append]
  rw [if_pos (by omega)]
  have hd : List.drop 104 (List.take 100 (encode g.pos)) = [] := by simp [Shogi.C.encode_length]
  rw [hd]
  simp only [List.nil_append]
  have hle : 8 ≤ (encodeLE 8 (Position.zobrist K g.pos)).length := by omega
  rw [List.take_append_of_le_length (l₁ := encodeLE 8 (Position.zobrist K g.pos))
    (l₂ := List.drop 112 (encode g.pos) ++ T) (i := 8) hle]
  have htake : List.take 8 (encodeLE 8 (Position.zobrist K g.pos)) =
      encodeLE 8 (Position.zobrist K g.pos) := by
    simpa [h8] using (List.take_left (l₁ := encodeLE 8 (Position.zobrist K g.pos)) (l₂ := ([] : List UInt8)))
  rw [htake]

end Shogi.C.Proofs
