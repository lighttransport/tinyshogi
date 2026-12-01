import MiniC.Extend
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
import Shogi.C.Proofs.Probe4
import Shogi.C.Proofs.EntryPoints
import Shogi.C.Proofs.NoWrite

set_option maxRecDepth 1000000
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

/-- Turn a repetition key into a position (the move number is irrelevant). -/
def keyPos (k : Key) : Position := ⟨k.board, k.hands, k.side, 0⟩

/-- The three Zobrist globals hold the little-endian bytes of `K`. -/
def ZobristIn (M : Mem) (K : Keys) : Prop :=
  (∀ (s : Square) (pc : Fin 32), K.board s pc < 2 ^ 64) ∧
  (∀ (c : Fin 2) (t : Fin 7) (n : Fin 19), K.hand c t n < 2 ^ 64) ∧
  K.side < 2 ^ 64 ∧
  (∃ B, M 8197 = some B ∧ 81 * 256 ≤ B.length) ∧
  (∃ B, M 8198 = some B ∧ 2 * 1064 ≤ B.length) ∧
  (∃ B, M 8199 = some B ∧ 8 ≤ B.length) ∧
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


/-- A 64-bit load of a Zobrist board key from the global block. -/
theorem ZobristIn.loadBoard {M : Mem} {K : Keys} (hZ : ZobristIn M K)
    (s : Square) (pc : Fin 32) :
    load M (Ty.int ⟨64, false⟩) (.ptr 8197 (s.val * 256 + pc.val * 8)) =
      .ok (.int ⟨64, false⟩ (K.board s pc)) := by
  rcases hZ with ⟨hbnd, _, _, hlenB, _, _, hbytes, _, _⟩
  simp [load, Ty.size, IntTy.bytes, hbytes s pc, decode_encode8 _ (hbnd s pc)]

/-- A 64-bit load of a Zobrist hand key. -/
theorem ZobristIn.loadHand {M : Mem} {K : Keys} (hZ : ZobristIn M K)
    (c : Fin 2) (t : Fin 7) (n : Fin 19) :
    load M (Ty.int ⟨64, false⟩) (.ptr 8198 (c.val * 1064 + t.val * 152 + n.val * 8)) =
      .ok (.int ⟨64, false⟩ (K.hand c t n)) := by
  rcases hZ with ⟨_, hbnd, _, _, hlenH, _, _, hbytes, _⟩
  simp [load, Ty.size, IntTy.bytes, hbytes c t n, decode_encode8 _ (hbnd c t n)]

/-- A 64-bit load of the side key. -/
theorem ZobristIn.loadSide {M : Mem} {K : Keys} (hZ : ZobristIn M K) :
    load M (Ty.int ⟨64, false⟩) (.ptr 8199 0) = .ok (.int ⟨64, false⟩ K.side) := by
  rcases hZ with ⟨_, _, hbnd, _, _, hlenS, _, _, hbytes⟩
  simp [load, Ty.size, IntTy.bytes, hbytes, decode_encode8 _ hbnd]


/-- `ZobristIn` only depends on the three global blocks. -/
theorem ZobristIn.of_eq {M M' : Mem} {K : Keys} (hZ : ZobristIn M K)
    (heq : ∀ b, b = 8197 ∨ b = 8198 ∨ b = 8199 → M' b = M b) : ZobristIn M' K := by
  rcases hZ with ⟨hb, hh, hs, hlenB, hlenH, hlenS, hbr, hhr, hsr⟩
  refine ⟨hb, hh, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hlenB with ⟨B, hB, hBl⟩
    exact ⟨B, by rw [heq 8197 (Or.inl rfl)]; exact hB, hBl⟩
  · rcases hlenH with ⟨B, hB, hBl⟩
    exact ⟨B, by rw [heq 8198 (Or.inr (Or.inl rfl))]; exact hB, hBl⟩
  · rcases hlenS with ⟨B, hB, hBl⟩
    exact ⟨B, by rw [heq 8199 (Or.inr (Or.inr rfl))]; exact hB, hBl⟩
  · intro s pc
    rw [show readBytes M' 8197 (s.val * 256 + pc.val * 8) 8 =
        readBytes M 8197 (s.val * 256 + pc.val * 8) 8 by
      simp only [readBytes, heq 8197 (Or.inl rfl)]]
    exact hbr s pc
  · intro c t n
    rw [show readBytes M' 8198 (c.val * 1064 + t.val * 152 + n.val * 8) 8 =
        readBytes M 8198 (c.val * 1064 + t.val * 152 + n.val * 8) 8 by
      simp only [readBytes, heq 8198 (Or.inr (Or.inl rfl))]]
    exact hhr c t n
  · rw [show readBytes M' 8199 0 8 = readBytes M 8199 0 8 by
      simp only [readBytes, heq 8199 (Or.inr (Or.inr rfl))]]
    exact hsr

/-- Allocating or writing any block other than the Zobrist globals preserves `ZobristIn`. -/
theorem ZobristIn.upd_ne {M : Mem} {K : Keys} (hZ : ZobristIn M K) {b : Nat}
    (blk : Block) (hb : b ≠ 8197 ∧ b ≠ 8198 ∧ b ≠ 8199) : ZobristIn (M.upd b blk) K := by
  apply hZ.of_eq
  intro g hg
  rw [Mem.upd_ne]
  rcases hg with rfl | rfl | rfl
  · exact Ne.symm hb.1
  · exact Ne.symm hb.2.1
  · exact Ne.symm hb.2.2

theorem ZobristIn.upd0 {M : Mem} {K : Keys} (hZ : ZobristIn M K) (blk : Block) :
    ZobristIn (M.upd 0 blk) K := by
  apply hZ.upd_ne blk
  decide


/-- `FullRel` only depends on the position block. -/
theorem FullRel.of_eq {M M' : Mem} {b : Nat} {K : Keys} {g : Game}
    (h : FullRel M b K g) (heq : M' b = M b) : FullRel M' b K g := by
  rcases h with ⟨hmn, hh, hpos, hlen, hhist, hmover, hcheck⟩
  refine ⟨hmn, hh, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hpos with ⟨T, hT⟩
    exact ⟨T, by rw [heq]; exact hT⟩
  · rw [show readBytes M' b Gen.off_history_length 8 =
        readBytes M b Gen.off_history_length 8 by simp only [readBytes, heq]]
    exact hlen
  · intro j hj1 hj2
    rw [show readBytes M' b (Gen.off_history + 8 * j) 8 =
        readBytes M b (Gen.off_history + 8 * j) 8 by simp only [readBytes, heq]]
    exact hhist j hj1 hj2
  · intro j hj1 hj2
    rw [show readBytes M' b (Gen.off_history_mover + j) 1 =
        readBytes M b (Gen.off_history_mover + j) 1 by simp only [readBytes, heq]]
    exact hmover j hj1 hj2
  · intro j hj1 hj2
    rw [show readBytes M' b (Gen.off_history_check + j) 1 =
        readBytes M b (Gen.off_history_check + j) 1 by simp only [readBytes, heq]]
    exact hcheck j hj1 hj2

/-- Writing any other block preserves `FullRel`. -/
theorem FullRel.upd_ne {M : Mem} {b blk : Nat} {B : Block} {K : Keys} {g : Game}
    (h : FullRel M b K g) (hblk : blk ≠ b) : FullRel (M.upd blk B) b K g := by
  apply h.of_eq
  rw [Mem.upd_ne]
  exact Ne.symm hblk


/-- The spec game step uses `Position.play` on the live position. -/
theorem Game.play_pos {g : Game} {m : Move} {g' : Game}
    (h : Game.play g m = some g') : g'.pos = g.pos.play m := by
  simp [Game.play] at h
  rcases h with ⟨_, heq⟩
  cases heq
  rfl

/-- The history grows by exactly one entry until the cap is reached. -/
theorem Game.play_history {g : Game} {m : Move} {g' : Game}
    (h : Game.play g m = some g') :
    g'.history = if g.history.length < maxHistory then
      g.history ++ [⟨(g.pos.play m).key, some g.pos.side, (g.pos.play m).inCheck (g.pos.play m).side⟩]
    else g.history := by
  simp [Game.play] at h
  rcases h with ⟨_, heq⟩
  cases heq
  rfl


/-- A game step preserves the board/hand shape. -/
theorem Game.play_shaped {g : Game} {m : Move} {g' : Game}
    (h : Game.play g m = some g') (hs : g.pos.Shaped) : g'.pos.Shaped := by
  rw [Game.play_pos h]
  exact Position.play_shaped hs m

/-- A legal game step preserves material feasibility. -/
theorem Game.play_materialOk {g : Game} {m : Move} {g' : Game}
    (h : Game.play g m = some g') (hs : g.pos.Shaped)
    (hm : m ∈ g.pos.legalMoves) (hmat : g.pos.materialOk = true) :
    g'.pos.materialOk = true := by
  rw [Game.play_pos h]
  have hfc := Position.play_familyCount hs (Position.legalMoves_pseudo hm)
  have hall : (List.finRange 7).all (fun i => g.pos.familyCount i ≤ PieceType.handMax i) := by
    simpa [Position.materialOk] using hmat
  have hhall : ∀ i : Fin 7, (g.pos.play m).familyCount i ≤ PieceType.handMax i := by
    intro i
    rw [hfc i]
    have hi := List.all_eq_true.mp hall i (by simp)
    simpa using hi
  simpa [Position.materialOk] using hhall


/-- A legal game step updates the cached hash by the move's xor delta. -/
theorem Game.play_zobrist {g : Game} {m : Move} {g' : Game} (K : Keys)
    (hs : g.pos.Shaped) (hmat : g.pos.materialOk = true)
    (hm : m ∈ g.pos.legalMoves) (h : Game.play g m = some g') :
    Position.zobrist K g'.pos = Position.zobrist K g.pos ^^^ Position.zobristDelta K g.pos m := by
  rw [Game.play_pos h]
  exact Position.zobrist_play_pseudo K g.pos hs hmat m (Position.legalMoves_pseudo hm)


/-- The game history never exceeds the C history cap. -/
theorem Game.play_history_length_le {g : Game} {m : Move} {g' : Game}
    (h : Game.play g m = some g') (hlen : g.history.length ≤ maxHistory) :
    g'.history.length ≤ maxHistory := by
  rw [Game.play_history h]
  by_cases hcap : g.history.length < maxHistory
  · simp [hcap]
    omega
  · simp [hcap, hlen]


/-- Piece codes fit in the 32-entry Zobrist board table. -/
theorem pieceCode_lt32 (pc : Piece) : pc.code < 32 := by
  cases pc with
  | mk c t =>
    cases c <;> cases t <;> decide

/-- Nat-indexed form of the board key load, used by `position_hash`. -/
theorem ZobristIn.loadBoardNat {M : Mem} {K : Keys} (hZ : ZobristIn M K)
    (i k : Nat) (hi : i < 81) (hk : k < 32) :
    load M (Ty.int ⟨64, false⟩) (.ptr 8197 (i * 256 + k * 8)) =
      .ok (.int ⟨64, false⟩ (K.board ⟨i, hi⟩ ⟨k, hk⟩)) := by
  exact hZ.loadBoard ⟨i, hi⟩ ⟨k, hk⟩


/-- The board-byte read used by `position_hash`'s first loop. -/
theorem ev_board_byte {s : State} {posBlock i : Nat} {p : Position} {w : List UInt8}
    (hw : w.length = 12) (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl2 : s.locals 2 = some (.int IntTy.u64 i)) (hpos : s.mem posBlock = some (encodeW p w))
    (hi : i < 81) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 2) 1))
      (.int IntTy.u8 (pieceByte (p.pieceAt ⟨i, hi⟩)).toNat) := by
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hraw := ev_pos_u (s := s) (P := encodeW p w) hlen hl0 hpos
    (e := .var 2) (t := IntTy.u64) (x := i) (base := 0) (by decide)
    (EvE.var hl2) (by omega)
  have hget : (encodeW p w).getD (0 + i) 0 = pieceByte (p.pieceAt ⟨i, hi⟩) := by
    simpa using encodeW_getD_board p (w := w) ⟨i, hi⟩
  rw [hget] at hraw
  simpa [IntTy.u8] using hraw


/-- The 64-bit board-key load used by `position_hash`'s first loop. -/
theorem ZobristIn.evBoardKey {M : Mem} {K : Keys} {s : State} (hZ : ZobristIn M K)
    (hmem : s.mem = M) {i k : Nat} (hi : i < 81) (hk : k < 32)
    (hl2 : s.locals 2 = some (.int IntTy.u64 i))
    (hl3 : s.locals 3 = some (.int IntTy.u8 k)) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩)
      (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8))
      (.int ⟨64, false⟩ (K.board ⟨i, hi⟩ ⟨k, hk⟩)) := by
  subst hmem
  have hload := hZ.loadBoardNat i k hi hk
  rcases hZ with ⟨_, _, _, hlenB, _, _, _, _, _⟩
  rcases hlenB with ⟨B, hB, hBl⟩
  have hp0 : EvE Gen.prog s (.const (.ptr 8197 0)) (.ptr 8197 0) := EvE.const _
  have hp1 : EvE Gen.prog s (.index (.const (.ptr 8197 0)) (.var 2) 256)
      (.ptr 8197 (i * 256)) := by
    exact EvE.index (pb := .ptr 8197 0) hp0 (EvE.var hl2) (by
      simp [ptrAddN, IntTy.u64, hB]
      omega)
  have hp2 : EvE Gen.prog s (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8)
      (.ptr 8197 (i * 256 + k * 8)) := by
    exact EvE.index (pb := .ptr 8197 (i * 256)) hp1 (EvE.var hl3) (by
      simp [ptrAddN, IntTy.u8, hB]
      omega)
  exact EvE.load hp2 hload

theorem position_hash_loop0_body_step {K : Keys} {p : Position} {w : List UInt8} {M : Mem} {s : State}
    {posBlock i acc : Nat} (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (.int IntTy.u64 acc))
    (hl2 : s.locals 2 = some (.int IntTy.u64 i))
    (hpos : s.mem posBlock = some (encodeW p w)) (hmem : s.mem = M)
    (hZ : ZobristIn M K) (hi : i < 81) (hacc : acc < 2 ^ 64) (hro : s.ro = false) :
    ∃ acc' s', ExS Gen.prog s
      (.seq (.set 3 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 2) 1)))
        (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3)) (.const (.int ⟨32, true⟩ 0)))
          (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 1))
            (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
              (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8)))))) .skip)) .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 acc') ∧
      acc' = (if p.pieceAt ⟨i, hi⟩ = none then acc else acc ^^^ Position.boardKey K p ⟨i, hi⟩) ∧
      s'.locals 2 = some (.int IntTy.u64 i) ∧ s'.mem = M ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 := by
  have hload := ev_board_byte (s := s) (posBlock := posBlock) (p := p) (w := w) hw hl0 hl2 hpos hi
  let k := (pieceByte (p.pieceAt ⟨i, hi⟩)).toNat
  have hk32 : k < 32 := by
    cases hsq : p.pieceAt ⟨i, hi⟩ with
    | none => simp [k, pieceByte, hsq]
    | some pc =>
      have hc256 : pc.code < 256 := by have := pieceCode_lt32 pc; omega
      simpa [k, hsq, pieceByte, Nat.mod_eq_of_lt hc256] using pieceCode_lt32 pc
  have set3 : ExS Gen.prog s (.set 3 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 2) 1))) .normal
      { s with locals := s.locals.upd 3 (.int IntTy.u8 k) } := by
    apply ExS.set
    simpa [k] using hload
  let s3 : State := { s with locals := s.locals.upd 3 (.int IntTy.u8 k) }
  have hl0s : s3.locals 0 = s.locals 0 := by simp [s3, Locals.upd]
  by_cases hk0 : k = 0
  · have hcond : EvE Gen.prog s3 (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3)) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
      apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, s3, k, hk0, Locals.upd,
        IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind, boolVal]
    have hpiece : p.pieceAt ⟨i, hi⟩ = none := by
      cases hsq : p.pieceAt ⟨i, hi⟩ with
      | none => rfl
      | some pc =>
        have hc0 : pc.code ≠ 0 := by
          cases pc with
          | mk c t => cases c <;> cases t <;> decide
        have hkneq : k ≠ 0 := by
          dsimp [k]
          rw [hsq, pieceByte]
          simp [Nat.mod_eq_of_lt (by have := pieceCode_lt32 pc; omega : pc.code < 256), hc0]
        exact False.elim (hkneq hk0)
    refine ⟨acc, s3, ExS.seq set3 (ExS.ite (bc := false) hcond rfl ExS.skip), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [s3, Locals.upd] using hl1
    · simp [hpiece]
    · simpa [s3, Locals.upd] using hl2
    · simp [s3, hmem]
    · simpa [s3] using hro
    · exact hl0s
  · have hl2s : s3.locals 2 = some (.int IntTy.u64 i) := by simpa [s3, Locals.upd] using hl2
    have hl3s : s3.locals 3 = some (.int IntTy.u8 k) := by simp [s3, Locals.upd]
    let key := K.board ⟨i, hi⟩ ⟨k, hk32⟩
    have hkey : EvE Gen.prog s3 (.load (.int ⟨64, false⟩)
        (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8))
        (.int ⟨64, false⟩ (key)) :=
      hZ.evBoardKey (s := s3) (by simp [s3, hmem]) hi hk32 hl2s hl3s
    have hkw : key < 2 ^ 64 := by
      rcases hZ with ⟨hb, _, _, _, _, _, _, _, _⟩
      exact hb ⟨i, hi⟩ ⟨k, hk32⟩
    let s4 : State := { s3 with locals := s3.locals.upd 1 (.int IntTy.u64 (acc ^^^ key)) }
    have hloadNat : load s3.mem (Ty.int ⟨64, false⟩) (.ptr 8197 (i * 256 + k * 8)) =
        .ok (.int ⟨64, false⟩ key) := by
      simpa [s3, hmem, key] using hZ.loadBoardNat i k hi hk32
    have hl1s : s3.locals 1 = some (.int IntTy.u64 acc) := by simpa [s3, Locals.upd] using hl1
    have hv1 : EvE Gen.prog s3 (.var 1) (.int ⟨64, false⟩ acc) := EvE.var hl1s
    have hc1 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.var 1)) (.int ⟨64, false⟩ acc) :=
      EvE.cast hv1 (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hacc])
    have hc2 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
        (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8)))
        (.int ⟨64, false⟩ key) :=
      EvE.cast hkey (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hkw])
    have hbin : EvE Gen.prog s3 (.bin .bxor (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 1))
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
          (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8))))
        (.int ⟨64, false⟩ (acc ^^^ key)) :=
      EvE.bin hc1 hc2 (by
        simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt, IntTy.modulus,
          Res.bind, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hkw, Nat.xor_lt_two_pow hacc hkw])
    have hxor : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 1))
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
          (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8)))))
        (.int ⟨64, false⟩ (acc ^^^ key)) :=
      EvE.cast hbin (by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hacc hkw)])
    have hset1 : ExS Gen.prog s3 (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 1))
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
          (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8)))))) .normal s4 :=
      ExS.set hxor
    have hcond : EvE Gen.prog s3 (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3)) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
      apply EvE_of_eval (n := 4)
      simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, s3, hk0, Locals.upd,
        IntTy.u8, IntTy.i32, IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind, boolVal,
        Nat.mod_eq_of_lt (by omega : k < 4294967296), show ¬ 2147483648 ≤ k by omega]
    have hpiece : p.pieceAt ⟨i, hi⟩ ≠ none := by
      intro hn
      have : k = 0 := by simp [k, hn, pieceByte]
      exact hk0 this
    have hkeyeq : K.board ⟨i, hi⟩ ⟨k, hk32⟩ = Position.boardKey K p ⟨i, hi⟩ := by
      cases hsq : p.pieceAt ⟨i, hi⟩ with
      | none => exact False.elim (hpiece hsq)
      | some pc =>
        have hc256 : pc.code < 256 := by have := pieceCode_lt32 pc; omega
        simp [Position.boardKey, hsq, k, pieceByte, Nat.mod_eq_of_lt hc256]
    refine ⟨acc ^^^ key, s4, ExS.seq set3 (ExS.ite (bc := true) hcond rfl hset1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s4, Locals.upd]
    · simp [hpiece, key, hkeyeq]
    · simpa [s4, s3, Locals.upd] using hl2
    · simp [s4, s3, hmem]
    · simpa [s4, s3] using hro
    · rw [show s4.locals 0 = s3.locals 0 by simp [s4, Locals.upd]]
      exact hl0s


/-- A board key is a 64-bit value. -/
theorem ZobristIn.boardKey_lt {M : Mem} {K : Keys} (hZ : ZobristIn M K)
    (p : Position) (sq : Square) : Position.boardKey K p sq < 2 ^ 64 := by
  rcases hZ with ⟨hb, _, _, _, _, _, _, _, _⟩
  unfold Position.boardKey
  cases hpc : p.pieceAt sq with
  | none => simp
  | some pc =>
    simpa [hpc] using hb sq ⟨pc.code, pieceCode_lt32 pc⟩




/-- The xor of board keys for the first `i` squares. -/
def PH0Acc (K : Keys) (p : Position) (i : Nat) : Nat :=
  XorList.xorList (((List.finRange 81).take i).map (Position.boardKey K p))

theorem PH0Acc_succ (K : Keys) (p : Position) (i : Nat) (hi : i < 81) :
    PH0Acc K p (i + 1) = PH0Acc K p i ^^^ Position.boardKey K p ⟨i, hi⟩ := by
  unfold PH0Acc
  rw [List.take_succ]
  simp [hi, XorList.xorList_append, XorList.xorList]

theorem PH0Acc_lt {M : Mem} {K : Keys} (hZ : ZobristIn M K) (p : Position)
    (i : Nat) (hi : i ≤ 81) : PH0Acc K p i < 2 ^ 64 := by
  induction i with
  | zero => simp [PH0Acc, XorList.xorList]
  | succ i ih =>
    have hi' : i < 81 := by omega
    rw [PH0Acc_succ K p i hi']
    exact Nat.xor_lt_two_pow (ih (by omega)) (hZ.boardKey_lt p ⟨i, hi'⟩)

theorem position_hash_loop0_runs {K : Keys} {p : Position} {w : List UInt8} {M : Mem}
    {s : State} {posBlock i acc : Nat} (hw : w.length = 12) (hZ : ZobristIn M K)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (.int IntTy.u64 acc))
    (hl2 : s.locals 2 = some (.int IntTy.u64 i))
    (hpos : s.mem posBlock = some (encodeW p w)) (hmem : s.mem = M)
    (hro : s.ro = false) (hi_le : i ≤ 81) (hacc : acc = PH0Acc K p i) :
    ∃ s', ExS Gen.prog s Gen.position_hash_loop0 .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 (PH0Acc K p 81)) ∧
      s'.mem = M ∧ s'.ro = false ∧ s'.locals 0 = s.locals 0 := by
  let P : Nat → Prop := fun d => ∀ (i acc : Nat) (s : State), i + d = 81 → i ≤ 81 →
    acc = PH0Acc K p i →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (.int IntTy.u64 acc) →
    s.locals 2 = some (.int IntTy.u64 i) → s.mem = M → s.ro = false →
    ∃ s', ExS Gen.prog s Gen.position_hash_loop0 .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 (PH0Acc K p 81)) ∧
      s'.mem = M ∧ s'.ro = false ∧ s'.locals 0 = s.locals 0
  have hP : ∀ d, P d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i acc s hi_eq hi_le' hacc' hl0' hl1' hl2' hmem' hro'
      by_cases hi81 : i = 81
      · subst i
        refine ⟨s, ?_, ?_, hmem', hro', rfl⟩
        · have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 2)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 81)))) (boolVal false) := by
            apply EvE_of_eval (n := 4)
            simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl2', IntTy.u64,
              IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind, boolVal,
              Nat.mod_eq_of_lt (by omega : (81 : Nat) < 2 ^ 64),
              show ¬ (81 < 81) by omega]
          exact ExS.loop_brk (ExS.ite (bc := false) hcond rfl ExS.brk)
        · simpa [hacc'] using hl1'
      · have hi_lt : i < 81 := by omega
        have hacclt : acc < 2 ^ 64 := by rw [hacc']; exact PH0Acc_lt hZ p i hi_le'
        have hpos' : s.mem posBlock = some (encodeW p w) := by rw [hmem', ← hmem]; exact hpos
        obtain ⟨acc', s3, ebody, hl1s, haccs, hl2s, hmems, hros, hl0same⟩ :=
          position_hash_loop0_body_step (K := K) (p := p) (w := w) (M := M) (s := s)
            (posBlock := posBlock) (i := i) (acc := acc)
            hw hl0' hl1' hl2' hpos' hmem' hZ hi_lt hacclt hro'
        have haccnext : acc' = PH0Acc K p (i + 1) := by
          rw [haccs, PH0Acc_succ K p i hi_lt]
          cases hsq : p.pieceAt ⟨i, hi_lt⟩ with
          | none => simp [hsq, XorList.xorList, Position.boardKey, hacc']
          | some pc => simp [hsq, XorList.xorList, hacc']
        have hl2s' : s3.locals 2 = some (.int IntTy.u64 i) := hl2s
        let s4 : State := { s3 with locals := s3.locals.upd 2 (.int IntTy.u64 (i+1)) }
        have hstep : ExS Gen.prog s3 (.set 2 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 2)) (.const (.int ⟨64, false⟩ 1))))) .normal s4 := by
          apply ExS.set
          apply EvE_of_eval (n := 5)
          simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, s4, Locals.upd,
            hl2s', IntTy.u64, IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 2)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 81)))) (boolVal true) := by
          apply EvE_of_eval (n := 4)
          simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl2', IntTy.u64,
            IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind, boolVal, hi_lt,
            Nat.mod_eq_of_lt (by omega : (81 : Nat) < 2 ^ 64)]
        unfold Gen.position_hash_loop0
        have hiter : ExS Gen.prog s
            (.ite (.bin .lt (some ⟨64, false⟩) (.var 2)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 81))))
              (.seq (.set 3 (.load (.int ⟨8, false⟩) (.index (.field (.var 0) 0) (.var 2) 1)))
                (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3)) (.const (.int ⟨32, true⟩ 0)))
                  (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 1))
                    (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
                      (.index (.index (.const (.ptr 8197 0)) (.var 2) 256) (.var 3) 8)))))) .skip)) .brk)
            .normal s3 := by
          exact ExS.ite (bc := true) hcond rfl ebody
        have hl0s' : s3.locals 0 = some (posPtr' posBlock) := by rw [hl0same]; exact hl0'
        obtain ⟨sf, erec, hfin, hmemfin, hrofin, hl0fin⟩ := ih (d - 1) (by omega) (i + 1) acc' s4 (by omega) (by omega)
          haccnext (by simpa [s4, Locals.upd] using hl0s')
          (by simpa [s4, Locals.upd] using hl1s) (by simp [s4, Locals.upd])
          (by simp [s4, hmems]) (by simpa [s4] using hros)
        exact ⟨sf, ExS.loop_next hiter (Or.inl rfl) hstep erec, hfin, hmemfin, hrofin,
          by rw [hl0fin, show s4.locals 0 = s3.locals 0 by simp [s4, Locals.upd], hl0same]⟩
  exact hP (81 - i) i acc s (by omega) hi_le hacc hl0 hl1 hl2 hmem hro


/-- The 64-bit hand-key load used by `position_hash`'s hand loops. -/
theorem ZobristIn.evHandKey {M : Mem} {K : Keys} {s : State} (hZ : ZobristIn M K)
    (hmem : s.mem = M) {c t k : Nat} (hc : c < 2) (ht : t < 7) (hk : k < 19)
    (hl4 : s.locals 4 = some (.int IntTy.u64 c))
    (hl5 : s.locals 5 = some (.int IntTy.u64 t))
    (hl6 : s.locals 6 = some (.int IntTy.u32 k)) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩)
      (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8))
      (.int ⟨64, false⟩ (K.hand ⟨c, hc⟩ ⟨t, ht⟩ ⟨k, hk⟩)) := by
  subst hmem
  have hload := hZ.loadHand ⟨c, hc⟩ ⟨t, ht⟩ ⟨k, hk⟩
  rcases hZ with ⟨_, _, _, _, hlenH, _, _, _, _⟩
  rcases hlenH with ⟨B, hB, hBl⟩
  have hp0 : EvE Gen.prog s (.const (.ptr 8198 0)) (.ptr 8198 0) := EvE.const _
  have hp1 : EvE Gen.prog s (.index (.const (.ptr 8198 0)) (.var 4) 1064)
      (.ptr 8198 (c * 1064)) := by
    exact EvE.index (pb := .ptr 8198 0) hp0 (EvE.var hl4) (by
      simp [ptrAddN, IntTy.u64, hB]
      omega)
  have hp2 : EvE Gen.prog s (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152)
      (.ptr 8198 (c * 1064 + t * 152)) := by
    exact EvE.index (pb := .ptr 8198 (c * 1064)) hp1 (EvE.var hl5) (by
      simp [ptrAddN, IntTy.u64, hB]
      omega)
  have hp3 : EvE Gen.prog s (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8)
      (.ptr 8198 (c * 1064 + t * 152 + k * 8)) := by
    exact EvE.index (pb := .ptr 8198 (c * 1064 + t * 152)) hp2 (EvE.var hl6) (by
      simp [ptrAddN, IntTy.u32, hB]
      omega)
  exact EvE.load hp3 hload

theorem ev_hand_byte {s : State} {posBlock c t : Nat} {p : Position} {w : List UInt8}
    (hw : w.length = 12) (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl4 : s.locals 4 = some (.int IntTy.u64 c))
    (hl5 : s.locals 5 = some (.int IntTy.u64 t))
    (hpos : s.mem posBlock = some (encodeW p w)) (hc : c < 2) (ht : t < 7) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 4) 7) (.var 5) 1))
      (.int IntTy.u8 ((p.hand (if c = 0 then Color.black else Color.white) ⟨t, ht⟩).toUInt8).toNat) := by
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hp0 : EvE Gen.prog s (.field (.var 0) 81) (.ptr posBlock 81) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hpos, hlen])
  have hp1 : EvE Gen.prog s (.index (.field (.var 0) 81) (.var 4) 7) (.ptr posBlock (81 + c * 7)) := by
    exact EvE.index (pb := .ptr posBlock 81) hp0 (EvE.var hl4) (by
      have hb : 81 + c * 7 ≤ (encodeW p w).length := by rw [hlen]; omega
      simp [ptrAddN, hpos, hb, show ¬ IntTy.u64.signed = true by decide])
  have hp2 : EvE Gen.prog s (.index (.index (.field (.var 0) 81) (.var 4) 7) (.var 5) 1)
      (.ptr posBlock (81 + 7 * c + t)) := by
    exact EvE.index (pb := .ptr posBlock (81 + c * 7)) hp1 (EvE.var hl5) (by
      have hb : 81 + c * 7 + t ≤ (encodeW p w).length := by rw [hlen]; omega
      simp [ptrAddN, hpos, hb, Nat.mul_comm, show ¬ IntTy.u64.signed = true by decide])
  apply EvE.load hp2
  simp [load, readBytes, hpos, hlen, Ty.size, IntTy.bytes]
  have hidx : (if c = 0 then Color.black else Color.white).idx = c := by
    cases c with
    | zero => rfl
    | succ c =>
      cases c with
      | zero => rfl
      | succ c => omega
  have hget : (encodeW p w).getD (81 + 7 * c + t) 0 =
      (p.hand (if c = 0 then Color.black else Color.white) ⟨t, ht⟩).toUInt8 := by
    simpa [hidx, Nat.mul_comm] using encodeW_getD_hand p (w := w)
      (if c = 0 then Color.black else Color.white) ⟨t, ht⟩
  rw [if_pos (by omega)]
  rw [show List.take 1 (List.drop (81 + 7 * c + t) (encodeW p w)) =
      [(encodeW p w).getD (81 + 7 * c + t) 0] by
    rw [List.take_one, List.head?_drop]
    have hidxlt : 81 + c * 7 + t < (encodeW p w).length := by rw [hlen]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxlt, Nat.mul_comm]]
  rw [hget]
  simp [decodeLE, IntTy.u8]

theorem position_hash_loop1_body_step {K : Keys} {p : Position} {w : List UInt8} {M : Mem} {s : State}
    {posBlock c t acc : Nat} (hw : w.length = 12)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (.int IntTy.u64 acc))
    (hl4 : s.locals 4 = some (.int IntTy.u64 c))
    (hl5 : s.locals 5 = some (.int IntTy.u64 t))
    (hpos : s.mem posBlock = some (encodeW p w)) (hmem : s.mem = M)
    (hZ : ZobristIn M K) (hc : c < 2) (ht : t < 7) (hacc : acc < 2 ^ 64)
    (hhand : p.hand (if c = 0 then Color.black else Color.white) ⟨t, ht⟩ ≤ 18)
    (hro : s.ro = false) :
    ∃ acc' s', ExS Gen.prog s
      (.seq (.set 6 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 0) 81) (.var 4) 7) (.var 5) 1))))
        (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.var 6) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 18))))
          (.set 6 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 18)))) .skip)
          (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 1))
            (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
              (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8))))))))
      .normal s' ∧ s'.locals 1 = some (.int IntTy.u64 acc') ∧
      acc' = acc ^^^ Position.keyForCount K (if c = 0 then Color.black else Color.white)
        ⟨t, ht⟩ (p.hand (if c = 0 then Color.black else Color.white) ⟨t, ht⟩) ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧ s'.locals 5 = s.locals 5 ∧
      s'.mem = M ∧ s'.ro = false ∧ s'.locals 0 = s.locals 0 := by
  let col := if c = 0 then Color.black else Color.white
  let n := p.hand col ⟨t, ht⟩
  have hnle : n ≤ 18 := by simpa [col, n] using hhand
  have hnlt : n < 256 := by omega
  have hraw := ev_hand_byte (s := s) (posBlock := posBlock) (p := p) (w := w) hw hl0 hl4 hl5 hpos hc ht
  have hbyte : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 4) 7) (.var 5) 1)) (.int IntTy.u8 n) := by
    simpa [col, n, Nat.mod_eq_of_lt hnlt] using hraw
  let s6 : State := { s with locals := s.locals.upd 6 (.int IntTy.u32 n) }
  have hset6 : ExS Gen.prog s (.set 6 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
      (.index (.index (.field (.var 0) 81) (.var 4) 7) (.var 5) 1)))) .normal s6 := by
    apply ExS.set
    apply EvE.cast hbyte
    simp [evalCast, IntTy.u8, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  have hl6s : s6.locals 6 = some (.int IntTy.u32 n) := by simp [s6, Locals.upd]
  have hl1s : s6.locals 1 = some (.int IntTy.u64 acc) := by simpa [s6, Locals.upd] using hl1
  have hl4s : s6.locals 4 = some (.int IntTy.u64 c) := by simpa [s6, Locals.upd] using hl4
  have hl5s : s6.locals 5 = some (.int IntTy.u64 t) := by simpa [s6, Locals.upd] using hl5
  have hcond : EvE Gen.prog s6 (.bin .gt (some ⟨32, false⟩) (.var 6) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 18)))) (boolVal false) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl6s, IntTy.u32,
      IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind, boolVal,
      Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt (by omega : (18 : Nat) < 2 ^ 32),
      show ¬ 18 < n by omega]
  let key := K.hand ⟨c, hc⟩ ⟨t, ht⟩ ⟨n, by omega⟩
  let s7 : State := { s6 with locals := s6.locals.upd 1 (.int IntTy.u64 (acc ^^^ key)) }
  have hkey : EvE Gen.prog s6 (.load (.int ⟨64, false⟩)
      (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8))
      (.int ⟨64, false⟩ key) := by
    simpa [key] using hZ.evHandKey (s := s6) (by simp [s6, hmem]) hc ht (by omega) hl4s hl5s hl6s
  have hkey64 : key < 2 ^ 64 := by
    rcases hZ with ⟨_, hb, _, _, _, _, _, _, _⟩
    exact hb ⟨c, hc⟩ ⟨t, ht⟩ ⟨n, by omega⟩
  have hv1 : EvE Gen.prog s6 (.var 1) (.int ⟨64, false⟩ acc) := EvE.var hl1s
  have hc1 : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.var 1)) (.int ⟨64, false⟩ acc) :=
    EvE.cast hv1 (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hacc])
  have hc2 : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
      (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8)))
      (.int ⟨64, false⟩ key) :=
    EvE.cast hkey (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hkey64])
  have hbin : EvE Gen.prog s6 (.bin .bxor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 1))
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8))))
      (.int ⟨64, false⟩ (acc ^^^ key)) :=
    EvE.bin hc1 hc2 (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt, IntTy.modulus,
        Res.bind, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hkey64, Nat.xor_lt_two_pow hacc hkey64])
  have hxor : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 1))
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8)))))
      (.int ⟨64, false⟩ (acc ^^^ key)) :=
    EvE.cast hbin (by simp [evalCast, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hacc hkey64)])
  have hset1 : ExS Gen.prog s6 (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 1))
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
        (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8)))))) .normal s7 :=
    ExS.set hxor
  have hcolidx : (if c = 0 then Color.black else Color.white).idx = c := by
    cases c with
    | zero => rfl
    | succ c =>
      cases c with
      | zero => rfl
      | succ c => omega
  have hkey_eq : key = Position.keyForCount K col ⟨t, ht⟩ (p.hand col ⟨t, ht⟩) := by
    unfold Position.keyForCount Position.countIndex
    simp [key, col, n, hnle, hcolidx,
      show ¬ 18 < p.hand (if c = 0 then Color.black else Color.white) ⟨t, ht⟩ by omega]
  refine ⟨acc ^^^ key, s7, ExS.seq hset6 (ExS.seq
    (ExS.ite (bc := false) hcond rfl ExS.skip) hset1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s7, Locals.upd]
  · simp [hkey_eq, col]
  · simp [s7, s6, Locals.upd]
  · simp [s7, s6, Locals.upd]
  · simp [s7, s6, Locals.upd]
  · simp [s7, s6, hmem]
  · simp [s7, s6, hro]
  · simp [s7, s6, Locals.upd]


/-- The xor of hand keys for one colour and the first `t` hand slots. -/
def PH1Acc (K : Keys) (p : Position) (c : Nat) (hc : c < 2) (t : Nat) : Nat :=
  let col := if c = 0 then Color.black else Color.white
  XorList.xorList (((List.finRange 7).take t).map fun i =>
    Position.keyForCount K col i (p.hand col i))

theorem PH1Acc_succ (K : Keys) (p : Position) (c : Nat) (hc : c < 2) (t : Nat)
    (ht : t < 7) :
    PH1Acc K p c hc (t + 1) =
      PH1Acc K p c hc t ^^^ Position.keyForCount K (if c = 0 then Color.black else Color.white)
        ⟨t, ht⟩ (p.hand (if c = 0 then Color.black else Color.white) ⟨t, ht⟩) := by
  unfold PH1Acc
  rw [List.take_succ]
  simp [ht, XorList.xorList_append, XorList.xorList]

/-- A hand key by count is a 64-bit value. -/
theorem ZobristIn.keyForCount_lt {M : Mem} {K : Keys} (hZ : ZobristIn M K)
    (c : Color) (i : Fin 7) (n : Nat) : Position.keyForCount K c i n < 2 ^ 64 := by
  rcases hZ with ⟨_, hb, _, _, _, _, _, _, _⟩
  exact hb ⟨c.idx, by cases c <;> decide⟩ i (Position.countIndex n)

theorem PH1Acc_lt {M : Mem} {K : Keys} (hZ : ZobristIn M K) (p : Position)
    (c : Nat) (hc : c < 2) (t : Nat) (ht : t ≤ 7) : PH1Acc K p c hc t < 2 ^ 64 := by
  induction t with
  | zero => simp [PH1Acc, XorList.xorList]
  | succ t ih =>
    have ht' : t < 7 := by omega
    rw [PH1Acc_succ K p c hc t ht']
    exact Nat.xor_lt_two_pow (ih (by omega)) (hZ.keyForCount_lt _ _ _)

theorem position_hash_loop1_runs {K : Keys} {p : Position} {w : List UInt8} {M : Mem}
    {s : State} {posBlock base c acc t : Nat} (hw : w.length = 12) (hZ : ZobristIn M K)
    (hmat : p.materialOk = true) (hc : c < 2)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (.int IntTy.u64 acc))
    (hl4 : s.locals 4 = some (.int IntTy.u64 c))
    (hl5 : s.locals 5 = some (.int IntTy.u64 t))
    (hpos : s.mem posBlock = some (encodeW p w)) (hmem : s.mem = M)
    (hro : s.ro = false) (ht_le : t ≤ 7)
    (hacc : acc = base ^^^ PH1Acc K p c hc t) (hbase : base < 2 ^ 64) :
    ∃ s', ExS Gen.prog s Gen.position_hash_loop1 .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 (base ^^^ PH1Acc K p c hc 7)) ∧
      s'.locals 4 = some (.int IntTy.u64 c) ∧ s'.mem = M ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 := by
  let P : Nat → Prop := fun d => ∀ (t acc : Nat) (s : State), t + d = 7 → t ≤ 7 →
    acc = base ^^^ PH1Acc K p c hc t →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (.int IntTy.u64 acc) →
    s.locals 4 = some (.int IntTy.u64 c) → s.locals 5 = some (.int IntTy.u64 t) →
    s.mem = M → s.ro = false →
    ∃ s', ExS Gen.prog s Gen.position_hash_loop1 .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 (base ^^^ PH1Acc K p c hc 7)) ∧
      s'.locals 4 = some (.int IntTy.u64 c) ∧ s'.mem = M ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0
  have hP : ∀ d, P d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro t acc s ht_eq ht_le' hacc' hl0' hl1' hl4' hl5' hmem' hro'
      by_cases ht7 : t = 7
      · subst t
        refine ⟨s, ?_, ?_, hl4', hmem', hro', rfl⟩
        have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 5)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7)))) (boolVal false) := by
          apply EvE_of_eval (n := 4)
          simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl5', IntTy.u64,
            IntTy.modulus, IntTy.toInt, IntTy.wrap, Res.bind, boolVal, show ¬ (7 : Nat) < 7 by omega,
            Nat.mod_eq_of_lt (by omega : (7 : Nat) < 2 ^ 64)]
        exact ExS.loop_brk (ExS.ite (bc := false) hcond rfl ExS.brk)
        · simpa [hacc'] using hl1'
      · have ht_lt : t < 7 := by omega
        let col := if c = 0 then Color.black else Color.white
        have hnle : p.hand col ⟨t, ht_lt⟩ ≤ 18 := by
          dsimp [col]
          exact Sfen.hand_le_18 hmat _ _
        have hacclt : acc < 2 ^ 64 := by
          rw [hacc']
          exact Nat.xor_lt_two_pow hbase (PH1Acc_lt hZ p c hc t ht_le')
        have hpos' : s.mem posBlock = some (encodeW p w) := by rw [hmem', ← hmem]; exact hpos
        obtain ⟨acc', s7, ebody, hl1s, hacckey, hl2s, hl4s, hl5s, hmems, hros, hl0same⟩ :=
          position_hash_loop1_body_step (K := K) (p := p) (w := w) (M := M) (s := s)
            (posBlock := posBlock) (c := c) (t := t) (acc := acc)
            hw hl0' hl1' hl4' hl5' hpos' hmem' hZ hc ht_lt hacclt hnle hro'
        have haccnext : acc' = base ^^^ PH1Acc K p c hc (t + 1) := by
          rw [hacckey, hacc', PH1Acc_succ K p c hc t ht_lt]
          ac_rfl
        let s8 : State := { s7 with locals := s7.locals.upd 5 (.int IntTy.u64 (t+1)) }
        have hstep : ExS Gen.prog s7 (.set 5 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 5)) (.const (.int ⟨64, false⟩ 1))))) .normal s8 := by
          apply ExS.set
          apply EvE_of_eval (n := 5)
          simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, s8, Locals.upd,
            hl5', hl5s, IntTy.u64, IntTy.modulus, IntTy.toInt, Res.bind,
            Nat.mod_eq_of_lt (by omega : t < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : t + 1 < 2 ^ 64)]
        have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 5)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7)))) (boolVal true) := by
          apply EvE_of_eval (n := 4)
          simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl5', IntTy.u64,
            IntTy.modulus, IntTy.toInt, IntTy.wrap, Res.bind, boolVal, ht_lt,
            Nat.mod_eq_of_lt (by omega : (7 : Nat) < 2 ^ 64)]
        unfold Gen.position_hash_loop1
        have hiter : ExS Gen.prog s
            (.ite (.bin .lt (some ⟨64, false⟩) (.var 5)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7))))
              (.seq (.set 6 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
                (.index (.index (.field (.var 0) 81) (.var 4) 7) (.var 5) 1))))
                (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.var 6)
                  (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 18))))
                  (.set 6 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 18)))) .skip)
                  (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
                    (.cast ⟨64, false⟩ (.var 1))
                    (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩)
                      (.index (.index (.index (.const (.ptr 8198 0)) (.var 4) 1064) (.var 5) 152) (.var 6) 8)))))))) .brk)
            .normal s7 := by
          exact ExS.ite (bc := true) hcond rfl ebody
        obtain ⟨sf, erec, hfin, hl4fin, hmemfin, hrofin, hl0fin⟩ := ih (d - 1) (by omega) (t + 1) acc' s8
          (by omega) (by omega) haccnext (by simpa [s8, Locals.upd] using (by rw [hl0same]; exact hl0'))
          (by simpa [s8, Locals.upd] using hl1s)
          (by rw [show s8.locals 4 = s7.locals 4 by simp [s8, Locals.upd], hl4s]; exact hl4')
          (by simp [s8, Locals.upd]) (by simp [s8, hmems]) (by simpa [s8] using hros)
        exact ⟨sf, ExS.loop_next hiter (Or.inl rfl) hstep erec, hfin, hl4fin,
          hmemfin, hrofin,
          by rw [hl0fin, show s8.locals 0 = s7.locals 0 by simp [s8, Locals.upd], hl0same]⟩
  exact hP (7 - t) t acc s (by omega) ht_le hacc hl0 hl1 hl4 hl5 hmem hro

/-- The hand contribution for the first `c` colours. -/
def PH2Acc (K : Keys) (p : Position) (c : Nat) : Nat :=
  XorList.xorList (((List.finRange 2).take c).map fun cFin =>
    PH1Acc K p cFin.val cFin.isLt 7)

theorem PH2Acc_succ (K : Keys) (p : Position) (c : Nat) (hc : c < 2) :
    PH2Acc K p (c + 1) = PH2Acc K p c ^^^ PH1Acc K p c hc 7 := by
  unfold PH2Acc
  rw [List.take_succ]
  simp [hc, XorList.xorList_append, XorList.xorList]

theorem PH2Acc_lt {M : Mem} {K : Keys} (hZ : ZobristIn M K) (p : Position)
    (c : Nat) (hc : c ≤ 2) : PH2Acc K p c < 2 ^ 64 := by
  induction c with
  | zero => simp [PH2Acc, XorList.xorList]
  | succ c ih =>
    have hc' : c < 2 := by omega
    rw [PH2Acc_succ K p c hc']
    exact Nat.xor_lt_two_pow (ih (by omega)) (PH1Acc_lt hZ p c hc' 7 (by decide))

/-- The inner hand accumulator at `t = 7` is exactly the C hand-key xor. -/
theorem PH1Acc_seven (K : Keys) (p : Position) (c : Nat) (hc : c < 2) :
    PH1Acc K p c hc 7 =
      XorList.xorList ((List.finRange 7).map fun i => Position.handKey K p ⟨c, hc⟩ i) := by
  unfold PH1Acc
  rw [show (List.finRange 7).take 7 = List.finRange 7 by rfl]
  apply congrArg XorList.xorList
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map]
    have hcol : (if c = 0 then Color.black else Color.white) = Position.fin2Color ⟨c, hc⟩ := by
      unfold Position.fin2Color
      cases c with
      | zero => rfl
      | succ c =>
        cases c with
        | zero => rfl
        | succ c => omega
    have hidx : (Position.fin2Color ⟨c, hc⟩).idx = c := by
      unfold Position.fin2Color
      cases c with
      | zero => rfl
      | succ c =>
        cases c with
        | zero => rfl
        | succ c => omega
    simp [Position.keyForCount, Position.handKey, hcol, hidx, Position.countIndex]

/-- The full hand contribution equals the spec `zobristHand`. -/
theorem PH2Acc_two (K : Keys) (p : Position) :
    PH2Acc K p 2 = Position.zobristHand K p := by
  rw [show (2 : Nat) = 1 + 1 by rfl, PH2Acc_succ K p 1 (by decide),
    PH2Acc_succ K p 0 (by decide)]
  simp [PH2Acc, XorList.xorList, PH1Acc_seven K p 0 (by decide),
    PH1Acc_seven K p 1 (by decide), Position.zobristHand_eq_xor2, List.finRange]

theorem position_hash_loop2_runs {K : Keys} {p : Position} {w : List UInt8} {M : Mem}
    {s : State} {posBlock c acc : Nat} (hw : w.length = 12) (hZ : ZobristIn M K)
    (hmat : p.materialOk = true)
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hl1 : s.locals 1 = some (.int IntTy.u64 acc))
    (hl4 : s.locals 4 = some (.int IntTy.u64 c))
    (hpos : s.mem posBlock = some (encodeW p w)) (hmem : s.mem = M)
    (hro : s.ro = false) (hc_le : c ≤ 2)
    (hacc : acc = PH0Acc K p 81 ^^^ PH2Acc K p c) :
    ∃ s', ExS Gen.prog s Gen.position_hash_loop2 .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 (PH0Acc K p 81 ^^^ Position.zobristHand K p)) ∧
      s'.locals 4 = some (.int IntTy.u64 2) ∧ s'.mem = M ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 := by
  let P : Nat → Prop := fun d => ∀ (c acc : Nat) (s : State), c + d = 2 → c ≤ 2 →
    s.locals 0 = some (posPtr' posBlock) → s.locals 1 = some (.int IntTy.u64 acc) →
    s.locals 4 = some (.int IntTy.u64 c) → s.mem = M → s.ro = false →
    acc = PH0Acc K p 81 ^^^ PH2Acc K p c →
    ∃ s', ExS Gen.prog s Gen.position_hash_loop2 .normal s' ∧
      s'.locals 1 = some (.int IntTy.u64 (PH0Acc K p 81 ^^^ Position.zobristHand K p)) ∧
      s'.locals 4 = some (.int IntTy.u64 2) ∧ s'.mem = M ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0
  have hP : ∀ d, P d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro c acc s hc_eq hc_le' hl0' hl1' hl4' hmem' hro' hacc'
      by_cases hc2 : c = 2
      · subst c
        refine ⟨s, ?_, ?_, hl4', hmem', hro', rfl⟩
        · have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 4)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2)))) (boolVal false) := by
            apply EvE_of_eval (n := 4)
            simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl4', IntTy.u64,
              IntTy.modulus, IntTy.toInt, IntTy.wrap, Res.bind, boolVal, show ¬ (2 : Nat) < 2 by omega,
              Nat.mod_eq_of_lt (by omega : (2 : Nat) < 2 ^ 64)]
          exact ExS.loop_brk (ExS.ite (bc := false) hcond rfl ExS.brk)
        · have hh := hl1'
          rw [hacc', PH2Acc_two K p] at hh
          exact hh
      · have hc_lt : c < 2 := by omega
        have hpos' : s.mem posBlock = some (encodeW p w) := by rw [hmem', ← hmem]; exact hpos
        have hbase : PH0Acc K p 81 < 2 ^ 64 := PH0Acc_lt hZ p 81 (by decide)
        have hacclt : acc < 2 ^ 64 := by
          rw [hacc']
          exact Nat.xor_lt_two_pow hbase (PH2Acc_lt hZ p c hc_le')
        let s5 : State := { s with locals := s.locals.upd 5 (.int IntTy.u64 0) }
        have hset5 : ExS Gen.prog s (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s5 := by
          apply ExS.set
          apply EvE_of_eval (n := 3)
          simp [evalExpr, evalCast, IntTy.u64, IntTy.modulus, IntTy.toInt, IntTy.wrap, Res.bind, s5,
            Locals.upd, Nat.mod_eq_of_lt (by omega : (0 : Nat) < 2 ^ 64)]
        have hl4s : s5.locals 4 = some (.int IntTy.u64 c) := by simpa [s5, Locals.upd] using hl4'
        have hl0s : s5.locals 0 = some (posPtr' posBlock) := by simpa [s5, Locals.upd] using hl0'
        obtain ⟨s6, einner, hl1six, hl4six, hmems6, hros6, hl0six⟩ := position_hash_loop1_runs (K := K) (p := p) (w := w)
          (M := M) (s := s5) (posBlock := posBlock) (base := acc) (c := c) (t := 0)
          hw hZ hmat hc_lt hl0s hl1' hl4s (by simp [s5, Locals.upd]) hpos' hmem' hro' (by decide)
          (by simpa using (show acc = acc ^^^ PH1Acc K p c hc_lt 0 by simp [PH1Acc, XorList.xorList]))
          hacclt
        let s7 : State := { s6 with locals := s6.locals.upd 4 (.int IntTy.u64 (c+1)) }
        have hstep : ExS Gen.prog s6 (.set 4 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 4)) (.const (.int ⟨64, false⟩ 1))))) .normal s7 := by
          apply ExS.set
          apply EvE_of_eval (n := 5)
          simp [evalExpr, evalCast, evalBin, isPtr, evalBinInt, binInt, intOf, s7, Locals.upd,
            hl4six, IntTy.u64, IntTy.modulus, IntTy.toInt, Res.bind,
            Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 64)]
        have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 4)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2)))) (boolVal true) := by
          apply EvE_of_eval (n := 4)
          simp [evalExpr, evalCast, evalBin, evalBinInt, binInt, intOf, isPtr, hl4', IntTy.u64,
            IntTy.modulus, IntTy.toInt, IntTy.wrap, Res.bind, boolVal, hc_lt,
            Nat.mod_eq_of_lt (by omega : (2 : Nat) < 2 ^ 64)]
        have haccnext : acc ^^^ PH1Acc K p c hc_lt 7 = PH0Acc K p 81 ^^^ PH2Acc K p (c + 1) := by
          rw [PH2Acc_succ K p c hc_lt, hacc']
          ac_rfl
        unfold Gen.position_hash_loop2
        have hiter : ExS Gen.prog s
            (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))
              (.seq (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
                Gen.position_hash_loop1) .brk)
            .normal s6 := by
          exact ExS.ite (bc := true) hcond rfl (ExS.seq hset5 einner)
        have hl0s7 : s7.locals 0 = some (posPtr' posBlock) := by
          rw [show s7.locals 0 = s6.locals 0 by simp [s7, Locals.upd], hl0six]
          simpa [s5, Locals.upd] using hl0'
        obtain ⟨sf, erec, hfin, hl4fin, hmemfin, hrofin, hl0fin⟩ := ih (d - 1) (by omega) (c + 1)
          (acc ^^^ PH1Acc K p c hc_lt 7) s7 (by omega) (by omega)
          hl0s7
          (by simpa [s7, Locals.upd] using hl1six)
          (by simp [s7, Locals.upd])
          (by simpa [s7] using hmems6) (by simpa [s7] using hros6) haccnext
        exact ⟨sf, ExS.loop_next hiter (Or.inl rfl) hstep erec, hfin, hl4fin, hmemfin, hrofin,
          by rw [hl0fin, show s7.locals 0 = s6.locals 0 by simp [s7, Locals.upd], hl0six]
             simpa [s5, Locals.upd] using hl0'⟩
  exact hP (2 - c) c acc s (by omega) hc_le hl0 hl1 hl4 hmem hro hacc

/-- The board accumulator at 81 squares is the spec board hash contribution. -/
theorem PH0Acc_81 (K : Keys) (p : Position) : PH0Acc K p 81 = Position.zobristBoard K p := by
  unfold PH0Acc
  rw [show (List.finRange 81).take 81 = List.finRange 81 by rfl]
  rw [Position.zobristBoard_eq_xor]


/-- XOR of a list of 64-bit values stays 64-bit. -/
theorem XorList.xorList_lt_two_pow (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 64) :
    XorList.xorList l < 2 ^ 64 := by
  induction l with
  | nil => simp [XorList.xorList]
  | cons x xs ih =>
    simp [XorList.xorList]
    exact Nat.xor_lt_two_pow (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

/-- The spec hand hash is a 64-bit value. -/
theorem zobristHand_lt {M : Mem} {K : Keys} (hZ : ZobristIn M K) (p : Position) :
    Position.zobristHand K p < 2 ^ 64 := by
  rw [Position.zobristHand_eq_xor2]
  apply XorList.xorList_lt_two_pow
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨c, hc, rfl⟩
  apply XorList.xorList_lt_two_pow
  intro y hy
  simp only [List.mem_map] at hy
  rcases hy with ⟨i, hi, rfl⟩
  rcases hZ with ⟨_, hb, _, _, _, _, _, _, _⟩
  exact hb c i (Position.countIndex (p.hand (Position.fin2Color c) i))

theorem position_hash_refines (K : Keys) {M : Mem} (hZ : ZobristIn M K)
    (p : Position) (hs : p.Shaped) (hmat : p.materialOk = true)
    {posBlock : Nat} {w : List UInt8} (hw : w.length = 12)
    (hm : M posBlock = some (encodeW p w)) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.position_hash.params [posPtr' posBlock], M, false⟩
      Gen.position_hash.body (.ret (some (.int IntTy.u64 (Position.zobrist K p)))) s' ∧
      s'.mem = M := by
  let s0 : State := ⟨frameLocals Gen.position_hash.params [posPtr' posBlock], M, false⟩
  have hl0 : s0.locals 0 = some (posPtr' posBlock) := by simp [s0, frameLocals, Gen.position_hash]
  have hro : s0.ro = false := rfl
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int IntTy.u64 0) }
  have hset1 : ExS Gen.prog s0 (.set 1 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s1 := by
    apply ExS.set
    apply EvE_of_eval (n := 3)
    simp [s1, Locals.upd, evalExpr, evalCast, IntTy.u64, IntTy.modulus, IntTy.toInt, IntTy.wrap,
      Nat.mod_eq_of_lt (by omega : (0 : Nat) < 2 ^ 64)]
  let s2 : State := { s1 with locals := s1.locals.upd 2 (.int IntTy.u64 0) }
  have hset2 : ExS Gen.prog s1 (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s2 := by
    apply ExS.set
    apply EvE_of_eval (n := 3)
    simp [s2, Locals.upd, evalExpr, evalCast, IntTy.u64, IntTy.modulus, IntTy.toInt, IntTy.wrap,
      Nat.mod_eq_of_lt (by omega : (0 : Nat) < 2 ^ 64)]
  have hl0s2 : s2.locals 0 = some (posPtr' posBlock) := by simpa [s2, s1, Locals.upd] using hl0
  have hl1s2 : s2.locals 1 = some (.int IntTy.u64 0) := by simp [s2, s1, Locals.upd]
  have hl2s2 : s2.locals 2 = some (.int IntTy.u64 0) := by simp [s2, Locals.upd]
  have hpos2 : s2.mem posBlock = some (encodeW p w) := by simpa [s2, s1] using hm
  obtain ⟨s3, e0, hl1s3, hmems3, hros3, hl0s3⟩ := position_hash_loop0_runs (K := K) (p := p)
    (w := w) (M := M) (s := s2) (posBlock := posBlock) (i := 0) (acc := 0)
    hw hZ hl0s2 hl1s2 hl2s2 hpos2 rfl hro (by decide)
    (by simp [PH0Acc, XorList.xorList])
  let s4 : State := { s3 with locals := s3.locals.upd 4 (.int IntTy.u64 0) }
  have hset4 : ExS Gen.prog s3 (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    apply ExS.set
    apply EvE_of_eval (n := 3)
    simp [s4, Locals.upd, evalExpr, evalCast, IntTy.u64, IntTy.modulus, IntTy.toInt, IntTy.wrap,
      Nat.mod_eq_of_lt (by omega : (0 : Nat) < 2 ^ 64)]
  have hpos4 : s4.mem posBlock = some (encodeW p w) := by
    change s3.mem posBlock = some (encodeW p w)
    rw [hmems3]
    exact hm
  obtain ⟨s5, e2, hl1s5, hl4s5, hmems5, hros5, hl0s5⟩ := position_hash_loop2_runs (K := K) (p := p)
    (w := w) (M := M) (s := s4) (posBlock := posBlock) (c := 0)
    (acc := PH0Acc K p 81) hw hZ hmat hl0s3 (by simpa [s4, Locals.upd] using hl1s3)
    (by simp [s4, Locals.upd]) hpos4 (by simpa [s4] using hmems3)
    (by simpa [s4] using hros3) (by decide)
    (by simp [PH2Acc, XorList.xorList])
  have hl0s5' : s5.locals 0 = some (posPtr' posBlock) := by
    rw [hl0s5]
    have h4 : s4.locals 0 = s3.locals 0 := by simp [s4, Locals.upd]
    rw [h4, hl0s3]
    exact hl0s2
  -- final side branch
  have hlen : (encodeW p w).length = 114 := encodeW_length p hw
  have hside : EvE Gen.prog s5 (.load (.int ⟨32, false⟩) (.field (.var 0) 96))
      (.int IntTy.u32 p.side.idx) := by
    have hp : EvE Gen.prog s5 (.field (.var 0) 96) (.ptr posBlock 96) := by
      exact EvE.field (EvE.var hl0s5') (by
        simp [ptrAddN, posPtr', hmems5, hm, hlen])
    apply EvE.load hp
    rw [hmems5]
    simp [load, readBytes, Ty.size, IntTy.bytes, hlen, hm, encodeW_side_bytes, decode_le32, IntTy.u32, decode_le32 p.side.idx (by cases p.side <;> decide)]
  have hcond : EvE Gen.prog s5 (.bin .eq (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (boolVal (p.side == .white)) := by
    have hidxlt : p.side.idx < 2 ^ 32 := by cases p.side <;> decide
    have hc1 : EvE Gen.prog s5 (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
        (.int ⟨32, false⟩ p.side.idx) :=
      EvE.cast hside (by simp [evalCast, IntTy.u32, IntTy.modulus,
        Nat.mod_eq_of_lt hidxlt])
    have hc2 : EvE Gen.prog s5 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))
        (.int ⟨32, false⟩ 1) :=
      EvE.cast (EvE.const _) (by simp [evalCast, IntTy.u32, IntTy.modulus, IntTy.toInt,
        IntTy.wrap, Nat.mod_eq_of_lt (by decide : (1 : Nat) < 2 ^ 32)])
    exact EvE.bin hc1 hc2 (by
      cases p.side <;> simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32,
        IntTy.toInt, IntTy.wrap, Res.bind, boolVal, Color.idx])
  have hloadside : EvE Gen.prog s5 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0)))
      (.int ⟨64, false⟩ K.side) := EvE.load (EvE.const _) (by simpa [hmems5] using hZ.loadSide)
  cases hps : p.side with
  | black =>
      rw [hps] at hcond
      refine ⟨s5, ?_, hmems5⟩
      have hbefore : PH0Acc K p 81 ^^^ Position.zobristHand K p = Position.zobrist K p := by
        rw [PH0Acc_81 K p, Position.zobrist, hps]
        simp
      have hl1final : s5.locals 1 = some (.int IntTy.u64 (Position.zobrist K p)) := by
        rw [← hbefore]
        exact hl1s5
      have hcond' : EvE Gen.prog s5 (.bin .eq (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (boolVal false) := by
        have hbw : (Color.black == Color.white) = false := by decide
        simpa [hbw] using hcond
      have hite : ExS Gen.prog s5 (.ite (.bin .eq (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
          (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 1)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))) .skip)
          .normal s5 := ExS.ite (bc := false) hcond' rfl ExS.skip
      have hret : ExS Gen.prog s5 (.ret (some (.var 1)))
          (.ret (some (.int IntTy.u64 (Position.zobrist K p)))) s5 := ExS.ret (EvE.var hl1final)
      unfold Gen.position_hash
      exact ExS.seq hset1 (ExS.seq (ExS.seq hset2 e0)
        (ExS.seq (ExS.seq hset4 e2) (ExS.seq hite hret)))
  | white =>
      rw [hps] at hcond
      let s6 : State := s5
      let vfinal := PH0Acc K p 81 ^^^ Position.zobristHand K p ^^^ K.side
      let s7 : State := { s6 with locals := s6.locals.upd 1 (.int IntTy.u64 vfinal) }
      have hl1final : s7.locals 1 = some (.int IntTy.u64 vfinal) := by simp [s7, Locals.upd]
      have hbefore : vfinal = Position.zobrist K p := by
        dsimp [vfinal]
        rw [PH0Acc_81 K p, Position.zobrist, hps]
        simp [Nat.xor_assoc]
      have hv1 : EvE Gen.prog s6 (.var 1) (.int ⟨64, false⟩ (PH0Acc K p 81 ^^^ Position.zobristHand K p)) := by
        apply EvE.var
        change s5.locals 1 = some (.int IntTy.u64 (PH0Acc K p 81 ^^^ Position.zobristHand K p))
        exact hl1s5
      have hfinal64 : vfinal < 2 ^ 64 := by
        dsimp [vfinal]
        have hha : Position.zobristHand K p < 2 ^ 64 := by
          exact zobristHand_lt hZ p
        have hb1' : PH0Acc K p 81 ^^^ Position.zobristHand K p < 2 ^ 64 :=
          Nat.xor_lt_two_pow (PH0Acc_lt hZ p 81 (by decide)) hha
        have hks : K.side < 2 ^ 64 := by
          rcases hZ with ⟨_, _, hs, _, _, _, _, _, _⟩
          exact hs
        exact Nat.xor_lt_two_pow hb1' hks
      have hb1 : PH0Acc K p 81 ^^^ Position.zobristHand K p < 2 ^ 64 := by
        apply Nat.xor_lt_two_pow (PH0Acc_lt hZ p 81 (by decide))
        exact zobristHand_lt hZ p
      have hc1 : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.var 1))
          (.int ⟨64, false⟩ (PH0Acc K p 81 ^^^ Position.zobristHand K p)) :=
        EvE.cast hv1 (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hb1])
      have hkey64 : K.side < 2 ^ 64 := by
        rcases hZ with ⟨_, _, hh, _, _, _, _, _, _⟩
        exact hh
      have hloadside6 : EvE Gen.prog s6 (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0)))
          (.int ⟨64, false⟩ K.side) := by
        simpa [s6] using hloadside
      have hc2 : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))
          (.int ⟨64, false⟩ K.side) :=
        EvE.cast hloadside6 (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hkey64])
      have hbin : EvE Gen.prog s6 (.bin .bxor (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 1))
          (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0)))))
          (.int ⟨64, false⟩ vfinal) := by
        dsimp [vfinal]
        exact EvE.bin hc1 hc2 (by
          simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt, IntTy.modulus,
            Res.bind, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hkey64,
            Nat.xor_lt_two_pow hb1 hkey64])
      have hxor : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 1))
          (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))
          (.int ⟨64, false⟩ vfinal) :=
        EvE.cast hbin (by simp [evalCast, IntTy.u64, IntTy.modulus,
          Nat.mod_eq_of_lt hfinal64])
      have hsetside : ExS Gen.prog s6
          (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 1))
            (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))) .normal s7 :=
        ExS.set hxor
      refine ⟨s7, ?_, by simpa [s7, s6] using hmems5⟩
      have hcondT : EvE Gen.prog s6 (.bin .eq (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (boolVal true) := by
        simpa [s6, hps] using hcond
      have hite : ExS Gen.prog s6 (.ite (.bin .eq (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
          (.set 1 (.cast ⟨64, false⟩ (.bin .bxor (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 1)) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.const (.ptr 8199 0))))))) .skip)
          .normal s7 := ExS.ite (bc := true) hcondT rfl hsetside
      have hl1s7 : s7.locals 1 = some (.int IntTy.u64 (Position.zobrist K p)) := by
        rw [hl1final, hbefore]
      have hret : ExS Gen.prog s7 (.ret (some (.var 1)))
          (.ret (some (.int IntTy.u64 (Position.zobrist K p)))) s7 :=
        ExS.ret (EvE.var hl1s7)
      unfold Gen.position_hash
      exact ExS.seq hset1 (ExS.seq (ExS.seq hset2 e0)
        (ExS.seq (ExS.seq hset4 e2) (ExS.seq hite hret)))


/-- The Zobrist hash ignores the move number, so it agrees on a position key. -/
theorem zobrist_keyPos_key (K : Keys) (p : Position) :
    Position.zobrist K (keyPos p.key) = Position.zobrist K p := by
  have hb : Position.zobristBoard K
      ({ board := p.board, hands := p.hands, side := p.side, moveNumber := 0 } : Position) =
      Position.zobristBoard K p := rfl
  have hh : Position.zobristHand K
      ({ board := p.board, hands := p.hands, side := p.side, moveNumber := 0 } : Position) =
      Position.zobristHand K p := rfl
  cases p.side <;> simp [Position.zobrist, keyPos, Position.key, hb, hh]

/-- Build `FullRel` from its individual field facts. -/
theorem FullRel.of_parts {M : Mem} {b : Nat} {K : Keys} {g : Game}
    (hmn : g.pos.moveNumber < 2 ^ 32) (hh : Position.zobrist K g.pos < 2 ^ 64)
    (hpos : ∃ T, M b = some (encodeW g.pos
      (encodeLE 4 g.pos.moveNumber ++ encodeLE 8 (Position.zobrist K g.pos)) ++ T))
    (hlen : readBytes M b Gen.off_history_length 8 =
      .ok (encodeLE 8 (min g.history.length maxHistory)))
    (hhist : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes M b (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key))))
    (hmover : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes M b (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover)))
    (hcheck : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes M b (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0))) :
    FullRel M b K g := ⟨hmn, hh, hpos, hlen, hhist, hmover, hcheck⟩

/-- The initial history entry of `Game.init` occupies slot 0. -/
theorem FullRel.init_history {M : Mem} {b : Nat} {K : Keys} {p : Position}
    (h0 : readBytes M b Gen.off_history 8 = .ok (encodeLE 8 (Position.zobrist K (keyPos p.key))))
    (hmv : readBytes M b Gen.off_history_mover 1 = .ok (encodeLE 1 2))
    (hck : readBytes M b Gen.off_history_check 1 = .ok (encodeLE 1 0)) :
    (∀ j (hj1 : j < (Game.init p).history.length) (hj2 : j < maxHistory),
      readBytes M b (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos ((Game.init p).history.get ⟨j, hj1⟩).key)))) ∧
    (∀ j (hj1 : j < (Game.init p).history.length) (hj2 : j < maxHistory),
      readBytes M b (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte ((Game.init p).history.get ⟨j, hj1⟩).mover))) ∧
    (∀ j (hj1 : j < (Game.init p).history.length) (hj2 : j < maxHistory),
      readBytes M b (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if ((Game.init p).history.get ⟨j, hj1⟩).check then 1 else 0))) := by
  have hj0 : ∀ j, j < (Game.init p).history.length → j = 0 := by
    intro j hj
    simp [Game.init] at hj
    omega
  constructor
  · intro j hj1 hj2
    have hjeq := hj0 j hj1
    subst j
    simpa [Game.init] using h0
  constructor
  · intro j hj1 hj2
    have hjeq := hj0 j hj1
    subst j
    simpa [Game.init, moverByte] using hmv
  · intro j hj1 hj2
    have hjeq := hj0 j hj1
    subst j
    simpa [Game.init] using hck

theorem position_hash_refines_full (K : Keys) {M : Mem} (hZ : ZobristIn M K)
    (p : Position) (hs : p.Shaped) (hmat : p.materialOk = true)
    {posBlock : Nat} {w T : List UInt8} (hw : w.length = 12)
    (hm : M posBlock = some (encodeW p w ++ T))
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.position_hash.params [posPtr' posBlock], M, false⟩
      Gen.position_hash.body (.ret (some (.int IntTy.u64 (Position.zobrist K p)))) s' ∧
      s'.mem = M := by
  let m0 : Mem := M.upd posBlock (encodeW p w)
  have hm0 : m0 posBlock = some (encodeW p w) := by dsimp [m0]; rw [Mem.upd_eq]
  have hZ0 : ZobristIn m0 K := by
    apply hZ.of_eq
    intro b hb
    rcases hb with rfl | rfl | rfl
    · dsimp [m0]; rw [Mem.upd_ne (Ne.symm hglob.1)]
    · dsimp [m0]; rw [Mem.upd_ne (Ne.symm hglob.2.1)]
    · dsimp [m0]; rw [Mem.upd_ne (Ne.symm hglob.2.2)]
  obtain ⟨s0, e0, hmem0⟩ := position_hash_refines K hZ0 p hs hmat hw hm0
  have hExt : MiniC.MemExt m0 M := by
    intro b
    by_cases hb : b = posBlock
    · subst b
      right
      exact ⟨encodeW p w, T, hm0, hm⟩
    · cases hmb : M b with
      | none =>
        left
        constructor <;> dsimp [m0] <;> rw [Mem.upd_ne hb] <;> exact hmb
      | some B =>
        right
        refine ⟨B, [], ?_, ?_⟩
        · dsimp [m0]; rw [Mem.upd_ne hb]; exact hmb
        · simp [hmb]
  obtain ⟨s1, e1, hrel⟩ := MiniC.ExS_mem_ext hExt e0
  have hmem : s1.mem = M := (ExS_noWrite (by decide) e1).1
  exact ⟨s1, e1, hmem⟩

/-- A take of the whole list returns the list itself. -/
theorem List.take_eq_self_of_length {α : Type} {l : List α} {n : Nat} (h : l.length = n) :
    List.take n l = l := by
  rw [← h, List.take_length]

theorem history_writes_facts {M : Mem} {b : Nat} {B : List UInt8} (hb : M b = some B)
    (hB : B.length = 41088) (hash : Nat) :
    let m1 := M.write b Gen.off_hash (encodeLE 8 hash)
    let m2 := m1.write b Gen.off_history_length (encodeLE 8 1)
    let m3 := m2.write b Gen.off_history (encodeLE 8 hash)
    let m4 := m3.write b Gen.off_history_mover (encodeLE 1 2)
    let m5 := m4.write b Gen.off_history_check (encodeLE 1 0)
    readBytes m5 b Gen.off_hash 8 = .ok (encodeLE 8 hash) ∧
    readBytes m5 b Gen.off_history_length 8 = .ok (encodeLE 8 1) ∧
    readBytes m5 b Gen.off_history 8 = .ok (encodeLE 8 hash) ∧
    readBytes m5 b Gen.off_history_mover 1 = .ok (encodeLE 1 2) ∧
    readBytes m5 b Gen.off_history_check 1 = .ok (encodeLE 1 0) := by
  have h8 : (encodeLE 8 hash).length = 8 := by simp [encodeLE]
  have h8one : (encodeLE 8 1).length = 8 := by simp [encodeLE]
  have h1two : (encodeLE 1 2).length = 1 := by simp [encodeLE]
  have h1zero : (encodeLE 1 0).length = 1 := by simp [encodeLE]
  have hfitH : Gen.off_hash + 8 ≤ B.length := by simp [Gen.off_hash, hB]
  have hfitL : Gen.off_history_length + 8 ≤ B.length := by simp [Gen.off_history_length, hB]
  have hfitHi : Gen.off_history + 8 ≤ B.length := by simp [Gen.off_history, hB]
  have hfitM : Gen.off_history_mover + 1 ≤ B.length := by simp [Gen.off_history_mover, hB]
  have hfitC : Gen.off_history_check + 1 ≤ B.length := by simp [Gen.off_history_check, hB]
  let B1 := B.take Gen.off_hash ++ encodeLE 8 hash ++ B.drop (Gen.off_hash + 8)
  let m1 := M.write b Gen.off_hash (encodeLE 8 hash)
  have hm1 : m1 b = some B1 := by simpa [m1, B1, h8] using write_some2 b Gen.off_hash (encodeLE 8 hash) hb
  have hlen1 : B1.length = B.length := by dsimp [B1]; exact hlen2 hfitH
  have hfitL1 : Gen.off_history_length + 8 ≤ B1.length := by rw [hlen1]; exact hfitL
  let B2 := B1.take Gen.off_history_length ++ encodeLE 8 1 ++ B1.drop (Gen.off_history_length + 8)
  let m2 := m1.write b Gen.off_history_length (encodeLE 8 1)
  have hm2 : m2 b = some B2 := by simpa [m2, B2, h8one] using write_some2 b Gen.off_history_length (encodeLE 8 1) hm1
  have hlen2' : B2.length = B.length := by
    have ha : B2.length = B1.length := by dsimp [B2]; exact hlen2 hfitL1
    rw [ha, hlen1]
  have hfitHi2 : Gen.off_history + 8 ≤ B2.length := by rw [hlen2']; exact hfitHi
  let B3 := B2.take Gen.off_history ++ encodeLE 8 hash ++ B2.drop (Gen.off_history + 8)
  let m3 := m2.write b Gen.off_history (encodeLE 8 hash)
  have hm3 : m3 b = some B3 := by simpa [m3, B3, h8] using write_some2 b Gen.off_history (encodeLE 8 hash) hm2
  have hlen3 : B3.length = B.length := by
    have ha : B3.length = B2.length := by dsimp [B3]; exact hlen2 hfitHi2
    rw [ha, hlen2']
  have hfitM3 : Gen.off_history_mover + 1 ≤ B3.length := by rw [hlen3]; exact hfitM
  let B4 := B3.take Gen.off_history_mover ++ encodeLE 1 2 ++ B3.drop (Gen.off_history_mover + 1)
  let m4 := m3.write b Gen.off_history_mover (encodeLE 1 2)
  have hm4 : m4 b = some B4 := by simpa [m4, B4, h1two] using write_some2 b Gen.off_history_mover (encodeLE 1 2) hm3
  have hlen4 : B4.length = B.length := by
    have ha : B4.length = B3.length := by dsimp [B4]; exact hlen2 hfitM3
    rw [ha, hlen3]
  have hfitC4 : Gen.off_history_check + 1 ≤ B4.length := by rw [hlen4]; exact hfitC
  let B5 := B4.take Gen.off_history_check ++ encodeLE 1 0 ++ B4.drop (Gen.off_history_check + 1)
  let m5 := m4.write b Gen.off_history_check (encodeLE 1 0)
  have hm5 : m5 b = some B5 := by simpa [m5, B5, h1zero] using write_some2 b Gen.off_history_check (encodeLE 1 0) hm4
  have hC : readBytes m5 b Gen.off_history_check 1 = .ok (encodeLE 1 0) := by
    change readBytes (m4.write b Gen.off_history_check (encodeLE 1 0)) b Gen.off_history_check 1 = .ok (encodeLE 1 0)
    have hw := readBytes_write_window (o := Gen.off_history_check) (bs := encodeLE 1 0) hm4 (by simpa [h1zero] using hfitC4) (by constructor <;> exact Nat.le_refl _)
    rw [show Gen.off_history_check - Gen.off_history_check = 0 by simp, List.drop_zero] at hw
    rw [show 1 = (encodeLE 1 0).length by rw [h1zero], List.take_length] at hw
    exact hw
  have hM4 : readBytes m5 b Gen.off_history_mover 1 = readBytes m4 b Gen.off_history_mover 1 :=
    readBytes_write_disjoint hm4 hfitC4 (Or.inl (by simp [Gen.off_history_mover, Gen.off_history_check]))
  have hM : readBytes m5 b Gen.off_history_mover 1 = .ok (encodeLE 1 2) := by
    rw [hM4]
    change readBytes (m3.write b Gen.off_history_mover (encodeLE 1 2)) b Gen.off_history_mover 1 = .ok (encodeLE 1 2)
    have hw := readBytes_write_window (o := Gen.off_history_mover) (bs := encodeLE 1 2) hm3 (by simpa [h1two] using hfitM3) (by constructor <;> exact Nat.le_refl _)
    rw [show Gen.off_history_mover - Gen.off_history_mover = 0 by simp, List.drop_zero] at hw
    rw [show 1 = (encodeLE 1 2).length by rw [h1two], List.take_length] at hw
    exact hw
  have hHi4 : readBytes m5 b Gen.off_history 8 = readBytes m4 b Gen.off_history 8 :=
    readBytes_write_disjoint hm4 hfitC4 (Or.inl (by simp [Gen.off_history, Gen.off_history_check]))
  have hHi3 : readBytes m4 b Gen.off_history 8 = readBytes m3 b Gen.off_history 8 :=
    readBytes_write_disjoint hm3 hfitM3 (Or.inl (by simp [Gen.off_history, Gen.off_history_mover]))
  have hHi : readBytes m5 b Gen.off_history 8 = .ok (encodeLE 8 hash) := by
    rw [hHi4, hHi3]
    change readBytes (m2.write b Gen.off_history (encodeLE 8 hash)) b Gen.off_history 8 = .ok (encodeLE 8 hash)
    have hw := readBytes_write_window (o := Gen.off_history) (bs := encodeLE 8 hash) hm2 (by simpa [h8] using hfitHi2) (by constructor <;> exact Nat.le_refl _)
    rw [show Gen.off_history - Gen.off_history = 0 by simp, List.drop_zero] at hw
    rw [show 8 = (encodeLE 8 hash).length by rw [h8], List.take_length] at hw
    exact hw
  have hL4 : readBytes m5 b Gen.off_history_length 8 = readBytes m4 b Gen.off_history_length 8 :=
    readBytes_write_disjoint hm4 hfitC4 (Or.inr (by simp [Gen.off_history_length, Gen.off_history_check, h1zero]))
  have hL3 : readBytes m4 b Gen.off_history_length 8 = readBytes m3 b Gen.off_history_length 8 :=
    readBytes_write_disjoint hm3 hfitM3 (Or.inr (by simp [Gen.off_history_length, Gen.off_history_mover, h1two]))
  have hL2 : readBytes m3 b Gen.off_history_length 8 = readBytes m2 b Gen.off_history_length 8 :=
    readBytes_write_disjoint hm2 hfitHi2 (Or.inr (by simp [Gen.off_history_length, Gen.off_history, h8]))
  have hL : readBytes m5 b Gen.off_history_length 8 = .ok (encodeLE 8 1) := by
    rw [hL4, hL3, hL2]
    change readBytes (m1.write b Gen.off_history_length (encodeLE 8 1)) b Gen.off_history_length 8 = .ok (encodeLE 8 1)
    have hw := readBytes_write_window (o := Gen.off_history_length) (bs := encodeLE 8 1) hm1 (by simpa [h8one] using hfitL1) (by constructor <;> exact Nat.le_refl _)
    rw [show Gen.off_history_length - Gen.off_history_length = 0 by simp, List.drop_zero] at hw
    rw [show 8 = (encodeLE 8 1).length by rw [h8one], List.take_length] at hw
    exact hw
  have hH4 : readBytes m5 b Gen.off_hash 8 = readBytes m4 b Gen.off_hash 8 :=
    readBytes_write_disjoint hm4 hfitC4 (Or.inl (by simp [Gen.off_hash, Gen.off_history_check]))
  have hH3 : readBytes m4 b Gen.off_hash 8 = readBytes m3 b Gen.off_hash 8 :=
    readBytes_write_disjoint hm3 hfitM3 (Or.inl (by simp [Gen.off_hash, Gen.off_history_mover]))
  have hH2 : readBytes m3 b Gen.off_hash 8 = readBytes m2 b Gen.off_hash 8 :=
    readBytes_write_disjoint hm2 hfitHi2 (Or.inl (by simp [Gen.off_hash, Gen.off_history]))
  have hH1 : readBytes m2 b Gen.off_hash 8 = readBytes m1 b Gen.off_hash 8 :=
    readBytes_write_disjoint hm1 hfitL1 (Or.inl (by simp [Gen.off_hash, Gen.off_history_length, h8one]))
  have hH : readBytes m5 b Gen.off_hash 8 = .ok (encodeLE 8 hash) := by
    rw [hH4, hH3, hH2, hH1]
    change readBytes (M.write b Gen.off_hash (encodeLE 8 hash)) b Gen.off_hash 8 = .ok (encodeLE 8 hash)
    have hw := readBytes_write_window (o := Gen.off_hash) (bs := encodeLE 8 hash) hb (by simpa [h8] using hfitH) (by constructor <;> exact Nat.le_refl _)
    rw [show Gen.off_hash - Gen.off_hash = 0 by simp, List.drop_zero] at hw
    rw [show 8 = (encodeLE 8 hash).length by rw [h8], List.take_length] at hw
    exact hw
  exact ⟨hH, hL, hHi, hM, hC⟩
/-- The block produced by the five tail writes of `reset_history`. -/
def resetTailBlock (B : Block) (hash : Nat) : Block :=
  let B1 := B.take Gen.off_hash ++ encodeLE 8 hash ++ B.drop (Gen.off_hash + 8)
  let B2 := B1.take Gen.off_history_length ++ encodeLE 8 1 ++ B1.drop (Gen.off_history_length + 8)
  let B3 := B2.take Gen.off_history ++ encodeLE 8 hash ++ B2.drop (Gen.off_history + 8)
  let B4 := B3.take Gen.off_history_mover ++ encodeLE 1 2 ++ B3.drop (Gen.off_history_mover + 1)
  B4.take Gen.off_history_check ++ encodeLE 1 0 ++ B4.drop (Gen.off_history_check + 1)

theorem reset_history_tail_refines (K : Keys) {M : Mem} (hZ : ZobristIn M K)
    (p : Position) (hs : p.Shaped) (hmat : p.materialOk = true)
    {posBlock : Nat} {w T : List UInt8} (hw : w.length = 12)
    (hm : M posBlock = some (encodeW p w ++ T))
    (hWlen : (encodeW p w ++ T).length = 41088)
    (hglob : posBlock ≠ 8197 ∧ posBlock ≠ 8198 ∧ posBlock ≠ 8199)
    {s0 : State} (hsmem : s0.mem = M) (hsro : s0.ro = false)
    (hl0arg : s0.locals 0 = some (posPtr' posBlock)) :
    ∃ s', ExS Gen.prog s0
      (.seq (.seq (.call (some 6) 39 [(.var 0)])
        (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 6)))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 41080)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
            (.seq (.store (.int ⟨64, false⟩) (.index (.field (.var 0) 120) (.const (.int ⟨32, true⟩ 0)) 8)
              (.load (.int ⟨64, false⟩) (.field (.var 0) 104)))
              (.seq (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 32888) (.const (.int ⟨32, true⟩ 0)) 1)
                (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 2))))
                (.store (.int ⟨8, false⟩) (.index (.field (.var 0) 36984) (.const (.int ⟨32, true⟩ 0)) 1)
                  (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))))))) .normal s' ∧
      readBytes s'.mem posBlock Gen.off_hash 8 = .ok (encodeLE 8 (Position.zobrist K p)) ∧
      readBytes s'.mem posBlock Gen.off_history_length 8 = .ok (encodeLE 8 1) ∧
      readBytes s'.mem posBlock Gen.off_history 8 = .ok (encodeLE 8 (Position.zobrist K p)) ∧
      readBytes s'.mem posBlock Gen.off_history_mover 1 = .ok (encodeLE 1 2) ∧
      readBytes s'.mem posBlock Gen.off_history_check 1 = .ok (encodeLE 1 0) ∧
      s'.mem posBlock = some (resetTailBlock (encodeW p w ++ T) (Position.zobrist K p)) := by
  let hash := Position.zobrist K p
  have hboardlt : Position.zobristBoard K p < 2 ^ 64 := by
    rw [Position.zobristBoard_eq_xor]
    apply XorList.xorList_lt_two_pow
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hZ.boardKey_lt p i
  have hhashlt : hash < 2 ^ 64 := by
    dsimp [hash, Position.zobrist]
    cases p.side with
    | black => exact Nat.xor_lt_two_pow hboardlt (zobristHand_lt hZ p)
    | white =>
      have hbh := Nat.xor_lt_two_pow hboardlt (zobristHand_lt hZ p)
      have hs : K.side < 2 ^ 64 := by rcases hZ with ⟨_, _, hh, _, _, _, _, _, _⟩; exact hh
      exact Nat.xor_lt_two_pow hbh hs
  let B0 := encodeW p w ++ T
  have hlen8 : (encodeLE 8 hash).length = 8 := by simp [encodeLE]
  have hlenOne : (encodeLE 8 1).length = 8 := by simp [encodeLE]
  have hlen2b : (encodeLE 1 2).length = 1 := by simp [encodeLE]
  have hlen0b : (encodeLE 1 0).length = 1 := by simp [encodeLE]
  have hfitH : Gen.off_hash + 8 ≤ B0.length := by rw [hWlen]; simp [B0, Gen.off_hash]
  have hfitL : Gen.off_history_length + 8 ≤ B0.length := by rw [hWlen]; simp [B0, Gen.off_history_length]
  have hfitHi : Gen.off_history + 8 ≤ B0.length := by rw [hWlen]; simp [B0, Gen.off_history]
  have hfitM : Gen.off_history_mover + 1 ≤ B0.length := by rw [hWlen]; simp [B0, Gen.off_history_mover]
  have hfitC : Gen.off_history_check + 1 ≤ B0.length := by rw [hWlen]; simp [B0, Gen.off_history_check]
  let M1 := M.write posBlock Gen.off_hash (encodeLE 8 hash)
  let B1 := B0.take Gen.off_hash ++ encodeLE 8 hash ++ B0.drop (Gen.off_hash + 8)
  have hM1 : M1 posBlock = some B1 := by simpa [M1, B1, B0, hlen8] using write_some2 posBlock Gen.off_hash (encodeLE 8 hash) hm
  have hlenB1 : B1.length = B0.length := by dsimp [B1]; exact hlen2 hfitH
  let M2 := M1.write posBlock Gen.off_history_length (encodeLE 8 1)
  let B2 := B1.take Gen.off_history_length ++ encodeLE 8 1 ++ B1.drop (Gen.off_history_length + 8)
  have hM2 : M2 posBlock = some B2 := by simpa [M2, B2, hlenOne] using write_some2 posBlock Gen.off_history_length (encodeLE 8 1) hM1
  have hlenB2 : B2.length = B0.length := by
    have ha : B2.length = B1.length := by dsimp [B2]; exact hlen2 (by rw [hlenB1]; exact hfitL)
    rw [ha, hlenB1]
  let M3 := M2.write posBlock Gen.off_history (encodeLE 8 hash)
  let B3 := B2.take Gen.off_history ++ encodeLE 8 hash ++ B2.drop (Gen.off_history + 8)
  have hM3 : M3 posBlock = some B3 := by simpa [M3, B3, hlen8] using write_some2 posBlock Gen.off_history (encodeLE 8 hash) hM2
  have hlenB3 : B3.length = B0.length := by
    have ha : B3.length = B2.length := by dsimp [B3]; exact hlen2 (by rw [hlenB2]; exact hfitHi)
    rw [ha, hlenB2]
  let M4 := M3.write posBlock Gen.off_history_mover (encodeLE 1 2)
  let B4 := B3.take Gen.off_history_mover ++ encodeLE 1 2 ++ B3.drop (Gen.off_history_mover + 1)
  have hM4 : M4 posBlock = some B4 := by simpa [M4, B4, hlen2b] using write_some2 posBlock Gen.off_history_mover (encodeLE 1 2) hM3
  have hlenB4 : B4.length = B0.length := by
    have ha : B4.length = B3.length := by dsimp [B4]; exact hlen2 (by rw [hlenB3]; exact hfitM)
    rw [ha, hlenB3]
  let M5 := M4.write posBlock Gen.off_history_check (encodeLE 1 0)
  let B5 := B4.take Gen.off_history_check ++ encodeLE 1 0 ++ B4.drop (Gen.off_history_check + 1)
  have hM5 : M5 posBlock = some B5 := by simpa [M5, B5, hlen0b] using write_some2 posBlock Gen.off_history_check (encodeLE 1 0) hM4
  have hlenB5 : B5.length = B0.length := by
    have ha : B5.length = B4.length := by dsimp [B5]; exact hlen2 (by rw [hlenB4]; exact hfitC)
    rw [ha, hlenB4]
  have hl0 : s0.locals 0 = some (posPtr' posBlock) := hl0arg
  have hro0 : s0.ro = false := hsro
  obtain ⟨s1, e1, hmem1⟩ := position_hash_refines_full K hZ p hs hmat (w := w) hw hm hglob
  have hargs : EvArgs Gen.prog s0 [(.var 0)] [posPtr' posBlock] := EvArgs.cons (EvE.var hl0) EvArgs.nil
  let s2 : State := { s0 with mem := s1.mem, locals := s0.locals.upd 6 (.int IntTy.u64 hash) }
  have hmem2 : s2.mem = M := by simpa [s2] using hmem1
  have hro2 : s2.ro = false := by simpa [s2] using hro0
  have hl6 : s2.locals 6 = some (.int IntTy.u64 hash) := by simp [s2, Locals.upd]
  have e1' : ExS Gen.prog ⟨frameLocals Gen.position_hash.params [posPtr' posBlock], s0.mem, s0.ro⟩
      Gen.position_hash.body (Outcome.ret (some (.int IntTy.u64 hash))) s1 := by
    simpa [hash, ← hsmem, ← hsro] using e1
  have hcall : ExS Gen.prog s0 (.call (some 6) 39 [(.var 0)]) .normal s2 := by
    simpa [s2, hash] using ExS.call_dst (p := Gen.prog) (d := 6) (f := 39) hargs rfl rfl e1'
  have haddrH : EvE Gen.prog s2 (.field (.var 0) Gen.off_hash) (.ptr posBlock Gen.off_hash) := by
    exact EvE.field (EvE.var hl0) (by simp [ptrAddN, posPtr', hmem2, hm, hWlen, Gen.off_hash])
  let s3 : State := { s2 with mem := M1 }
  have estore1 : ExS Gen.prog s2 (.store (.int ⟨64, false⟩) (.field (.var 0) 104) (.var 6)) .normal s3 := by
    exact ExS.store haddrH (EvE.var hl6) hro2 (by
      rw [hmem2]
      simpa [M1, store, IntTy.u64, Ty.size, IntTy.bytes] using
        writeBytes_ok hm (by rw [hlen8, hWlen]; simp [Gen.off_hash])
    )
  have hvalOne : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.int ⟨64, false⟩ 1) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u64, IntTy.wrap, IntTy.toInt, IntTy.modulus, Res.bind]
  have haddrL : EvE Gen.prog s3 (.field (.var 0) Gen.off_history_length) (.ptr posBlock Gen.off_history_length) := by
    exact EvE.field (EvE.var (by simpa [s3, s2, Locals.upd] using hl0)) (by
      simp [ptrAddN, posPtr', s3, hM1, hlenB1, hWlen, B0, Gen.off_history_length])
  let s4 : State := { s3 with mem := M2 }
  have estore2 : ExS Gen.prog s3 (.store (.int ⟨64, false⟩) (.field (.var 0) 41080)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) .normal s4 := by
    exact ExS.store haddrL hvalOne (by simpa [s3] using hro2) (by
      simpa [M2, store, IntTy.u64, Ty.size, IntTy.bytes] using
        writeBytes_ok hM1 (by rw [hlenOne, hlenB1, hWlen]; simp [Gen.off_history_length])
    )
  have hread104M2 : readBytes M2 posBlock Gen.off_hash 8 = .ok (encodeLE 8 hash) := by
    rw [show readBytes M2 posBlock Gen.off_hash 8 = readBytes M1 posBlock Gen.off_hash 8 from
      readBytes_write_disjoint (b := posBlock) (o := Gen.off_history_length) (bs := encodeLE 8 1)
        hM1 (by rw [hlenOne, hlenB1, hWlen]; simp [Gen.off_history_length])
        (Or.inl (by simp [Gen.off_hash, Gen.off_history_length]))]
    have hw := readBytes_write_window (o := Gen.off_hash) (bs := encodeLE 8 hash) (o' := Gen.off_hash) (k := 8) hm
      (by rw [hlen8, hWlen]; simp [B0, Gen.off_hash])
      (by constructor <;> simp [Gen.off_hash, hlen8])
    simp [hlen8, Gen.off_hash] at hw
    rw [List.take_eq_self_of_length hlen8] at hw
    simpa [M1, Gen.off_hash] using hw
  have hread104' : readBytes M2 posBlock 104 8 = .ok (encodeLE 8 hash) := by
    simpa [Gen.off_hash] using hread104M2
  have hl0s3 : s3.locals 0 = some (posPtr' posBlock) := by simpa [s3, s2, Locals.upd] using hl0
  have hl0s4 : s4.locals 0 = some (posPtr' posBlock) := by simpa [s4, s3, s2, Locals.upd] using hl0
  have hpHi : EvE Gen.prog s4 (.field (.var 0) Gen.off_history) (.ptr posBlock Gen.off_history) := by
    exact EvE.field (EvE.var hl0s4) (by
      simp [ptrAddN, posPtr', s4, hM2, hlenB2, hWlen, B0, Gen.off_history])
  have haddrHi : EvE Gen.prog s4 (.index (.field (.var 0) 120) (.const (.int ⟨32, true⟩ 0)) 8)
      (.ptr posBlock Gen.off_history) := by
    exact EvE.index (pb := .ptr posBlock Gen.off_history) hpHi (EvE.const _) (by
      simp [ptrAdd, ptrAddN, s4, hM2, hlenB2, hWlen, B0, Gen.off_history, IntTy.i32, IntTy.toInt])
  have hvHi : EvE Gen.prog s4 (.load (.int ⟨64, false⟩) (.field (.var 0) 104)) (.int ⟨64, false⟩ hash) := by
    apply EvE_of_eval (n := 4)
    simp [evalExpr, load, Ty.size, IntTy.bytes, s4, hl0s3, hM2, hlenB2, hWlen, B0, hread104',
      posPtr', ptrAddN, Gen.off_hash, decode_encode8 hash hhashlt]
  let s5 : State := { s4 with mem := M3 }
  have estore3 : ExS Gen.prog s4 (.store (.int ⟨64, false⟩)
      (.index (.field (.var 0) 120) (.const (.int ⟨32, true⟩ 0)) 8)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 104))) .normal s5 := by
    exact ExS.store haddrHi hvHi (by simpa [s4] using hro2) (by
      simpa [M3, store, IntTy.u64, Ty.size, IntTy.bytes, hl0s3, hl0s4, hread104M2] using
        writeBytes_ok hM2 (by rw [hlen8, hlenB2, hWlen]; simp [Gen.off_history])
    )
  have hl0s5 : s5.locals 0 = some (posPtr' posBlock) := by simpa [s5, s4, s3, s2, Locals.upd] using hl0
  have haddrM : EvE Gen.prog s5 (.index (.field (.var 0) Gen.off_history_mover) (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr posBlock Gen.off_history_mover) := by
    have hp : EvE Gen.prog s5 (.field (.var 0) Gen.off_history_mover) (.ptr posBlock Gen.off_history_mover) := by
      exact EvE.field (EvE.var hl0s5) (by
        simp [ptrAddN, posPtr', s5, hM3, hlenB3, hWlen, B0, Gen.off_history_mover])
    exact EvE.index (pb := .ptr posBlock Gen.off_history_mover) hp (EvE.const _) (by
      simp [ptrAdd, ptrAddN, s5, hM3, hlenB3, hWlen, B0, Gen.off_history_mover, IntTy.i32, IntTy.toInt])
  have hval2 : EvE Gen.prog s5 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 2))) (.int IntTy.u8 2) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u8, IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind]
  let s6 : State := { s5 with mem := M4 }
  have estore4 : ExS Gen.prog s5 (.store (.int ⟨8, false⟩)
      (.index (.field (.var 0) 32888) (.const (.int ⟨32, true⟩ 0)) 1)
      (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 2)))) .normal s6 := by
    exact ExS.store haddrM hval2 (by simpa [s5] using hro2) (by
      simpa [M4, store, IntTy.u8, Ty.size, IntTy.bytes, hl0s5] using
        writeBytes_ok hM3 (by rw [hlen2b, hlenB3, hWlen]; simp [Gen.off_history_mover])
    )
  have hl0s6 : s6.locals 0 = some (posPtr' posBlock) := by simpa [s6, s5, s4, s3, s2, Locals.upd] using hl0
  have haddrC : EvE Gen.prog s6 (.index (.field (.var 0) Gen.off_history_check) (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr posBlock Gen.off_history_check) := by
    have hp : EvE Gen.prog s6 (.field (.var 0) Gen.off_history_check) (.ptr posBlock Gen.off_history_check) := by
      exact EvE.field (EvE.var hl0s6) (by
        simp [ptrAddN, posPtr', s6, hM4, hlenB4, hWlen, B0, Gen.off_history_check])
    exact EvE.index (pb := .ptr posBlock Gen.off_history_check) hp (EvE.const _) (by
      simp [ptrAdd, ptrAddN, s6, hM4, hlenB4, hWlen, B0, Gen.off_history_check, IntTy.i32, IntTy.toInt])
  have hval0 : EvE Gen.prog s6 (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int IntTy.u8 0) := by
    apply EvE_of_eval (n := 2)
    simp [evalExpr, evalCast, IntTy.u8, IntTy.wrap, IntTy.modulus, IntTy.toInt, Res.bind]
  let s7 : State := { s6 with mem := M5 }
  have estore5 : ExS Gen.prog s6 (.store (.int ⟨8, false⟩)
      (.index (.field (.var 0) 36984) (.const (.int ⟨32, true⟩ 0)) 1)
      (.cast ⟨8, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s7 := by
    exact ExS.store haddrC hval0 (by simpa [s6] using hro2) (by
      simpa [M5, store, IntTy.u8, Ty.size, IntTy.bytes, hl0s6] using
        writeBytes_ok hM4 (by rw [hlen0b, hlenB4, hWlen]; simp [Gen.off_history_check])
    )
  refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (ExS.seq hcall estore1) (ExS.seq estore2 (ExS.seq estore3 (ExS.seq estore4 estore5)))
  · simpa [s7] using (history_writes_facts hm hWlen hash).1
  · simpa [s7] using (history_writes_facts hm hWlen hash).2.1
  · simpa [s7] using (history_writes_facts hm hWlen hash).2.2.1
  · simpa [s7] using (history_writes_facts hm hWlen hash).2.2.2.1
  · simpa [s7] using (history_writes_facts hm hWlen hash).2.2.2.2
  · simpa [s7, resetTailBlock, B1, B2, B3, B4, B5, hash] using hM5

/-- A legal game step flips the side to move. -/
theorem Game.play_side' {g : Game} {m : Move} {g' : Game} (h : Game.play g m = some g') :
    g'.pos.side = g.pos.side.opp := by
  rw [Game.play_pos h]
  simp [Position.play]

/-- A legal game step increments the move number by one. -/
theorem Game.play_moveNumber' {g : Game} {m : Move} {g' : Game}
    (h : Game.play g m = some g') : g'.pos.moveNumber = g.pos.moveNumber + 1 := by
  rw [Game.play_pos h]
  simp [Position.play]

theorem moverByte_inj {a b : Option Color} (h : moverByte a = moverByte b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some d => cases d <;> simp [moverByte] at h
  | some c =>
    cases b with
    | none => cases c <;> simp [moverByte] at h
    | some d =>
      cases c <;> cases d <;> simp [moverByte] at h ⊢

theorem moverByte_two_iff {x : Option Color} : moverByte x = 2 ↔ x = none := by
  cases x with
  | none => simp [moverByte]
  | some c => cases c <;> simp [moverByte]

theorem Position.play_side (p : Position) (m : Move) : (p.play m).side = p.side.opp := by
  simp [Position.play]

theorem Position.play_moveNumber (p : Position) (m : Move) : (p.play m).moveNumber = p.moveNumber + 1 := by
  simp [Position.play]
end Shogi.C.Proofs
