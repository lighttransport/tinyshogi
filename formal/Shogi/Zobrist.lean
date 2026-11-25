/-
  Zobrist hashing at the spec level (R4a).

  `position_hash` in `src/shogi.c` maintains a 64-bit hash incrementally.
  The spec hash is a pure function of the position, parametric in the key
  arrays: the key VALUES are never assumed (collisions stay a hypothesis).
  This file sets up the spec hash and proves it decomposes into board / hand /
  side parts, the form used by the C's incremental update rule.
-/
import Shogi.Rules
import Shogi.SfenTheorems

namespace Shogi

/-- The Zobrist key arrays, indexed as in the C globals. Keys are 64-bit
    values; we keep them as `Nat` because the proofs never use their size. -/
structure Keys where
  board : Fin 81 → Fin 32 → Nat
  hand  : Fin 2 → Fin 7 → Fin 19 → Nat
  side  : Nat

namespace XorList

/-- XOR of a list of keys (left fold). -/
def xorList : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ xorList xs

theorem xorList_append (a b : List Nat) : xorList (a ++ b) = xorList a ^^^ xorList b := by
  induction a with
  | nil => simp [xorList]
  | cons x xs ih =>
      simp [xorList, ih, Nat.xor_assoc]

theorem xorList_self (a : List Nat) (x : Nat) : xorList (x :: a ++ [x]) = xorList a := by
  rw [xorList_append]
  simp only [xorList, Nat.xor_zero]
  rw [Nat.xor_comm x (xorList a), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xorList_map_eq_of_forall {α : Type} (f g : α → Nat) (l : List α)
    (h : ∀ x ∈ l, f x = g x) : xorList (l.map f) = xorList (l.map g) := by
  induction l with
  | nil => simp [xorList]
  | cons x xs ih =>
      simp [xorList, h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

theorem xorList_map_update {α : Type} [DecidableEq α] (f g : α → Nat) (l : List α) (a : α)
    (hl : l.Nodup) (ha : a ∈ l) (h : ∀ x, x ≠ a → f x = g x) :
    xorList (l.map g) = xorList (l.map f) ^^^ f a ^^^ g a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      simp only [List.map_cons, xorList]
      by_cases hxa : x = a
      · subst x
        have hnd : a ∉ xs ∧ xs.Nodup := by simpa using hl
        have hxs : a ∉ xs := hnd.1
        have h' : ∀ y ∈ xs, f y = g y := by intro y hy; exact h y (by intro e; exact hxs (by simpa [e] using hy))
        rw [xorList_map_eq_of_forall f g xs h']
        have hinner : f a ^^^ xorList (List.map g xs) ^^^ f a = xorList (List.map g xs) := by
          rw [Nat.xor_assoc, Nat.xor_comm (xorList (List.map g xs)) (f a),
            ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hinner, Nat.xor_comm]
      · have hfg : f x = g x := h x hxa
        have hax' : a ≠ x := fun h => hxa h.symm
        have hmem : a ∈ xs := by simpa [hax'] using ha
        have hnod : xs.Nodup := (by
          have hnd : x ∉ xs ∧ xs.Nodup := by simpa using hl
          exact hnd.2)
        rw [ih hnod hmem]
        rw [hfg]
        ac_rfl

theorem foldl_acc (f : α → Nat) (l : List α) (acc : Nat) :
    l.foldl (fun acc x => acc ^^^ f x) acc = acc ^^^ xorList (l.map f) := by
  induction l generalizing acc with
  | nil => simp [xorList, Nat.xor_zero]
  | cons x xs ih =>
      rw [List.foldl_cons]
      rw [ih]
      simp [xorList, List.map_cons, Nat.xor_assoc]

theorem foldl_eq_xorList (f : α → Nat) (l : List α) :
    l.foldl (fun acc x => acc ^^^ f x) 0 = xorList (l.map f) := by
  rw [foldl_acc]
  simp [Nat.xor_zero]

end XorList

namespace Position

/-- Board key at a square (0 for an empty square). -/
def boardKey (K : Keys) (p : Position) (s : Fin 81) : Nat :=
  match p.pieceAt s with
  | none => 0
  | some pc => K.board s ⟨pc.code, by
      have ht : pc.type.code ≤ 14 := by cases pc.type <;> decide
      have hi : pc.color.idx ≤ 1 := by cases pc.color <;> decide
      simp [Piece.code]
      omega⟩

/-- Board contribution to `position_hash`. -/
def zobristBoard (K : Keys) (p : Position) : Nat :=
  (List.finRange 81).foldl (fun acc s => acc ^^^ boardKey K p s) 0

/-- Hand contribution (counts clamped at 18, as in the C). -/
def zobristHand (K : Keys) (p : Position) : Nat :=
  (List.finRange 2).foldl (fun acc c =>
    (List.finRange 7).foldl (fun acc i =>
      let col := if c.val = 0 then .black else .white
      let n := p.hand col i
      let k := if n > 18 then 18 else n
      acc ^^^ K.hand c i ⟨k, by
        dsimp [k]
        by_cases h : n > 18
        · simp [h]
        · simp [h]
          omega⟩) acc) 0

/-- Full recomputation of `position_hash`. -/
def zobrist (K : Keys) (p : Position) : Nat :=
  let h := zobristBoard K p ^^^ zobristHand K p
  if p.side == .white then h ^^^ K.side else h

end Position



namespace Position

theorem zobristBoard_eq_xor (K : Keys) (p : Position) :
    zobristBoard K p = XorList.xorList ((List.finRange 81).map (boardKey K p)) := by
  unfold zobristBoard
  apply XorList.foldl_eq_xorList

theorem zobristBoard_side (K : Keys) (p : Position) :
    zobristBoard K { p with side := p.side.opp } = zobristBoard K p := by
  unfold zobristBoard boardKey
  simp only [Position.pieceAt]

theorem zobristHand_side (K : Keys) (p : Position) :
    zobristHand K { p with side := p.side.opp } = zobristHand K p := by
  unfold zobristHand
  rfl

theorem zobrist_side_flip (K : Keys) (p : Position) :
    zobrist K { p with side := p.side.opp } = zobrist K p ^^^ K.side := by
  unfold zobrist
  rw [zobristBoard_side, zobristHand_side]
  cases p.side <;> simp [Color.opp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def pieceKey (K : Keys) (s : Fin 81) (v : Option Piece) : Nat :=
  match v with
  | none => 0
  | some pc => K.board s ⟨pc.code, by
      have ht : pc.type.code ≤ 14 := by cases pc.type <;> decide
      have hi : pc.color.idx ≤ 1 := by cases pc.color <;> decide
      simp [Piece.code]
      omega⟩


theorem boardKey_eq_pieceKey (K : Keys) (p : Position) (s : Fin 81) :
    boardKey K p s = pieceKey K s (p.pieceAt s) := by rfl

theorem pieceAt_set (p : Position) (_hs : p.board.length = 81) (s : Square) (v : Option Piece) (x : Square)
    (hx : x ≠ s) : ({ p with board := Position.setSq p.board s v } : Position).pieceAt x = p.pieceAt x := by
  simp only [Position.pieceAt, Position.setSq]
  have hv : x.val ≠ s.val := fun e => hx (Fin.ext e)
  simpa [List.getD_eq_getElem?_getD, Ne.symm hv]

theorem zobristBoard_set (K : Keys) (p : Position) (hs : p.board.length = 81)
    (s : Square) (v : Option Piece) :
    zobristBoard K { p with board := Position.setSq p.board s v } =
      zobristBoard K p ^^^ pieceKey K s (p.pieceAt s) ^^^ pieceKey K s v := by
  rw [zobristBoard_eq_xor, zobristBoard_eq_xor]
  have hnod : (List.finRange 81).Nodup := List.nodup_finRange 81
  have hmem : s ∈ List.finRange 81 := by simp
  rw [XorList.xorList_map_update (f := boardKey K p) (g := boardKey K { p with board := Position.setSq p.board s v })
      (l := List.finRange 81) (a := s) hnod hmem]
  · have hsq : ({ p with board := Position.setSq p.board s v } : Position).pieceAt s = v := by
      simp [Position.pieceAt, Position.setSq, List.getD_eq_getElem?_getD, hs, s.isLt]
    rw [boardKey_eq_pieceKey, boardKey_eq_pieceKey, hsq]
  · intro t ht
    rw [boardKey_eq_pieceKey, boardKey_eq_pieceKey]
    rw [pieceAt_set p hs s v t ht]


theorem zobristBoard_set_two (K : Keys) (p : Position) (hs : p.board.length = 81)
    (s d : Square) (vs vd : Option Piece) (hsd : s ≠ d) :
    zobristBoard K ({ p with board := Position.setSq (Position.setSq p.board s vs) d vd } : Position) =
      zobristBoard K p ^^^ pieceKey K s (p.pieceAt s) ^^^ pieceKey K s vs ^^^
        pieceKey K d (p.pieceAt d) ^^^ pieceKey K d vd := by
  let q : Position := { p with board := Position.setSq p.board s vs }
  have hq_len : q.board.length = 81 := by simp [q, Position.setSq, hs]
  rw [show ({ p with board := Position.setSq (Position.setSq p.board s vs) d vd } : Position) =
      ({ q with board := Position.setSq q.board d vd } : Position) by rfl]
  rw [zobristBoard_set K q hq_len d vd]
  rw [zobristBoard_set K p hs s vs]
  have hpqd : q.pieceAt d = p.pieceAt d := pieceAt_set p hs s vs d hsd.symm
  rw [hpqd]

def fin2Color (c : Fin 2) : Color := if c.val = 0 then Color.black else Color.white

def handKey (K : Keys) (p : Position) (c : Fin 2) (i : Fin 7) : Nat :=
  let n := p.hand (fin2Color c) i
  let k := if n > 18 then 18 else n
  K.hand c i ⟨k, by
    dsimp [k]
    by_cases h : n > 18
    · simp [h]
    · simp [h]; omega⟩

theorem zobristHand_eq_xor2 (K : Keys) (p : Position) :
    zobristHand K p = XorList.xorList ((List.finRange 2).map fun c =>
      XorList.xorList ((List.finRange 7).map fun i => handKey K p c i)) := by
  unfold zobristHand handKey fin2Color
  simp [XorList.foldl_acc]

theorem hand_get_set (p : Position) (hs : p.Shaped) (c c' : Color) (i i' : Fin 7) (n : Nat) :
    ({ p with hands := p.hands.set c i n } : Position).hand c' i' =
      if c' = c ∧ i' = i then n else p.hand c' i' := by
  unfold Position.hand Hands.get Hands.set
  cases c <;> cases c' <;> simp only [Color.idx, ite_true, ite_false, and_true, and_false]
  all_goals simp [show Color.black ≠ Color.white by decide, show Color.white ≠ Color.black by decide]
  · by_cases h : i' = i
    · subst i'
      have hi : i.val < p.hands.black.length := by simp [hs.2.1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hi]
    · have hidx : i.val ≠ i'.val := fun e => h (Fin.ext e.symm)
      have hi : i.val < p.hands.black.length := by simp [hs.2.1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hi, hidx, h]
  · by_cases h : i' = i
    · subst i'
      have hi : i.val < p.hands.white.length := by simp [hs.2.2]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hi]
    · have hidx : i.val ≠ i'.val := fun e => h (Fin.ext e.symm)
      have hi : i.val < p.hands.white.length := by simp [hs.2.2]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hi, hidx, h]

theorem fin2Color_idx (c : Color) : fin2Color ⟨c.idx, by cases c <;> decide⟩ = c := by
  cases c <;> rfl

theorem xor_cancel2 (X Y a b : Nat) : X ^^^ Y ^^^ (Y ^^^ a ^^^ b) = X ^^^ a ^^^ b := by
  rw [Nat.xor_assoc X Y ((Y ^^^ a) ^^^ b)]
  rw [← Nat.xor_assoc Y (Y ^^^ a) b]
  rw [← Nat.xor_assoc Y Y a, Nat.xor_self, Nat.zero_xor]
  rw [Nat.xor_assoc]

theorem zobristHand_set (K : Keys) (p : Position) (hs : p.Shaped)
    (c : Color) (i : Fin 7) (n : Nat) (hbefore : p.hand c i ≤ 18) (hafter : n ≤ 18) :
    zobristHand K ({ p with hands := p.hands.set c i n } : Position) =
      zobristHand K p ^^^ K.hand ⟨c.idx, by cases c <;> decide⟩ i ⟨p.hand c i, by omega⟩ ^^^
        K.hand ⟨c.idx, by cases c <;> decide⟩ i ⟨n, by omega⟩ := by
  let q : Position := { p with hands := p.hands.set c i n }
  let ci : Fin 2 := ⟨c.idx, by cases c <;> decide⟩
  have hcolci : fin2Color ci = c := by simpa [ci] using fin2Color_idx c
  have hcolidx : (if c.idx = 0 then Color.black else Color.white) = c := by
    cases c <;> rfl
  rw [zobristHand_eq_xor2, zobristHand_eq_xor2]
  rw [XorList.xorList_map_update (f := fun c' => XorList.xorList ((List.finRange 7).map fun j => handKey K p c' j))
      (g := fun c' => XorList.xorList ((List.finRange 7).map fun j => handKey K q c' j))
      (l := List.finRange 2) (a := ci) (List.nodup_finRange 2) (by simp [ci, Color.idx])]
  · rw [XorList.xorList_map_update (f := fun j => handKey K p ci j)
        (g := fun j => handKey K q ci j) (l := List.finRange 7) (a := i)
        (List.nodup_finRange 7) (by simp)]
    · have hqi : q.hand c i = n := by
        rw [show q = { p with hands := p.hands.set c i n } from rfl]
        rw [hand_get_set p hs c c i i n]
        simp
      have hb_lt : ¬ 18 < p.hand c i := by omega
      have ha_lt : ¬ 18 < n := by omega
      simp [ci, q, handKey, hcolci, hcolidx, hb_lt, ha_lt, hqi]
      apply xor_cancel2
    · intro j hj
      have hcval : q.hand c j = p.hand c j := by
        rw [show q = { p with hands := p.hands.set c i n } from rfl]
        rw [hand_get_set p hs c c i j n]
        simp [hj]
      simp [handKey, hcolci, hcolidx, hcval]
  · intro c' hc'
    apply XorList.xorList_map_eq_of_forall
    intro j hj
    have hcol : fin2Color c' ≠ c := by
      intro heq
      apply hc'
      apply Fin.ext
      have hval : c'.val = c.idx := by
        rw [← heq]
        cases c' with
        | mk v hv =>
          by_cases h0 : v = 0
          · simp [fin2Color, h0, Color.idx]
          · have hv1 : v = 1 := by omega
            simp [fin2Color, h0, hv1, Color.idx]
      simpa [ci] using hval
    have hhand : q.hand (fin2Color c') j = p.hand (fin2Color c') j := by
      rw [show q = { p with hands := p.hands.set c i n } from rfl]
      rw [hand_get_set p hs c (fin2Color c') i j n]
      by_cases hcond : fin2Color c' = c ∧ j = i
      · exact False.elim (hcol hcond.1)
      · rw [if_neg hcond]
    simp [handKey, hhand]


end Position
end Shogi
