/-
  Games: a position plus its history, sennichite (fourfold repetition) with
  the perpetual-check rule, and the game result, following
  `shogi_repetition_result` and `shogi_game_result`.

  The C identifies positions by a 64-bit Zobrist hash; the spec compares
  the positions themselves (board, hands, side to move). The two agree
  unless the hash collides (PLAN.md §3 T9, `NoCollision`).
-/
import Shogi.Rules
import Shogi.Declaration
import Shogi.Sfen

namespace Shogi

/-- What identifies a position for repetition: everything but the move number. -/
structure Key where
  board : List (Option Piece)
  hands : Hands
  side : Color
  deriving DecidableEq, Repr

def Position.key (p : Position) : Key := ⟨p.board, p.hands, p.side⟩

structure Entry where
  key : Key
  /-- Who made the move that produced this position (`none` for the start). -/
  mover : Option Color
  /-- That move left the opponent in check. -/
  check : Bool
  deriving DecidableEq, Repr

/-- `SHOGI_MAX_HISTORY`; later positions are not recorded. -/
def maxHistory : Nat := 4096

structure Game where
  pos : Position
  history : List Entry
  deriving Repr

inductive Result where
  | ongoing | blackWin | whiteWin | draw
  deriving DecidableEq, Repr

def Result.winFor : Color → Result
  | .black => .blackWin
  | .white => .whiteWin

theorem Result.winFor_ne_ongoing (c : Color) : Result.winFor c ≠ .ongoing := by
  cases c <;> simp [Result.winFor]

theorem Result.winFor_ne_draw (c : Color) : Result.winFor c ≠ .draw := by
  cases c <;> simp [Result.winFor]

@[simp] theorem Result.winFor_black : Result.winFor .black = .blackWin := rfl
@[simp] theorem Result.winFor_white : Result.winFor .white = .whiteWin := rfl

theorem Result.winFor_inj {c1 c2 : Color} (h : Result.winFor c1 = Result.winFor c2) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp [Result.winFor] at h <;> simp

theorem Result.winFor_ne_winFor_opp (c : Color) : Result.winFor c ≠ Result.winFor c.opp := by
  cases c <;> simp [Result.winFor, Color.opp]

namespace Game

def init (p : Position) : Game := ⟨p, [⟨p.key, none, false⟩]⟩

/-- Play a legal move. `none` if illegal, or if the move counter would pass
    `UINT_MAX` (the C refuses such a move). -/
def play (g : Game) (m : Move) : Option Game :=
  if g.pos.moveNumber ≥ Sfen.uintMax || !g.pos.legalMoves.contains m then none
  else
    let q := g.pos.play m
    let e : Entry := ⟨q.key, some g.pos.side, q.inCheck q.side⟩
    some ⟨q, if g.history.length < maxHistory then g.history ++ [e] else g.history⟩

/-- Indices of history entries whose key is the current position's. -/
def occurrences (g : Game) : List Nat :=
  (g.history.zipIdx.filter fun (e, _) => e.key == g.pos.key).map (·.2)

/-- Fourfold repetition. The cycle is everything after the first of the last
    four occurrences; a side that moved in the cycle and gave check with every
    one of its moves loses (black is examined first); otherwise a draw. -/
def repetition (g : Game) : Option Result :=
  let occ := g.occurrences
  if occ.length < 4 then none
  else
    let start := occ[occ.length - 4]!
    let cycle := g.history.drop (start + 1)
    let perpetual (c : Color) : Bool :=
      let mine := cycle.filter (·.mover == some c)
      !mine.isEmpty && mine.all (·.check)
    if perpetual .black then some .whiteWin
    else if perpetual .white then some .blackWin
    else some .draw

/-- `shogi_game_result`: repetition, then declaration by the side to move,
    then mate (no legal move loses). -/
def result (g : Game) : Result :=
  match g.repetition with
  | some r => r
  | none =>
    if g.pos.declarationWin g.pos.side then Result.winFor g.pos.side
    else if g.pos.legalMoves.isEmpty then Result.winFor g.pos.side.opp
    else .ongoing

theorem init_pos (p : Position) : (init p).pos = p := rfl
theorem init_history_length (p : Position) : (init p).history.length = 1 := rfl
theorem init_history (p : Position) : (init p).history = [⟨p.key, none, false⟩] := rfl

theorem play_isSome_of_legal (g : Game) (m : Move)
    (hm : g.pos.legalMoves.contains m = true) (hn : g.pos.moveNumber < Sfen.uintMax) :
    (g.play m).isSome = true := by
  unfold Game.play
  by_cases h : g.pos.moveNumber ≥ Sfen.uintMax
  · omega
  · simp [h]
    simpa using hm

theorem play_contains_of_some (g : Game) (m : Move) {g' : Game}
    (h : g.play m = some g') : g.pos.legalMoves.contains m = true := by
  simp only [Game.play] at h
  split at h
  · simp at h
  · rename_i hc
    simp at hc
    simp_all

theorem play_some_pos (g : Game) (m : Move) {g' : Game}
    (h : g.play m = some g') : g'.pos = g.pos.play m := by
  simp only [Game.play] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

theorem play_some_side (g : Game) (m : Move) {g' : Game}
    (h : g.play m = some g') : g'.pos.side = g.pos.side.opp := by
  have hp := play_some_pos g m h
  simp [hp, Position.play]

theorem play_some_moveNumber (g : Game) (m : Move) {g' : Game}
    (h : g.play m = some g') : g'.pos.moveNumber = g.pos.moveNumber + 1 := by
  have hp := play_some_pos g m h
  simp [hp, Position.play]

theorem init_occurrences (p : Position) : (Game.init p).occurrences = [0] := by
  simp [Game.init, Game.occurrences, Position.key]

theorem init_repetition_none (p : Position) : (Game.init p).repetition = none := by
  simp [Game.repetition, init_occurrences]

theorem play_moveNumber_lt_of_some (g : Game) (m : Move) {g' : Game}
    (h : g.play m = some g') : g.pos.moveNumber < Sfen.uintMax := by
  simp only [Game.play] at h
  split at h
  · simp at h
  · rename_i hc
    simp at hc
    exact hc.1

theorem play_eq_none_of_not_contains (g : Game) (m : Move)
    (hm : g.pos.legalMoves.contains m = false) : g.play m = none := by
  unfold Game.play
  simp [hm]
  intro _; simpa using hm

theorem play_some_history_length {g g' : Game} {m : Move} (h : g.play m = some g') :
    g'.history.length = if g.history.length < maxHistory then g.history.length + 1 else g.history.length := by
  simp only [Game.play] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    split <;> simp

theorem play_some_history {g g' : Game} {m : Move} (h : g.play m = some g') :
    g'.history = if g.history.length < maxHistory
      then g.history ++ [⟨(g.pos.play m).key, some g.pos.side, (g.pos.play m).inCheck (g.pos.play m).side⟩]
      else g.history := by
  simp only [Game.play] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

theorem play_some_last_entry {g g' : Game} {m : Move} (h : g.play m = some g')
    (hlt : g.history.length < maxHistory) :
    g'.history.getLast? = some ⟨(g.pos.play m).key, some g.pos.side, (g.pos.play m).inCheck (g.pos.play m).side⟩ := by
  rw [play_some_history h, if_pos hlt]
  simp

theorem play_some_last_key {g g' : Game} {m : Move} (h : g.play m = some g')
    (hlt : g.history.length < maxHistory) :
    (g'.history.getLast (by rw [play_some_history h, if_pos hlt]; simp)).key = (g.pos.play m).key := by
  simp [play_some_history h, if_pos hlt]

theorem play_some_last_mover {g g' : Game} {m : Move} (h : g.play m = some g')
    (hlt : g.history.length < maxHistory) :
    (g'.history.getLast (by rw [play_some_history h, if_pos hlt]; simp)).mover = some g.pos.side := by
  simp [play_some_history h, if_pos hlt]

theorem play_some_last_check {g g' : Game} {m : Move} (h : g.play m = some g')
    (hlt : g.history.length < maxHistory) :
    (g'.history.getLast (by rw [play_some_history h, if_pos hlt]; simp)).check = (g.pos.play m).inCheck (g.pos.play m).side := by
  simp [play_some_history h, if_pos hlt]

theorem play_eq_none_of_moveNumber_ge (g : Game) (m : Move)
    (hn : g.pos.moveNumber ≥ Sfen.uintMax) : g.play m = none := by
  unfold Game.play
  simp [hn]

theorem play_eq_none_iff (g : Game) (m : Move) :
    g.play m = none ↔ g.pos.moveNumber ≥ Sfen.uintMax ∨ g.pos.legalMoves.contains m = false := by
  unfold Game.play
  by_cases hn : g.pos.moveNumber ≥ Sfen.uintMax <;>
    by_cases hm : g.pos.legalMoves.contains m = false <;>
      simp [hn, hm]

theorem play_isSome_iff (g : Game) (m : Move) :
    (g.play m).isSome = true ↔ g.pos.moveNumber < Sfen.uintMax ∧ g.pos.legalMoves.contains m = true := by
  constructor
  · intro hs
    cases h : g.play m with
    | none => simp [h] at hs
    | some _ =>
      have hne : g.play m ≠ none := by simp [h]
      have hcond : ¬ (g.pos.moveNumber ≥ Sfen.uintMax ∨ g.pos.legalMoves.contains m = false) :=
        fun hc => hne ((play_eq_none_iff g m).mpr hc)
      refine ⟨?_, ?_⟩
      · cases Nat.lt_or_ge g.pos.moveNumber Sfen.uintMax with
        | inl hlt => exact hlt
        | inr hge => exact False.elim (hcond (Or.inl hge))
      · cases hc : g.pos.legalMoves.contains m with
        | true => rfl
        | false => exact False.elim (hcond (Or.inr hc))
  · intro ⟨hn, hm⟩
    cases h : g.play m with
    | none =>
      have := (play_eq_none_iff g m).mp h
      rcases this with hge | hmc
      · omega
      · simp_all
    | some _ => simp

theorem play_exists_of_isSome {g : Game} {m : Move} (h : (g.play m).isSome = true) :
    ∃ g', g.play m = some g' := by
  cases hp : g.play m with
  | none => simp [hp] at h
  | some g' => exact ⟨g', rfl⟩

theorem play_some_moveNumber_lt {g g' : Game} {m : Move} (h : g.play m = some g') :
    g.pos.moveNumber < Sfen.uintMax := by
  have hs : (g.play m).isSome = true := by simp [h]
  exact ((play_isSome_iff g m).mp hs).1

theorem play_some_legal {g g' : Game} {m : Move} (h : g.play m = some g') :
    g.pos.legalMoves.contains m = true := by
  have hs : (g.play m).isSome = true := by simp [h]
  exact ((play_isSome_iff g m).mp hs).2

theorem result_of_repetition {g : Game} {r : Result} (h : g.repetition = some r) :
    g.result = r := by
  simp [Game.result, h]

theorem result_draw_of_repetition {g : Game} (h : g.repetition = some .draw) :
    g.result = .draw := result_of_repetition h

theorem result_blackWin_of_repetition {g : Game} (h : g.repetition = some .blackWin) :
    g.result = .blackWin := result_of_repetition h

theorem result_whiteWin_of_repetition {g : Game} (h : g.repetition = some .whiteWin) :
    g.result = .whiteWin := result_of_repetition h

theorem repetition_ne_some_ongoing (g : Game) : g.repetition ≠ some .ongoing := by
  intro h
  simp only [Game.repetition] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h

theorem result_ne_ongoing_of_repetition {g : Game} {r : Result} (h : g.repetition = some r) :
    g.result ≠ .ongoing := by
  intro ho
  rw [result_of_repetition h] at ho
  subst ho
  exact repetition_ne_some_ongoing g h

theorem result_ne_draw_of_repetition_blackWin {g : Game} (h : g.repetition = some .blackWin) :
    g.result ≠ .draw := by
  rw [result_blackWin_of_repetition h]; decide

theorem result_ne_draw_of_repetition_whiteWin {g : Game} (h : g.repetition = some .whiteWin) :
    g.result ≠ .draw := by
  rw [result_whiteWin_of_repetition h]; decide

theorem result_no_repetition {g : Game} (h : g.repetition = none) :
    g.result = if g.pos.declarationWin g.pos.side then Result.winFor g.pos.side
               else if g.pos.legalMoves.isEmpty then Result.winFor g.pos.side.opp
               else .ongoing := by
  simp [Game.result, h]

theorem init_result (p : Position) :
    (Game.init p).result = if p.declarationWin p.side then Result.winFor p.side
                           else if p.legalMoves.isEmpty then Result.winFor p.side.opp
                           else .ongoing := by
  simp [result_no_repetition, init_repetition_none, init_pos]

theorem init_result_ongoing (p : Position)
    (hd : p.declarationWin p.side = false) (hm : p.legalMoves.isEmpty = false) :
    (Game.init p).result = .ongoing := by
  simp [init_result, hd, hm]

theorem init_result_declarationWin (p : Position) (hd : p.declarationWin p.side = true) :
    (Game.init p).result = Result.winFor p.side := by
  simp [init_result, hd]

theorem init_result_mate (p : Position)
    (hd : p.declarationWin p.side = false) (hm : p.legalMoves.isEmpty = true) :
    (Game.init p).result = Result.winFor p.side.opp := by
  simp [init_result, hd, hm]

theorem init_result_ne_ongoing_of_declarationWin (p : Position)
    (hd : p.declarationWin p.side = true) : (Game.init p).result ≠ .ongoing := by
  rw [init_result_declarationWin p hd]; exact Result.winFor_ne_ongoing _

theorem init_result_ne_ongoing_of_mate (p : Position)
    (hd : p.declarationWin p.side = false) (hm : p.legalMoves.isEmpty = true) :
    (Game.init p).result ≠ .ongoing := by
  rw [init_result_mate p hd hm]; exact Result.winFor_ne_ongoing _

theorem result_declarationWin {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = true) :
    g.result = Result.winFor g.pos.side := by
  simp [result_no_repetition, hr, hd]

theorem result_mate {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = false)
    (hm : g.pos.legalMoves.isEmpty = true) :
    g.result = Result.winFor g.pos.side.opp := by
  simp [result_no_repetition, hr, hd, hm]

theorem result_ne_ongoing_of_declarationWin {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = true) : g.result ≠ .ongoing := by
  rw [result_declarationWin hr hd]
  exact Result.winFor_ne_ongoing _

theorem result_ne_ongoing_of_mate {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = false)
    (hm : g.pos.legalMoves.isEmpty = true) : g.result ≠ .ongoing := by
  rw [result_mate hr hd hm]
  exact Result.winFor_ne_ongoing _

theorem result_ne_draw_of_declarationWin {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = true) : g.result ≠ .draw := by
  rw [result_declarationWin hr hd]
  exact Result.winFor_ne_draw _

theorem result_ne_draw_of_mate {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = false)
    (hm : g.pos.legalMoves.isEmpty = true) : g.result ≠ .draw := by
  rw [result_mate hr hd hm]
  exact Result.winFor_ne_draw _

theorem result_ongoing {g : Game} (hr : g.repetition = none)
    (hd : g.pos.declarationWin g.pos.side = false)
    (hm : g.pos.legalMoves.isEmpty = false) :
    g.result = .ongoing := by
  simp [result_no_repetition, hr, hd, hm]

theorem result_eq_draw_iff (g : Game) : g.result = .draw ↔ g.repetition = some .draw := by
  constructor
  · intro h
    cases hr : g.repetition with
    | some r =>
      have hr' := result_of_repetition hr
      rw [hr'] at h; subst h; rfl
    | none =>
      have hr' := result_no_repetition hr
      rw [hr'] at h
      by_cases hd : g.pos.declarationWin g.pos.side = true
      · simp only [hd, ite_true] at h
        revert h; cases g.pos.side <;> simp [Result.winFor]
      · simp only [hd] at h
        by_cases hm : g.pos.legalMoves.isEmpty = true
        · simp only [hm, ite_true] at h
          revert h; cases g.pos.side <;> simp [Result.winFor, Color.opp]
        · simp only [hm] at h
          cases h
  · intro h; exact result_draw_of_repetition h

theorem init_result_ne_draw (p : Position) : (Game.init p).result ≠ .draw := by
  intro h
  have := (result_eq_draw_iff (Game.init p)).mp h
  simp [init_repetition_none] at this

theorem result_draw_repetition_some {g : Game} (h : g.result = .draw) : g.repetition = some .draw :=
  (result_eq_draw_iff g).mp h

theorem result_draw_ne_ongoing {g : Game} (h : g.result = .draw) : g.result ≠ .ongoing := by simp [h]

theorem result_ongoing_ne_draw {g : Game} (h : g.result = .ongoing) : g.result ≠ .draw := by simp [h]

theorem result_ongoing_ne_winFor {g : Game} (h : g.result = .ongoing) (c : Color) :
    g.result ≠ Result.winFor c := by
  cases c <;> simp [Result.winFor, h]

theorem result_draw_ne_winFor {g : Game} (h : g.result = .draw) (c : Color) :
    g.result ≠ Result.winFor c := by
  cases c <;> simp [Result.winFor, h]

theorem result_winFor_ne_draw {g : Game} {c : Color} (h : g.result = Result.winFor c) : g.result ≠ .draw := by
  rw [h]; cases c <;> simp [Result.winFor]

theorem result_winFor_ne_ongoing {g : Game} {c : Color} (h : g.result = Result.winFor c) : g.result ≠ .ongoing := by
  rw [h]; cases c <;> simp [Result.winFor]

theorem result_winFor_ne_ongoing_or_draw {g : Game} {c : Color} (h : g.result = Result.winFor c) :
    g.result ≠ .ongoing ∧ g.result ≠ .draw :=
  ⟨result_winFor_ne_ongoing h, result_winFor_ne_draw h⟩

theorem result_winFor_cases {g : Game} {c : Color} (h : g.result = Result.winFor c) :
    g.repetition = some (Result.winFor c) ∨
    (g.repetition = none ∧ g.pos.declarationWin g.pos.side = true ∧ c = g.pos.side) ∨
    (g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = true ∧ c = g.pos.side.opp) := by
  cases hr : g.repetition with
  | some r =>
    rw [Game.result_of_repetition hr] at h
    left; subst h; rfl
  | none =>
    rw [Game.result_no_repetition hr] at h
    by_cases hd : g.pos.declarationWin g.pos.side = true
    · simp only [hd, ite_true] at h
      right; left
      refine ⟨rfl, hd, ?_⟩
      revert h; cases g.pos.side <;> cases c <;> simp [Result.winFor]
    · simp only [hd] at h
      by_cases hm : g.pos.legalMoves.isEmpty = true
      · simp only [hm, ite_true] at h
        right; right
        refine ⟨rfl, by cases hbd : g.pos.declarationWin g.pos.side <;> simp_all, hm, ?_⟩
        revert h; cases g.pos.side <;> cases c <;> simp [Result.winFor, Color.opp]
      · simp only [hm] at h
        cases c <;> simp [Result.winFor] at h

theorem result_blackWin_cases {g : Game} (h : g.result = .blackWin) :
    g.repetition = some .blackWin ∨
    (g.repetition = none ∧ g.pos.declarationWin g.pos.side = true ∧ g.pos.side = .black) ∨
    (g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = true ∧ g.pos.side = .white) := by
  have := result_winFor_cases (c := .black) (by simpa [Result.winFor] using h)
  rcases this with h1 | h2 | h3
  · left; simpa [Result.winFor] using h1
  · right; left
    rcases h2 with ⟨hr, hd, hc⟩
    exact ⟨hr, hd, hc.symm⟩
  · right; right
    rcases h3 with ⟨hr, hd, hm, hc⟩
    refine ⟨hr, hd, hm, ?_⟩
    revert hc; cases g.pos.side <;> simp [Color.opp] <;> intro hc <;> cases hc <;> rfl

theorem result_whiteWin_cases {g : Game} (h : g.result = .whiteWin) :
    g.repetition = some .whiteWin ∨
    (g.repetition = none ∧ g.pos.declarationWin g.pos.side = true ∧ g.pos.side = .white) ∨
    (g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = true ∧ g.pos.side = .black) := by
  have := result_winFor_cases (c := .white) (by simpa [Result.winFor] using h)
  rcases this with h1 | h2 | h3
  · left; simpa [Result.winFor] using h1
  · right; left
    rcases h2 with ⟨hr, hd, hc⟩
    exact ⟨hr, hd, hc.symm⟩
  · right; right
    rcases h3 with ⟨hr, hd, hm, hc⟩
    refine ⟨hr, hd, hm, ?_⟩
    revert hc; cases g.pos.side <;> simp [Color.opp] <;> intro hc <;> cases hc <;> rfl

theorem result_eq_winFor_iff (g : Game) (c : Color) :
    g.result = Result.winFor c ↔
      g.repetition = some (Result.winFor c) ∨
      (g.repetition = none ∧ g.pos.declarationWin g.pos.side = true ∧ c = g.pos.side) ∨
      (g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = true ∧ c = g.pos.side.opp) := by
  constructor
  · exact Game.result_winFor_cases
  · intro h
    rcases h with h | h | h
    · exact Game.result_of_repetition h
    · rcases h with ⟨hr, hd, hc⟩
      subst hc
      exact Game.result_declarationWin hr hd
    · rcases h with ⟨hr, hd, hm, hc⟩
      subst hc
      exact Game.result_mate hr hd hm

theorem result_eq_blackWin_iff (g : Game) :
    g.result = .blackWin ↔
      g.repetition = some .blackWin ∨
      (g.repetition = none ∧ g.pos.declarationWin g.pos.side = true ∧ g.pos.side = .black) ∨
      (g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = true ∧ g.pos.side = .white) := by
  constructor
  · intro h
    have := (result_eq_winFor_iff g .black).mp (by simpa [Result.winFor] using h)
    rcases this with h1 | h2 | h3
    · left; simpa [Result.winFor] using h1
    · right; left; rcases h2 with ⟨hr, hd, hc⟩; exact ⟨hr, hd, hc.symm⟩
    · right; right; rcases h3 with ⟨hr, hd, hm, hc⟩
      refine ⟨hr, hd, hm, ?_⟩
      revert hc; cases g.pos.side <;> simp [Color.opp] <;> intro hc <;> cases hc <;> rfl
  · intro h
    rcases h with h | ⟨hr, hd, hs⟩ | ⟨hr, hd, hm, hs⟩
    · exact result_of_repetition (by simpa [Result.winFor] using h)
    · simp [hs, Result.winFor, result_declarationWin hr hd]
    · simp [hs, Result.winFor, Color.opp, result_mate hr hd hm]

theorem result_eq_whiteWin_iff (g : Game) :
    g.result = .whiteWin ↔
      g.repetition = some .whiteWin ∨
      (g.repetition = none ∧ g.pos.declarationWin g.pos.side = true ∧ g.pos.side = .white) ∨
      (g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = true ∧ g.pos.side = .black) := by
  constructor
  · intro h
    have := (result_eq_winFor_iff g .white).mp (by simpa [Result.winFor] using h)
    rcases this with h1 | h2 | h3
    · left; simpa [Result.winFor] using h1
    · right; left; rcases h2 with ⟨hr, hd, hc⟩; exact ⟨hr, hd, hc.symm⟩
    · right; right; rcases h3 with ⟨hr, hd, hm, hc⟩
      refine ⟨hr, hd, hm, ?_⟩
      revert hc; cases g.pos.side <;> simp [Color.opp] <;> intro hc <;> cases hc <;> rfl
  · intro h
    rcases h with h | ⟨hr, hd, hs⟩ | ⟨hr, hd, hm, hs⟩
    · exact result_of_repetition (by simpa [Result.winFor] using h)
    · simp [hs, Result.winFor, result_declarationWin hr hd]
    · simp [hs, Result.winFor, Color.opp, result_mate hr hd hm]

theorem result_blackWin_ne_ongoing {g : Game} (h : g.result = .blackWin) : g.result ≠ .ongoing := by simp [h]

theorem result_whiteWin_ne_ongoing {g : Game} (h : g.result = .whiteWin) : g.result ≠ .ongoing := by simp [h]

theorem result_blackWin_ne_draw {g : Game} (h : g.result = .blackWin) : g.result ≠ .draw := by simp [h]

theorem result_whiteWin_ne_draw {g : Game} (h : g.result = .whiteWin) : g.result ≠ .draw := by simp [h]

theorem result_blackWin_ne_whiteWin {g : Game} (h : g.result = .blackWin) : g.result ≠ .whiteWin := by simp [h]

theorem result_whiteWin_ne_blackWin {g : Game} (h : g.result = .whiteWin) : g.result ≠ .blackWin := by simp [h]

theorem result_eq_ongoing_iff (g : Game) :
    g.result = .ongoing ↔ g.repetition = none ∧ g.pos.declarationWin g.pos.side = false ∧ g.pos.legalMoves.isEmpty = false := by
  constructor
  · intro h
    cases hr : g.repetition with
    | some r =>
      have hr' := result_of_repetition hr
      rw [hr'] at h
      subst h
      exact absurd hr (repetition_ne_some_ongoing g)
    | none =>
      have hr' := result_no_repetition hr
      rw [hr'] at h
      refine ⟨rfl, ?_, ?_⟩
      · by_cases hd : g.pos.declarationWin g.pos.side = true
        · simp only [hd, ite_true] at h
          revert h; cases g.pos.side <;> simp [Result.winFor]
        · cases hbd : g.pos.declarationWin g.pos.side <;> simp_all
      · by_cases hd : g.pos.declarationWin g.pos.side = true
        · simp only [hd, ite_true] at h
          revert h; cases g.pos.side <;> simp [Result.winFor]
        · simp only [hd] at h
          by_cases hm : g.pos.legalMoves.isEmpty = true
          · simp only [hm, ite_true] at h
            revert h; cases g.pos.side <;> simp [Result.winFor, Color.opp]
          · cases hbm : g.pos.legalMoves.isEmpty <;> simp_all
  · intro ⟨hr, hd, hm⟩
    exact result_ongoing hr hd hm

theorem result_ongoing_repetition_none {g : Game} (h : g.result = .ongoing) : g.repetition = none :=
  ((result_eq_ongoing_iff g).mp h).1

theorem result_ongoing_declaration_false {g : Game} (h : g.result = .ongoing) :
    g.pos.declarationWin g.pos.side = false :=
  ((result_eq_ongoing_iff g).mp h).2.1

theorem result_ongoing_legalMoves_not_empty {g : Game} (h : g.result = .ongoing) :
    g.pos.legalMoves.isEmpty = false :=
  ((result_eq_ongoing_iff g).mp h).2.2

theorem result_ne_ongoing_iff (g : Game) :
    g.result ≠ .ongoing ↔ g.repetition ≠ none ∨ g.pos.declarationWin g.pos.side = true ∨ g.pos.legalMoves.isEmpty = true := by
  constructor
  · intro h
    cases hr : g.repetition with
    | some r => exact Or.inl (by simp [hr])
    | none =>
      right
      by_cases hd : g.pos.declarationWin g.pos.side = true
      · exact Or.inl hd
      · right
        by_cases hm : g.pos.legalMoves.isEmpty = true
        · exact hm
        · have hd' : g.pos.declarationWin g.pos.side = false := by
            cases hhd : g.pos.declarationWin g.pos.side <;> simp_all
          have hm' : g.pos.legalMoves.isEmpty = false := by
            cases hhm : g.pos.legalMoves.isEmpty <;> simp_all
          exact absurd ((result_eq_ongoing_iff g).mpr ⟨hr, hd', hm'⟩) h
  · intro h ho
    rcases h with hr | hd | hm
    · rcases Option.ne_none_iff_exists'.mp hr with ⟨r, hr⟩
      exact result_ne_ongoing_of_repetition hr ho
    · cases hr : g.repetition with
      | some r => exact result_ne_ongoing_of_repetition hr ho
      | none => exact result_ne_ongoing_of_declarationWin hr hd ho
    · cases hr : g.repetition with
      | some r => exact result_ne_ongoing_of_repetition hr ho
      | none =>
        by_cases hd : g.pos.declarationWin g.pos.side = true
        · exact result_ne_ongoing_of_declarationWin hr hd ho
        · have hd' : g.pos.declarationWin g.pos.side = false := by
            cases hhd : g.pos.declarationWin g.pos.side <;> simp_all
          exact result_ne_ongoing_of_mate hr hd' hm ho

end Game
end Shogi
