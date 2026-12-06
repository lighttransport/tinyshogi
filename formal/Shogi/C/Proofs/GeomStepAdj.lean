import Shogi.C.Proofs.FastPath
namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C Shogi.Tables

set_option maxRecDepth 100000

def allSteps : List (Int × Int) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1), (-2, -1), (-2, 1), (2, -1), (2, 1)]

theorem stepOffsets_sub (c : Color) (t : PieceType) : ∀ o ∈ stepOffsets c.fwd t, o ∈ allSteps := by
  cases c <;> cases t <;> decide

theorem step_adj_all : ∀ k : Fin 81, ∀ r : Fin 8,
    ((List.range (ray k (rdir r.val)).length).all fun i => (List.range (ray k (rdir r.val)).length).all fun j =>
      decide (j ≤ i + 1) || allSteps.all fun o =>
        ((ray k (rdir r.val)).getD i k).offset o != some ((ray k (rdir r.val)).getD j k)) = true := by
  decide +kernel

end Shogi.C.Proofs
