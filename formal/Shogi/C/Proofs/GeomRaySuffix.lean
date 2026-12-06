import Shogi.C.Proofs.FastPath
namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C Shogi.Tables

set_option maxRecDepth 100000

theorem ray_suffix_all : ∀ k : Fin 81, ∀ r : Fin 8,
    ((List.range (ray k (rdir r.val)).length).all fun i =>
      ray ((ray k (rdir r.val)).getD i k) (rdir r.val) == (ray k (rdir r.val)).drop (i + 1)) = true := by
  decide +kernel

end Shogi.C.Proofs
