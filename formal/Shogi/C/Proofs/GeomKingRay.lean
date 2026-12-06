import Shogi.C.Proofs.FastPath
namespace Shogi.C.Proofs
variable {posBlock : Nat}
open MiniC Shogi Shogi.C Shogi.Tables

set_option maxRecDepth 100000

theorem sameKingRay_ray : ∀ k : Fin 81, ∀ r : Fin 8,
    (ray k (rdir r.val)).all (fun s => (List.finRange 81).all (fun d =>
      !sameKingRay k s d || (ray k (rdir r.val)).contains d)) = true := by
  decide +kernel

end Shogi.C.Proofs
