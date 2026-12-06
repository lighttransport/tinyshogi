import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem ray_mem_geom_finite : ∀ (f t : Square) (r : Fin 8),
  f ≠ t → t ∈ ray f (rdir r.val) →
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let d := rdir r.val
  (d.1 = 0 → dr = 0) ∧ (d.2 = 0 → dc = 0) ∧
  (d.1 ≠ 0 → d.2 ≠ 0 → (if dr < 0 then -dr else dr) = (if dc < 0 then -dc else dc)) ∧
  (d.1 * dr > 0 ∨ d.1 = 0) ∧ (d.2 * dc > 0 ∨ d.2 = 0)
:= by decide +kernel

end Shogi.C.Proofs
