import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir0
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir1
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir2
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir3
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir4
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir5
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir6
import Shogi.C.Proofs.Fid18GeomAuxSquareRayMemDir7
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
:= by
  intro f t r hf ht
  have hlt : r.val < 8 := r.isLt
  have hc : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hr : r = (0 : Fin 8) := Fin.ext h0
    subst hr
    exact ray_mem_dir_0 f t hf ht
  · have hr : r = (1 : Fin 8) := Fin.ext h1
    subst hr
    exact ray_mem_dir_1 f t hf ht
  · have hr : r = (2 : Fin 8) := Fin.ext h2
    subst hr
    exact ray_mem_dir_2 f t hf ht
  · have hr : r = (3 : Fin 8) := Fin.ext h3
    subst hr
    exact ray_mem_dir_3 f t hf ht
  · have hr : r = (4 : Fin 8) := Fin.ext h4
    subst hr
    exact ray_mem_dir_4 f t hf ht
  · have hr : r = (5 : Fin 8) := Fin.ext h5
    subst hr
    exact ray_mem_dir_5 f t hf ht
  · have hr : r = (6 : Fin 8) := Fin.ext h6
    subst hr
    exact ray_mem_dir_6 f t hf ht
  · have hr : r = (7 : Fin 8) := Fin.ext h7
    subst hr
    exact ray_mem_dir_7 f t hf ht

end Shogi.C.Proofs
