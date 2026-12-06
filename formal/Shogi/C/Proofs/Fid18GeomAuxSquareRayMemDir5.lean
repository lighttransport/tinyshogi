import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem ray_mem_dir_5 : ∀ (f t : Square),
  f ≠ t → t ∈ ray f (rdir (5 : Fin 8).val) →
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let dd := rdir (5 : Fin 8).val
  (dd.1 = 0 → dr = 0) ∧ (dd.2 = 0 → dc = 0) ∧
  (dd.1 ≠ 0 → dd.2 ≠ 0 → (if dr < 0 then -dr else dr) = (if dc < 0 then -dc else dc)) ∧
  (dd.1 * dr > 0 ∨ dd.1 = 0) ∧ (dd.2 * dc > 0 ∨ dd.2 = 0)
:= by decide +kernel

end Shogi.C.Proofs
