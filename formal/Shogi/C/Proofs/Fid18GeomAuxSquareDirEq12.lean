import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem dir_eq_1_2 : ∀ (f t : Square), f ≠ t →
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let rs : Int := if dr > 0 then 1 else if dr < 0 then -1 else 0
  let cs : Int := if dc > 0 then 1 else if dc < 0 then -1 else 0
  t ∈ ray f (((1 : Fin 3).val : Int) - 1, ((2 : Fin 3).val : Int) - 1) →
  (((1 : Fin 3).val : Int) - 1, ((2 : Fin 3).val : Int) - 1) = (rs, cs)
:= by decide +kernel

end Shogi.C.Proofs
