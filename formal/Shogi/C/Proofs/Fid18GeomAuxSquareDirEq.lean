import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

set_option maxRecDepth 100000

theorem slide_dir_eq_of_mem : ∀ (f t : Square) (d1 d2 : Fin 3), f ≠ t →
  let dr : Int := (t.row : Int) - f.row
  let dc : Int := (t.col : Int) - f.col
  let rs : Int := if dr > 0 then 1 else if dr < 0 then -1 else 0
  let cs : Int := if dc > 0 then 1 else if dc < 0 then -1 else 0
  t ∈ ray f (((d1.val : Int) - 1), ((d2.val : Int) - 1)) →
  (((d1.val : Int) - 1), ((d2.val : Int) - 1)) = (rs, cs)
:= by decide +kernel

end Shogi.C.Proofs
