import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq00
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq01
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq02
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq10
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq11
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq12
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq20
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq21
import Shogi.C.Proofs.Fid18GeomAuxSquareDirEq22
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
:= by
  intro f t d1 d2 hf
  have h10 : d1.val = 0 ∨ d1.val = 1 ∨ d1.val = 2 := by omega
  have h20 : d2.val = 0 ∨ d2.val = 1 ∨ d2.val = 2 := by omega
  rcases h10 with h10 | h11 | h12 <;> rcases h20 with h20 | h21 | h22
  · have e1 : d1 = (0 : Fin 3) := Fin.ext h10
    have e2 : d2 = (0 : Fin 3) := Fin.ext h20
    subst e1
    subst e2
    exact dir_eq_0_0 f t hf
  · have e1 : d1 = (0 : Fin 3) := Fin.ext h10
    have e2 : d2 = (1 : Fin 3) := Fin.ext h21
    subst e1
    subst e2
    exact dir_eq_0_1 f t hf
  · have e1 : d1 = (0 : Fin 3) := Fin.ext h10
    have e2 : d2 = (2 : Fin 3) := Fin.ext h22
    subst e1
    subst e2
    exact dir_eq_0_2 f t hf
  · have e1 : d1 = (1 : Fin 3) := Fin.ext h11
    have e2 : d2 = (0 : Fin 3) := Fin.ext h20
    subst e1
    subst e2
    exact dir_eq_1_0 f t hf
  · have e1 : d1 = (1 : Fin 3) := Fin.ext h11
    have e2 : d2 = (1 : Fin 3) := Fin.ext h21
    subst e1
    subst e2
    exact dir_eq_1_1 f t hf
  · have e1 : d1 = (1 : Fin 3) := Fin.ext h11
    have e2 : d2 = (2 : Fin 3) := Fin.ext h22
    subst e1
    subst e2
    exact dir_eq_1_2 f t hf
  · have e1 : d1 = (2 : Fin 3) := Fin.ext h12
    have e2 : d2 = (0 : Fin 3) := Fin.ext h20
    subst e1
    subst e2
    exact dir_eq_2_0 f t hf
  · have e1 : d1 = (2 : Fin 3) := Fin.ext h12
    have e2 : d2 = (1 : Fin 3) := Fin.ext h21
    subst e1
    subst e2
    exact dir_eq_2_1 f t hf
  · have e1 : d1 = (2 : Fin 3) := Fin.ext h12
    have e2 : d2 = (2 : Fin 3) := Fin.ext h22
    subst e1
    subst e2
    exact dir_eq_2_2 f t hf

end Shogi.C.Proofs
