import Shogi.C.Proofs.Fid18Guard
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C Shogi.C.Proofs

def guardExpr : Expr := (.un .lnot ⟨32, true⟩ (.lor (.lor (.land (.cast ⟨32, true⟩ (.var 15)) (.lor (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 4)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 6)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 4)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 13)))))) (.land (.cast ⟨32, true⟩ (.var 16)) (.lor (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 4)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 4)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 14))))))) (.land (.land (.bin .eq (some ⟨32, true⟩) (.var 9) (.const (.int ⟨32, true⟩ 0))) (.bin .gt (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩) (.var 6) (.var 12)) (.const (.int ⟨32, true⟩ 0)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 4)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))))))

def guardState (ty : Nat) (dr dc fwd : Int) (diag straight : Nat) : State :=
  ⟨(fun i => match i with
      | 4 => some (u32 ty) | 6 => some (i32 dr) | 9 => some (i32 dc)
      | 12 => some (i32 fwd) | 15 => some (u8 diag) | 16 => some (u8 straight)
      | _ => none), (fun _ => none), false⟩

def evalSig (r : Res Val) : Option (IntTy × Nat) := match r with | .ok (.int t n) => some (t,n) | _ => none

def guardSpec (ty : Nat) (dr dc fwd : Int) (diag straight : Nat) : Nat :=
  let v := (decide (diag != 0) && decide (ty = 6 ∨ ty = 13)) ||
           (decide (straight != 0) && decide (ty = 7 ∨ ty = 14)) ||
           (decide (dc = 0) && decide (dr * fwd > 0) && decide (ty = 2))
  if v then 0 else 1


#eval evalSig (evalExpr Gen.prog 12 (guardState 6 1 1 1 1 1) guardExpr)
#eval guardSpec 6 1 1 1 1 1
#eval evalSig (evalExpr Gen.prog 12 (guardState 0 1 1 1 1 1) guardExpr)
#eval guardSpec 0 1 1 1 1 1

def absI (z : Int) : Int := if z < 0 then -z else z

def set15expr : Expr := .cast ⟨8,false⟩ (.bin .ne (some ⟨32,true⟩)
  (.bin .eq (some ⟨32,true⟩)
    (.cond (.bin .lt (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 0))) (.un .neg ⟨32,true⟩ (.var 6)) (.var 6))
    (.cond (.bin .lt (some ⟨32,true⟩) (.var 9) (.const (.int ⟨32,true⟩ 0))) (.un .neg ⟨32,true⟩ (.var 9)) (.var 9)))
  (.const (.int ⟨32,true⟩ 0)))

def sTest (dr dc : Int) : State :=
  ⟨fun i => if i = 6 then some (i32 dr) else if i = 9 then some (i32 dc) else none, (fun _ => none), false⟩

def set16expr : Expr := .cast ⟨8,false⟩ (.bin .ne (some ⟨32,true⟩)
  (.lor (.bin .eq (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 0)))
        (.bin .eq (some ⟨32,true⟩) (.var 9) (.const (.int ⟨32,true⟩ 0))))
  (.const (.int ⟨32,true⟩ 0)))

def ptByCode (n : Nat) : PieceType :=
  if n = 1 then .pawn else if n = 2 then .lance else if n = 3 then .knight
  else if n = 4 then .silver else if n = 5 then .gold else if n = 6 then .bishop
  else if n = 7 then .rook else if n = 8 then .king else if n = 9 then .proPawn
  else if n = 10 then .proLance else if n = 11 then .proKnight else if n = 12 then .proSilver
  else if n = 13 then .horse else .dragon


def signExpr (i : Nat) : Expr := .bin .sub (some ⟨32,true⟩)
  (.bin .gt (some ⟨32,true⟩) (.var i) (.const (.int ⟨32,true⟩ 0)))
  (.bin .lt (some ⟨32,true⟩) (.var i) (.const (.int ⟨32,true⟩ 0)))

def sSign (z : Int) : State :=
  ⟨(fun j => if j = 6 then some (i32 z) else none), (fun _ => none), false⟩


end Shogi.C.Proofs
