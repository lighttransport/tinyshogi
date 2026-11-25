import Shogi.C.Model
import Shogi.C.Proofs.Probe1
import Shogi.C.Proofs.PlaySpec
namespace Shogi.C.Proofs
open MiniC Shogi Shogi.C

theorem encodeW_getD_board (p : Position) {w : List UInt8} (x : Square) :
    (encodeW p w).getD x.val 0 = pieceByte (p.pieceAt x) := by
  rw [encodeW_getD_lt100 (w := w) p x.val (by omega)]
  rw [encode_enc]
  exact enc_getD_board p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white) x

theorem encodeW_getD_hand (p : Position) {w : List UInt8} (c : Color) (i : Fin 7) :
    (encodeW p w).getD (81 + 7 * c.idx + i.val) 0 = (p.hand c i).toUInt8 := by
  have hc : c.idx < 2 := by cases c <;> decide
  rw [encodeW_getD_lt100 (w := w) p (81 + 7 * c.idx + i.val) (by omega)]
  rw [encode_enc]
  exact enc_getD_hand p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white) c i

theorem encodeW_side_bytes (p : Position) {w : List UInt8} :
    ((encodeW p w).drop 96).take 4 = le32 p.side.idx := by
  rw [List.take_drop, encodeW_take100 (w := w) p, encode_enc]
  have hs := enc_side p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white)
  rw [List.take_drop] at hs
  exact hs
/-- A 114-byte `enc` block with the 12 implementation bytes replaced by `w`. -/
def blockW (B : Block) (w : List UInt8) : Block := B.take 100 ++ w ++ B.drop 112

def encW (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) (w : List UInt8) : Block :=
  blockW (enc pa h sd kb kw) w

theorem blockW_length {B : Block} (hB : B.length = 114) {w : List UInt8} (hw : w.length = 12) :
    (blockW B w).length = 114 := by
  simp [blockW, hB, hw]

theorem blockW_set_lt100 {B : Block} (hB : B.length = 114) {w : List UInt8} (hw : w.length = 12)
    (o : Nat) (v : UInt8) (ho : o < 100) :
    (blockW B w).set o v = blockW (B.set o v) w := by
  unfold blockW
  rw [List.set_append_left o v (by simp [hB, hw]; omega)]
  rw [List.set_append_left o v (by simpa [hB] using ho)]
  rw [List.take_set]
  have hdrop : (B.set o v).drop 112 = B.drop 112 := by
    rw [List.drop_set]
    rw [if_pos (by omega : o < 112)]
  rw [hdrop]


theorem encW_length (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (hw : w.length = 12) :
    (encW pa h sd kb kw w).length = 114 :=
  blockW_length (enc_length pa h sd kb kw) hw

/-- The first 96 bytes and the last 2 bytes of `enc` do not depend on the
    side byte at offset 96..99. -/
theorem enc_take96_color_independent (pa : Square → Option Piece) (h : Color → Fin 7 → Nat)
    (sd sd' : Color) (kb kw : UInt8) :
    (enc pa h sd kb kw).take 96 = (enc pa h sd' kb kw).take 96 := by
  unfold enc
  repeat rw [List.take_append]
  simp [le32]

theorem enc_drop112_color_independent (pa : Square → Option Piece) (h : Color → Fin 7 → Nat)
    (sd sd' : Color) (kb kw : UInt8) :
    (enc pa h sd kb kw).drop 112 = (enc pa h sd' kb kw).drop 112 := by
  unfold enc
  repeat rw [List.drop_append]
  simp [le32]

theorem encodeW_encW (p : Position) {w : List UInt8} :
    encodeW p w = encW p.pieceAt p.hand p.side (kingByte p .black) (kingByte p .white) w := by
  unfold encodeW encW blockW
  rw [encode_enc]

theorem encW_of_enc_eq_encodeW (q : Position) (pa : Square → Option Piece)
    (h : Color → Fin 7 → Nat) (sd : Color) (kb kw : UInt8) {w : List UInt8}
    (heq : enc pa h sd kb kw = encode q) :
    encW pa h sd kb kw w = encodeW q w := by
  unfold encW encodeW blockW
  rw [heq]

theorem encW_take100 (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} :
    (encW pa h sd kb kw w).take 100 = (enc pa h sd kb kw).take 100 := by
  have hlen : (enc pa h sd kb kw).length = 114 := enc_length pa h sd kb kw
  simp [encW, blockW, hlen, List.take_left]

theorem encW_getD_lt100 (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (o : Nat) (ho : o < 100) :
    (encW pa h sd kb kw w).getD o 0 = (enc pa h sd kb kw).getD o 0 := by
  have hkt : (enc pa h sd kb kw).getD o 0 = ((enc pa h sd kb kw).take 100).getD o 0 := by
    simp [List.getD_eq_getElem?_getD, ho]
  rw [hkt, ← encW_take100 (w := w) pa h sd kb kw]
  simp [List.getD_eq_getElem?_getD, ho]

theorem encW_getD_boardG (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (x : Square) :
    (encW pa h sd kb kw w).getD x.val 0 = pieceByte (pa x) := by
  rw [encW_getD_lt100 pa h sd kb kw x.val (by omega)]
  exact enc_getD_board pa h sd kb kw x

theorem encW_getD_handG (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (c : Color) (i : Fin 7) :
    (encW pa h sd kb kw w).getD (81 + 7 * c.idx + i.val) 0 = (h c i).toUInt8 := by
  have hc : c.idx < 2 := by cases c <;> decide
  rw [encW_getD_lt100 pa h sd kb kw (81 + 7 * c.idx + i.val) (by omega)]
  exact enc_getD_hand pa h sd kb kw c i

theorem encW_side_bytesG (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} :
    ((encW pa h sd kb kw w).drop 96).take 4 = le32 sd.idx := by
  rw [List.take_drop, encW_take100 pa h sd kb kw]
  have hs := enc_side pa h sd kb kw
  rw [List.take_drop] at hs
  exact hs

theorem blockW_set_ge112 {B : Block} (hB : B.length = 114) {w : List UInt8} (hw : w.length = 12)
    (o : Nat) (v : UInt8) (ho : 112 ≤ o) :
    (blockW B w).set o v = blockW (B.set o v) w := by
  unfold blockW
  rw [List.set_append_right o v (by simp [hB, hw, ho])]
  rw [List.take_set]
  have ht : (B.take 100).set o v = B.take 100 := by
    rw [List.set_eq_take_append_cons_drop]
    rw [if_neg]
    simp [hB] at ho ⊢
    omega
  rw [ht]
  rw [List.drop_set]
  simp only [if_neg (by omega : ¬ o < 112)]
  simp [hB, hw]

theorem encW_set_side (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd sd' : Color)
    (kb kw : UInt8) {w : List UInt8} (hw : w.length = 12) :
    (encW pa h sd kb kw w).take 96 ++ encodeLE 4 sd'.idx ++ (encW pa h sd kb kw w).drop 100 =
      encW pa h sd' kb kw w := by
  have hside : ((enc pa h sd' kb kw).take 100).drop 96 = encodeLE 4 sd'.idx := by
    rw [← List.take_drop (i := 4) (j := 96) (l := enc pa h sd' kb kw)]
    simpa [le32, encodeLE, Nat.div_div_eq_div_mul] using enc_side pa h sd' kb kw
  have ht100 : (enc pa h sd' kb kw).take 100 =
      (enc pa h sd' kb kw).take 96 ++ encodeLE 4 sd'.idx := by
    rw [← List.take_append_drop 96 ((enc pa h sd' kb kw).take 100)]
    rw [List.take_take]
    rw [hside]
    simp
  unfold encW blockW
  have hE := enc_length pa h sd kb kw
  rw [List.take_append_of_le_length (l₁ := (enc pa h sd kb kw).take 100 ++ w)
    (l₂ := (enc pa h sd kb kw).drop 112) (i := 96) (by simp [hw, hE])]
  rw [List.drop_append_of_le_length (l₁ := (enc pa h sd kb kw).take 100 ++ w)
    (l₂ := (enc pa h sd kb kw).drop 112) (i := 100) (by simp [hw, hE])]
  rw [List.take_append_of_le_length (l₁ := (enc pa h sd kb kw).take 100)
    (l₂ := w) (i := 96) (by simp [hE])]
  rw [List.drop_append_of_le_length (l₁ := (enc pa h sd kb kw).take 100)
    (l₂ := w) (i := 100) (by simp [hE])]
  rw [List.take_take]
  rw [List.drop_take]
  simp
  rw [ht100]
  rw [enc_take96_color_independent pa h sd sd' kb kw]
  rw [enc_drop112_color_independent pa h sd' sd kb kw]
  simp

theorem encW_set_king (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (hw : w.length = 12) (c : Color) (v : UInt8) :
    ((encW pa h sd kb kw w).set (112 + c.idx) v) =
      encW pa h sd (if c = .black then v else kb) (if c = .white then v else kw) w := by
  unfold encW
  rw [blockW_set_ge112 (B := enc pa h sd kb kw) (by simp [enc_length]) (w := w) hw
    (112 + c.idx) v (by omega)]
  cases c <;> rw [enc_set_king pa h sd kb kw] <;> simp

theorem encW_set_handG (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (hw : w.length = 12) (c : Color) (i : Fin 7) (n : Nat) :
    ((encW pa h sd kb kw w).set (81 + 7 * c.idx + i.val) n.toUInt8) =
      encW pa (hupd h c i n) sd kb kw w := by
  unfold encW
  have hc : c.idx < 2 := by cases c <;> decide
  rw [blockW_set_lt100 (B := enc pa h sd kb kw) (by simp [enc_length]) (w := w) hw
    (81 + 7 * c.idx + i.val) n.toUInt8 (by omega)]
  rw [enc_set_hand pa h sd kb kw c i n]

theorem encW_set_boardG (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) {w : List UInt8} (hw : w.length = 12) (x : Square) (v : Option Piece) :
    ((encW pa h sd kb kw w).set x.val (pieceByte v)) =
      encW (fun y => if y = x then v else pa y) h sd kb kw w := by
  unfold encW
  rw [blockW_set_lt100 (B := enc pa h sd kb kw) (by simp [enc_length]) (w := w) hw
    x.val (pieceByte v) (by omega)]
  rw [enc_set_board pa h sd kb kw x v]


theorem encW_congr {pa1 pa2 : Square → Option Piece} {h1 h2 : Color → Fin 7 → Nat} {sd : Color}
    {kb1 kw1 kb2 kw2 : UInt8} {w : List UInt8}
    (hp : ∀ y, pa1 y = pa2 y) (hh : ∀ c i, (h1 c i).toUInt8 = (h2 c i).toUInt8)
    (hb : kb1 = kb2) (hw : kw1 = kw2) :
    encW pa1 h1 sd kb1 kw1 w = encW pa2 h2 sd kb2 kw2 w := by
  unfold encW blockW enc
  have e1 : (fun s => pieceByte (pa1 s)) = (fun s => pieceByte (pa2 s)) := funext fun y => by rw [hp y]
  have e2 : (fun i => (h1 .black i).toUInt8) = (fun i => (h2 .black i).toUInt8) := funext fun i => hh _ _
  have e3 : (fun i => (h1 .white i).toUInt8) = (fun i => (h2 .white i).toUInt8) := funext fun i => hh _ _
  rw [e1, e2, e3, hb, hw]

theorem encodeW_play_normal (p : Position) (hS : p.Shaped) (hK : KingsUnique p)
    {s d : Square} {pr : Bool} {pc : Piece} (hpc : p.pieceAt s = some pc)
    (hcol : pc.color = p.side) (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) {w : List UInt8} :
    encodeW (p.play (.normal s d pr)) w =
      encW (fun y => if y = d then some (movedPiece p.side pc pr) else if y = s then none else p.pieceAt y)
        (handsAfter p d) p.side.opp
        (kbOf (kingAfter p s d pc .black)) (kbOf (kingAfter p s d pc .white)) w := by
  symm
  apply encW_of_enc_eq_encodeW
  exact (encode_play_normal p hS hK hpc hcol hd).symm

theorem encodeW_play_drop (p : Position) (hS : p.Shaped) {t : PieceType} {d : Square} {i : Fin 7}
    (hi : t.handIndex = some i) (hd : p.pieceAt d = none) {w : List UInt8} :
    encodeW (p.play (.drop t d)) w =
      encW (fun y => if y = d then some (⟨p.side, t⟩ : Piece) else p.pieceAt y)
        (hupd p.hand p.side i (p.hand p.side i - 1)) p.side.opp
        (kingByte p .black) (kingByte p .white) w := by
  symm
  apply encW_of_enc_eq_encodeW
  exact (encode_play_drop p hS hi hd).symm

theorem encW_self (pa : Square → Option Piece) (h : Color → Fin 7 → Nat) (sd : Color)
    (kb kw : UInt8) :
    encW pa h sd kb kw (((enc pa h sd kb kw).drop 100).take 12) = enc pa h sd kb kw := by
  unfold encW blockW
  let E := enc pa h sd kb kw
  have hd : (E.drop 100).drop 12 = E.drop 112 := by
    rw [List.drop_drop]
  calc
    E.take 100 ++ (E.drop 100).take 12 ++ E.drop 112
        = E.take 100 ++ ((E.drop 100).take 12 ++ (E.drop 100).drop 12) := by
            rw [← hd, List.append_assoc]
    _ = E.take 100 ++ E.drop 100 := by rw [List.take_append_drop]
    _ = E := List.take_append_drop 100 E

end Shogi.C.Proofs
