/-
  R5 fid 41: block-level composition of a normal move's byte stores.

  The branch writes the hand byte (captures), clears `src`; the tail sets `dst`
  to the moved piece and flips the side.  `encodeW_play_normal_nocap` (in
  `MakeMoveTail5Final`) and `encodeW_play_normal_cap` (here) turn that write
  chain into `encodeW (p.play m) w`.  The king case is
  `encodeW_play_normal_king_board` in `MakeMoveTail5King`.
-/
import Shogi.C.Proofs.MakeMoveTail5King
import Shogi.C.Proofs.MakeMoveTail5Final
import Shogi.C.Proofs.MakeMoveNull
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- The branch block of a capturing normal move: hand byte, `src` clear, `dst`
    set to the moved piece and the side flip. -/
theorem encodeW_play_normal_cap {p : Position} {w T : List UInt8} {i : Fin 7}
    {n : Nat} {s d : Square} {pc r : Piece} {pr : Bool}
    (hS : p.Shaped) (hpc : p.pieceAt s = some pc)
    (hpd : p.pieceAt d = some r) (hhand : r.type.unpromote.handIndex = some i)
    (hn : n = p.hand p.side i + 1) (hn256 : n < 256)
    (hk : (movedPiece p.side pc pr).type ≠ .king)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnsd : s ≠ d) :
    (wr1 (wr1 (wr1 (encodeW p w ++ T) (81 + 7 * p.side.idx + i.val) n.toUInt8)
        s.val 0) d.val (pieceByte (some (movedPiece p.side pc pr)))).take 96 ++
      le32 (p.side.opp).idx ++
      (wr1 (wr1 (wr1 (encodeW p w ++ T) (81 + 7 * p.side.idx + i.val) n.toUInt8)
        s.val 0) d.val (pieceByte (some (movedPiece p.side pc pr)))).drop 100
      = encodeW (p.play (.normal s d pr)) w ++ T := by
  have hpcK : pc.type ≠ .king := by
    intro h
    apply hk
    simp only [movedPiece]
    cases pr <;> simp [h, promote_king]
  have hs : ∀ c', p.pieceAt s ≠ some (⟨c', .king⟩ : Piece) := by
    intro c' e
    rw [hpc] at e
    have hpce : pc = ⟨c', .king⟩ := Option.some.inj e
    exact hpcK (by rw [hpce])
  let p1 : Position :=
    { p with hands := p.hands.set p.side i n, board := Position.setSq p.board s none }
  have hS1 : p1.board.length = 81 := by simp [p1, setSq_length, hS.1]
  have h1 : wr1 (wr1 (encodeW p w ++ T) (81 + 7 * p.side.idx + i.val) n.toUInt8) s.val 0
      = encodeW p1 w ++ T := by
    simpa [wr1, p1] using encodeW_hand_clear (p := p) (w := w) (T := T) (c := p.side)
      (i := i) (n := n) (s := s) hS hn256 hs
  have hpd1 : p1.pieceAt d = p.pieceAt d := by
    simp only [p1, Position.pieceAt, Position.setSq, List.getD_eq_getElem?_getD,
      List.getElem?_set]
    rw [ite_eq_right (show ¬ s.val = d.val from fun h => hnsd (Fin.ext h))]
  have hd1 : ∀ c', p1.pieceAt d ≠ some (⟨c', .king⟩ : Piece) := by
    intro c' e
    exact hd c' (by rw [← hpd1]; exact e)
  let p2 : Position :=
    { p1 with board := Position.setSq p1.board d (some (movedPiece p.side pc pr)) }
  have h2 : wr1 (encodeW p1 w ++ T) d.val (pieceByte (some (movedPiece p.side pc pr)))
      = encodeW p2 w ++ T := by
    simpa only [wr1] using encodeW_set_piece (p := p1) (w := w) (T := T) (s := d)
      (pc := movedPiece p.side pc pr) hS1 hk hd1
  have h3 : (encodeW p2 w ++ T).take 96 ++ le32 (p.side.opp).idx ++ (encodeW p2 w ++ T).drop 100
      = encodeW { p2 with side := p.side.opp } w ++ T :=
    encodeW_side p2 w T (p.side.opp)
  rw [h1, h2, h3]
  have hpos : ({ p2 with side := p.side.opp } : Position) =
      { p.play (.normal s d pr) with moveNumber := p.moveNumber } := by
    simp only [p1, p2, Position.play, hpc, hpd, hhand, hn, movedPiece]
  rw [hpos, encodeW_moveNumber]

theorem encodeW_play_normal_king {p : Position} {w T : List UInt8} {s d : Square} {pc : Piece}
    {pr : Bool} (hS : p.Shaped) (hK : KingsUnique p) (hpc : p.pieceAt s = some pc)
    (hcol : pc.color = p.side) (hk : pc.type = .king)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnes : p.pieceAt d = none)
    (hw : w.length = 12) :
    (wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8).take 96 ++
      le32 (p.side.opp).idx ++
      (wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8).drop 100
      = encodeW (p.play (.normal s d pr)) w ++ T := by
  have hmv : movedPiece p.side pc pr = pc := by
    obtain ⟨c, t⟩ := pc
    have hc : p.side = c := hcol.symm
    have ht : t = .king := hk
    cases pr
    · simp [movedPiece, hc]
    · simp [movedPiece, hc, ht, promote_king]
  let q : Position := { p with board := Position.setSq (Position.setSq p.board s none) d (some pc) }
  have h1' : wr1 (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val (pieceByte (some pc)))
        (112 + pc.color.idx) d.val.toUInt8 = encodeW q w ++ T :=
    encodeW_play_normal_king_board (p := p) (w := w) (T := T) (s := s) (d := d)
      (pc := pc) hS hK hpc hcol hk hd hw
  have h2 : (encodeW q w ++ T).take 96 ++ le32 (p.side.opp).idx ++ (encodeW q w ++ T).drop 100
      = encodeW { q with side := p.side.opp } w ++ T :=
    encodeW_side q w T (p.side.opp)
  rw [h1', h2]
  have hpos : ({ q with side := p.side.opp } : Position) =
      { p.play (.normal s d pr) with moveNumber := p.moveNumber } := by
    simp only [q, Position.play, hpc, hnes]
    rw [show ({ color := p.side, type := if pr = true then pc.type.promote else pc.type } : Piece) = pc
      from hmv]
  rw [hpos, encodeW_moveNumber]

theorem encodeLE_one_toUInt8 (n : Nat) (h : n < 256) : encodeLE 1 n = [n.toUInt8] := by
  simp [encodeLE, Nat.mod_eq_of_lt h]

theorem encodeLE_one_u8 (b : UInt8) : encodeLE 1 b.toNat = [b] := by
  rw [encodeLE_one_toUInt8 _ b.toNat_lt]
  simp

theorem encodeLE_len4 (n : Nat) : (encodeLE 4 n).length = 4 := by simp [encodeLE]
theorem encodeLE_len8 (n : Nat) : (encodeLE 8 n).length = 8 := by simp [encodeLE]

/-- A one-byte board store keeps the `encodeW` shape. -/
theorem write_encodeW_board {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    {d : Square} {v : Option Piece}
    (h : M posBlock = some (encodeW p w ++ T)) (hS : p.board.length = 81)
    (hkb : kingByte { p with board := Position.setSq p.board d v } .black = kingByte p .black)
    (hkw : kingByte { p with board := Position.setSq p.board d v } .white = kingByte p .white) :
    ∃ T', (M.write posBlock d.val (encodeLE 1 (pieceByte v).toNat)) posBlock =
      some (encodeW { p with board := Position.setSq p.board d v } w ++ T') := by
  refine ⟨T, ?_⟩
  rw [write_some2 posBlock d.val _ h, encodeLE_one_u8]
  simp only [List.length_cons, List.length_nil]
  exact congrArg some (encodeW_board (p := p) (w := w) (T := T) (d := d) (v := v) hS hkb hkw)

/-- The 4-byte side store keeps the `encodeW` shape. -/
theorem write_encodeW_side {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (h : M posBlock = some (encodeW p w ++ T)) (c : Color) :
    ∃ T', (M.write posBlock 96 (encodeLE 4 c.idx)) posBlock =
      some (encodeW { p with side := c } w ++ T') := by
  refine ⟨T, ?_⟩
  rw [write_some2 posBlock 96 _ h, encodeLE_len4]
  rw [show (96 + 4 : Nat) = 100 by rfl]
  rw [← le32_eq_encodeLE]
  exact congrArg some (encodeW_side p w T c)

/-- The 12-byte move-number/hash store keeps the `encodeW` shape. -/
theorem write_encodeW_mn_hash {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (h : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) (mn hash : Nat) :
    ∃ T', (M.write posBlock 100 (encodeLE 4 mn ++ encodeLE 8 hash)) posBlock =
      some (encodeW p (encodeLE 4 mn ++ encodeLE 8 hash) ++ T') := by
  refine ⟨T, ?_⟩
  rw [write_some2 posBlock 100 _ h, List.length_append, encodeLE_len4, encodeLE_len8]
  rw [← List.append_assoc]
  exact congrArg some (encodeW_mn_hash p w T hw mn hash)

/-- The 1-byte king-square store at `112 + c.idx` keeps the `encW` shape. -/
theorem write_encW_king {M : Mem} {posBlock : Nat} {pa : Square → Option Piece}
    {h : Color → Fin 7 → Nat} {sd : Color} {kb kw : UInt8} {w T : List UInt8}
    (hpos : M posBlock = some (encW pa h sd kb kw w ++ T)) (hw : w.length = 12)
    (c : Color) (b : UInt8) :
    (M.write posBlock (112 + c.idx) (encodeLE 1 b.toNat)) posBlock =
      some (encW pa h sd (if c = .black then b else kb) (if c = .white then b else kw) w ++ T) := by
  rw [write_some2 posBlock (112 + c.idx) _ hpos, encodeLE_one_u8]
  simp only [List.length_cons, List.length_nil]
  show some (wr1 (encW pa h sd kb kw w ++ T) (112 + c.idx) b) =
    some (encW pa h sd (if c = .black then b else kb) (if c = .white then b else kw) w ++ T)
  have hc : c.idx < 2 := by cases c <;> decide
  rw [wr1_eq_set _ _ _ (by rw [List.length_append, encW_length pa h sd kb kw hw]; omega)]
  rw [List.set_append_left _ _ (by rw [encW_length pa h sd kb kw hw]; omega)]
  rw [encW_set_king pa h sd kb kw hw c b]


/-- The 4-byte move-number store at 100 rewrites the first four of the twelve
    implementation bytes. -/
theorem write_encodeW_mn {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (h : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) (mn : Nat) :
    ∃ T', (M.write posBlock 100 (encodeLE 4 mn)) posBlock =
      some (encodeW p (encodeLE 4 mn ++ w.drop 4) ++ T') := by
  refine ⟨T, ?_⟩
  rw [write_some2 posBlock 100 _ h, encodeLE_len4]
  simp [encodeW, encode_length, hw, List.drop_append, List.length_take, List.length_drop,
    List.append_assoc]

/-- Taking `m` bytes of `(A ++ w) ++ D` when `m` falls inside `w`. -/
theorem take_mid (A w D : Block) (o m : Nat) (hA : A.length = o)
    (hm1 : o ≤ m) (hm2 : m ≤ o + w.length) :
    ((A ++ w) ++ D).take m = A ++ w.take (m - o) := by
  rw [List.take_append]
  rw [show (A ++ w).take m = A ++ w.take (m - A.length) by
    rw [List.take_append]
    have hAm : A.take m = A := List.take_of_length_le (by omega)
    rw [hAm]]
  rw [show m - A.length = m - o by rw [hA]]
  rw [show D.take (m - (A ++ w).length) = [] by
    rw [show m - (A ++ w).length = 0 by simp [hA]; omega]; simp]
  simp

/-- Dropping `m` bytes of `(A ++ w) ++ D` when `m` falls inside `w`. -/
theorem drop_mid (A w D : Block) (o m : Nat) (hA : A.length = o)
    (hm1 : o ≤ m) (hm2 : m ≤ o + w.length) :
    ((A ++ w) ++ D).drop m = w.drop (m - o) ++ D := by
  rw [List.drop_append]
  rw [show (A ++ w).drop m = w.drop (m - A.length) by
    rw [List.drop_append]
    rw [show A.drop m = [] by rw [List.drop_eq_nil_of_le]; omega]
    simp]
  rw [show m - A.length = m - o by rw [hA]]
  rw [show m - (A ++ w).length = 0 by simp [hA]; omega, List.drop_zero]

/-- The 8-byte hash store at 104 rewrites the last eight of the twelve
    implementation bytes. -/
theorem write_encodeW_hash {M : Mem} {posBlock : Nat} {p : Position} {w T : List UInt8}
    (h : M posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) (hash : Nat) :
    ∃ T', (M.write posBlock 104 (encodeLE 8 hash)) posBlock =
      some (encodeW p (w.take 4 ++ encodeLE 8 hash) ++ T') := by
  refine ⟨T, ?_⟩
  rw [write_some2 posBlock 104 _ h, encodeLE_len8]
  have hA : ((encode p).take 100).length = 100 := by
    rw [List.length_take, encode_length, Nat.min_eq_left (by omega)]
  have hB : (encodeW p w ++ T) = ((encode p).take 100 ++ w) ++ ((encode p).drop 112 ++ T) := by
    rw [encodeW, List.append_assoc]
  rw [hB]
  rw [take_mid (A := (encode p).take 100) (w := w) (D := (encode p).drop 112 ++ T) 100 104
    hA (by omega) (by omega)]
  rw [drop_mid (A := (encode p).take 100) (w := w) (D := (encode p).drop 112 ++ T) 100 112
    hA (by omega) (by omega)]
  rw [show 104 - 100 = 4 by omega, show 112 - 100 = 12 by omega,
    show 12 = w.length by omega, List.drop_length, List.nil_append]
  simp only [encodeW, List.append_assoc]

theorem mmT5FS'_encodeW_cap {s : State} {posBlock dst cidx side mn nh qc tc : Nat}
    {p : Position} {w T : List UInt8} {i : Fin 7} {n : Nat}
    {src d : Square} {pc r : Piece} {pr : Bool}
    (hblk : s.mem posBlock = some (wr1 (wr1 (encodeW p w ++ T)
      (81 + 7 * p.side.idx + i.val) n.toUInt8) src.val 0))
    (hS : p.Shaped) (hpc : p.pieceAt src = some pc)
    (hpd : p.pieceAt d = some r) (hhand : r.type.unpromote.handIndex = some i)
    (hn : n = p.hand p.side i + 1) (hn256 : n < 256)
    (hk : (movedPiece p.side pc pr).type ≠ .king)
    (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnsd : src ≠ d)
    (hqc : qc = (pieceByte (some (movedPiece p.side pc pr))).toNat)
    (hdst : dst = d.val) (hside : side = p.side.idx) (hw : w.length = 12) :
    ∃ T', (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW (p.play (.normal src d pr))
        (encodeLE 4 (mn + 1) ++ encodeLE 8 nh) ++ T') := by
  let B : List UInt8 := encodeW p w ++ T
  let pb : UInt8 := pieceByte (some (movedPiece p.side pc pr))
  have hqc' : qc = pb.toNat := hqc
  let M1 : Mem := s.mem.write posBlock dst (encodeLE 1 qc)
  let M2 : Mem := M1.write posBlock 96 (encodeLE 4 (side ^^^ 1))
  have h1 : M1 posBlock =
      some (wr1 (wr1 (wr1 B (81 + 7 * p.side.idx + i.val) n.toUInt8) src.val 0) d.val pb) := by
    change (s.mem.write posBlock dst (encodeLE 1 qc)) posBlock = _
    rw [write_some2 posBlock dst _ hblk, hqc', encodeLE_one_u8, hdst]
    rfl
  have hside' : side ^^^ 1 = p.side.opp.idx := by
    rw [hside, side_opp_idx]
  have h2 : M2 posBlock =
      some ((wr1 (wr1 (wr1 B (81 + 7 * p.side.idx + i.val) n.toUInt8) src.val 0) d.val pb).take 96 ++
        le32 (p.side.opp).idx ++
        (wr1 (wr1 (wr1 B (81 + 7 * p.side.idx + i.val) n.toUInt8) src.val 0) d.val pb).drop 100) := by
    change (M1.write posBlock 96 (encodeLE 4 (side ^^^ 1))) posBlock = _
    rw [write_some2 posBlock 96 _ h1, encodeLE_len4]
    rw [show (96 + 4 : Nat) = 100 by rfl, hside', le32_eq_encodeLE]
  have h3 : M2 posBlock = some (encodeW (p.play (.normal src d pr)) w ++ T) := by
    rw [h2]
    exact congrArg some (encodeW_play_normal_cap (p := p) (w := w) (T := T) (i := i) (n := n)
      (s := src) (d := d) (pc := pc) (r := r) (pr := pr) hS hpc hpd hhand hn hn256 hk hd hnsd)
  obtain ⟨T1, h4⟩ := write_encodeW_mn (M := M2) h3 hw (mn + 1)
  have hw1 : (encodeLE 4 (mn + 1) ++ w.drop 4).length = 12 := by
    rw [List.length_append, encodeLE_len4, List.length_drop, hw]
  obtain ⟨T2, h5⟩ := write_encodeW_hash (M := M2.write posBlock 100 (encodeLE 4 (mn + 1))) h4 hw1 nh
  have htake : (encodeLE 4 (mn + 1) ++ w.drop 4).take 4 = encodeLE 4 (mn + 1) := by
    rw [List.take_append_of_le_length (l₁ := encodeLE 4 (mn + 1)) (i := 4)
      (by simp [encodeLE_len4])]
    exact List.take_of_length_le (by simp [encodeLE_len4])
  refine ⟨T2, ?_⟩
  change ((M2.write posBlock 100 (encodeLE 4 (mn + 1))).write posBlock 104 (encodeLE 8 nh)) posBlock = _
  rw [h5, htake]

theorem mmT5FS'_encodeW_nocap {s : State} {posBlock dst cidx side mn nh qc tc : Nat}
    {p : Position} {w T : List UInt8}
    {src d : Square} {pc : Piece} {pr : Bool}
    (hblk : s.mem posBlock = some (wr1 (encodeW p w ++ T) src.val 0))
    (hS : p.Shaped) (hpc : p.pieceAt src = some pc) (hne : p.pieceAt d = none)
    (hk : (movedPiece p.side pc pr).type ≠ .king)
    (hdk : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnsd : src ≠ d)
    (hqc : qc = (pieceByte (some (movedPiece p.side pc pr))).toNat)
    (hdst : dst = d.val) (hside : side = p.side.idx) (hw : w.length = 12) :
    ∃ T', (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW (p.play (.normal src d pr))
        (encodeLE 4 (mn + 1) ++ encodeLE 8 nh) ++ T') := by
  let B : List UInt8 := encodeW p w ++ T
  let pb : UInt8 := pieceByte (some (movedPiece p.side pc pr))
  have hqc' : qc = pb.toNat := hqc
  let M1 : Mem := s.mem.write posBlock dst (encodeLE 1 qc)
  let M2 : Mem := M1.write posBlock 96 (encodeLE 4 (side ^^^ 1))
  have h1 : M1 posBlock = some (wr1 (wr1 B src.val 0) d.val pb) := by
    change (s.mem.write posBlock dst (encodeLE 1 qc)) posBlock = _
    rw [write_some2 posBlock dst _ hblk, hqc', encodeLE_one_u8, hdst]
    rfl
  have hside' : side ^^^ 1 = p.side.opp.idx := by
    rw [hside, side_opp_idx]
  have h2 : M2 posBlock = some ((wr1 (wr1 B src.val 0) d.val pb).take 96 ++
      le32 (p.side.opp).idx ++ (wr1 (wr1 B src.val 0) d.val pb).drop 100) := by
    change (M1.write posBlock 96 (encodeLE 4 (side ^^^ 1))) posBlock = _
    rw [write_some2 posBlock 96 _ h1, encodeLE_len4]
    rw [show (96 + 4 : Nat) = 100 by rfl, hside', le32_eq_encodeLE]
  have h3 : M2 posBlock = some (encodeW (p.play (.normal src d pr)) w ++ T) := by
    rw [h2]
    exact congrArg some (encodeW_play_normal_nocap (p := p) (w := w) (T := T) (s := src) (d := d)
      (pc := pc) (pr := pr) hS.1 hpc hk hne hdk hnsd)
  obtain ⟨T1, h4⟩ := write_encodeW_mn (M := M2) h3 hw (mn + 1)
  have hw1 : (encodeLE 4 (mn + 1) ++ w.drop 4).length = 12 := by
    rw [List.length_append, encodeLE_len4, List.length_drop, hw]
  obtain ⟨T2, h5⟩ := write_encodeW_hash (M := M2.write posBlock 100 (encodeLE 4 (mn + 1))) h4 hw1 nh
  have htake : (encodeLE 4 (mn + 1) ++ w.drop 4).take 4 = encodeLE 4 (mn + 1) := by
    rw [List.take_append_of_le_length (l₁ := encodeLE 4 (mn + 1)) (i := 4)
      (by simp [encodeLE_len4])]
    exact List.take_of_length_le (by simp [encodeLE_len4])
  refine ⟨T2, ?_⟩
  change ((M2.write posBlock 100 (encodeLE 4 (mn + 1))).write posBlock 104 (encodeLE 8 nh)) posBlock = _
  rw [h5, htake]

theorem mmT5FS_encodeW_king {s : State} {posBlock dst cidx side mn nh qc tc : Nat}
    {p : Position} {w T : List UInt8}
    {src d : Square} {pc : Piece} {pr : Bool}
    (hblk : s.mem posBlock = some (wr1 (encodeW p w ++ T) src.val 0))
    (hS : p.Shaped) (hK : KingsUnique p) (hpc : p.pieceAt src = some pc) (hne : p.pieceAt d = none)
    (hcol : pc.color = p.side) (hk : pc.type = .king)
    (hdk : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩)
    (hqc : qc = (pieceByte (some pc)).toNat)
    (hdst : dst = d.val) (hcidx : cidx = pc.color.idx) (hside : side = p.side.idx)
    (hw : w.length = 12) :
    ∃ T', (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock =
      some (encodeW (p.play (.normal src d pr))
        (encodeLE 4 (mn + 1) ++ encodeLE 8 nh) ++ T') := by
  let B : List UInt8 := encodeW p w ++ T
  let pb : UInt8 := pieceByte (some pc)
  have hqc' : qc = pb.toNat := hqc
  let M1 : Mem := s.mem.write posBlock dst (encodeLE 1 qc)
  let M2 : Mem := M1.write posBlock (112 + cidx) (encodeLE 1 dst)
  let M3 : Mem := M2.write posBlock 96 (encodeLE 4 (side ^^^ 1))
  have h1 : M1 posBlock = some (wr1 (wr1 B src.val 0) d.val pb) := by
    change (s.mem.write posBlock dst (encodeLE 1 qc)) posBlock = _
    rw [write_some2 posBlock dst _ hblk, hqc', encodeLE_one_u8, hdst]
    rfl
  have h2 : M2 posBlock = some (wr1 (wr1 (wr1 B src.val 0) d.val pb)
      (112 + pc.color.idx) d.val.toUInt8) := by
    change (M1.write posBlock (112 + cidx) (encodeLE 1 dst)) posBlock = _
    rw [write_some2 posBlock (112 + cidx) _ h1, hcidx, hdst]
    have hlen1 : (encodeLE 1 d.val).length = 1 := by simp [encodeLE]
    rw [hlen1, encodeLE_one_toUInt8 _ (by omega)]
    rfl
  have hside' : side ^^^ 1 = p.side.opp.idx := by
    rw [hside, side_opp_idx]
  have h3 : M3 posBlock = some
      ((wr1 (wr1 (wr1 B src.val 0) d.val pb) (112 + pc.color.idx) d.val.toUInt8).take 96 ++
        le32 (p.side.opp).idx ++
        (wr1 (wr1 (wr1 B src.val 0) d.val pb) (112 + pc.color.idx) d.val.toUInt8).drop 100) := by
    change (M2.write posBlock 96 (encodeLE 4 (side ^^^ 1))) posBlock = _
    rw [write_some2 posBlock 96 _ h2, encodeLE_len4]
    rw [show (96 + 4 : Nat) = 100 by rfl, hside', le32_eq_encodeLE]
  have h4 : M3 posBlock = some (encodeW (p.play (.normal src d pr)) w ++ T) := by
    rw [h3]
    exact congrArg some (encodeW_play_normal_king (p := p) (w := w) (T := T) (s := src) (d := d)
      (pc := pc) (pr := pr) hS hK hpc hcol hk hdk hne hw)
  obtain ⟨T1, h5⟩ := write_encodeW_mn (M := M3) h4 hw (mn + 1)
  have hw1 : (encodeLE 4 (mn + 1) ++ w.drop 4).length = 12 := by
    rw [List.length_append, encodeLE_len4, List.length_drop, hw]
  obtain ⟨T2, h6⟩ := write_encodeW_hash (M := M3.write posBlock 100 (encodeLE 4 (mn + 1))) h5 hw1 nh
  have htake : (encodeLE 4 (mn + 1) ++ w.drop 4).take 4 = encodeLE 4 (mn + 1) := by
    rw [List.take_append_of_le_length (l₁ := encodeLE 4 (mn + 1)) (i := 4)
      (by simp [encodeLE_len4])]
    exact List.take_of_length_le (by simp [encodeLE_len4])
  refine ⟨T2, ?_⟩
  change ((M3.write posBlock 100 (encodeLE 4 (mn + 1))).write posBlock 104 (encodeLE 8 nh)) posBlock = _
  rw [h6, htake]

theorem mmT5HistPre_encodeW {s : State} {posBlock hl cidx : Nat} {p : Position}
    {w T hashBytes : List UInt8}
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) :
    ∃ T', (mmT5HistPre s posBlock hl cidx hashBytes).mem posBlock =
      some (encodeW p w ++ T') := by
  obtain ⟨T1, h1⟩ := write_above_encodeW (M := s.mem) (o := 41080)
    (bytes := encodeLE (IntTy.u64).bytes (hl + 1)) hpos hw (by omega)
  obtain ⟨T2, h2⟩ := write_above_encodeW (M := (mmT5HistLenState s posBlock hl).mem)
    (o := 120 + hl * 8) (bytes := hashBytes) h1 hw (by omega)
  obtain ⟨T3, h3⟩ := write_above_encodeW
    (M := (mmT5HistLenState s posBlock hl).mem.write posBlock (120 + hl * 8) hashBytes)
    (o := 32888 + hl) (bytes := encodeLE (IntTy.u8).bytes cidx) h2 hw (by omega)
  exact ⟨T3, by simpa [mmT5HistPre] using h3⟩

/-- A 41088-byte position block is never one of the Zobrist table blocks. -/
theorem posBlock_ne_tableW {posBlock : Nat} {w T : List UInt8} (hw : w.length = 12) {m : Mem}
    {p : Position} {b : Nat} {blk : Block} (hm : m posBlock = some (encodeW p w ++ T))
    (hb : m b = some blk) (hlen : blk.length ≠ 114 + T.length) : posBlock ≠ b := by
  intro e
  rw [e, hb] at hm
  exact hlen (by rw [Option.some.inj hm, List.length_append, encodeW_length p hw])

theorem TablesIn.write {m : Mem} (h : TablesIn m) {b o : Nat} {bs : List UInt8}
    (hb : b ≠ 8192 ∧ b ≠ 8193 ∧ b ≠ 8194 ∧ b ≠ 8195 ∧ b ≠ 8196) :
    TablesIn (m.write b o bs) := by
  unfold Mem.write
  cases hm : m b with
  | none => simpa [hm] using h
  | some blk =>
    simpa [hm] using TablesIn.upd_not (blk := List.take o blk ++ bs ++ List.drop (o + bs.length) blk) h hb

/-- Writing the live position block keeps the Zobrist tables. -/
theorem TablesIn.write_posBlockW {m : Mem} (h : TablesIn m) {posBlock o : Nat}
    {bs w T : List UInt8} {p : Position} (hw : w.length = 12)
    (hTlen : 114 + T.length = 41088) (hm : m posBlock = some (encodeW p w ++ T)) :
    TablesIn (m.write posBlock o bs) := by
  apply TablesIn.write h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e
  · exact posBlock_ne_tableW (T := T) hw hm h.g1 (by rw [hTlen]; decide) e
  · exact posBlock_ne_tableW (T := T) hw hm h.g2 (by rw [hTlen]; decide) e
  · exact posBlock_ne_tableW (T := T) hw hm h.g3 (by rw [hTlen]; decide) e
  · exact posBlock_ne_tableW (T := T) hw hm h.g4 (by rw [hTlen]; decide) e
  · exact posBlock_ne_tableW (T := T) hw hm h.g5 (by rw [hTlen]; decide) e

theorem AllocAt.write {m : Mem} {n : Nat} (h : AllocAt m n) {b o : Nat} {bs : List UInt8}
    (hb0 : b ≠ 0) (hbn : b ≠ n) : AllocAt (m.write b o bs) n := by
  obtain ⟨h0, hn0, hn64, hfree⟩ := h
  refine ⟨?_, hn0, hn64, ?_⟩
  · rw [Mem.write_ne (x := 0) (Ne.symm hb0)]; exact h0
  · rw [Mem.write_ne (x := n) (Ne.symm hbn)]; exact hfree

/-- Writing the live position block keeps the allocator state for `n`. -/
theorem AllocAt.write_posBlockW {m : Mem} {n posBlock o : Nat} {bs w T : List UInt8}
    {p : Position} (h : AllocAt m n) (hw : w.length = 12)
    (hTlen : 114 + T.length = 41088) (hm : m posBlock = some (encodeW p w ++ T)) :
    AllocAt (m.write posBlock o bs) n := by
  obtain ⟨h0, hn0, hn64, hfree⟩ := h
  have hpos : posBlock ≠ 0 := posBlock_ne_tableW (T := T) hw hm h0 (by
    rw [hTlen]
    have h8 : (encodeLE 8 n).length = 8 := by simp [encodeLE]
    rw [h8]; omega)
  have hpn : posBlock ≠ n := by
    intro e
    rw [e, hfree] at hm
    cases hm
  exact AllocAt.write ⟨h0, hn0, hn64, hfree⟩ hpos hpn

end Shogi.C.Proofs
