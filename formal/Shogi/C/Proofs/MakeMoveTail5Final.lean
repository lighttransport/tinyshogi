/-
  R5 fid 41: mmT5Final accessors, FullRel packaging and the encodeW toolkit.

  Split out of `MakeMoveTail5` to keep each module cheap to re-elaborate.
-/
import Shogi.C.Proofs.MakeMoveTail5Tail3
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- The byte block of `mmT5Final`: only the result byte at
    `posBlock + 36984 + hl` changes. -/
theorem mmT5Final_block {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) :
    (mmT5Final sc posBlock hl b).mem posBlock =
      some (B.take (36984 + hl) ++ encodeLE 1 (if b != 0 then 1 else 0) ++
        B.drop (36984 + hl + 1)) := by
  unfold mmT5Final
  simp only
  exact write_some2 posBlock (36984 + hl) (encodeLE 1 (if b != 0 then 1 else 0)) hpos

/-- Reads outside the result byte are untouched by `mmT5Final`. -/
theorem mmT5Final_readBytes_disjoint {sc : State} {posBlock hl b o' n : Nat}
    {B : Block} (hpos : sc.mem posBlock = some B) (hfit : 36984 + hl + 1 ≤ B.length)
    (h : o' + n ≤ 36984 + hl ∨ 36984 + hl + 1 ≤ o') :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock o' n =
      readBytes sc.mem posBlock o' n := by
  unfold mmT5Final
  simp only
  exact readBytes_write_disjoint hpos hfit h

/-- A one-byte write is read back exactly at its own offset. -/
theorem readBytes_write_le1 {m : Mem} {b o : Nat} {blk : Block}
    (hb : m b = some blk) (hfit : o + 1 ≤ blk.length) (x : Nat) :
    readBytes (m.write b o (encodeLE 1 x)) b o 1 = .ok (encodeLE 1 x) := by
  have hbs : (encodeLE 1 x).length = 1 := by simp [encodeLE]
  have hw := readBytes_write_window (m := m) (b := b) (o := o) (bs := encodeLE 1 x)
    (blk := blk) (o' := o) (k := 1) hb (by simpa [hbs] using hfit) ⟨by omega, by rw [hbs]; omega⟩
  simpa [hbs, List.take_of_length_le] using hw

/-- The result byte is exactly the game-result byte. -/
theorem mmT5Final_check {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hfit : 36984 + hl + 1 ≤ B.length) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (36984 + hl) 1 =
      .ok (encodeLE 1 (if b != 0 then 1 else 0)) := by
  unfold mmT5Final
  simp only
  rw [show (encodeLE (IntTy.u8).bytes (if b != 0 then 1 else 0)) =
      encodeLE 1 (if b != 0 then 1 else 0) from rfl]
  exact readBytes_write_le1 hpos (by simpa using hfit) _

/-- `mmT5Final` keeps the block in `encodeW` form. -/
theorem mmT5Final_encodeW {sc : State} {posBlock hl b : Nat} {p : Position} {w T : List UInt8}
    (hpos : sc.mem posBlock = some (encodeW p w ++ T)) (hw : w.length = 12) :
    ∃ T', (mmT5Final sc posBlock hl b).mem posBlock = some (encodeW p w ++ T') := by
  have h114 : (encodeW p w).length = 114 := encodeW_length p hw
  refine ⟨T.take (36984 + hl - 114) ++ encodeLE 1 (if b != 0 then 1 else 0) ++
    T.drop (36984 + hl + 1 - 114), ?_⟩
  rw [mmT5Final_block hpos]
  have htake : (encodeW p w ++ T).take (36984 + hl) =
      encodeW p w ++ T.take (36984 + hl - 114) := by
    rw [List.take_append]
    rw [h114]
    rw [List.take_of_length_le (by omega)]
  have hdrop : (encodeW p w ++ T).drop (36984 + hl + 1) =
      T.drop (36984 + hl + 1 - 114) := by
    rw [List.drop_append]
    rw [h114]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  rw [htake, hdrop]
  simp [List.append_assoc]

/-- `mmT5Final` does not change any other memory block. -/
theorem mmT5Final_mem_ne {sc : State} {posBlock hl b b' : Nat} (h : b' ≠ posBlock) :
    (mmT5Final sc posBlock hl b).mem b' = sc.mem b' := by
  unfold mmT5Final
  simp only
  exact Mem.write_ne h

/-- `mmT5Final` does not change the read-only flag. -/
theorem mmT5Final_ro {sc : State} {posBlock hl b : Nat} :
    (mmT5Final sc posBlock hl b).ro = sc.ro := rfl

/-- `mmT5Final` sets local 44 to the game-result flag. -/
theorem mmT5Final_locals44 {sc : State} {posBlock hl b : Nat} :
    (mmT5Final sc posBlock hl b).locals 44 = boolVal (b != 0) := by
  simp [mmT5Final, Locals.upd]

/-- `mmT5Final` leaves every other local untouched. -/
theorem mmT5Final_locals_ne {sc : State} {posBlock hl b j : Nat} (hj : j ≠ 44) :
    (mmT5Final sc posBlock hl b).locals j = sc.locals j := by
  simp [mmT5Final, Locals.upd, hj]

theorem mmT5Final_histlen {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock Gen.off_history_length 8 =
      readBytes sc.mem posBlock Gen.off_history_length 8 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  right
  simp only [Gen.off_history_length]
  omega

theorem mmT5Final_hist_hash {sc : State} {posBlock hl b j : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096)
    (hj : j < maxHistory) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history + 8 * j) 8 =
      readBytes sc.mem posBlock (Gen.off_history + 8 * j) 8 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  left
  simp only [Gen.off_history, maxHistory] at *
  omega

theorem mmT5Final_hist_mover {sc : State} {posBlock hl b j : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096)
    (hj : j < maxHistory) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history_mover + j) 1 =
      readBytes sc.mem posBlock (Gen.off_history_mover + j) 1 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  left
  simp only [Gen.off_history_mover, maxHistory] at *
  omega

theorem mmT5Final_hist_check {sc : State} {posBlock hl b j : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096)
    (hj : j < hl) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history_check + j) 1 =
      readBytes sc.mem posBlock (Gen.off_history_check + j) 1 := by
  apply mmT5Final_readBytes_disjoint hpos (by omega)
  left
  simp only [Gen.off_history_check]
  omega

/-- The result byte of the entry just appended. -/
theorem mmT5Final_hist_check_new {sc : State} {posBlock hl b : Nat} {B : Block}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088) (hlt : hl < 4096) :
    readBytes (mmT5Final sc posBlock hl b).mem posBlock (Gen.off_history_check + hl) 1 =
      .ok (encodeLE 1 (if b != 0 then 1 else 0)) := by
  have h := mmT5Final_check (sc := sc) (posBlock := posBlock) (hl := hl) (b := b)
    hpos (by omega)
  simpa [Gen.off_history_check] using h

/-- The last mile of the successful `shogi_make_move_internal`: if `sc` already
    holds the history of `g` plus the new entry `e` (hash and mover bytes) and
    the updated move number/hash of the played position, then the final
    result-byte store yields `FullRel` for the game with history
    `g.history ++ [e]`. -/
theorem fid41_fullRel_of_mmT5Final (K : Keys) {sc : State} {posBlock hl b : Nat}
    {B : Block} {p : Position} {w T : List UInt8} {g : Game} {e : Entry}
    (hpos : sc.mem posBlock = some B) (hB : B.length = 41088)
    (hBenc : B = encodeW p w ++ T) (hw : w.length = 12)
    (hwdef : w = encodeLE 4 p.moveNumber ++ encodeLE 8 (Position.zobrist K p))
    (hmn : p.moveNumber < 2 ^ 32) (hh : Position.zobrist K p < 2 ^ 64)
    (hglen : g.history.length = hl)
    (hlen : readBytes sc.mem posBlock Gen.off_history_length 8 = .ok (encodeLE 8 (hl + 1)))
    (hhist : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history + 8 * j) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos (g.history.get ⟨j, hj1⟩).key))))
    (hmover : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history_mover + j) 1 =
        .ok (encodeLE 1 (moverByte (g.history.get ⟨j, hj1⟩).mover)))
    (hcheck : ∀ j (hj1 : j < g.history.length) (hj2 : j < maxHistory),
      readBytes sc.mem posBlock (Gen.off_history_check + j) 1 =
        .ok (encodeLE 1 (if (g.history.get ⟨j, hj1⟩).check then 1 else 0)))
    (hhist_new : readBytes sc.mem posBlock (Gen.off_history + 8 * hl) 8 =
        .ok (encodeLE 8 (Position.zobrist K (keyPos e.key))))
    (hmover_new : readBytes sc.mem posBlock (Gen.off_history_mover + hl) 1 =
        .ok (encodeLE 1 (moverByte e.mover)))
    (hcheck_new : e.check = (b != 0))
    (hlt : hl < 4096) :
    FullRel (mmT5Final sc posBlock hl b).mem posBlock K ⟨p, g.history ++ [e]⟩ := by
  subst hl
  have hpos' : sc.mem posBlock = some (encodeW p w ++ T) := by rw [hBenc] at hpos; exact hpos
  have hlen' : (⟨p, g.history ++ [e]⟩ : Game).history.length = g.history.length + 1 := by
    simp
  have hmin : min (⟨p, g.history ++ [e]⟩ : Game).history.length maxHistory =
      g.history.length + 1 := by
    rw [hlen', maxHistory]; exact Nat.min_eq_left (by omega)
  refine FullRel.of_parts hmn hh ?_ ?_ ?_ ?_ ?_
  · obtain ⟨T', hT'⟩ := mmT5Final_encodeW (sc := sc) (posBlock := posBlock) (hl := g.history.length)
      (b := b) (p := p) (w := w) (T := T) hpos' hw
    exact ⟨T', by rw [← hwdef]; exact hT'⟩
  · rw [mmT5Final_histlen hpos hB hlt, hlen, hmin]
  · intro j hj1 hj2
    rw [mmT5Final_hist_hash hpos hB hlt hj2]
    by_cases hj : j < g.history.length
    · have hj1' : j < g.history.length := hj
      rw [hhist j hj1' hj2]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨j, hj1⟩ =
          g.history.get ⟨j, hj1'⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hj1'
      rw [hget]
    · have hje : j = g.history.length := by rw [hlen'] at hj1; omega
      subst j
      rw [hhist_new]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨g.history.length, hj1⟩ = e := by
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hget]
  · intro j hj1 hj2
    rw [mmT5Final_hist_mover hpos hB hlt hj2]
    by_cases hj : j < g.history.length
    · have hj1' : j < g.history.length := hj
      rw [hmover j hj1' hj2]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨j, hj1⟩ =
          g.history.get ⟨j, hj1'⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hj1'
      rw [hget]
    · have hje : j = g.history.length := by rw [hlen'] at hj1; omega
      subst j
      rw [hmover_new]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨g.history.length, hj1⟩ = e := by
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hget]
  · intro j hj1 hj2
    by_cases hj : j < g.history.length
    · rw [mmT5Final_hist_check hpos hB hlt hj, hcheck j hj hj2]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨j, hj1⟩ =
          g.history.get ⟨j, hj⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hj
      rw [hget]
    · have hje : j = g.history.length := by rw [hlen'] at hj1; omega
      subst j
      rw [mmT5Final_hist_check_new hpos hB hlt]
      congr 1
      have hget : (⟨p, g.history ++ [e]⟩ : Game).history.get ⟨g.history.length, hj1⟩ = e := by
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hget, hcheck_new]

theorem bNtNoCapS_P6_locals8 {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m : Mem} :
    (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color).locals 8
      = some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) := by
  rw [mmT5P6_facts.2.2.2.1]
  exact (bNtNoCapS_facts (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
    (q := q) (m' := m)).2.2.2.2.2.1

theorem bNtNoCapST_P6_locals8 {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} :
    (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).locals 8
      = some (.int IntTy.u64 (nh0 ^^^ K.board ⟨src, hsrc81⟩ ⟨q.code, pieceCode_lt32 q⟩)) := by
  rw [mmT5P6_facts.2.2.2.1]
  exact (bNtNoCapST_facts (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
    (q := q) (dst := dst) (m' := m)).2.2.2.2.2.1

theorem bNtNoCapST_P6_ev_load {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} {B : Block} {off : Nat}
    {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      (.load ty (.field (.var 0) off)) v :=
  EvE_load_field_congr
    (s := bNtNoCapST K s nh0 src hsrc81 q dst m)
    (s' := mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color) (k := 0)
    (by rw [mmT5P6_facts.2.2.2.2.1])
    (by rw [mmT5P6_facts.1])
    (bNtNoCapST_ev_load (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
      (q := q) (dst := dst) (m := m) (off := off) (ty := ty) (v := v)
      hl0 hpos hBlen hsrc hstore hOff hsz hload)

theorem bNtNoCapS_P6_ev_load {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {m : Mem} {B : Block} {off : Nat} {ty : Ty} {v : Val}
    (hl0 : s.locals 0 = some (posPtr' posBlock))
    (hpos : s.mem posBlock = some B) (hBlen : 41088 ≤ B.length)
    (hsrc : src < B.length)
    (hstore : store s.mem (.int ⟨8, false⟩) (.ptr posBlock src) (u8 0) = .ok m)
    (hOff : off = 96 ∨ off = 100) (hsz : ty.size ≤ 8)
    (hload : EvE Gen.prog s (.load ty (.field (.var 0) off)) v) :
    EvE Gen.prog (mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color)
      (.load ty (.field (.var 0) off)) v :=
  EvE_load_field_congr
    (s := bNtNoCapS K s nh0 src hsrc81 q m)
    (s' := mmT5P6 (bNtNoCapS K s nh0 src hsrc81 q m) q.type q.color) (k := 0)
    (by rw [mmT5P6_facts.2.2.2.2.1])
    (by rw [mmT5P6_facts.1])
    (bNtNoCapS_ev_load (K := K) (s := s) (nh0 := nh0) (src := src) (hsrc81 := hsrc81)
      (q := q) (m := m) (off := off) (ty := ty) (v := v)
      hl0 hpos hBlen hsrc hstore hOff hsz hload)

theorem mmT5FS'_locals0 {s : State} {dst side mn nh qc tc : Nat} :
    (mmT5FS' s posBlock dst side mn nh qc tc).locals 0 = s.locals 0 := by
  simp [mmT5FS', Locals.upd]

theorem write_block {m : Mem} {b o : Nat} {bs : Block} {B : Block} (h : m b = some B)
    (hfit : o + bs.length ≤ B.length) :
    ∃ B', (m.write b o bs) b = some B' ∧ B'.length = B.length := by
  refine ⟨B.take o ++ bs ++ B.drop (o + bs.length), write_some2 b o bs h, ?_⟩
  have hbs : bs.length = bs.length := rfl
  have := take_append_drop_length (B := B) (o := o) (k := bs.length) (X := bs) rfl hfit
  simpa using this

theorem mmT5FS'_block {s : State} {dst side mn nh qc tc : Nat} {B : Block}
    (hdst : dst < 81) (hpos : s.mem posBlock = some B) (hB : 112 ≤ B.length) :
    ∃ B', (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock = some B' ∧
      B'.length = B.length := by
  simp only [mmT5FS']
  have h1 : (encodeLE (IntTy.u8).bytes qc).length = 1 := rfl
  have h4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := rfl
  have h4' : (encodeLE (IntTy.u32).bytes (mn + 1)).length = 4 := rfl
  have h8 : (encodeLE (IntTy.u64).bytes nh).length = 8 := rfl
  obtain ⟨B1, hB1, hB1l⟩ := write_block (o := dst) (bs := encodeLE (IntTy.u8).bytes qc) hpos
    (by omega)
  obtain ⟨B2, hB2, hB2l⟩ := write_block (o := 96) (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) hB1
    (by rw [hB1l]; omega)
  obtain ⟨B3, hB3, hB3l⟩ := write_block (o := 100) (bs := encodeLE (IntTy.u32).bytes (mn + 1)) hB2
    (by rw [hB2l]; omega)
  obtain ⟨B4, hB4, hB4l⟩ := write_block (o := 104) (bs := encodeLE (IntTy.u64).bytes nh) hB3
    (by rw [hB3l]; omega)
  exact ⟨B4, hB4, by omega⟩

theorem mmT5FS'_readBytes_far {s : State} {dst side mn nh qc tc o n : Nat} {r : List UInt8}
    (hdst : dst < 81) (hread : readBytes s.mem posBlock o n = .ok r) (ho : 112 ≤ o) :
    readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock o n = .ok r := by
  simp only [mmT5FS']
  have h1 : (encodeLE (IntTy.u8).bytes qc).length = 1 := rfl
  have h4 : (encodeLE (IntTy.u32).bytes (side ^^^ 1)).length = 4 := rfl
  have h4' : (encodeLE (IntTy.u32).bytes (mn + 1)).length = 4 := rfl
  have h8 : (encodeLE (IntTy.u64).bytes nh).length = 8 := rfl
  refine readBytes_write_disjoint_ge (o := 104) (bs := encodeLE (IntTy.u64).bytes nh) ?_ ?_
  · omega
  refine readBytes_write_disjoint_ge (o := 100) (bs := encodeLE (IntTy.u32).bytes (mn + 1)) ?_ ?_
  · omega
  refine readBytes_write_disjoint_ge (o := 96) (bs := encodeLE (IntTy.u32).bytes (side ^^^ 1)) ?_ ?_
  · omega
  refine readBytes_write_disjoint_ge (o := dst) (bs := encodeLE (IntTy.u8).bytes qc) ?_ ?_
  · omega
  exact hread

/-- The history-length load at the counters-end state: all four stores are
    below offset 41080. -/
theorem ev_load_histlen_FS {K : Keys} {s : State} {nh0 src : Nat} {hsrc81 : src < 81}
    {q : Piece} {dst : Nat} {m : Mem} {Bcap : Block} {side mn nhRest qc tc hl : Nat}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hdst : dst < 81)
    (hm : m = s.mem.write posBlock src (encodeLE 1 0)) (hsrc : src < 81)
    (hposCap : m posBlock = some Bcap) (hBcapLen : 41088 ≤ Bcap.length)
    (hread : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) (hhl : hl < 2 ^ 64) :
    EvE Gen.prog
      (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
        posBlock dst side mn nhRest qc tc)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl) := by
  have hposCap' : (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).mem posBlock
      = some Bcap := by
    rw [mmT5P6_facts.2.2.2.2.1, bNtNoCapST_facts.2.2.2.2.2.2]
    exact hposCap
  have hl0' : (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      posBlock dst side mn nhRest qc tc).locals 0 = some (posPtr' posBlock) := by
    rw [mmT5FS'_locals0, mmT5P6_facts.1]
    exact hl0
  obtain ⟨B', hB', hB'l⟩ := mmT5FS'_block (s := mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m)
    q.type q.color) (dst := dst) hdst hposCap' (by omega)
  have hreadm : readBytes m posBlock 41080 8 = .ok (encodeLE 8 hl) := by
    rw [hm]
    exact readBytes_write_disjoint_ge (o := src) (bs := encodeLE 1 0)
      (by simp [encodeLE]; omega) hread
  have hreadP6 : readBytes (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color).mem
      posBlock 41080 8 = .ok (encodeLE 8 hl) := by
    rw [mmT5P6_facts.2.2.2.2.1, bNtNoCapST_facts.2.2.2.2.2.2]
    exact hreadm
  have hread' : readBytes (mmT5FS' (mmT5P6 (bNtNoCapST K s nh0 src hsrc81 q dst m) q.type q.color)
      posBlock dst side mn nhRest qc tc).mem posBlock 41080 8 = .ok (encodeLE 8 hl) :=
    mmT5FS'_readBytes_far hdst hreadP6 (by omega)
  apply ev_load0_of_load hl0' hB' (by omega)
  simp only [load, hB', hread', show 41080 + 8 ≤ B'.length by omega, ite_true, Ty.size,
    IntTy.bytes, IntTy.u64, Res.bind_eq, Res.bind_ok, Res.pure_eq]
  rw [decodeLE_encodeLE_8 hhl]

theorem board_map_pieceByte (p : Position) (hS : p.board.length = 81) :
    (List.finRange 81).map (fun s => pieceByte (p.pieceAt s)) = p.board.map pieceByte := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  by_cases h : i < 81
  · have h1 : i < (List.finRange 81).length := by simpa using h
    have h2 : i < p.board.length := by omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    have hv : ((List.finRange 81)[i]).val = i := by rw [List.getElem_finRange]; rfl
    simp only [Option.map_some, Position.pieceAt, List.getD_eq_getElem?_getD, h2,
      List.getElem?_eq_getElem, hv, Option.getD_some]
  · simp [h, hS]

theorem encode_set (p : Position) (d : Square) (v : Option Piece) (hS : p.board.length = 81)
    (hkb : kingByte { p with board := Position.setSq p.board d v } .black = kingByte p .black)
    (hkw : kingByte { p with board := Position.setSq p.board d v } .white = kingByte p .white) :
    encode { p with board := Position.setSq p.board d v } =
      (encode p).take d.val ++ [pieceByte v] ++ (encode p).drop (d.val + 1) := by
  have hd : d.val < 81 := d.isLt
  have hS' : (Position.setSq p.board d v).length = 81 := by simp [Position.setSq, hS]
  have hb : (List.finRange 81).map
      (fun s => pieceByte ({ p with board := Position.setSq p.board d v }.pieceAt s))
      = ((List.finRange 81).map (fun s => pieceByte (p.pieceAt s))).set d.val (pieceByte v) := by
    calc (List.finRange 81).map
          (fun s => pieceByte ({ p with board := Position.setSq p.board d v }.pieceAt s))
        = (Position.setSq p.board d v).map pieceByte := board_map_pieceByte _ hS'
      _ = (p.board.set d.val v).map pieceByte := rfl
      _ = (p.board.map pieceByte).set d.val (pieceByte v) := List.map_set
      _ = ((List.finRange 81).map (fun s => pieceByte (p.pieceAt s))).set d.val (pieceByte v) := by
          rw [board_map_pieceByte _ hS]
  have hhand : ({ p with board := Position.setSq p.board d v } : Position).hands = p.hands := rfl
  have hside : ({ p with board := Position.setSq p.board d v } : Position).side = p.side := rfl
  have hmn : ({ p with board := Position.setSq p.board d v } : Position).moveNumber = p.moveNumber := rfl
  have hrest : (encode { p with board := Position.setSq p.board d v }).drop 81 = (encode p).drop 81 := by
    simp [encode, Gen.off_side, Gen.off_king_square, le32, hkb, hkw, hS, hhand, hside, hmn, Position.hand]
  calc encode { p with board := Position.setSq p.board d v }
      = (List.finRange 81).map
          (fun s => pieceByte ({ p with board := Position.setSq p.board d v }.pieceAt s)) ++
          (encode { p with board := Position.setSq p.board d v }).drop 81 := by
        rw [← List.take_append_drop 81 (encode { p with board := Position.setSq p.board d v })]
        congr 1
    _ = ((List.finRange 81).map (fun s => pieceByte (p.pieceAt s))).set d.val (pieceByte v) ++
          (encode p).drop 81 := by rw [hb, hrest]
    _ = (encode p).take d.val ++ [pieceByte v] ++ (encode p).drop (d.val + 1) := by
        rw [List.set_eq_take_append_cons_drop, if_pos (by simp [hd])]
        have h81 : (encode p).take 81 =
            List.map (fun s => pieceByte (p.pieceAt s)) (List.finRange 81) := by
          simp [encode]
        have htake : (encode p).take d.val =
            (List.map (fun s => pieceByte (p.pieceAt s)) (List.finRange 81)).take d.val := by
          rw [← h81, List.take_take]
          rw [Nat.min_eq_left (by omega)]
        have hdrop : (encode p).drop (d.val + 1) =
            (List.map (fun s => pieceByte (p.pieceAt s)) (List.finRange 81)).drop (d.val + 1) ++
              (encode p).drop 81 := by
          rw [← List.take_append_drop 81 (encode p)]
          rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
          rw [h81]
          simp [List.drop_append_of_le_length, List.append_assoc]
        rw [htake, hdrop]
        simp [List.append_assoc]

theorem find?_congr {α : Type} {f g : α → Bool} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.find?_cons, List.find?_cons, h a (by simp)]
    cases g a with
    | true => rfl
    | false => simpa using ih (fun x hx => h x (by simp [hx]))

theorem kingSquare_setSq {p : Position} {d : Square} {v : Option Piece} {c : Color}
    (hS : p.board.length = 81)
    (hv : v ≠ some ⟨c, .king⟩) (hd : p.pieceAt d ≠ some ⟨c, .king⟩) :
    ({ p with board := Position.setSq p.board d v } : Position).kingSquare c = p.kingSquare c := by
  unfold Position.kingSquare
  apply find?_congr
  intro x _
  rw [pieceAt_setSq p p.board hS d v x]
  by_cases h : x = d
  · rw [if_pos h, h]
    rw [show (v == some ⟨c, .king⟩) = false by simp [hv],
      show (p.pieceAt d == some ⟨c, .king⟩) = false by simp [hd]]
  · rw [if_neg h]

theorem kingByte_setSq {p : Position} {d : Square} {v : Option Piece} {c : Color}
    (hS : p.board.length = 81)
    (hv : v ≠ some ⟨c, .king⟩) (hd : p.pieceAt d ≠ some ⟨c, .king⟩) :
    kingByte { p with board := Position.setSq p.board d v } c = kingByte p c := by
  unfold kingByte
  rw [kingSquare_setSq hS hv hd]

theorem take_100_append_singleton {α : Type} (P : List α) (x : α) (M : List α) (d : Nat)
    (hP : P.length = d) (hd : d < 100) :
    (P ++ [x] ++ M).take 100 = P ++ [x] ++ M.take (99 - d) := by
  rw [List.take_append, List.take_append]
  rw [List.take_of_length_le (by omega)]
  rw [List.take_of_length_le (by simp; omega)]
  rw [List.length_append, hP, List.length_cons, List.length_nil]
  rw [show 100 - (d + 1) = 99 - d by omega]

theorem encodeW_board {p : Position} {w T : List UInt8} {d : Square} {v : Option Piece}
    (hS : p.board.length = 81)
    (hkb : kingByte { p with board := Position.setSq p.board d v } .black = kingByte p .black)
    (hkw : kingByte { p with board := Position.setSq p.board d v } .white = kingByte p .white) :
    (encodeW p w ++ T).take d.val ++ [pieceByte v] ++ (encodeW p w ++ T).drop (d.val + 1)
      = encodeW { p with board := Position.setSq p.board d v } w ++ T := by
  have hd81 : d.val < 81 := d.isLt
  have hcore := encode_set p d v hS hkb hkw
  have h1 : (encodeW p w ++ T).take d.val = (encode p).take d.val := by
    rw [encodeW]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (encodeW p w ++ T).drop (d.val + 1) =
      ((encode p).drop (d.val + 1)).take (99 - d.val) ++ (w ++ ((encode p).drop 112 ++ T)) := by
    rw [encodeW]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_take]
    rw [show 100 - (d.val + 1) = 99 - d.val by omega]
    simp [List.append_assoc]
  have ht : (encode { p with board := Position.setSq p.board d v }).take 100 =
      (encode p).take d.val ++ [pieceByte v] ++ ((encode p).drop (d.val + 1)).take (99 - d.val) := by
    rw [hcore]
    exact take_100_append_singleton _ _ _ _ (by rw [List.length_take, encode_length,
      Nat.min_eq_left (by omega)]) (by omega)
  have hd : (encode { p with board := Position.setSq p.board d v }).drop 112 = (encode p).drop 112 := by
    rw [hcore]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
    rw [List.length_append, List.length_take, encode_length, Nat.min_eq_left (by omega)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [List.drop_drop]
    have harith : d.val + 1 + (112 - (d.val + 1)) = 112 := by omega
    rw [harith]
  rw [h1, h2, encodeW, ht, hd]
  simp [List.append_assoc]

theorem encodeW_board_of_ne_king {p : Position} {w T : List UInt8} {d : Square}
    {v : Option Piece} (hS : p.board.length = 81)
    (hv : ∀ c', v ≠ some ⟨c', .king⟩) (hd : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) :
    (encodeW p w ++ T).take d.val ++ [pieceByte v] ++ (encodeW p w ++ T).drop (d.val + 1)
      = encodeW { p with board := Position.setSq p.board d v } w ++ T :=
  encodeW_board hS (kingByte_setSq hS (hv .black) (hd .black))
    (kingByte_setSq hS (hv .white) (hd .white))

/-- Clearing a square that does not hold a king keeps the `encodeW` shape. -/
theorem encodeW_clear {p : Position} {w T : List UInt8} {s : Square}
    (hS : p.board.length = 81) (hd : ∀ c', p.pieceAt s ≠ some ⟨c', .king⟩) :
    (encodeW p w ++ T).take s.val ++ [0] ++ (encodeW p w ++ T).drop (s.val + 1)
      = encodeW { p with board := Position.setSq p.board s none } w ++ T := by
  have h := encodeW_board_of_ne_king (p := p) (w := w) (T := T) (d := s) (v := none) hS
    (fun c' => by simp) hd
  simpa [pieceByte] using h

/-- Setting a square to a non-king piece keeps the `encodeW` shape. -/
theorem encodeW_set_piece {p : Position} {w T : List UInt8} {s : Square} {pc : Piece}
    (hS : p.board.length = 81) (hv : pc.type ≠ .king)
    (hd : ∀ c', p.pieceAt s ≠ some ⟨c', .king⟩) :
    (encodeW p w ++ T).take s.val ++ [pieceByte (some pc)] ++ (encodeW p w ++ T).drop (s.val + 1)
      = encodeW { p with board := Position.setSq p.board s (some pc) } w ++ T :=
  encodeW_board_of_ne_king hS
    (fun c' => by intro e; exact hv (congrArg Piece.type (Option.some.inj e)))
    hd

/-- A one-byte hand store at `81 + 7*c.idx + i.val` keeps the `encodeW` shape,
    updating the spec hand slot `c, i` to `n`. -/
theorem encode_set_hand (p : Position) (c : Color) (i : Fin 7) (n : Nat)
    (hS : p.Shaped) (_hn : n < 256) :
    encode { p with hands := p.hands.set c i n } =
      (encode p).take (81 + 7 * c.idx + i.val) ++ [n.toUInt8] ++
        (encode p).drop (81 + 7 * c.idx + i.val + 1) := by
  have hci : c.idx < 2 := by cases c <;> decide
  have hi : i.val < 7 := i.isLt
  let o := 81 + 7 * c.idx + i.val
  have ho' : o < (encode p).length := by
    rw [encode_length]; omega
  have hhand : ({ p with hands := p.hands.set c i n } : Position).hand = hupd p.hand c i n :=
    hand_set p hS c i n
  have hgoal : (encode p).take o ++ [n.toUInt8] ++ (encode p).drop (o + 1) =
      encode { p with hands := p.hands.set c i n } := by
    change wr1 (encode p) o n.toUInt8 = encode { p with hands := p.hands.set c i n }
    rw [wr1_eq_set _ _ _ ho', encode_enc, enc_set_hand, encode_enc, hhand]
    rfl
  exact hgoal.symm

/-- The same store at the `encodeW p w ++ T` level. -/
theorem encodeW_hand {p : Position} {w T : List UInt8} {c : Color} {i : Fin 7} {n : Nat}
    (hS : p.Shaped) (hn : n < 256) :
    (encodeW p w ++ T).take (81 + 7 * c.idx + i.val) ++ [n.toUInt8] ++
        (encodeW p w ++ T).drop (81 + 7 * c.idx + i.val + 1)
      = encodeW ({ p with hands := p.hands.set c i n } : Position) w ++ T := by
  have hci : c.idx < 2 := by cases c <;> decide
  have hi : i.val < 7 := i.isLt
  let o := 81 + 7 * c.idx + i.val
  have ho100 : o < 100 := by omega
  have hcore := encode_set_hand p c i n hS hn
  have h1 : (encodeW p w ++ T).take o = (encode p).take o := by
    rw [encodeW]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (encodeW p w ++ T).drop (o + 1) =
      ((encode p).drop (o + 1)).take (99 - o) ++ (w ++ ((encode p).drop 112 ++ T)) := by
    rw [encodeW]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_append_of_le_length (by simp [encode_length]; omega)]
    rw [List.drop_take]
    rw [show 100 - (o + 1) = 99 - o by omega]
    simp [List.append_assoc]
  have ht : (encode { p with hands := p.hands.set c i n }).take 100 =
      (encode p).take o ++ [n.toUInt8] ++ ((encode p).drop (o + 1)).take (99 - o) := by
    rw [hcore]
    exact take_100_append_singleton _ _ _ _ (by rw [List.length_take, encode_length,
      Nat.min_eq_left (by omega)]) (by omega)
  have hd : (encode { p with hands := p.hands.set c i n }).drop 112 = (encode p).drop 112 := by
    rw [hcore]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
    rw [List.length_append, List.length_take, encode_length, Nat.min_eq_left (by omega)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [List.drop_drop]
    have harith : o + 1 + (112 - (o + 1)) = 112 := by omega
    rw [harith]
  rw [h1, h2, encodeW, ht, hd]
  simp [List.append_assoc]

/-- `encodeW` does not depend on the move number. -/
theorem encodeW_moveNumber (p : Position) (n : Nat) (w : List UInt8) :
    encodeW { p with moveNumber := n } w = encodeW p w := rfl

/-- The `encodeW` block after the two board stores and the side store of a
    non-capturing normal move (promoting or not): clearing `src`, setting `dst`
    to the moved piece and flipping the side yields the block of `p.play m`.
    (The `moveNumber` field is irrelevant to `encode`, so it is not tracked.) -/
theorem encodeW_play_normal_nocap {p : Position} {w T : List UInt8}
    {s d : Square} {pc : Piece} {pr : Bool}
    (hS : p.board.length = 81) (hpc : p.pieceAt s = some pc)
    (hk : (movedPiece p.side pc pr).type ≠ .king) (hnes : p.pieceAt d = none)
    (hdk : ∀ c', p.pieceAt d ≠ some ⟨c', .king⟩) (hnsd : s ≠ d) :
    (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val
        (pieceByte (some (movedPiece p.side pc pr)))).take 96 ++
      le32 (p.side.opp).idx ++
      (wr1 (wr1 (encodeW p w ++ T) s.val 0) d.val
        (pieceByte (some (movedPiece p.side pc pr)))).drop 100
      = encodeW (p.play (.normal s d pr)) w ++ T := by
  let p1 : Position := { p with board := Position.setSq p.board s none }
  let p2 : Position :=
    { p1 with board := Position.setSq p1.board d (some (movedPiece p.side pc pr)) }
  have hS1 : p1.board.length = 81 := by
    simp [p1, setSq_length, hS]
  have hd1 : p1.pieceAt d = p.pieceAt d := by
    change ({ p with board := Position.setSq p.board s none } : Position).pieceAt d = p.pieceAt d
    rw [pieceAt_setSq p p.board hS s none d]
    simp [show d ≠ s from fun e => hnsd e.symm]
  have hdk1 : ∀ c', p1.pieceAt d ≠ some ⟨c', .king⟩ := by
    intro c' h
    rw [hd1] at h
    exact hdk c' h
  have hsrc : ∀ c', p.pieceAt s ≠ some ⟨c', .king⟩ := by
    intro c' hc
    rw [hpc] at hc
    have hpc' : pc = ⟨c', .king⟩ := Option.some.inj hc
    subst pc
    exact hk (by cases pr <;> rfl)
  have h1 : wr1 (encodeW p w ++ T) s.val 0 = encodeW p1 w ++ T := by
    simpa [wr1, p1] using encodeW_clear (p := p) (w := w) (T := T) (s := s) hS hsrc
  have h2 : wr1 (encodeW p1 w ++ T) d.val
        (pieceByte (some (movedPiece p.side pc pr))) = encodeW p2 w ++ T := by
    simpa [wr1, p2] using encodeW_set_piece (p := p1) (w := w) (T := T) (s := d)
      (pc := movedPiece p.side pc pr) hS1 hk hdk1
  have h3 : (encodeW p2 w ++ T).take 96 ++ le32 (p.side.opp).idx ++
        (encodeW p2 w ++ T).drop 100 = encodeW { p2 with side := p.side.opp } w ++ T :=
    encodeW_side p2 w T (p.side.opp)
  rw [h1, h2, h3]
  have hpos : ({ p2 with side := p.side.opp } : Position) =
      { p.play (.normal s d pr) with moveNumber := p.moveNumber } := by
    simp only [p1, p2, Position.play, hpc, hnes, movedPiece]
  rw [hpos, encodeW_moveNumber]

/-- The branch block of a capturing normal move: the hand byte store followed by
    the `src` clear keep the `encodeW` shape. -/
theorem encodeW_hand_clear {p : Position} {w T : List UInt8} {c : Color} {i : Fin 7}
    {n : Nat} {s : Square}
    (hS : p.Shaped) (hn : n < 256) (hs : ∀ c', p.pieceAt s ≠ some ⟨c', .king⟩) :
    wr1 (wr1 (encodeW p w ++ T) (81 + 7 * c.idx + i.val) n.toUInt8) s.val 0
      = encodeW ({ p with hands := p.hands.set c i n, board := Position.setSq p.board s none }
          : Position) w ++ T := by
  have h1 : wr1 (encodeW p w ++ T) (81 + 7 * c.idx + i.val) n.toUInt8
      = encodeW ({ p with hands := p.hands.set c i n } : Position) w ++ T := by
    simpa [wr1] using
      encodeW_hand (p := p) (w := w) (T := T) (c := c) (i := i) (n := n) hS hn
  have hS' : ({ p with hands := p.hands.set c i n } : Position).board.length = 81 := by
    simpa using hS.1
  have hs' : ∀ c', ({ p with hands := p.hands.set c i n } : Position).pieceAt s
      ≠ some ⟨c', .king⟩ := by
    intro c' h
    exact hs c' (by simpa [Position.pieceAt] using h)
  have h2 : wr1 (encodeW { p with hands := p.hands.set c i n } w ++ T) s.val 0
      = encodeW ({ p with hands := p.hands.set c i n, board := Position.setSq p.board s none }
          : Position) w ++ T := by
    simpa [wr1] using
      encodeW_clear (p := { p with hands := p.hands.set c i n }) (w := w) (T := T)
        (s := s) hS' hs'
  rw [h1, h2]

end Shogi.C.Proofs
