/-
  R5 fid 41: 64-bit history-length loads at 41080 from an `encodeW` block.
-/
import Shogi.C.Proofs.MakeMoveTail5Blocks
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
open MiniC Shogi Shogi.C Shogi.C.Proofs

namespace Shogi.C.Proofs

/-- Dropping a prefix of at least 114 bytes from `encodeW p w ++ T` leaves `T`. -/
theorem encodeW_drop_above {p : Position} {w T : List UInt8} (hw : w.length = 12) {o : Nat}
    (ho : 114 ≤ o) : (encodeW p w ++ T).drop o = T.drop (o - 114) := by
  rw [List.drop_append]
  rw [List.drop_eq_nil_of_le (by rw [encodeW_length p hw]; omega)]
  rw [List.nil_append, encodeW_length p hw]

/-- A read beyond the 114-byte `encodeW` prefix only sees the tail. -/
theorem readBytes_encodeW_above {m : Mem} {b o n : Nat} {p : Position} {w T : List UInt8}
    (hb : m b = some (encodeW p w ++ T)) (hw : w.length = 12) (ho : 114 ≤ o)
    (hfit : o + n ≤ 114 + T.length) :
    readBytes m b o n = .ok ((T.drop (o - 114)).take n) := by
  rw [MiniC.readBytes.eq_def, hb]
  simp only
  rw [show (encodeW p w ++ T).length = 114 + T.length by
    rw [List.length_append, encodeW_length p hw]]
  rw [if_pos hfit, encodeW_drop_above hw ho]

/-- Reads beyond 114 bytes agree for two `encodeW` blocks sharing the tail. -/
theorem readBytes_eq_of_encodeW {m m' : Mem} {b o n : Nat} {p q : Position}
    {w w' T : List UInt8} (hb : m b = some (encodeW p w ++ T))
    (hb' : m' b = some (encodeW q w' ++ T)) (hw : w.length = 12) (hw' : w'.length = 12)
    (ho : 114 ≤ o) (hfit : o + n ≤ 114 + T.length) :
    readBytes m b o n = readBytes m' b o n := by
  rw [readBytes_encodeW_above hb hw ho hfit, readBytes_encodeW_above hb' hw' ho hfit]

/-- The 64-bit history-length load at 41080, for a state whose block is an
    `encodeW` block. -/
theorem ev_load_histlen_encodeW {s : State} {posBlock hl : Nat} {p : Position}
    {w T : List UInt8}
    (hl0 : s.locals 0 = some (posPtr' posBlock)) (hro : s.ro = false)
    (hpos : s.mem posBlock = some (encodeW p w ++ T)) (hw : w.length = 12)
    (hTlen : (encodeW p w ++ T).length = 41088) (h64 : hl < 2 ^ 64)
    (hread : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 41080))
      (.int IntTy.u64 hl) := by
  refine ev_load0_of_load_null hl0 hpos (by rw [hTlen]; omega) ?_
  simp only [load, Ty.size, IntTy.bytes, IntTy.u64]
  rw [hread]
  simp only [Res.bind_eq, Res.bind_ok, Res.pure_eq]
  rw [decodeLE_encodeLE_8 h64]

/-- The history-length load after the counters path: the counters only write
    bytes below 114, so the read at 41080 is unchanged. -/
theorem ev_load_histlen_mmT5FS {s : State} {posBlock dst cidx side mn nh qc tc hl : Nat}
    {p q : Position} {w w' T : List UInt8}
    (hl0 : (mmT5FS s posBlock dst cidx side mn nh qc tc).locals 0 =
      some (posPtr' posBlock))
    (hro : (mmT5FS s posBlock dst cidx side mn nh qc tc).ro = false)
    (hposS : s.mem posBlock = some (encodeW p w ++ T))
    (hposFS : (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088) (h64 : hl < 2 ^ 64)
    (hread : readBytes s.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) :
    EvE Gen.prog (mmT5FS s posBlock dst cidx side mn nh qc tc)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl) := by
  have hsame : readBytes (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock 41080 8
      = readBytes s.mem posBlock 41080 8 :=
    readBytes_eq_of_encodeW hposFS hposS hw' hw (by omega) (by rw [hTlen]; omega)
  have hreadFS : readBytes (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock 41080 8
      = .ok (encodeLE 8 hl) := by
    rw [hsame]; exact hread
  exact ev_load_histlen_encodeW hl0 hro hposFS hw'
    (by rw [show (encodeW q w' ++ T).length = 114 + T.length by
      rw [List.length_append, encodeW_length q hw']]; exact hTlen)
    h64 hreadFS

/-- The history-length load after the counters path, with the entry block and
    the counters block sharing the tail `T`. -/
theorem ev_load_histlen_mmT5FS'_of {s sE : State} {posBlock dst cidx side mn nh qc tc hl : Nat}
    {p q : Position} {w w' T : List UInt8}
    (hl0 : (mmT5FS' s posBlock dst side mn nh qc tc).locals 0 = some (posPtr' posBlock))
    (hro : (mmT5FS' s posBlock dst side mn nh qc tc).ro = false)
    (hposE : sE.mem posBlock = some (encodeW p w ++ T))
    (hposFS : (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088) (h64 : hl < 2 ^ 64)
    (hread : readBytes sE.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) :
    EvE Gen.prog (mmT5FS' s posBlock dst side mn nh qc tc)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl) := by
  have hsame : readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock 41080 8
      = readBytes sE.mem posBlock 41080 8 :=
    readBytes_eq_of_encodeW hposFS hposE hw' hw (by omega) (by rw [hTlen]; omega)
  have hreadFS : readBytes (mmT5FS' s posBlock dst side mn nh qc tc).mem posBlock 41080 8
      = .ok (encodeLE 8 hl) := by
    rw [hsame]; exact hread
  exact ev_load_histlen_encodeW hl0 hro hposFS hw'
    (by rw [show (encodeW q w' ++ T).length = 114 + T.length by
      rw [List.length_append, encodeW_length q hw']]; exact hTlen)
    h64 hreadFS

/-- The history-length load after the counters path (king variant). -/
theorem ev_load_histlen_mmT5FS_of {s sE : State} {posBlock dst cidx side mn nh qc tc hl : Nat}
    {p q : Position} {w w' T : List UInt8}
    (hl0 : (mmT5FS s posBlock dst cidx side mn nh qc tc).locals 0 = some (posPtr' posBlock))
    (hro : (mmT5FS s posBlock dst cidx side mn nh qc tc).ro = false)
    (hposE : sE.mem posBlock = some (encodeW p w ++ T))
    (hposFS : (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock =
      some (encodeW q w' ++ T))
    (hw : w.length = 12) (hw' : w'.length = 12)
    (hTlen : 114 + T.length = 41088) (h64 : hl < 2 ^ 64)
    (hread : readBytes sE.mem posBlock 41080 8 = .ok (encodeLE 8 hl)) :
    EvE Gen.prog (mmT5FS s posBlock dst cidx side mn nh qc tc)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 41080)) (.int IntTy.u64 hl) := by
  have hsame : readBytes (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock 41080 8
      = readBytes sE.mem posBlock 41080 8 :=
    readBytes_eq_of_encodeW hposFS hposE hw' hw (by omega) (by rw [hTlen]; omega)
  have hreadFS : readBytes (mmT5FS s posBlock dst cidx side mn nh qc tc).mem posBlock 41080 8
      = .ok (encodeLE 8 hl) := by
    rw [hsame]; exact hread
  exact ev_load_histlen_encodeW hl0 hro hposFS hw'
    (by rw [show (encodeW q w' ++ T).length = 114 + T.length by
      rw [List.length_append, encodeW_length q hw']]; exact hTlen)
    h64 hreadFS

end Shogi.C.Proofs
