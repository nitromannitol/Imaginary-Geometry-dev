import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N11_4SdyCut

/-! # Node 11.4, the middle of a walk: the wall which the records know (text change to `Known`, `recW`)

At a boxed end the second walk may touch the wall at levels up to `5L` (`WallShape`, `Staged`), and the gate has to lie beyond all touches.
There its rail runs on the wall, on which the first walk goes; but the record of the first walk begins at level `0`. So the old words
`q ∈ (Φ.seen z.y).1.trace` cannot be met there. The records know this piece of the flank all the same: it is the ray.

`rayNear`: the wall in the windows of the boxed ends, fixed with the strand. `ray_wal`: it lies on the flank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sqm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff level_iff ray_unique)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {y : Curve} {e : End}

/-- The wall in the windows of the boxed ends. -/
def rayNear (Φ : Strand A) : Set Sph :=
  {q | q ∈ closure Φ.s.physicalRay ∧ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∨ Boxed Φ.i Φ.b Φ.u ∧ q ∈ wnd Φ Φ.b)}

/-- **At a boxed end the first walk runs along the whole wall in the window.** -/
theorem ray_first (hi : Φ.i = false) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) (hb : Boxed Φ.i e Φ.u) :
    closure Φ.s.physicalRay ∩ wnd Φ e ⊆ y.trace := by
  rintro q ⟨hq, hn⟩
  have h0 : e.wallValue (Φ.p.wall Φ.s) ≤ 0 := by
    unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact (show e.wallValue Φ.u < 0 from hb).le
  obtain ⟨hs, hh, h1, -⟩ := hy
  have hr := (h1 e h0).1
  have e1 : (e.outward y).trace = y.trace := N12_2Fin.out_trace e y
  have st : (e.outward y).start = tip e := N12_2Fin.out_start hh
  have fi : (e.outward y).finish = tip (oth e) := N12_2Fin.out_finish hh
  have si : (e.outward y).Simple := N12_2Fin.out_simple hs
  rw [← e1]
  by_cases ht : q = tip e
  · rw [ht, ← st]; exact ⟨0, I0, rfl⟩
  have hl : q ∈ extendedLevel e (e.sign * level q) ∧ Φ.h e - 40 * Φ.L < e.sign * level q := by
    rcases near_iff.1 hn with h | ⟨h2, h3, h4⟩
    · exact absurd h ht
    · exact ⟨level_iff.2 ⟨h2, h3, rfl⟩, h4⟩
  obtain ⟨t, E, h2⟩ := endAt_flat' (h := e.sign * level q) si st (by
    rw [fi]
    have h3 := N11_4Ssa.tip_far (oth e) (e.sign * level q)
    rwa [oth_oth] at h3) hl.2 hr
  exact ⟨t, E.mem, ray_unique (h2 t ⟨E.mem.1, le_rfl⟩) hq E.at_w hl.1⟩

/-- The known piece of the wall lies on the flank. -/
theorem ray_wal (hy : N11_4Sdj.Before Φ y) : rayNear Φ ⊆ wal Φ y := by
  rintro q ⟨hq, h⟩
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · unfold wal flk; rw [ite_eq_left rfl, ite_eq_left hi, N11_4Sdy.ray_tr]; exact hq
  · unfold wal flk; rw [ite_eq_left rfl, hi]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ray_first hi (hy hi) h1 ⟨hq, h2⟩
    · exact ray_first hi (hy hi) h1 ⟨hq, h2⟩

end IGBlueprint.Lib.N11_4Sqm
