import IGBlueprint.Lib.N36_2FinUni
import IGBlueprint.Lib.N36_2FinSrv
import IGBlueprint.Lib.N34_5FinSamLvl

/-!
# Node 36.2, step `GapStep`: the levels of the chain

`Lev`: the chain of the contour before the target, in the plane. `Lev.top`: the last time of a level. `Lev.sep`: the first level at
which a point is separated. `lens_at`: the disk of a mark before the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

/-- The chain of the contour before the target. -/
structure Lev (c : Contour) (u : ℂ) (e : Inward) : Prop where
  area : c.atArea
  mark : ∀ t, c.η t = u ↔ t = c.through u
  cont : ContinuousOn e.A (Iio (c.through u))
  mono : MonotoneOn e.A (Iio (c.through u))
  onto : ∀ s, ∃ t < c.through u, e.A t = s
  dom : ∀ t < c.through u, ∀ z, z - u ∈ points (e.U (e.A t)) ↔ z ∈ rm c u t
  disk : ∀ s, normalizedDisk (e.U s) s (e.f s)
  ode : separatorODE univ e.w e.v
  flow : ∀ s t, s < t → ∀ z ∈ D, localCoord (e.f t) z = localCoord (e.f s) ((e.future s 0).inv (t-s).toNNReal z)

variable {k : ℝ} {u z : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e : Inward} {X : PlaneRay} {i m n : ℕ} {t s σ : ℝ}

theorem Chn.lev (hS : Sites q u) (G : Geo k q L R c) (C : Chn k u q L R c e X) : Lev c u e := by
  obtain ⟨hI, hη, ⟨-, hm, -, -, hc, hmo, ho, hd⟩, ho', -, hN, hfl⟩ := C.contour
  obtain ⟨m, hm'⟩ := hS.mem
  refine ⟨contour_area G, fun t => by rw [← hm']; exact eta_iff G m t, hI ▸ hc, hI ▸ hmo, fun s => ?_, fun t ht z => ?_, hN, ho', hfl⟩
  · obtain ⟨t, ht, h⟩ := (ho ▸ mem_univ s : s ∈ e.A '' e.I)
    rw [hI] at ht
    exact ⟨t, ht, h⟩
  · have htI : t ∈ e.I := hI ▸ ht
    have h1 := (hd t htI).2
    have h2 : e.η '' Iic t = cen c u '' Iic t := image_congr fun r hr => hη r (hm t htI hr)
    rw [h2] at h1
    show z - u ∈ e.survivor t ↔ _
    rw [h1]
    have h3 := srv_iff c u t (z - u)
    rw [sub_add_cancel] at h3
    exact h3

namespace Lev

variable (H : Lev c u e)
include H

theorem self (ht : t < c.through u) : u ∈ rm c u t := mem_connectedComponentIn (by
  rintro ⟨r, hr, h⟩
  have h1 := (H.mark r).1 h
  have h2 : r ≤ t := hr
  linarith)

theorem lvl_ne (hs : s < c.through u) (ht : t < c.through u) (h : e.A s ≠ e.A t) : rm c u s ≠ rm c u t := fun hr => by
  have h1 : points (e.U (e.A s)) = points (e.U (e.A t)) := by
    ext z
    have h2 := H.dom s hs (z + u)
    have h3 := H.dom t ht (z + u)
    rw [add_sub_cancel_right] at h2 h3
    rw [h2, h3, hr]
  have h2 : e.U (e.A s) = e.U (e.A t) := TopologicalSpace.Opens.ext h1
  have h3 := H.disk (e.A s)
  rw [h2] at h3
  exact h (lvl_eq h3 (H.disk (e.A t)))

/-- **The last time of a level.** -/
theorem top (s : ℝ) : ∃ t < c.through u, e.A t = s ∧ ∀ r, t < r → r < c.through u → s < e.A r := by
  obtain ⟨t₀, h1, h2⟩ := H.onto s
  obtain ⟨t₁, h3, h4⟩ := H.onto (s+1)
  have h01 : t₀ ≤ t₁ := by
    by_contra hn
    have := H.mono h3 h1 (not_le.1 hn).le
    linarith
  have hsub : Icc t₀ t₁ ⊆ Iio (c.through u) := fun r hr => hr.2.trans_lt h3
  have hK : IsCompact (Icc t₀ t₁ ∩ e.A ⁻¹' Iic s) :=
    isCompact_Icc.of_isClosed_subset ((H.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ⟨h5, h6⟩, h7⟩ := hK.exists_isGreatest ⟨t₀, ⟨le_rfl, h01⟩, h2.le⟩
  have ht := hsub h5
  refine ⟨t, ht, le_antisymm h6 (h2.symm.le.trans (H.mono h1 ht h5.1)), fun r hr hr' => ?_⟩
  by_contra hn
  rcases le_or_gt r t₁ with h8 | h8
  · exact absurd (h7 ⟨⟨h5.1.trans hr.le, h8⟩, not_lt.1 hn⟩) hr.not_ge
  · have := H.mono h3 hr' h8.le
    linarith [not_lt.1 hn]

/-- The levels at which `v` is separated. -/
def _root_.IGBlueprint.Lib.N36_2Fin.Sep (e : Inward) (u v : ℂ) : Set ℝ := {s | v - u ∉ points (e.U s)}

theorem sep_iff {v : ℂ} (ht : t < c.through u) : e.A t ∈ Sep e u v ↔ v ∉ rm c u t := not_congr (H.dom t ht v)

theorem sep_up {v : ℂ} (hs : s ∈ Sep e u v) (h : s ≤ σ) : σ ∈ Sep e u v := by
  rcases h.eq_or_lt with rfl | h
  · exact hs
  obtain ⟨t, h1, rfl⟩ := H.onto s
  obtain ⟨t', h2, rfl⟩ := H.onto σ
  have h3 : t ≤ t' := by
    by_contra hn
    exact absurd (H.mono h2 h1 (not_le.1 hn).le) h.not_ge
  exact (H.sep_iff h2).2 fun h4 => (H.sep_iff h1).1 hs (rm_anti u h3 h4)

/-- **The first level at which a point is separated.** -/
theorem sep {v : ℂ} (hn : (Sep e u v).Nonempty) : sInf (Sep e u v) ∈ Sep e u v ∧ ∀ s < sInf (Sep e u v), s ∉ Sep e u v := by
  have hb : BddBelow (Sep e u v) := by
    obtain ⟨s, h1, h2⟩ := rm_far H.area u v (c.through u - 1)
    have h3 : s < c.through u := by linarith
    refine ⟨e.A s, fun r hr => ?_⟩
    by_contra h4
    exact (H.sep_iff h3).1 (H.sep_up hr (not_le.1 h4).le) h2
  refine ⟨?_, fun s hs h => absurd (csInf_le hb h) hs.not_ge⟩
  obtain ⟨t, h1, h2, h3⟩ := H.top (sInf (Sep e u v))
  rw [← h2, H.sep_iff h1]
  intro h4
  obtain ⟨ε, hε, h5⟩ := rm_right H.area h4
  set r := min (t + ε) ((t + c.through u)/2) with hr
  have h6 : t < r := lt_min (by linarith) (by linarith)
  have h7 : r < c.through u := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨s, h8, h9⟩ := exists_lt_of_csInf_lt hn (h3 r h6 h7)
  exact (H.sep_iff h7).1 (H.sep_up h8 h9.le) (rm_anti u (min_le_left _ _) h5)

end Lev

/-- **The disk of a mark before the target.** -/
theorem lens_at (hS : Sites q u) (G : Geo k q L R c) (h : c.through (q i) < c.through u) :
    ∃ l, Fit k (L i) (R i) l ∧ points (l.window (q i)) = rm c u (c.through (q i)) := by
  have hu : u ∈ points (c.openSide (q i) .right) := (G.prj_act hS i).1 h
  have hF := G.future hS i
  rcases le_or_gt k 2 with hk | hk
  · obtain ⟨⟨l, h1, h2⟩, -⟩ := G.one hk i
    refine ⟨l, ⟨h1, h2⟩, ?_⟩
    have h3 := G.prj_comp i h1
    have h4 := ((G.one hk i).2 l h1).1
    rw [h4] at h3 ⊢
    obtain ⟨x, hx, e⟩ := h3
    have h5 : u ∈ connectedComponentIn (points (c.openSide (q i) .right)) x := e ▸ hu
    rw [e, connectedComponentIn_eq h5, hF]; rfl
  · obtain ⟨l, h1, h2, h3⟩ := (G.many hk i .right).2.1 _ ⟨u, hu, rfl⟩
    refine ⟨l, ⟨h1, h2⟩, ?_⟩
    rw [h3, hF]; rfl

end IGBlueprint.Lib.N36_2Fin
