import IGBlueprint.Lib.N63_1FinRec
import IGBlueprint.Lib.N49_2FinTgrPhy
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N29_8FinPos

/-!
# Node 63.1: the map of the common disk of a clean host

`Sit d`: the two charts of a host extend to the line, and the closing point of the upper disk is not in the closure of the common disk.
`shr_of`: then the map `common d` has the properties `Shr`. The fresh shores are in the boundary of the upper disk since the chart of a cut goes
to the open half-plane on a dense set of its support (`cut_dense`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Lib.N50_2Fin (Site)
open IGBlueprint.Host (driver toV)
open IGBlueprint.Host (cut)

variable {d : Host} {s : Side}

/-- **The charts of a host at the line.** -/
structure Sit (d : Host) : Prop where
  extC : Extended d.inC half (onSphere (d.C.window d.z))
  extV : Extended (d.V.chartAt d.u) half (onSphere (d.V.window d.u))
  nob : d.inC pole ∉ closure d.D

theorem exch_exch (x : Sph) : exchange (exchange x) = x := N3_2.exchange_exchange x

theorem exch_up {x : Sph} (h : x ∈ half) : exchange x ∈ half := N17_2Raw.mapsTo_exchange_half h
theorem exch_cl {x : Sph} (h : x ∈ closure half) : exchange x ∈ closure half := N3_2.mapsTo_exchange h
theorem exch_not {x : Sph} (h : x ∉ half) : exchange x ∉ half := fun h1 => h (by have := exch_up h1; rwa [exch_exch] at this)

theorem compact_cl : IsCompact (closure half) := isClosed_closure.isCompact

theorem pole_not (U : Window) : pole ∉ onSphere U := by
  rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h

/-- The points of a closed half ball whose real points are in an interval. -/
theorem re_mem {z : ℂ} {y r : ℝ} (hz : z ∈ closedBall (y : ℂ) r) : |z.re - y| ≤ r := by
  have h1 : |z.re - y| ≤ ‖z - (y : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (y : ℂ))
  have h2 := mem_closedBall.1 hz
  rw [Complex.dist_eq] at h2
  exact h1.trans h2

/-- **The chart of a cut is in the open half-plane at a dense set** of the part of the line between the two edges. -/
theorem cut_dense {A : Curve} (h : N48_2Fin.Cut A) {c : NNReal} (hE : A.halfCut.hydro 1 c A.hydroChart) {a b : ℝ} (hab : a < b)
    (hI : Ioo a b ⊆ Ioo (A.endImage .left) (A.endImage .right)) : ∃ y ∈ Ioo a b, A.hydroChart (realPt y) ∈ half := by
  by_contra hcon
  push Not at hcon
  have hx := hE.1
  have hex : pt '' A.halfCut.exterior 1 ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ N48_2Fin.Ex A := hz
    rw [h.ex] at h1
    exact ⟨z, h1.1, rfl⟩
  have hInc : Inc A.hydroChart := ⟨hx.2, fun p hp => hex (hx.1.2.2.1.mapsTo hp), hx.1.2.2.1.injOn, h.conf.1⟩
  -- the values at the line
  have hval : ∀ y : ℝ, A.hydroChart (realPt y) = pt (N48_2Fin.Fc A y) := fun y => by
    haveI := N29_3R.neBot y
    have h1 : Tendsto (fun z : ℂ => A.hydroChart (pt z)) (𝓝[H] (y : ℂ)) (𝓝 (A.hydroChart (realPt y))) := by
      have h2 : ContinuousWithinAt (A.hydroChart ∘ pt) H (y : ℂ) :=
        ContinuousWithinAt.comp (f := pt) (hx.2 (pt (y : ℂ)) (realPt_mem y)) OnePoint.continuous_coe.continuousWithinAt
          fun z hz => subset_closure ⟨z, hz, rfl⟩
      exact h2.tendsto
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((OnePoint.continuous_coe.tendsto _).comp (h.lim y)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨w, -, e⟩ := hex (hx.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩))
    show pt (value (A.hydroChart (pt z))) = _
    rw [← e]; rfl
  have hreal : ∀ y ∈ Ioo a b, A.hydroChart (realPt y) ∈ range realPt := fun y hy => by
    have h1 : A.hydroChart (realPt y) ∈ A.trace := by rw [hval]; exact h.mid (hI hy)
    rcases closed_cases (h.sub h1).1 with h2 | h2 | ⟨v, h2⟩
    · exact absurd h2 (hcon y hy)
    · exact absurd h2 (h.sub h1).2
    · exact ⟨v, h2.symm⟩
  set y₀ := (a + b) / 2 with hy₀
  have hy : y₀ ∈ Ioo a b := ⟨by rw [hy₀]; linarith, by rw [hy₀]; linarith⟩
  obtain ⟨⟨r, hr, H⟩, -⟩ := hInc.near (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) hreal)
  set s := min r ((b - a) / 4) with hsd
  have hs : 0 < s := lt_min hr (by linarith)
  have hsab : s ≤ (b - a) / 4 := min_le_right _ _
  obtain ⟨-, -, hN⟩ := H s hs (min_le_left _ _)
  -- the path is near this point at a time in the open half-plane
  have h1 : A.hydroChart (realPt y₀) ∈ A.trace := by rw [hval]; exact h.mid (hI hy)
  obtain ⟨t₀, ht₀, e₀⟩ := h1
  have h2 : ∃ᶠ t in 𝓝 t₀, t ∈ unitInterval ∧ A.run t ∈ half := mem_closure_iff_frequently.1 (h.dns ht₀)
  have h3 : Tendsto A.run (𝓝 t₀) (𝓝 (A.hydroChart (realPt y₀))) := by
    rw [← e₀]; exact (N17_2Window.continuous_run A).tendsto t₀
  have h4 := h3.eventually (eventually_nhdsWithin_iff.1 (Filter.eventually_of_mem hN fun x hx => hx))
  obtain ⟨t, ⟨ht, hth⟩, h5⟩ := (h2.and_eventually h4).exists
  obtain ⟨_, ⟨z, hz, rfl⟩, e1⟩ := h5 (subset_closure hth)
  rcases (N29_7Fin.mem_clH.1 hz.2).eq_or_lt with hi | hi
  · have h6 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hi])
    have h7 := abs_le.1 (re_mem hz.1)
    refine hcon z.re ⟨by rw [hy₀] at h7; linarith [h7.1], by rw [hy₀] at h7; linarith [h7.2]⟩ ?_
    have h8 : A.hydroChart (realPt z.re) = A.run t := by rw [← e1]; exact congrArg (fun w => A.hydroChart (pt w)) h6.symm
    rw [h8]; exact hth
  · obtain ⟨w, hw, e2⟩ := hx.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hi, rfl⟩)
    have h9 : w ∈ N48_2Fin.Ex A := hw
    rw [h.ex] at h9
    refine N29_8Fin.exterior_track h9 (h.mem_track.2 ?_)
    rw [e2, e1]; exact ⟨t, ht, rfl⟩

end IGBlueprint.Lib.N63_1Fin
