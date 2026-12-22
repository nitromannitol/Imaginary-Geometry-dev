import IGBlueprint.Lib.N27_1Escape
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N6_4Reflect

/-! Node 27.1 (board draft, igc-c2), I-c: `Corridor.fits` for the paper's narrow Jordan corridor.
Take the outer region to be the whole upper half-plane `hWin`, so the outer clauses (collars,
closure) are trivial. `f` is the conformal map of `H` onto the Jordan corridor in the slit window `V`.
`V` itself is doubly connected, so `f` is not onto `V`. Escape comes from boundary limits of `f`
outside `V` near the contacts (prime-end collars at the tip `p` and at `0`). The observation window is
the actual crosscut corridor of `N5_4.actual_crosscut_corridor`. Its collar clause makes both
endpoints interior contacts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem ofReal_mem_closure_H (t : ℝ) : (t : ℂ) ∈ closure IGBlueprint.H := by
  change (t : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im 0]
  simp

/-- A collar `ball u δ ∩ H` inside the observation window makes `u` an interior contact. -/
theorem mem_interior_contacts {C : Corridor} {u δ : ℝ} (hδ : 0 < δ)
    (hsub : Metric.ball (u : ℂ) δ ∩ IGBlueprint.H ⊆ points C.obs) : u ∈ interior C.contacts := by
  refine mem_interior.2 ⟨Ioo (u - δ) (u + δ), fun t ht => ?_, isOpen_Ioo,
    ⟨by linarith, by linarith⟩⟩
  have hb : (t : ℂ) ∈ Metric.ball (u : ℂ) δ := ofReal_mem_ball_of_mem_Ioo ht
  exact closure_mono hsub (Metric.isOpen_ball.inter_closure ⟨hb, ofReal_mem_closure_H t⟩)

/-- A continuous arg-lift of `f′` on `H` for an injective holomorphic `f` (Lib). -/
theorem exists_lift_H {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f IGBlueprint.H)
    (hi : InjOn f IGBlueprint.H) : ∃ a : ℂ → ℝ, Lift IGBlueprint.H f a :=
  N4_6LaunchLift.exists_physical_lift hd hi

/-- **Boundary limits from a continuous extension.** If the sphere extension `F` of the corridor
chart (as in `N5_4InverseChart.exists_inverse_chart`) is continuous within the closed half-plane at
the real point `t` with a finite value `q`, then the corridor map `localCoord F` tends to `q` at `t`
from `H`. This supplies the limits `hlim` of `fits_of_halfPlane` once `q ∉ V` is known on the
collars. -/
theorem tendsto_localCoord_of_continuousWithinAt {F : SphereMap} {t : ℝ} {q : ℂ}
    (hF : ContinuousWithinAt F (closure half) (realPt t)) (hq : F (realPt t) = pt q) :
    Tendsto (localCoord F) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : Tendsto pt (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝[closure half] (realPt t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun z hz =>
      subset_closure (show pt z ∈ half from ⟨z, hz, rfl⟩)
  have h2 : Tendsto F (𝓝[closure half] (realPt t)) (𝓝 (pt q)) := by
    rw [← hq]
    exact hF
  exact (N1_1.continuousAt_value q).tendsto.comp (h2.comp h1)

/-- **`fits` with outer region `H`.** `f` is a conformal map of `H` onto a Jordan corridor inside the
slit window `V` (the paper's narrow corridor from the tip `p` to `0`). The slit window itself is
doubly connected, so `f` is not onto `V`. Near the contacts, `f` has boundary limits outside `V` (the
prime-end collars at `p` and `0`). This gives the escape clause. -/
theorem fits_of_halfPlane {V obs : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} {x y : ℝ}
    (hV : Greenian V) (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hmap : MapsTo f IGBlueprint.H (points V)) (hL : Lift IGBlueprint.H f a)
    (hobs : IsRegion (points obs)) (hcpt : IsCompact (closure (points obs)))
    (hobsH : points obs ⊆ IGBlueprint.H) (hxy : x ≠ y)
    (hx : x ∈ interior (Corridor.mk hWin obs x y f a).contacts)
    (hy : y ∈ interior (Corridor.mk hWin obs x y f a).contacts)
    (hlim : ∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u - r) (u + r), ∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) :
    (Corridor.mk hWin obs x y f a).fits V := by
  have hreg : IsRegion (points hWin) := N2_3.isRegion_H
  refine ⟨hV, hreg, fun z hz => hz, hobs, hcpt, fun z hz => hz.2, fun z hz => hobsH hz, hxy, hx, hy,
    hd, hi, hmap, hL, fun u hu => ?_⟩
  obtain ⟨r, hr, ht⟩ := hlim u hu
  refine ⟨r, hr, fun z hz => hz.2, fun t htr K hKV hK => ?_⟩
  obtain ⟨q, hq, hfq⟩ := ht t htr
  exact eventually_not_mem_of_tendsto hq hfq hK hKV

/-- **`fits` from a conformal corridor chart.** A conformal bijection `f : H → D` onto a corridor
`D ⊆ V` (as produced by `exists_inverse_chart`, `localCoord F`) gives the outer clauses of
`fits_of_halfPlane`, with the lift from `exists_lift_H`. -/
theorem fits_of_conformal {V obs : Window} {f : ℂ → ℂ} {D : Set ℂ} {x y : ℝ} (hV : Greenian V)
    (hf : SupercriticalConformalCovariance.IsConformalBijection f IGBlueprint.H D)
    (hDV : D ⊆ points V) (hobs : IsRegion (points obs)) (hcpt : IsCompact (closure (points obs)))
    (hobsH : points obs ⊆ IGBlueprint.H) (hxy : x ≠ y) :
    ∃ a : ℂ → ℝ, Lift IGBlueprint.H f a ∧
      ((x ∈ interior (Corridor.mk hWin obs x y f a).contacts) →
        (y ∈ interior (Corridor.mk hWin obs x y f a).contacts) →
        (∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
          ∀ t ∈ Ioo (u - r) (u + r), ∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) →
        (Corridor.mk hWin obs x y f a).fits V) := by
  obtain ⟨a, ha⟩ := exists_lift_H hf.1 hf.2.injOn
  exact ⟨a, ha, fun hx hy hlim => fits_of_halfPlane hV hf.1 hf.2.injOn
    (fun z hz => hDV (hf.2.mapsTo hz)) ha hobs hcpt hobsH hxy hx hy hlim⟩

/-- **The observation window from the actual crosscut corridor.** The image of the open disk is a
region with compact closure inside `H`, and both crosscut endpoints are interior contacts. -/
theorem obs_of_crosscut {g : ℂ → ℂ} {x : ℝ} (hgc : ContinuousOn g (Metric.closedBall 0 1))
    (hgo : IsOpen (g '' Metric.ball 0 1)) (hgH : g '' Metric.ball 0 1 ⊆ IGBlueprint.H)
    (hcol : ∀ u ∈ ({0, x} : Set ℝ), ∃ δ > 0,
      Metric.ball (u : ℂ) δ ∩ IGBlueprint.H ⊆ g '' Metric.ball 0 1)
    (V : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) :
    let obs : Window := ⟨g '' Metric.ball 0 1, hgo⟩
    IsRegion (points obs) ∧ IsCompact (closure (points obs)) ∧ points obs ⊆ IGBlueprint.H ∧
      (0 : ℝ) ∈ interior (Corridor.mk V obs 0 x f a).contacts ∧
      x ∈ interior (Corridor.mk V obs 0 x f a).contacts := by
  intro obs
  have hK : IsCompact (g '' Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hgc
  have hsub : g '' Metric.ball 0 1 ⊆ g '' Metric.closedBall 0 1 :=
    image_mono Metric.ball_subset_closedBall
  refine ⟨⟨hgo, (Metric.isConnected_ball one_pos).image _ (hgc.mono Metric.ball_subset_closedBall)⟩,
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed), hgH, ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hcol 0 (by simp)
    exact mem_interior_contacts hδ h
  · obtain ⟨δ, hδ, h⟩ := hcol x (by simp)
    exact mem_interior_contacts hδ h

/-- The lift of `arg f'` of a half-plane self-map that is real on an open real set tends to one
integer turn along each interval of that set (reflection, `N6_4.turnRegular_of`, `N6_4.interval_turn`). -/
theorem contact_turn {F : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hc : ContinuousOn F (QuantumZipper.H ∪ Complex.ofReal '' I))
    (hd : DifferentiableOn ℂ F QuantumZipper.H) (hreal : ∀ x ∈ I, (F x).im = 0)
    (hm : MapsTo F QuantumZipper.H QuantumZipper.H) (hi : InjOn F QuantumZipper.H)
    (hl : Lift QuantumZipper.H F a) {l r : ℝ} (hlr : l < r) (hsub : Ioo l r ⊆ I) :
    ∃ n : ℤ, ∀ x ∈ Ioo l r,
      Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((n : ℝ) * (2 * Real.pi))) :=
  N6_4.interval_turn hlr fun x hx => N6_4.turnRegular_of hI hc hd hreal hm hi hl (hsub hx)

/-- **I-c (iii): `matched` from boundary limits.** For constant ambient data `m₀`, a corridor is
matched to a word if near every contact the lift of `arg f'` tends to one integer turn `n·2π`
(N6_4.interval_turn gives this for corridor maps real on the contacts), the contacts avoid the
marks, and the word heights there equal `m₀ − χ·n·2π`. The word mean has the heights as boundary
values off the marks (`N4_1.mean_spec'`). -/
theorem matched_of_limits {C : Corridor} {q : ℝ} {w : Word} {m₀ : ℝ} (n : ℤ)
    (h : ∀ x ∈ C.contacts, ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r),
      Tendsto C.a (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 ((n : ℝ) * (2 * Real.pi))) ∧
      t ∉ w.marks ∧ w.heights q t = m₀ - chi q * ((n : ℝ) * (2 * Real.pi))) :
    C.matched q w (fun _ => m₀) := by
  intro x hx
  obtain ⟨r, hr, hx'⟩ := h x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨ha, hm, hh⟩ := hx' t ht
  have hmean : Tendsto (w.mean q) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (w.heights q t)) :=
    (N4_1.mean_spec' q w).2.2 t hm
  have hlim : Tendsto (fun z => m₀ - chi q * C.a z - w.mean q z) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝 (m₀ - chi q * ((n : ℝ) * (2 * Real.pi)) - w.heights q t)) :=
    (tendsto_const_nhds.sub (ha.const_mul (chi q))).sub hmean
  rw [hh, sub_self] at hlim
  exact hlim

end IGBlueprint.Lib.N27_1
