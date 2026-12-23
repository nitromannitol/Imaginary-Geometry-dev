import IGBlueprint.Lib.N59_1FinDefs
import IGBlueprint.Lib.N59_2FinChart
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 59.1: the inverse of a chart and boundary collars

`inv f`: the inverse of the chart `f` on `f '' H`. `Slit.grab`: a connected set off `T` which meets the domain of a chart lies in
this domain. `collar` is `N59_2Fin.collar` for a `Plate`: a holomorphic injective map from a half ball into the domain of the
chart, with boundary values off this domain, gives a holomorphic extension of the coordinate change to a full ball.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

theorem H_sub : H ⊆ Hbar := fun z hz => le_of_lt (show 0 < z.im from hz)

theorem mem_closure_uh {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure H := N59_2Fin.mem_closure_uh hz

/-- The inverse of a chart. -/
def inv (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f H

variable {f : ℂ → ℂ} {θ : ℂ → ℝ}

theorem inv_mem {w : ℂ} (h : w ∈ f '' H) : inv f w ∈ H := Function.invFunOn_mem h

theorem inv_right {w : ℂ} (h : w ∈ f '' H) : f (inv f w) = w := Function.invFunOn_eq h

theorem inv_left (c : Plate f θ) {z : ℂ} (hz : z ∈ H) : inv f (f z) = z :=
  c.inj (inv_mem (mem_image_of_mem f hz)) hz (inv_right (mem_image_of_mem f hz))

theorem strict_deriv (c : Plate f θ) {z : ℂ} (hz : z ∈ H) : HasStrictDerivAt f (deriv f z) z ∧ deriv f z ≠ 0 :=
  ⟨(c.hol.analyticAt (isOpen_uh.mem_nhds hz)).hasStrictDerivAt, (c.lift.2 z hz).1⟩

theorem open_image (c : Plate f θ) : IsOpen (f '' H) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := strict_deriv c hz
  rw [← h1.map_nhds_eq h2]
  exact image_mem_map (isOpen_uh.mem_nhds hz)

theorem inv_diff (c : Plate f θ) : DifferentiableOn ℂ (inv f) (f '' H) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := strict_deriv c hz
  have h3 := h1.to_localInverse h2
  refine (h3.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt.differentiableWithinAt
  have h4 : ∀ᶠ w in 𝓝 (f z), h1.localInverse f _ z h2 w ∈ H :=
    h3.hasDerivAt.continuousAt.eventually (by
      show ∀ᶠ y in 𝓝 (h1.localInverse f _ z h2 (f z)), y ∈ H
      rw [show h1.localInverse f _ z h2 (f z) = z from (h1.hasStrictFDerivAt_equiv h2).localInverse_apply_image]
      exact isOpen_uh.mem_nhds hz)
  filter_upwards [h4, (h1.hasStrictFDerivAt_equiv h2).eventually_right_inverse] with w h5 h6
  have h7 := inv_left c h5
  rwa [show f (h1.localInverse f _ z h2 w) = w from h6] at h7

/-- The points which go to a bounded set are bounded. -/
theorem bound_of (c : Plate f θ) (C : ℝ) : ∃ D : ℝ, ∀ z ∈ Hbar, ‖f z‖ ≤ C → ‖z‖ ≤ D := by
  have h1 := c.far.eventually (eventually_gt_atTop C)
  rw [Filter.eventually_inf_principal, ← comap_norm_atTop, Filter.eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  refine ⟨R, fun z hz h => ?_⟩
  by_contra hn
  exact absurd h (not_le.2 (hR _ (not_le.1 hn).le z rfl hz))

theorem isClosed_Hbar : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im

/-- Boundary points of the domain of a chart come from boundary points of the half-plane. -/
theorem closure_image (c : Plate f θ) {w : ℂ} (hw : w ∈ closure (f '' H)) : ∃ z ∈ Hbar, f z = w := by
  obtain ⟨D, hD⟩ := bound_of c (‖w‖ + 1)
  have hK : IsCompact (closedBall (0 : ℂ) D ∩ Hbar) := (isCompact_closedBall _ _).inter_right isClosed_Hbar
  have hI : IsClosed (f '' (closedBall (0 : ℂ) D ∩ Hbar)) := (hK.image_of_continuousOn (c.cont.mono inter_subset_right)).isClosed
  have h1 : w ∈ closure (f '' (closedBall (0 : ℂ) D ∩ Hbar)) := by
    rw [mem_closure_iff_nhds] at hw ⊢
    intro V hV
    obtain ⟨_, ⟨h2, h3⟩, z, hz, rfl⟩ := hw (V ∩ ball w 1) (inter_mem hV (ball_mem_nhds _ one_pos))
    refine ⟨_, h2, z, ⟨?_, H_sub hz⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    refine hD z (H_sub hz) ?_
    have h4 : ‖f z - w‖ < 1 := by rwa [mem_ball, dist_eq_norm] at h3
    have h5 := norm_sub_norm_le (f z) w
    linarith
  rw [hI.closure_eq] at h1
  obtain ⟨z, hz, h⟩ := h1
  exact ⟨z, hz.2, h⟩

/-- **A connected set off `T` which meets the domain of the chart lies in it.** -/
theorem Slit.grab {r : ℝ} {T : Set ℂ} {a : ℂ} (h : Slit r T a f θ) {Q : Set ℂ} (hQ : IsPreconnected Q) (hH : Q ⊆ H)
    (hT : ∀ z ∈ Q, z ∉ T) (hne : (Q ∩ f '' H).Nonempty) : Q ⊆ f '' H := by
  refine hQ.subset_of_closure_inter_subset (open_image h.plate) hne ?_
  rintro w ⟨h1, h2⟩
  obtain ⟨z, hz, rfl⟩ := closure_image h.plate h1
  rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h3 | h3
  · exfalso
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h3])
    have h4 : 0 < (f z).im := hH h2
    rcases eq_or_ne z.re 0 with h5 | h5
    · rw [hz', h5] at h2
      refine hT _ h2 ?_
      rw [Complex.ofReal_zero, h.tip]; exact h.mem
    · obtain ⟨s, hs⟩ := N42_1Fin.exists_side h5
      rw [hz'] at h2 h4
      rcases h.bd s _ hs with h6 | h6
      · exact hT _ h2 h6
      · rw [h6.1] at h4; exact lt_irrefl _ h4
  · exact ⟨z, h3, rfl⟩

/-- **Boundary collars.** -/
theorem collar (c : Plate f θ) {ψ : ℂ → ℂ} {p r : ℝ} (hr : 0 < r)
    (hψc : ContinuousOn ψ (ball (p : ℂ) r ∩ Hbar)) (hψd : DifferentiableOn ℂ ψ (ball (p : ℂ) r ∩ H))
    (hψm : MapsTo ψ (ball (p : ℂ) r ∩ H) (f '' H)) (hψi : InjOn ψ (ball (p : ℂ) r ∩ H))
    (hψr : ∀ y : ℝ, (y : ℂ) ∈ ball (p : ℂ) r → ψ y ∉ f '' H) :
    ∃ G : ℂ → ℂ, ∃ δ > 0, δ ≤ r ∧ RH G p δ ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 < z.im → G z = inv f (ψ z)) ∧
      (∀ z ∈ ball (p : ℂ) δ, z.im < 0 → (G z).im < 0) ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 ≤ z.im → f (G z) = ψ z) ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 < (deriv G z).re) ∧ ∀ z ∈ ball (p : ℂ) δ, z.im < 0 → G z = conj (inv f (ψ (conj z))) := by
  have hr2 : 0 < r / 2 := by positivity
  have hsub : closedBall (p : ℂ) (r / 2) ⊆ ball (p : ℂ) r := closedBall_subset_ball (by linarith)
  have hHc : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (p : ℂ) (r / 2)).inter_right hHc).exists_bound_of_continuousOn
    (hψc.mono (inter_subset_inter_left _ hsub))
  obtain ⟨D, hD⟩ := bound_of c C
  have hb : ∀ z ∈ H ∩ ball (p : ℂ) (r / 2), ‖inv f (ψ z)‖ ≤ D := by
    intro z hz
    have h1 := hψm ⟨hsub (ball_subset_closedBall hz.2), hz.1⟩
    refine hD _ (H_sub (inv_mem h1)) ?_
    rw [inv_right h1]
    exact hC z ⟨ball_subset_closedBall hz.2, H_sub hz.1⟩
  set B := ball (p : ℂ) (r / 2) ∩ Hbar with hB
  have hbig : ball (p : ℂ) (r / 2) ⊆ ball (p : ℂ) r := ball_subset_ball (by linarith)
  -- limits at the real points
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ ball (p : ℂ) (r / 2) →
      ∃ v : ℝ, Tendsto (fun z => inv f (ψ z)) (𝓝[H] (y : ℂ)) (𝓝 (v : ℂ)) := by
    intro y hy
    obtain ⟨δ₀, hδ₀, hs⟩ := Metric.isOpen_iff.1 isOpen_ball (y : ℂ) hy
    refine N4_5ZB.exists_limit (F := f) (U := f '' H) (p := ψ y) (δ₀ := δ₀) (M := D) c.cont c.hol
      c.inj (mapsTo_image f H) (fun _ h => inv_mem h) (fun _ h => inv_right h) (inv_diff c).continuousOn (fun z hz => hψm ⟨hbig (hs hz.2), hz.1⟩)
      (hψd.continuousOn.mono fun z hz => ⟨hbig (hs hz.2), hz.1⟩) ?_ (hψr y (hbig hy)) hδ₀
      (fun z hz => hb z ⟨hz.1, hs hz.2⟩)
    have h1 := hψc (y : ℂ) ⟨hbig hy, by show (0:ℝ) ≤ (y : ℂ).im; simp⟩
    refine h1.tendsto.mono_left ?_
    rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hbig hy)))]
    exact nhdsWithin_mono _ H_sub
  have hΦd : DifferentiableOn ℂ (fun z => inv f (ψ z)) (ball (p : ℂ) r ∩ H) :=
    (inv_diff c).comp hψd hψm
  have hUo : IsOpen (ball (p : ℂ) r ∩ H) := isOpen_ball.inter isOpen_uh
  have hreq : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have hlim : ∀ z ∈ B, ∃ v, Tendsto (fun z => inv f (ψ z)) (𝓝[H] z) (𝓝 v) := by
    intro z hz
    rcases (show (0:ℝ) ≤ z.im from hz.2).eq_or_lt with h | h
    · rw [hreq z h.symm]
      obtain ⟨v, hv⟩ := hreal z.re (by rw [← hreq z h.symm]; exact hz.1)
      exact ⟨_, hv⟩
    · exact ⟨_, ((hΦd.continuousOn.continuousAt (hUo.mem_nhds ⟨hbig hz.1, h⟩)).tendsto).mono_left
        nhdsWithin_le_nhds⟩
  set Φ := extendFrom H (fun z => inv f (ψ z)) with hΦ
  have hΦc : ContinuousOn Φ B := continuousOn_extendFrom (fun z hz => mem_closure_uh hz.2) hlim
  have hΦe : ∀ z ∈ ball (p : ℂ) (r / 2), 0 < z.im → Φ z = inv f (ψ z) := fun z hz h =>
    extendFrom_eq (mem_closure_uh h.le)
      (((hΦd.continuousOn.continuousAt (hUo.mem_nhds ⟨hbig hz, h⟩)).tendsto).mono_left
        nhdsWithin_le_nhds)
  have hΦr : ∀ z ∈ ball (p : ℂ) (r / 2), z.im = 0 → (Φ z).im = 0 := by
    intro z hz h
    obtain ⟨v, hv⟩ := hreal z.re (by rw [← hreq z h]; exact hz)
    rw [← hreq z h] at hv
    rw [hΦ, extendFrom_eq (mem_closure_uh h.ge) hv]
    simp
  have hΦu : ∀ z ∈ ball (p : ℂ) (r / 2), 0 < z.im → 0 < (Φ z).im := fun z hz h => by
    rw [hΦe z hz h]; exact inv_mem (hψm ⟨hbig hz, h⟩)
  have hΦd' : DifferentiableOn ℂ Φ (ball (p : ℂ) (r / 2) ∩ {z | 0 < z.im}) :=
    (hΦd.mono (inter_subset_inter_left _ hbig)).congr fun z hz => hΦe z hz.1 hz.2
  obtain ⟨G, hGd, hGu, hGl⟩ := N4_1.reflection_conj Φ p (r / 2) hr2 hΦc hΦd' hΦr
  have hGr : ∀ z ∈ ball (p : ℂ) (r / 2), z.im = 0 → (G z).im = 0 := fun z hz h => by
    rw [hGu z hz h.ge]; exact hΦr z hz h
  obtain ⟨d, hd, hdG⟩ := N4_6PositiveReal.reflected_deriv_positive hr2 hGd hGr
    (fun z hz => by
      show 0 < (G z).im
      rw [hGu z hz.1 (le_of_lt hz.2)]; exact hΦu z hz.1 hz.2)
    (fun z hz w hw h => by
      rw [hGu z hz.1 (le_of_lt hz.2), hGu w hw.1 (le_of_lt hw.2), hΦe z hz.1 hz.2,
        hΦe w hw.1 hw.2] at h
      have h1 := hψm ⟨hbig hz.1, hz.2⟩
      have h2 := hψm ⟨hbig hw.1, hw.2⟩
      refine hψi ⟨hbig hz.1, hz.2⟩ ⟨hbig hw.1, hw.2⟩ ?_
      rw [← inv_right h1, h, inv_right h2])
  have hdc : ContinuousAt (deriv G) (p : ℂ) :=
    ((hGd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr2)
  have hev : ∀ᶠ z in 𝓝 (p : ℂ), 0 < (deriv G z).re :=
    (Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds (by
      show 0 < (deriv G p).re; rw [hdG]; simpa using hd))
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hs1 : ball (p : ℂ) (min (r / 2) η) ⊆ ball (p : ℂ) (r / 2) := ball_subset_ball (min_le_left _ _)
  refine ⟨G, min (r / 2) η, lt_min hr2 hη, (min_le_left _ _).trans (by linarith),
    ⟨hGd.mono hs1, fun y hy => hGr _ (hs1 hy) (by simp)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz h
    rw [hGu z (hs1 hz) h.le, hΦe z (hs1 hz) h]
  · intro z hz h
    exact N4_1.im_neg_of_lower hΦu hGl (hs1 hz) h
  · intro z hz h
    have hz' := hs1 hz
    have hB' : z ∈ B := ⟨hz', h⟩
    have h1 : Tendsto (fun w => f (G w)) (𝓝[H] z) (𝓝 (f (G z))) := by
      have h2 : ContinuousWithinAt f Hbar (G z) := c.cont _ (by
        show 0 ≤ (G z).im
        rcases h.eq_or_lt with h3 | h3
        · exact (hGr z hz' h3.symm).ge
        · rw [hGu z hz' h]; exact (hΦu z hz' h3).le)
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hz')).tendsto).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz')] with w h3 h4
        show 0 ≤ (G w).im
        rw [hGu w h4 (le_of_lt h3)]; exact (hΦu w h4 h3).le
    have h2 : Tendsto ψ (𝓝[H] z) (𝓝 (ψ z)) := by
      refine (hψc z ⟨hbig hz', h⟩).tendsto.mono_left ?_
      rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hbig hz')))]
      exact nhdsWithin_mono _ H_sub
    have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh h)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz')] with w h3 h4
    rw [hGu w h4 (le_of_lt h3), hΦe w h4 h3, inv_right (hψm ⟨hbig h4, h3⟩)]
  · exact fun z hz => hηd z (ball_subset_ball (min_le_right _ _) hz)
  · intro z hz h
    have h1 := hs1 hz
    rw [hGl z h1 h, hΦe _ (N4_1.conj_mem_ball h1) (by rw [Complex.conj_im]; linarith)]

end IGBlueprint.Lib.N59_1Fin
