import IGBlueprint.Lib.N59_2FinChart
import IGBlueprint.Lib.N62_8FinBkSlit
import IGBlueprint.Lib.N11_1FinGeo

/-!
# Node 62.8: collars at the bank of a slit

`Flap E f g`: a chart `f` of the half-plane minus a hull with inverse `g`, without normalisation at infinity.
`Flap.collar`: the boundary collar of node 59.2 for it. `Slit.flap`: the chart of a slit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N59_2Fin
open QuantumZipper (Hbar)

structure Flap (E : Set ℂ) (f g : ℂ → ℂ) : Prop where
  cont : ContinuousOn f Hc
  diff : DifferentiableOn ℂ f H
  maps : MapsTo f H E
  gdiff : DifferentiableOn ℂ g E
  gmaps : MapsTo g E H
  left : ∀ z ∈ H, g (f z) = z
  right : ∀ w ∈ E, f (g w) = w
  bdd : ∀ C : ℝ, ∃ M : ℝ, ∀ z ∈ H, ‖f z‖ ≤ C → ‖z‖ ≤ M

theorem Flap.injOn {E : Set ℂ} {f g : ℂ → ℂ} (c : Flap E f g) : InjOn f H := fun z hz w hw h => by
  rw [← c.left z hz, h, c.left w hw]

variable {E : Set ℂ} {f g : ℂ → ℂ}

/-- **Boundary collars** (as `N59_2Fin.collar`). -/
theorem Flap.collar (c : Flap E f g) {ψ : ℂ → ℂ} {p r : ℝ} (hr : 0 < r)
    (hψc : ContinuousOn ψ (ball (p : ℂ) r ∩ Hc)) (hψd : DifferentiableOn ℂ ψ (ball (p : ℂ) r ∩ H))
    (hψm : MapsTo ψ (ball (p : ℂ) r ∩ H) E) (hψi : InjOn ψ (ball (p : ℂ) r ∩ H))
    (hψr : ∀ y : ℝ, (y : ℂ) ∈ ball (p : ℂ) r → ψ y ∉ E) :
    ∃ G : ℂ → ℂ, ∃ δ > 0, δ ≤ r ∧ RH G p δ ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 < z.im → G z = g (ψ z)) ∧
      (∀ z ∈ ball (p : ℂ) δ, z.im < 0 → (G z).im < 0) ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 ≤ z.im → f (G z) = ψ z) ∧
      ∀ z ∈ ball (p : ℂ) δ, 0 < (deriv G z).re := by
  have hr2 : 0 < r / 2 := by positivity
  have hsub : closedBall (p : ℂ) (r / 2) ⊆ ball (p : ℂ) r := closedBall_subset_ball (by linarith)
  have hHc : IsClosed Hc := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (p : ℂ) (r / 2)).inter_right hHc).exists_bound_of_continuousOn
    (hψc.mono (inter_subset_inter_left _ hsub))
  obtain ⟨M, hM⟩ := c.bdd C
  have hb : ∀ z ∈ H ∩ ball (p : ℂ) (r / 2), ‖g (ψ z)‖ ≤ M := fun z hz => by
    have h1 := hψm ⟨hsub (ball_subset_closedBall hz.2), hz.1⟩
    refine hM _ (c.gmaps h1) ?_
    rw [c.right _ h1]
    exact hC z ⟨ball_subset_closedBall hz.2, H_sub hz.1⟩
  set B := ball (p : ℂ) (r / 2) ∩ Hc with hB
  have hbig : ball (p : ℂ) (r / 2) ⊆ ball (p : ℂ) r := ball_subset_ball (by linarith)
  -- limits at the real points
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ ball (p : ℂ) (r / 2) →
      ∃ v : ℝ, Tendsto (fun z => g (ψ z)) (𝓝[H] (y : ℂ)) (𝓝 (v : ℂ)) := by
    intro y hy
    obtain ⟨δ₀, hδ₀, hs⟩ := Metric.isOpen_iff.1 isOpen_ball (y : ℂ) hy
    refine N4_5ZB.exists_limit (F := f) (U := E) (p := ψ y) (δ₀ := δ₀) (M := M) c.cont c.diff
      c.injOn c.maps c.gmaps c.right c.gdiff.continuousOn (fun z hz => hψm ⟨hbig (hs hz.2), hz.1⟩)
      (hψd.continuousOn.mono fun z hz => ⟨hbig (hs hz.2), hz.1⟩) ?_ (hψr y (hbig hy)) hδ₀
      (fun z hz => hb z ⟨hz.1, hs hz.2⟩)
    have h1 := hψc (y : ℂ) ⟨hbig hy, by show (0:ℝ) ≤ (y : ℂ).im; simp⟩
    refine h1.tendsto.mono_left ?_
    rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hbig hy)))]
    exact nhdsWithin_mono _ H_sub
  have hΦd : DifferentiableOn ℂ (fun z => g (ψ z)) (ball (p : ℂ) r ∩ H) :=
    c.gdiff.comp hψd hψm
  have hUo : IsOpen (ball (p : ℂ) r ∩ H) := isOpen_ball.inter isOpen_uh
  have hreq : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have hlim : ∀ z ∈ B, ∃ v, Tendsto (fun z => g (ψ z)) (𝓝[H] z) (𝓝 v) := by
    intro z hz
    rcases (show (0:ℝ) ≤ z.im from hz.2).eq_or_lt with h | h
    · rw [hreq z h.symm]
      obtain ⟨v, hv⟩ := hreal z.re (by rw [← hreq z h.symm]; exact hz.1)
      exact ⟨_, hv⟩
    · exact ⟨_, ((hΦd.continuousOn.continuousAt (hUo.mem_nhds ⟨hbig hz.1, h⟩)).tendsto).mono_left
        nhdsWithin_le_nhds⟩
  set Φ := extendFrom H (fun z => g (ψ z)) with hΦ
  have hΦc : ContinuousOn Φ B := continuousOn_extendFrom (fun z hz => mem_closure_uh hz.2) hlim
  have hΦe : ∀ z ∈ ball (p : ℂ) (r / 2), 0 < z.im → Φ z = g (ψ z) := fun z hz h =>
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
    rw [hΦe z hz h]; exact c.gmaps (hψm ⟨hbig hz, h⟩)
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
      rw [← c.right _ h1, h, c.right _ h2])
  have hdc : ContinuousAt (deriv G) (p : ℂ) :=
    ((hGd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr2)
  have hev : ∀ᶠ z in 𝓝 (p : ℂ), 0 < (deriv G z).re :=
    (Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds (by
      show 0 < (deriv G p).re; rw [hdG]; simpa using hd))
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hs1 : ball (p : ℂ) (min (r / 2) η) ⊆ ball (p : ℂ) (r / 2) := ball_subset_ball (min_le_left _ _)
  refine ⟨G, min (r / 2) η, lt_min hr2 hη, (min_le_left _ _).trans (by linarith),
    ⟨hGd.mono hs1, fun y hy => hGr _ (hs1 hy) (by simp)⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz h
    rw [hGu z (hs1 hz) h.le, hΦe z (hs1 hz) h]
  · intro z hz h
    exact N4_1.im_neg_of_lower hΦu hGl (hs1 hz) h
  · intro z hz h
    have hz' := hs1 hz
    have hB' : z ∈ B := ⟨hz', h⟩
    have h1 : Tendsto (fun w => f (G w)) (𝓝[H] z) (𝓝 (f (G z))) := by
      have h2 : ContinuousWithinAt f Hc (G z) := c.cont _ (by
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
    rw [hGu w h4 (le_of_lt h3), hΦe w h4 h3, c.right _ (hψm ⟨hbig h4, h3⟩)]
  · exact fun z hz => hηd z (ball_subset_ball (min_le_right _ _) hz)


variable {γ : ℝ → ℂ} {F : ℂ → ℂ} {β : ℂ → ℝ} {A B : ℝ}

theorem Slit.flap (S : Slit γ F β A B) : Flap (H \ γ '' Ioc 0 1) F (Function.invFunOn F H) := by
  have hb := S.ext.bij
  have him : F '' H = H \ γ '' Ioc 0 1 := hb.image_eq
  refine ⟨S.ext.cont, S.ext.diff, hb.mapsTo, ?_, fun w hw => ?_, fun z hz => ?_, fun w hw => ?_, fun C => ?_⟩
  · rw [← him]; exact N11_1FinGeo.inv_diff isOpen_uh S.ext.diff hb.injOn
  · exact Function.invFunOn_mem (hb.surjOn hw)
  · exact hb.injOn.leftInvOn_invFunOn hz
  · exact Function.invFunOn_eq (hb.surjOn hw)
  · have h1 := S.plate.far.eventually_gt_atTop C
    rw [eventually_inf_principal, ← Metric.comap_dist_left_atTop (0 : ℂ), eventually_comap] at h1
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    refine ⟨max M 0, fun z hz hC => ?_⟩
    by_contra h2
    have h3 := hM ‖z‖ ((le_max_left _ _).trans (not_le.1 h2).le) z (by simp) (H_sub hz)
    exact absurd hC (not_le.2 h3)

end IGBlueprint.Lib.N62_8Fin
