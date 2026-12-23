import IGBlueprint.Lib.N28_2FinPerPull
import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N27_3FinNest

/-!
# Node 37.4: the change of coordinates is a chart

`tau_chart`: two conformal maps `f`, `φ` of the half-plane with `φ H ⊆ f Ω`, `Ω` bounded. When `φ` sends the base `(-δ, δ)` off the image of `f`,
the map `f⁻¹ ∘ φ` is a chart with this base. `near_cap`, `near_unif`: two compactness facts on circle caps. `root_cap`: small points of the
half-plane are in the image of small points of a cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up FlatAt isOpen_H kcap closure_kcap kcap_region S0 isOpen_S0 ball_zero_cast)
open IGBlueprint.Lib.N28_2FinPer (back back_mem back_eq back_map back_diff)

theorem neBot_Hr (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp

/-- **The change of coordinates.** -/
theorem tau_chart {f φ : ℂ → ℂ} {Ω K : Set ℂ} {δ : ℝ} {p₀ : ℂ} (hδ : 0 < δ) (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hΩ : Ω ⊆ H) (hΩb : Bornology.IsBounded Ω) (hφd : DifferentiableOn ℂ φ H) (hφi : InjOn φ H) (hm : MapsTo φ H (f '' Ω))
    (hK : ∀ z ∈ H, f z ∉ K) (hb : ∀ x : ℝ, |x| < δ → ∃ p ∈ K, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 p)) (h0 : Tendsto φ (𝓝[H] (0 : ℂ)) (𝓝 p₀))
    (hr : ∀ x : ℝ, (x : ℂ) ∈ closure Ω → x ≠ 0 → ∃ O ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[H] (x : ℂ), f z ∉ O) :
    ∃ k : ℂ → ℂ, CapChart (back f ∘ φ) δ k ∧ MapsTo (back f ∘ φ) H Ω ∧ ∀ z ∈ H, f (back f (φ z)) = φ z := by
  set τ := back f ∘ φ with hτ
  have hτΩ : MapsTo τ H Ω := fun z hz => by
    obtain ⟨w, hw, he⟩ := hm hz
    show back f (φ z) ∈ Ω
    rw [← he, back_map hfi (hΩ hw)]; exact hw
  have hmH : MapsTo φ H (f '' H) := fun z hz => image_mono hΩ (hm hz)
  have hfτ : ∀ z ∈ H, f (τ z) = φ z := fun z hz => back_eq (hmH hz)
  have hτd : DifferentiableOn ℂ τ H := (back_diff hfd hfi).comp hφd hmH
  have hτi : InjOn τ H := fun z hz w hw h => hφi hz hw (by rw [← hfτ z hz, h, hfτ w hw])
  have hτH : MapsTo τ H H := fun z hz => hΩ (hτΩ hz)
  have hcl : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hcl0 : ∀ w ∈ closure Ω, 0 ≤ w.im := fun w hw =>
    closure_minimal (fun z hz => (show (0 : ℝ) < z.im from hΩ hz).le) (isClosed_le continuous_const Complex.continuous_im) hw
  have him : ∀ t : ℝ, |t| < δ → Tendsto (fun z => (τ z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    obtain ⟨p, hpK, hp⟩ := hb t ht
    refine (hcl.image Complex.continuous_im).tendsto_nhds_of_unique_mapClusterPt ?_ fun b _ hbc => ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using ⟨_, subset_closure (hτΩ hz), rfl⟩
    · obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 hbc
      have hUH : ∀ᶠ z in (U : Filter ℂ), z ∈ H := hU self_mem_nhdsWithin
      obtain ⟨w, hw, h2⟩ := hcl.ultrafilter_le_nhds (U.map τ) (by
        rw [le_principal_iff]
        exact hUH.mono fun z hz => subset_closure (hτΩ hz))
      have h3 : Tendsto τ U (𝓝 w) := h2
      have h4 : b = w.im := tendsto_nhds_unique h1 ((Complex.continuous_im.tendsto w).comp h3)
      rw [h4]
      rcases (hcl0 w hw).eq_or_lt with h5 | h5
      · exact h5.symm
      · exfalso
        have h6 : Tendsto (fun z => f (τ z)) U (𝓝 (f w)) :=
          (hfd.continuousOn.continuousAt (isOpen_H.mem_nhds h5)).tendsto.comp h3
        have h7 : Tendsto (fun z => f (τ z)) U (𝓝 p) := (hp.mono_left hU).congr' (hUH.mono fun z hz => (hfτ z hz).symm)
        exact hK w h5 (tendsto_nhds_unique h6 h7 ▸ hpK)
  obtain ⟨k, hk, hkτ⟩ := N27_1Fin.exists_flat_ext (φ := τ) (x := 0) hδ (hτd.mono inter_subset_left) (hτi.mono inter_subset_left)
    (hτH.mono_left inter_subset_left) (fun t ht => (him t (by simpa using ht)).mono_left (nhdsWithin_mono _ inter_subset_right))
  have hkc : ContinuousAt k ((0 : ℝ) : ℂ) := hk.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hk0' := hk.value hδ
  rw [Complex.ofReal_zero] at hkτ hkc hk0'
  have hne := neBot_Hr 0
  rw [Complex.ofReal_zero] at hne
  have hlim : Tendsto τ (𝓝[H] (0 : ℂ)) (𝓝 (k 0)) := by
    refine (hkc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)] with z hz hz'
    exact hkτ ⟨hz, hz'⟩
  have hk0 : k 0 = 0 := by
    by_contra hn
    have h1 : (k 0).re ≠ 0 := fun h => hn (by rw [hk0', h, Complex.ofReal_zero])
    have h2 : k 0 ∈ closure Ω := mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz => hτΩ hz)
    rw [hk0'] at h2 hlim
    obtain ⟨O, hO, h3⟩ := hr _ h2 h1
    have h4 : Tendsto τ (𝓝[H] (0 : ℂ)) (𝓝[H] ((k 0).re : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, eventually_nhdsWithin_of_forall fun z hz => hτH hz⟩
    obtain ⟨z, h5, h6, h7⟩ := ((h4.eventually h3).and ((h0.eventually hO).and self_mem_nhdsWithin)).exists
    rw [hfτ z h7] at h5
    exact h5 h6
  refine ⟨k, ⟨hδ, hτd, hτi, hτH, hk, hk0, fun z hz => (hkτ hz).symm⟩, hτΩ, hfτ⟩

/-! ### Constants of circle caps -/

/-- Points near a smaller closed cap are in the larger cap. -/
theorem near_cap {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b) : ∃ m > 0, ∀ z ∈ closure (kcap h a), ∀ w ∈ H, ‖w - z‖ < m → w ∈ kcap h b := by
  have hc := (kcap_region hh ha).cpt
  have ho : IsOpen {w : ℂ | w.re ^ 2 + w.im ^ 2 - 2 * h * w.im < b ^ 2} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨m, hm, h1⟩ := hc.exists_thickening_subset_open ho fun z hz => by
    rw [closure_kcap hh ha] at hz
    exact hz.2.trans_lt (by nlinarith)
  exact ⟨m, hm, fun z hz w hw hd => ⟨hw, h1 (mem_thickening_iff.2 ⟨z, hz, by rwa [dist_eq_norm]⟩)⟩⟩

variable {g k : ℂ → ℂ} {δ : ℝ}

/-- A chart is uniformly continuous near a closed cap. -/
theorem near_unif (hg : CapChart g δ k) {h a ε : ℝ} (hh : 0 < h) (ha : 0 < a) (haδ : a < δ) (hε : 0 < ε) :
    ∃ m > 0, ∀ z ∈ closure (kcap h a), ∀ w, ‖w - z‖ < m → ‖hat g k w - hat g k z‖ < ε := by
  have hR := kcap_region hh ha
  obtain ⟨m, hm, h1⟩ := Metric.mem_uniformity_dist.1 (hR.cpt.uniformContinuousAt_of_continuousAt (hat g k)
    (fun z hz => (hg.analyticAt (hg.dom' hR (by linarith) haδ hz)).continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨m, hm, fun z hz w hw => ?_⟩
  have h2 : dist (hat g k z) (hat g k w) < ε := h1 (show dist z w < m by rwa [dist_comm, dist_eq_norm]) hz
  rwa [dist_comm, dist_eq_norm] at h2

/-- Small points of the half-plane are images of small points. -/
theorem root_cap (hg : CapChart g δ k) {h a ε : ℝ} (hh : 0 < h) (ha : 0 < a) (hε : 0 < ε) :
    ∃ m > 0, ∀ p ∈ H, ‖p‖ < m → ∃ u ∈ kcap h a, ‖u‖ ≤ ε ∧ hat g k u = p := by
  set ε' := min ε (min a δ) with hε'
  have h1 : 0 < ε' := lt_min hε (lt_min ha hg.pos)
  have h2 : ball (0 : ℂ) ε' ⊆ S0 δ := fun z hz => Or.inr (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
  have ho : IsOpen (hat g k '' ball 0 ε') := QuantumZipper.CA.isOpen_image_of_injOn (isOpen_S0 δ)
    (fun z hz => (hg.analyticAt hz).differentiableAt.differentiableWithinAt) hg.injS0 isOpen_ball h2
  obtain ⟨m, hm, h3⟩ := Metric.isOpen_iff.1 ho 0 ⟨0, mem_ball_self h1, hg.hat_zero⟩
  refine ⟨m, hm, fun p hp hpm => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h3 (mem_ball_zero_iff.2 hpm)
  have h4 : 0 < u.im := (hg.im_pos (h2 hu)).1 hp
  have h5 := mem_ball_zero_iff.1 hu
  have h6 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h7 : ‖u‖ < a := h5.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨u, ⟨h4, ?_⟩, (h5.trans_le (min_le_left _ _)).le, rfl⟩
  rw [h6]
  nlinarith [norm_nonneg u, mul_pos hh h4]

end IGBlueprint.Lib.N37_4Fin
