import MoT.SrfGroup

/-!
# The charts which keep the two marks (for SRO5)

A conformal bijection of the half-plane which keeps the marks `0` and `∞` is a dilation; a conformal
bijection of the plane which keeps `0` and `∞` is `z ↦ a z`. Conversely these charts keep the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Classical

namespace MoT.SRO5

/-- An automorphism of the half-plane which keeps the marks `0` and `∞` is a dilation. -/
theorem half_auto {f : ℂ → ℂ} (hf : ConfOnto f hWin hWin)
    (h0 : Tendsto f (bdryMark hWin 0) (𝓝 0))
    (hi : Tendsto f (inftyMark hWin) (Bornology.cobounded ℂ)) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (mulChart a) (points hWin) := by
  obtain ⟨a, b, c, d, hdet, hE⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hf.1 hf.2
  have key : ∀ z ∈ points hWin, f z * (c * z + d) = a * z + b := fun z hz => by
    rw [hE hz, QuantumZipper.CA.realMobius,
      div_mul_cancel₀ _ (QuantumZipper.CA.realMobius_denom_ne_zero hdet hz)]
  have : (bdryMark hWin 0).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using hε
    · rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have : (inftyMark hWin).NeBot := by
    unfold inftyMark
    rw [← comap_norm_atTop, Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨t, ht, htU⟩ := hU
    obtain ⟨r, hr⟩ := mem_atTop_sets.1 ht
    refine ⟨((max r 1 : ℝ) : ℂ) * Complex.I, htU ?_, ?_⟩
    · show ‖((max r 1 : ℝ) : ℂ) * Complex.I‖ ∈ t
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
      exact hr _ (le_max_left _ _)
    · show 0 < (((max r 1 : ℝ) : ℂ) * Complex.I).im
      simp
  -- the mark `0`
  have hid0 : Tendsto (fun z : ℂ => z) (bdryMark hWin 0) (𝓝 0) := inf_le_left
  have hb : (b : ℂ) = 0 := by
    have l1 : Tendsto (fun z => f z * (c * z + d)) (bdryMark hWin 0) (𝓝 (0 * (c * 0 + d))) :=
      h0.mul ((hid0.const_mul _).add_const _)
    have l2 : Tendsto (fun z : ℂ => (a : ℂ) * z + b) (bdryMark hWin 0) (𝓝 (a * 0 + b)) :=
      (hid0.const_mul _).add_const _
    have l3 := l1.congr' (eventually_inf_principal.2 (Eventually.of_forall key))
    simpa using tendsto_nhds_unique l2 l3
  have hb' : b = 0 := by exact_mod_cast hb
  subst hb'
  have had : 0 < a * d := by simpa using hdet
  -- the mark `∞`
  have hc : (c : ℂ) = 0 := by
    have hidi : Tendsto (fun z : ℂ => z⁻¹) (inftyMark hWin) (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have l1 : Tendsto (fun z => (a : ℂ) * (f z)⁻¹) (inftyMark hWin) (𝓝 (a * 0)) :=
      (tendsto_inv₀_cobounded.comp hi).const_mul _
    have l2 : Tendsto (fun z : ℂ => (c : ℂ) + d * z⁻¹) (inftyMark hWin) (𝓝 (c + d * 0)) :=
      (hidi.const_mul _).const_add _
    have l3 : Tendsto (fun z : ℂ => (c : ℂ) + d * z⁻¹) (inftyMark hWin) (𝓝 (a * 0)) := by
      refine l1.congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
      have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
      have hfz : f z ≠ 0 := by
        intro h
        have := hf.2.mapsTo hz
        rw [h] at this
        exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from this)
      have := key z hz
      push_cast at this
      field_simp
      linear_combination -this
    simpa using tendsto_nhds_unique l2 l3
  have hc' : c = 0 := by exact_mod_cast hc
  subst hc'
  have hd : d ≠ 0 := by rintro rfl; simp at had
  refine ⟨a / d, ?_, fun z hz => ?_⟩
  · have : a / d = a * d / d ^ 2 := by field_simp
    rw [this]; positivity
  · have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    have := key z hz
    show f z = ((a / d : ℝ) : ℂ) * z
    push_cast at this ⊢
    field_simp
    linear_combination this

/-- An injective entire function which keeps `0` and `∞` is `z ↦ a z`. -/
theorem plane_auto {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hinj : Function.Injective f)
    (h0 : f 0 = 0) (hi : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) :
    ∃ a : ℂ, a ≠ 0 ∧ f = mulChart a := by
  -- `F` is `f` in the chart at infinity
  set F : ℂ → ℂ := fun w => (f w⁻¹)⁻¹ with hF
  have hF0 : F 0 = 0 := by simp [hF, h0]
  have hFi : Function.Injective F := fun x y h => inv_injective (hinj (inv_injective h))
  have hFl : Tendsto F (𝓝[≠] 0) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (hi.comp tendsto_inv₀_nhdsNE_zero)
  have hFc : ContinuousAt F 0 := by
    rw [continuousAt_iff_punctured_nhds, hF0]; exact hFl
  have hFd1 : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ F w := fun w hw => by
    refine (hf.differentiableAt.comp w (differentiableAt_inv hw)).inv ?_
    intro h
    exact inv_ne_zero hw (hinj (h.trans h0.symm))
  have hFan : AnalyticAt ℂ F 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_nhdsWithin_of_forall fun w hw => hFd1 w hw) hFc
  have hFd : Differentiable ℂ F := fun w => by
    by_cases hw : w = 0
    · rw [hw]; exact hFan.differentiableAt
    · exact hFd1 w hw
  have hc : deriv F 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_univ
    hFd.differentiableOn hFi.injOn (mem_univ 0)
  have hs : Tendsto (slope F 0) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
    hasDerivAt_iff_tendsto_slope.1 (hFd 0).hasDerivAt
  have hl : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 (deriv F 0)⁻¹) := by
    rw [← Metric.cobounded_eq_cocompact]
    have ht : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded,
        (Bornology.eventually_ne_cobounded (0 : ℂ)).mono fun z hz => inv_ne_zero hz⟩
    refine ((hs.comp ht).inv₀ hc).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    simp [dslope_of_ne _ hz, slope_def_field, hF, h0, div_eq_mul_inv, mul_comm]
  have hdd : Differentiable ℂ (dslope f 0) := by
    rw [← differentiableOn_univ] at hf ⊢
    exact (Complex.differentiableOn_dslope univ_mem).2 hf
  refine ⟨(deriv F 0)⁻¹, inv_ne_zero hc, funext fun z => ?_⟩
  have h1 := sub_smul_dslope f 0 z
  rw [hdd.apply_eq_of_tendsto_cocompact z hl, h0, sub_zero, sub_zero, smul_eq_mul] at h1
  rw [← h1]; exact mul_comm _ _

theorem comap_mul_nhds {a : ℂ} (ha : a ≠ 0) : (𝓝 (0 : ℂ)).comap (mulChart a) = 𝓝 0 := by
  have := (Homeomorph.mulLeft₀ a ha).comap_nhds_eq 0
  have h2 : (Homeomorph.mulLeft₀ a ha).symm 0 = 0 := by simp
  rw [h2] at this
  exact this

theorem comap_mul_cobounded {a : ℂ} (ha : a ≠ 0) :
    (Bornology.cobounded ℂ).comap (mulChart a) = Bornology.cobounded ℂ := by
  rw [Metric.cobounded_eq_cocompact]
  exact (Homeomorph.mulLeft₀ a ha).comap_cocompact

/-- A chart which keeps the domain and a filter `F` of the plane keeps the mark `F` in the domain. -/
theorem mark_comap {U : Window} {f : ℂ → ℂ} {F : Filter ℂ} (hF : F.comap f = F)
    (hU : MapsTo f (points U) (points U)) :
    (F ⊓ 𝓟 (points U)).comap f ⊓ 𝓟 (points U) = F ⊓ 𝓟 (points U) := by
  rw [comap_inf, hF, comap_principal, inf_assoc, inf_principal, show f ⁻¹' points U ∩ points U = points U from
    inter_eq_right.2 hU]

theorem onto_half {a : ℝ} (ha : 0 < a) : ConfOnto (mulChart a) hWin hWin := by
  refine ⟨(conf_mul_half ha).diff, (conf_mul_half ha).maps, (conf_mul_half ha).inj, fun z hz => ?_⟩
  refine ⟨mulChart (a⁻¹ : ℝ) z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  simp [mulChart, this]

theorem onto_plane {a : ℂ} (ha : a ≠ 0) : ConfOnto (mulChart a) ⊤ ⊤ :=
  ⟨(conf_mul_plane ha).diff, (conf_mul_plane ha).maps, (conf_mul_plane ha).inj, fun z _ =>
    ⟨a⁻¹ * z, trivial, by simp [mulChart, ha]⟩⟩

/-- The coordinate change depends only on the chart in the new domain. -/
theorem chg_congr (γ : ℝ) {U V : Window} {f g : ℂ → ℂ} (h : Fld U) (hfg : EqOn f g (points V)) :
    chg γ V f h = chg γ V g h :=
  Lib.N21_2Fin.pullAdd_congr_window h hfg fun z hz => by
    simp only [corr, hfg.deriv V.isOpen hz]

end MoT.SRO5
