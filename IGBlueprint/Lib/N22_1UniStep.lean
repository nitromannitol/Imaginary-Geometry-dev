import IGBlueprint.Lib.N22_1UniLin
import IGBlueprint.Lib.N22_1Ray

/-!
# Node 22.1, uniqueness of the lift: the difference of the conditional means vanishes

* `mean_step`: the difference of the conditional means of two couplings, tested against the
  exponential of the increment of the centre value, is carried from one stopped time to another.
* `mean_early`: at early times the difference vanishes on tests off the origin.
* `mean_eq`: so it vanishes at the exit time, since the increments of the centre value are total.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Uni

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N22_1Noise

variable {V : Window} {p : Seed} {Q Q' : Measure (RayPath × Fld ⊤)}
  {Mh Mh' : ℝ → TestC → ℝ × PlaneRay → ℝ} {S₀ T₀ : ℝ}

/-- the difference of two conditional means -/
def Df (V : Window) (Mh Mh' : ℝ → TestC → ℝ × PlaneRay → ℝ) (t : ℝ) (φ : TestC) (s : RayPath) : ℝ :=
  Mh' t φ (recP V t s) - Mh t φ (recP V t s)

/-- the weight which cancels the character of the centre value at the time of the record -/
def cw (p : Seed) (κ ξ S : ℝ) (r : ℝ × PlaneRay) : ℂ :=
  Complex.exp (-(Complex.I * ((ξ * noiseN p r.1 r.2 : ℝ) : ℂ)) +
    ((ξ ^ 2 / 2 * (κ - max r.1 S) : ℝ) : ℂ))

theorem measurable_cw (p : Seed) (κ ξ S : ℝ) : Measurable (cw p κ ξ S) := by
  have h1 : Measurable fun r : ℝ × PlaneRay => noiseN p r.1 r.2 := measurable_noise2 p
  unfold cw
  fun_prop

theorem cw_bdd (p : Seed) (κ ξ S : ℝ) (r : ℝ × PlaneRay) :
    ‖cw p κ ξ S r‖ ≤ Real.exp (ξ ^ 2 / 2 * (κ - S)) := by
  unfold cw
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (-(Complex.I * ((ξ * noiseN p r.1 r.2 : ℝ) : ℂ)) +
      ((ξ ^ 2 / 2 * (κ - max r.1 S) : ℝ) : ℂ)).re = ξ ^ 2 / 2 * (κ - max r.1 S) := by
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_right r.1 S]) (by positivity)

theorem cw_mul (p : Seed) (V : Window) (κ ξ : ℝ) {S a : ℝ} (b : ℝ) {s : RayPath}
    (hS : S ≤ cap V a (rayDecode s)) :
    cw p κ ξ S (recP V a s) * charGaussian (ξ * capN p V b (rayDecode s))
      (ξ ^ 2 * (κ - cap V b (rayDecode s))) = capExp p V ξ a b (rayDecode s) := by
  have h1 : noiseN p (recP V a s).1 (recP V a s).2 = capN p V a (rayDecode s) :=
    noiseN_absolute p s le_rfl
  have h2 : max (recP V a s).1 S = cap V a (rayDecode s) := max_eq_left hS
  unfold cw capExp charGaussian
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- An almost sure property of the ray holds under the law of the ray. -/
theorem ae_ray_std (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst)) {q : RayPath → Prop}
    (h : ∀ᵐ y ∂Q, q y.1) : ∀ᵐ s ∂(Q.map Prod.fst), q s := by
  have h1 : StandardBorelSpace (Fld ⊤) := LQGMetric.standardBorelSpace_distOn ⊤
  have h2 : SigmaFinite (Q.map Prod.fst) := law_sigma hN
  have h3 : SigmaFinite Q := SigmaFinite.of_map Q measurable_fst.aemeasurable h2
  obtain ⟨ν, hν, hQν, hνQ⟩ := exists_isFiniteMeasure_absolutelyContinuous Q
  exact (hQν.map measurable_fst).ae_le (AeFactor.ae_map_of_ae measurable_fst (hνQ.ae_le h))

section Two

variable (h : PlaneChar p V Q Mh) (h' : PlaneChar p V Q' Mh')
  (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst)) (hfst : Q.map Prod.fst = Q'.map Prod.fst)
include h h' hN hfst

theorem measurable_Df (t : ℝ) (φ : TestC) : Measurable (Df V Mh Mh' t φ) :=
  have _ := hN; have _ := hfst
  ((h'.meas t φ).comp (measurable_recP V t)).sub ((h.meas t φ).comp (measurable_recP V t))

theorem integrableOn_Df {S t : ℝ} (hS : S ≤ S₀) (hSt : S ≤ t) (R : ℝ) (φ : TestC) :
    IntegrableOn (Df V Mh Mh' t φ) {s | |Nv p S s| ≤ R} (Q.map Prod.fst) := by
  have h1 := integrableOn_mean h hN hS hSt R φ
  have h2 := integrableOn_mean h' (by rw [← hfst]; exact hN) hS hSt R φ
  rw [← hfst] at h2
  exact h2.sub h1

/-- **At early times the difference vanishes on tests off the origin.** -/
theorem mean_early {ρ S : ℝ} (hS : S ≤ S₀) (hSρ : 4 * Real.exp S ≤ ρ) {φ : TestC}
    (hφ : OffZero ρ φ) : ∀ᵐ s ∂(Q.map Prod.fst), Df V Mh Mh' S φ s = 0 := by
  have key : ∀ {Q : Measure (RayPath × Fld ⊤)} {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ},
      PlaneChar p V Q Mh → NoiseLaw p V S₀ T₀ (Q.map Prod.fst) → ∀ᵐ y ∂Q,
        Mh S φ (recP V S y.1) = ∫ z, (rayDecode y.1).mean p (cap V S (rayDecode y.1)) z * φ z := by
    intro Q Mh h hN
    filter_upwards [h.off S φ, h.adm, ae_exit hN] with y h1 h2 h3
    refine h1 ?_
    unfold outP
    rw [show cap V S (rayDecode y.1) = S from min_eq_left (hS.trans h3.1)]
    exact off_early hφ hSρ h2 (hS.trans h3.1)
  have hN' : NoiseLaw p V S₀ T₀ (Q'.map Prod.fst) := by rw [← hfst]; exact hN
  have h1 := ae_ray_std hN (q := fun s => Mh S φ (recP V S s) =
    ∫ z, (rayDecode s).mean p (cap V S (rayDecode s)) z * φ z) (key h hN)
  have h2 := ae_ray_std hN' (q := fun s => Mh' S φ (recP V S s) =
    ∫ z, (rayDecode s).mean p (cap V S (rayDecode s)) z * φ z) (key h' hN')
  rw [← hfst] at h2
  filter_upwards [h1, h2] with s h3 h4
  unfold Df
  rw [h3, h4, sub_self]

/-- **The difference of the conditional means between two stopped times.** -/
theorem mean_step {S a b R : ℝ} (hS : S ≤ S₀) (hSa : S ≤ a) (hab : a ≤ b) (φ : TestC) (ξ : ℝ)
    {w : ℝ × PlaneRay → ℂ} (hw : Measurable w) (hb : ∃ C, ∀ y, ‖w y‖ ≤ C)
    (hsupp : ∀ᵐ s ∂(Q.map Prod.fst), R < |Nv p S s| → w (recP V a s) = 0) :
    ∫ s, (Df V Mh Mh' b φ s : ℂ) * (w (recP V a s) * capExp p V ξ a b (rayDecode s))
        ∂(Q.map Prod.fst) =
      ∫ s, (Df V Mh Mh' a φ s : ℂ) * w (recP V a s) ∂(Q.map Prod.fst) := by
  have hN' : NoiseLaw p V S₀ T₀ (Q'.map Prod.fst) := by rw [← hfst]; exact hN
  obtain ⟨ψ, κ, hψ1, hψ⟩ := N22_1Lev.exists_center_adm p T₀
  obtain ⟨C, hC⟩ := hb
  have hSb : S ≤ b := hSa.trans hab
  set P := Q.map Prod.fst with hP
  have hB : MeasurableSet {s | |Nv p S s| ≤ R} :=
    measurableSet_le (measurable_Nv p S).abs measurable_const
  have hPB : P {s | |Nv p S s| ≤ R} < ⊤ := law_finite hN hS R
  have hra := measurable_recP V a
  -- the weight
  let w₁ : ℝ × PlaneRay → ℂ := fun r => w r * cw p κ ξ S r
  have hw₁ : Measurable w₁ := hw.mul (measurable_cw p κ ξ S)
  have hC₁ : ∀ r, ‖w₁ r‖ ≤ C * Real.exp (ξ ^ 2 / 2 * (κ - S)) := fun r => by
    rw [norm_mul]
    exact mul_le_mul (hC r) (cw_bdd p κ ξ S r) (norm_nonneg _) ((norm_nonneg _).trans (hC r))
  have hW0 : ∀ᵐ s ∂P, s ∉ {s | |Nv p S s| ≤ R} → w₁ (recP V a s) = 0 := by
    filter_upwards [hsupp] with s hs h1
    show w _ * _ = 0
    rw [hs (not_le.1 h1), zero_mul]
  have hWi : Integrable (fun s => w₁ (recP V a s)) P := by
    have h1 : IntegrableOn (fun s => w₁ (recP V a s)) {s | |Nv p S s| ≤ R} P :=
      IntegrableOn.of_bound hPB (hw₁.comp hra).aestronglyMeasurable _
        (Eventually.of_forall fun s => hC₁ _)
    exact h1.integrable_of_ae_notMem_eq_zero hW0
  have hDi : ∀ t, S ≤ t → Integrable (fun s => w₁ (recP V a s) *
      ((Mh' t φ (recP V t s) - Mh t φ (recP V t s) : ℝ) : ℂ)) P := fun t ht => by
    have h1 : IntegrableOn (fun s => w₁ (recP V a s) * ((Df V Mh Mh' t φ s : ℝ) : ℂ))
        {s | |Nv p S s| ≤ R} P :=
      ((integrableOn_Df h h' hN hfst hS ht R φ).ofReal).bdd_mul
        (hw₁.comp hra).aestronglyMeasurable (Eventually.of_forall fun s => hC₁ _)
    refine h1.integrable_of_ae_notMem_eq_zero ?_
    filter_upwards [hW0] with s hs h2
    rw [hs h2, zero_mul]
  -- the limit of the linearized characters at the time `t`
  let L : ℝ → ℝ → ℂ := fun t ε => ε⁻¹ •
    (∫ s, w₁ (recP V a s) * charGaussian (ε * Mh' t φ (recP V t s) + ξ * capN p V t (rayDecode s))
        (gr V t (ε • φ + ξ • ψ) s) ∂P -
      ∫ s, w₁ (recP V a s) * charGaussian (ε * Mh t φ (recP V t s) + ξ * capN p V t (rayDecode s))
        (gr V t (ε • φ + ξ • ψ) s) ∂P)
  have hexit := hN.exit
  have hlim : ∀ t, a ≤ t → Tendsto (L t) (𝓝[≠] 0) (𝓝 (Complex.I *
      ∫ s, (Df V Mh Mh' t φ s : ℂ) * (w (recP V a s) * capExp p V ξ a t (rayDecode s)) ∂P)) := by
    intro t ht
    have h1 := lin_lim (P := P) (W := fun s => w₁ (recP V a s))
      (m := fun s => Mh t φ (recP V t s)) (m' := fun s => Mh' t φ (recP V t s))
      (N := fun s => ξ * capN p V t (rayDecode s)) (g := fun s => ξ ^ 2 * gr V t ψ s)
      (G := fun ε s => gr V t (ε • φ + ξ • ψ) s) hWi ((h.meas t φ).comp (measurable_recP V t))
      ((h'.meas t φ).comp (measurable_recP V t)) ((measurable_capN p V t).const_mul ξ)
      (fun ε => ae_gr hN.adm t _)
      (fun ε => hN.adm.mono fun s hs => green_nonneg hs (cap_le V t _) _)
      (hN.adm.mono fun s hs => green_lim (hs.pit (cap_le V t _)) φ ψ ξ) (hDi t (hSa.trans ht))
    convert h1 using 2
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hN.adm, hexit] with s h2 h3
    have h4 : gr V t ψ s = κ - cap V t (rayDecode s) :=
      (hψ V _ h2 _ (cap_le V t _) ((cap_le V t _).trans h3.2)).var
    rw [h4, ← cw_mul p V κ ξ t (le_min hSa (hS.trans h3.1) : S ≤ cap V a (rayDecode s))]
    show _ = Complex.I * (w _ * cw p κ ξ S _ * _ * _)
    unfold Df
    ring
  -- the characters agree at the two times
  have key : ∀ {Q : Measure (RayPath × Fld ⊤)} {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ},
      PlaneChar p V Q Mh → NoiseLaw p V S₀ T₀ (Q.map Prod.fst) → Q.map Prod.fst = P → ∀ ε : ℝ,
      ∫ s, w₁ (recP V a s) * charGaussian (ε * Mh a φ (recP V a s) + ξ * capN p V a (rayDecode s))
        (gr V a (ε • φ + ξ • ψ) s) ∂P =
      ∫ s, w₁ (recP V a s) * charGaussian (ε * Mh b φ (recP V b s) + ξ * capN p V b (rayDecode s))
        (gr V b (ε • φ + ξ • ψ) s) ∂P := by
    intro Q Mh h hN hQ ε
    have h1 := two_times h hN hab (ε • φ + ξ • ψ) hw₁ ⟨_, hC₁⟩ (by rwa [hQ])
    have h2 : ∀ t, ∀ᵐ s ∂(Q.map Prod.fst), Mh t (ε • φ + ξ • ψ) (recP V t s) =
        ε * Mh t φ (recP V t s) + ξ * capN p V t (rayDecode s) := fun t => by
      filter_upwards [mean_lin h t ε ξ φ ψ, mean_centre h hN hψ t] with s h3 h4
      rw [h3, h4]
    rw [hQ] at h1 h2
    refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae ?_))
    · filter_upwards [h2 a] with s hs
      rw [hs]
    · filter_upwards [h2 b] with s hs
      rw [hs]
  have hL : L a = L b := funext fun ε => by
    show ε⁻¹ • (_ - _) = ε⁻¹ • (_ - _)
    rw [key h hN rfl ε, key h' hN' hfst.symm ε]
  have h1 := tendsto_nhds_unique (hlim b hab) (hL ▸ hlim a le_rfl)
  refine (mul_left_cancel₀ Complex.I_ne_zero h1).trans (integral_congr_ae ?_)
  refine Eventually.of_forall fun s => ?_
  have h2 : capExp p V ξ a a (rayDecode s) = 1 := by
    unfold capExp
    rw [sub_self, sub_self]; simp
  beta_reduce
  rw [h2, mul_one]

end Two

end IGBlueprint.Lib.N22_1Uni
