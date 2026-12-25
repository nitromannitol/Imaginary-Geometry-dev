import IGBlueprint.Lib.PrintedP16U1Cur1

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Real

/-! # The separator chain at a curve filtration, part 2

The declarations of the chain up to `ae_inv_hs` which name the record Markov property, restated
for `CurveMarkov`. The proofs are those of the library. -/

namespace IGBlueprint.Lib.N21_3U

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- **The moment identities of an explicit version.** The conditional mean `m` moves by
`Pt - Ps` and the conditional variance drops by `D`; all three are bounded, and no bound on `m`
or on the variance is needed. -/
theorem moments_of_char {φ : PlaneTest} (hφ : mass φ = 0) {m V : ℝ → PlanePair p → ℝ} {s t : ℝ}
    (hst : s ≤ t)
    (hchar : ∀ (ξ u : ℝ), u ≤ t →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | curFilt p J u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    {Ps Pt D : PlanePair p → ℝ} {B : ℝ} (hPs : Measurable[curFilt p J s] Ps)
    (hPt : Measurable Pt) (hD : Measurable D) (bs : ∀ x, |Ps x| ≤ B) (bt : ∀ x, |Pt x| ≤ B)
    (bD : ∀ x, |D x| ≤ B) (hm : ∀ᵐ x ∂J, m t x - m s x = Pt x - Ps x)
    (hV : ∀ᵐ x ∂J, V s x - V t x = D x) {A : Set (PlanePair p)}
    (hA : MeasurableSet[curFilt p J s] A) :
    ∫ x in A, (Pt x - Ps x) ∂J = 0 ∧ ∫ x in A, (Pt x ^ 2 - Ps x ^ 2 - D x) ∂J = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  have hle := (curFilt p J).le s
  have hPs' : Measurable Ps := hPs.mono hle le_rfl
  have hB : ∀ x, 0 ≤ B := fun x => (abs_nonneg _).trans (bs x)
  have hsub := aestronglyMeasurable_sub_of_charGaussian (m := curFilt p J s) (μ := J)
    (fun ζ => ⟨_, stronglyMeasurable_condExp, (hchar ζ s hst).symm⟩)
  obtain ⟨g₁, hg₁, hge₁⟩ := hsub.1
  obtain ⟨g₂, hg₂, hge₂⟩ := hsub.2
  let L : ℕ → Set (PlanePair p) := fun k => g₁ ⁻¹' Icc (-(k : ℝ)) k ∩ g₂ ⁻¹' Icc (-(k : ℝ)) k
  have hL : ∀ k, MeasurableSet[curFilt p J s] (L k) := fun k =>
    (hg₁.measurable measurableSet_Icc).inter (hg₂.measurable measurableSet_Icc)
  have hLmono : Monotone L := fun k l hkl x hx => by
    have h : (k : ℝ) ≤ l := by exact_mod_cast hkl
    exact ⟨⟨by linarith [hx.1.1], hx.1.2.trans h⟩, ⟨by linarith [hx.2.1], hx.2.2.trans h⟩⟩
  have hLU : ⋃ k, L k = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (max |g₁ x| |g₂ x|)
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · exact abs_le.1 ((le_max_left _ _).trans hk)
    · exact abs_le.1 ((le_max_right _ _).trans hk)
  -- passing from the localised identity to the full one
  have glue : ∀ f : PlanePair p → ℝ, Integrable f J → ∀ A, MeasurableSet[curFilt p J s] A →
      (∀ k, ∫ x in A ∩ L k, f x ∂J = 0) → ∫ x in A, f x ∂J = 0 := by
    intro f hf A hA hk
    have h1 := tendsto_setIntegral_of_monotone (μ := J) (f := f) (s := fun k => A ∩ L k)
      (fun k => (hle A hA).inter (hle _ (hL k)))
      (fun k l h => inter_subset_inter_right _ (hLmono h)) hf.integrableOn
    rw [← inter_iUnion, hLU, inter_univ] at h1
    simp only [hk] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  -- shrinking to good points
  have hgood : ∀ᵐ x ∂J, m t x - m s x = Pt x - Ps x ∧ V s x - V t x = D x ∧ m s x = g₁ x ∧
      V s x = g₂ x := by
    filter_upwards [hm, hV, hge₁, hge₂] with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hloc : ∀ A, MeasurableSet[curFilt p J s] A → ∀ k : ℕ, ∃ A' ⊆ A ∩ L k,
      MeasurableSet[curFilt p J s] A' ∧ A' =ᵐ[J] (A ∩ L k : Set (PlanePair p)) ∧
      (∀ x ∈ A', m t x - m s x = Pt x - Ps x ∧ V s x - V t x = D x ∧ m s x = g₁ x ∧
        V s x = g₂ x) ∧ ∀ x ∈ A', |m t x| ≤ k + 2 * B ∧ |V t x| ≤ k + 2 * B ∧
          |m s x| ≤ k + 2 * B ∧ |V s x| ≤ k + 2 * B := by
    intro A hA k
    obtain ⟨A', h1, h2, h3, h4⟩ := exists_recSet_ae hJ hgood (hA.inter (hL k))
    refine ⟨A', h1, h2, h3, h4, fun x hx => ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := h4 x hx
    have b1 : |m s x| ≤ k := by rw [e3]; exact abs_le.2 (h1 hx).2.1
    have b2 : |V s x| ≤ k := by rw [e4]; exact abs_le.2 (h1 hx).2.2
    have a1 := abs_le.1 (bs x); have a2 := abs_le.1 (bt x); have a3 := abs_le.1 (bD x)
    have c1 := abs_le.1 b1; have c2 := abs_le.1 b2
    have hB0 := hB x
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      b1.trans (by linarith), b2.trans (by linarith)⟩
  have hdi : Integrable (fun x => Pt x - Ps x) J :=
    integrable_bdd hJ (hPt.sub hPs') (B := B + B) fun x =>
      (abs_sub _ _).trans (add_le_add (bt x) (bs x))
  have key : ∀ A, MeasurableSet[curFilt p J s] A → ∫ x in A, (Pt x - Ps x) ∂J = 0 := by
    intro A hA
    refine glue _ hdi A hA fun k => ?_
    obtain ⟨A', -, h2, h3, h4, h5⟩ := hloc A hA k
    have h := (setIntegral_mean_of_char hJ hφ hchar hst le_rfl h2 h5).1
    rw [← setIntegral_congr_set h3]
    have hA'm := hle _ h2
    have i1 : IntegrableOn (fun x => m s x) A' J := by
      refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
        (hsub.1.mono hle) (M := k + 2 * B) ?_
      exact (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => (h5 x hx).2.2.1)
    have e : ∀ x ∈ A', m t x = m s x + (Pt x - Ps x) := fun x hx => by
      linarith [(h4 x hx).1]
    rw [setIntegral_congr_fun hA'm e, integral_add i1 hdi.integrableOn] at h
    linarith
  refine ⟨key A hA, ?_⟩
  have hqi : Integrable (fun x => Pt x ^ 2 - Ps x ^ 2 - D x) J := by
    refine integrable_bdd hJ (((hPt.pow_const 2).sub (hPs'.pow_const 2)).sub hD)
      (B := B ^ 2 + B ^ 2 + B) fun x => ?_
    have h1 : |Pt x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bt x) 2
    have h2 : |Ps x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bs x) 2
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) (bD x))
  refine glue _ hqi A hA fun k => ?_
  obtain ⟨A', -, h2, h3, h4, h5⟩ := hloc A hA k
  have h := (setIntegral_mean_of_char hJ hφ hchar hst le_rfl h2 h5).2
  rw [← setIntegral_congr_set h3]
  have hA'm := hle _ h2
  have hκ : AEStronglyMeasurable[curFilt p J s] (fun x => 2 * (m s x - Ps x)) J :=
    (hsub.1.sub hPs.stronglyMeasurable.aestronglyMeasurable).const_mul 2
  have hz := setIntegral_mul_eq_zero hJ hdi key hκ h2 (B := 2 * (k + 3 * B)) fun x hx => by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) two_pos.le
    linarith [(h5 x hx).2.2.1, bs x]
  have i1 : IntegrableOn (fun x => m s x ^ 2 + V s x) A' J := by
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (((hsub.1.mono hle).pow 2).add (hsub.2.mono hle)) (M := (k + 2 * B) ^ 2 + (k + 2 * B)) ?_
    refine (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h5 x hx).2.2.2)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h5 x hx).2.2.1 2
  have i2 : IntegrableOn (fun x => 2 * (m s x - Ps x) * (Pt x - Ps x)) A' J := by
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      ((hκ.mono hle).mul (hPt.sub hPs').aestronglyMeasurable)
      (M := 2 * (k + 3 * B) * (2 * B)) ?_
    refine (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => ?_)
    have hb := h5 x hx
    have hB0 := hB x
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) two_pos.le)
      ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    · linarith [hb.2.2.1, bs x]
    · linarith [bt x, bs x]
  have e : ∀ x ∈ A', m t x ^ 2 + V t x = (m s x ^ 2 + V s x) +
      (2 * (m s x - Ps x) * (Pt x - Ps x) + (Pt x ^ 2 - Ps x ^ 2 - D x)) := fun x hx => by
    obtain ⟨e1, e2, -, -⟩ := h4 x hx
    have e1' : m t x = m s x + (Pt x - Ps x) := by linarith
    have e2' : V t x = V s x - D x := by linarith
    rw [e1', e2']; ring
  have h6 := integral_add i1 (i2.add hqi.integrableOn)
  have h7 := integral_add i2 hqi.integrableOn
  simp only [Pi.add_apply] at h6
  rw [setIntegral_congr_fun hA'm e, h6, h7, hz] at h
  linarith
end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
include hJ hδ0 hδ hac hsupp hrad in
/-- **The conditional characters of the linear tests.** -/
theorem condExp_char_lin {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (α β ξ : ℝ) {u : ℝ}
    (hu : u ≤ T) :
    J[fun x : PlanePair p => x.2.character (ξ • planeTest (linTest bRe bIm α β)) |
        curFilt p J u] =ᵐ[J]
      fun x => charGaussian (ξ * modeLin p a α β u x)
        (ξ ^ 2 * planeVar x.1 u (linTest bRe bIm α β)) := by
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hm0 := mass_linTest hrad hre him α β
  have hres : resonant p.r (ξ • planeTest (linTest bRe bIm α β)) := ⟨0, by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, show ∫ z, (planeTest (linTest bRe bIm α β)) z =
      mass (planeTest (linTest bRe bIm α β)) from rfl, hm0]
    simp⟩
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hJ.2.2.1,
    greenCov_mode_smul hJ hδ hsupp (linTest bRe bIm α β)
      (c := fun z => α * z.re + β * z.im) (linTest_apply hre him α β) ξ hu] with x hx hxM he hv
  have hv' : greenCov (x.1.outside u) ⇑(ξ • planeTest (linTest bRe bIm α β))
      ⇑(ξ • planeTest (linTest bRe bIm α β)) =
        ξ ^ 2 * planeVar x.1 u (linTest bRe bIm α β) := hv
  rw [hx, map_smul, smul_eq_mul, hv']
  have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
    simp only [n, dite_eq_left hxM.2]
    exact hxM.2.choose_spec
  have h1 := apply_fixed_re (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu)
    hac hsupp hrad bRe hre hn
  have h2 := apply_fixed_im (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu)
    hac hsupp hrad bIm him hn
  rw [linTest, planeTest_lin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]
  rfl
end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- Time integrals of adapted continuous functions of the driver phase are adapted. -/
theorem measurable_timeInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : ℝ × ℂ × ℝ → E} (hg : Continuous g) (s t : ℝ) (hst : s ≤ t) :
    Measurable[curFilt p J t] fun x : PlanePair p =>
      ∫ v in s..t, g (v, cis (rU v x.1), (0 : ℝ)) := by
  let m : MeasurableSpace (PlanePair p) := curFilt p J t
  have h1 : ∀ v, Measurable[curFilt p J t] fun x : PlanePair p =>
      g (min v t, cis (rU (min v t) x.1), (0 : ℝ)) := fun v =>
    hg.measurable.comp (measurable_const.prodMk ((measurable_read hJ (min_le_right v t)).fst.prodMk measurable_const))
  have h2 : ∀ x : PlanePair p, Continuous fun v =>
      g (min v t, cis (rU (min v t) x.1), (0 : ℝ)) := fun x => by
    have hm : Continuous fun v : ℝ => min v t := continuous_id.min continuous_const
    exact hg.comp (hm.prodMk ((continuous_cis.comp ((continuous_rU x.1).comp hm)).prodMk
      continuous_const))
  have h3 : StronglyMeasurable (uncurry fun (v : ℝ) (x : PlanePair p) =>
      g (min v t, cis (rU (min v t) x.1), (0 : ℝ))) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h2
      fun v => (h1 v).stronglyMeasurable
  have h4 := (h3.integral_prod_left' (μ := volume.restrict (Ioc s t))).measurable
  have e : (fun x : PlanePair p => ∫ v in s..t, g (v, cis (rU v x.1), (0 : ℝ))) =
      fun x => ∫ v, uncurry (fun (v : ℝ) (x : PlanePair p) =>
        g (min v t, cis (rU (min v t) x.1), (0 : ℝ))) (v, x)
          ∂(volume.restrict (Ioc s t)) := by
    funext x
    rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    simp only [uncurry, min_eq_left hv.2]
  rw [e]; exact h4
end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_sg {t T : ℝ} (htT : t ≤ T) :
    Measurable[curFilt p J T] fun x : PlanePair p => sg p t x.1 := by
  have h := measurable_read hJ htT
  have hc : Continuous fun y : ℂ × ℂ => (cco p : ℂ) * y.1 + (uco p : ℂ) * (y.1 * y.2) := by
    have := continuous_cis
    fun_prop
  have h2 := hc.measurable.comp h
  refine (congrArg (fun f => Measurable[curFilt p J T] f) (funext fun x => ?_)).mp h2
  simp only [comp, sg, cis_mul_cis]
end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_lead {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) :
    Measurable[curFilt p J T] fun x : PlanePair p => lead p S t x.1 := by
  have hc : Continuous fun y : ℝ × ℂ × ℝ => 2 * (Real.exp y.1 : ℂ) * y.2.1 := by fun_prop
  have h1 := (measurable_timeInt hJ hc S t hSt).mono ((curFilt p J).mono htT) le_rfl
  exact (measurable_const.mul (measurable_sg hJ htT)).add (measurable_const.mul h1)
end

end IGBlueprint.Lib.N21_3U
