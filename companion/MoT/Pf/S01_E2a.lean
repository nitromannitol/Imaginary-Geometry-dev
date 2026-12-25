import Mathlib.Probability.BrownianMotion.Basic

/-!
# The Brownian bridge on `[0,b]` is absolutely continuous with respect to Brownian motion

For `0 < b < T` the path on `[0,b]` of `B t - (t/T) B T` has a law which is absolutely continuous with
respect to the law of the path of `B` (both at countably many times). Both paths are
`U + (t/b) Z` with the same `U` and independent nondegenerate Gaussian variables `Z`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E2

/-- A measurable set of paths depends on countably many times. -/
lemma exists_countable_restrict {ι : Type*} {E : Set (ι → ℝ)} (hE : MeasurableSet E) :
    ∃ J : Set ι, J.Countable ∧ ∃ E' : Set (J → ℝ), MeasurableSet E' ∧ E = J.domRestrict ⁻¹' E' := by
  let m : MeasurableSpace (ι → ℝ) :=
    { MeasurableSet' := fun E => ∃ J : Set ι, J.Countable ∧ ∃ E' : Set (J → ℝ),
        MeasurableSet E' ∧ E = J.domRestrict ⁻¹' E'
      measurableSet_empty := ⟨∅, countable_empty, ∅, .empty, rfl⟩
      measurableSet_compl := by
        rintro _ ⟨J, hJ, E', hE', rfl⟩
        exact ⟨J, hJ, E'ᶜ, hE'.compl, rfl⟩
      measurableSet_iUnion := by
        intro f hf
        choose J hJ E' hE' h using hf
        have hsub : ∀ n, J n ⊆ ⋃ k, J k := fun n => subset_iUnion J n
        refine ⟨⋃ k, J k, countable_iUnion hJ,
          ⋃ n, (fun (g : (⋃ k, J k : Set ι) → ℝ) (j : J n) => g ⟨j.1, hsub n j.2⟩) ⁻¹' E' n,
          .iUnion fun n => (measurable_pi_iff.2 fun j => measurable_pi_apply _) (hE' n), ?_⟩
        rw [preimage_iUnion]
        exact iUnion_congr fun n => h n }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) ≤ m := by
    refine iSup_le fun i => ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨{i}, countable_singleton i, (fun g => g ⟨i, rfl⟩) ⁻¹' s, measurable_pi_apply _ hs, rfl⟩
  exact hle E hE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {ι : Type*} [Countable ι]

/-- The path of the bridge of duration `T` at the times `τ i`. -/
noncomputable def br (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (τ : ι → ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  B (τ i) ω - τ i / T * B T ω

lemma aemeasurable_br (hB : IsPreBrownianReal B P) (T : ℝ≥0) (τ : ι → ℝ≥0) :
    AEMeasurable (br T B τ) P :=
  .of_eval fun _ => (hB.aemeasurable _).sub ((hB.aemeasurable _).const_mul _)

/-- Independence of `U` and one Gaussian variable `c B r + d B s` which is uncorrelated with it. -/
lemma indep_br (hB : IsPreBrownianReal B P) {b : ℝ≥0} (hb : 0 < b) (τ : ι → ℝ≥0) (hτ : ∀ i, τ i ≤ b)
    {r s : ℝ≥0} {c d : ℝ}
    (h : ∀ t ≤ b, c * min (t : ℝ) r + d * min (t : ℝ) s
      - (t / b) * (c * min (b : ℝ) r + d * min (b : ℝ) s) = 0) :
    IndepFun (br b B τ) (fun ω => c * B r ω + d * B s ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have mB := hB.aemeasurable
  have hL : ∀ t, MemLp (B t) 2 P := fun t => (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have key := IsGaussianProcess.indepFun_of_covariance_eq_zero (P := P)
    (X := fun i ω => br b B τ ω i) (Y := fun (_ : Unit) ω => c * B r ω + d * B s ω) ?_
    (fun i => (aemeasurable_br hB b τ).eval i)
    (fun _ => ((mB r).const_mul c).add ((mB s).const_mul d)) ?_
  · exact key.comp (φ := id) (ψ := fun g => g ()) measurable_id (measurable_pi_apply (X := fun _ : Unit => ℝ) ())
  · classical
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (i | u)
    · refine ⟨{τ i, b},
        { toFun := fun x => x ⟨τ i, by simp⟩ - (τ i / b : ℝ) * x ⟨b, by simp⟩
          map_add' := fun x y => by simp; ring
          map_smul' := fun e x => by simp; ring }, fun ω => by simp [br]⟩
    · refine ⟨{r, s},
        { toFun := fun x => c * x ⟨r, by simp⟩ + d * x ⟨s, by simp⟩
          map_add' := fun x y => by simp; ring
          map_smul' := fun e x => by simp; ring }, fun ω => by simp⟩
  · intro i _
    have hcov : ∀ u v : ℝ≥0, cov[B u, B v; P] = min (u : ℝ) v := fun u v => by
      rw [hB.covariance_eval, NNReal.coe_min]
    have e1 : (fun ω => br b B τ ω i) = B (τ i) - (fun ω => (τ i / b : ℝ) * B b ω) := rfl
    have e2 : (fun ω => c * B r ω + d * B s ω) = (fun ω => c * B r ω) + (fun ω => d * B s ω) := rfl
    have h1 := (hL b).const_mul (τ i / b : ℝ)
    have h2 := (hL r).const_mul c
    have h3 := (hL s).const_mul d
    rw [e1, e2, covariance_sub_left (hL _) h1 (h2.add h3), covariance_add_right (hL _) h2 h3,
      covariance_add_right h1 h2 h3]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hcov]
    linear_combination h (τ i) (hτ i)

/-- `c B r + d B s` is a centred Gaussian variable. -/
lemma law_comb (hB : IsPreBrownianReal B P) (r s : ℝ≥0) (c d : ℝ) :
    P.map (fun ω => c * B r ω + d * B s ω) =
      gaussianReal 0 (c ^ 2 * r + d ^ 2 * s + 2 * (c * d * min (r : ℝ) s)).toNNReal := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hL : ∀ t, MemLp (B t) 2 P := fun t => (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hG : HasGaussianLaw (fun ω => c * B r ω + d * B s ω) P := by
    classical
    refine IsGaussianProcess.hasGaussianLaw_eval (X := fun (_ : Unit) ω => c * B r ω + d * B s ω)
      (hB.isGaussianProcess.of_isGaussianProcess fun _ => ?_) ()
    refine ⟨{r, s},
      { toFun := fun x => c * x ⟨r, by simp⟩ + d * x ⟨s, by simp⟩
        map_add' := fun x y => by simp; ring
        map_smul' := fun e x => by simp; ring }, fun ω => by simp⟩
  rw [hG.map_eq_gaussianReal]
  congr 1
  · rw [integral_add, integral_const_mul, integral_const_mul, hB.integral_eval, hB.integral_eval]
    · simp
    · exact ((hL r).integrable one_le_two).const_mul c
    · exact ((hL s).integrable one_le_two).const_mul d
  · have h2 := (hL r).const_mul c
    have h3 := (hL s).const_mul d
    have e : (fun ω => c * B r ω + d * B s ω) = (fun ω => c * B r ω) + (fun ω => d * B s ω) := rfl
    have hcov : ∀ u v : ℝ≥0, cov[B u, B v; P] = min (u : ℝ) v := fun u v => by
      rw [hB.covariance_eval, NNReal.coe_min]
    rw [← covariance_self hG.aemeasurable, e, covariance_add_left h2 h3 (h2.add h3),
      covariance_add_right h2 h2 h3, covariance_add_right h3 h2 h3]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hcov, min_self,
      min_comm (s : ℝ)]
    ring_nf

/-- **E0, one coordinate.** -/
lemma br_ac (hB : IsPreBrownianReal B P) {b T : ℝ≥0} (hb : 0 < b) (hbT : b < T) (τ : ι → ℝ≥0)
    (hτ : ∀ i, τ i ≤ b) :
    P.map (br T B τ) ≪ P.map (fun ω i => B (τ i) ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have mB := hB.aemeasurable
  have hb' : (0 : ℝ) < b := hb
  have hbT' : (b : ℝ) < T := hbT
  have hT' : (0 : ℝ) < T := hb'.trans hbT'
  have mU := aemeasurable_br hB b τ
  set Φ : (ι → ℝ) × ℝ → ι → ℝ := fun p i => p.1 i + (τ i / b : ℝ) * p.2 with hΦ
  have mΦ : Measurable Φ := by
    refine measurable_pi_iff.2 fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_fst).add (measurable_snd.const_mul _)
  -- the law of `U + (t/b) Z` for an independent `Z`
  have main : ∀ Z : Ω → ℝ, AEMeasurable Z P → IndepFun (br b B τ) Z P →
      P.map (fun ω => Φ (br b B τ ω, Z ω)) = ((P.map (br b B τ)).prod (P.map Z)).map Φ := by
    intro Z mZ hi
    rw [← (indepFun_iff_map_prod_eq_prod_map_map mU mZ).1 hi,
      AEMeasurable.map_map_of_aemeasurable mΦ.aemeasurable (mU.prodMk mZ)]
    rfl
  set Y : Ω → ℝ := fun ω => 1 * B b ω + (-(b / T : ℝ)) * B T ω with hY
  set Z : Ω → ℝ := fun ω => 1 * B b ω + 0 * B b ω with hZ
  have mY : AEMeasurable Y P := ((mB _).const_mul _).add ((mB _).const_mul _)
  have mZ : AEMeasurable Z P := ((mB _).const_mul _).add ((mB _).const_mul _)
  have hmin : ∀ t ≤ b, min (t : ℝ) b = t ∧ min (t : ℝ) T = t := fun t ht => by
    have ht' : (t : ℝ) ≤ b := ht
    exact ⟨min_eq_left ht', min_eq_left (ht'.trans hbT'.le)⟩
  have iY : IndepFun (br b B τ) Y P := by
    refine indep_br hB hb τ hτ fun t ht => ?_
    rw [(hmin t ht).1, (hmin t ht).2, (hmin b le_rfl).1, (hmin b le_rfl).2]
    field_simp
    ring
  have iZ : IndepFun (br b B τ) Z P := by
    refine indep_br hB hb τ hτ fun t ht => ?_
    rw [(hmin t ht).1, (hmin b le_rfl).1]
    field_simp
    ring
  have eY : br T B τ = fun ω => Φ (br b B τ ω, Y ω) := by
    funext ω i
    simp only [br, hΦ, hY]
    field_simp
    ring
  have eZ : (fun ω i => B (τ i) ω) = fun ω => Φ (br b B τ ω, Z ω) := by
    funext ω i
    simp only [br, hΦ, hZ]
    ring
  rw [eY, eZ, main Y mY iY, main Z mZ iZ]
  refine (Measure.AbsolutelyContinuous.prod .rfl ?_).map mΦ
  have vZ : ((1 : ℝ) ^ 2 * b + 0 ^ 2 * b + 2 * (1 * 0 * min (b : ℝ) b)).toNNReal ≠ 0 := by
    simpa using hb.ne'
  have vY : ((1 : ℝ) ^ 2 * b + (-(b / T : ℝ)) ^ 2 * T
      + 2 * (1 * (-(b / T : ℝ)) * min (b : ℝ) T)).toNNReal ≠ 0 := by
    rw [(hmin b le_rfl).2]
    have : (1 : ℝ) ^ 2 * b + (-(b / T : ℝ)) ^ 2 * T + 2 * (1 * (-(b / T : ℝ)) * b)
        = b * (T - b) / T := by field_simp; ring
    rw [this]
    have : (0 : ℝ) < b * (T - b) / T := div_pos (mul_pos hb' (sub_pos.2 hbT')) hT'
    simpa using this
  rw [hY, hZ, law_comb hB, law_comb hB]
  exact (gaussianReal_absolutelyContinuous 0 vY).trans (gaussianReal_absolutelyContinuous' 0 vZ)

end MoT.Pf.S01_E2
