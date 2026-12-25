import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S11ZGB

/-!
# 15.A61, the parts (c) and (a): the density on trivial germs, the joint germ of field and chord

(c) The density `f = dν/dμ` is approximated in `L¹(μ)` by a simple function `g`; for `g` the reversed martingale `E[g | F n]` tends to a constant in
`L²`. (a) Both germs are trivial (`S11ZG.germ_half`, `N6_3.adj_germ_zeroOne`), and they are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc

/-! ## (c) -/

/-- For a square integrable `g` the integrals over the sets of `F n` are `μ(A) ∫ g` up to `o(1)`. -/
theorem l2_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → MeasurableSpace Ω}
    (hanti : Antitone F) (hle : ∀ n, F n ≤ mΩ) (ht : IsTrivialSigma (⨅ n, F n) μ) {g : Ω → ℝ} (hg : MemLp g 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A, MeasurableSet[F n] A → |∫ x in A, g x ∂μ - μ.real A * ∫ x, g x ∂μ| ≤ ε := by
  have hle' : (⨅ n, F n) ≤ mΩ := (iInf_le F 0).trans (hle 0)
  have hgi : Integrable g μ := hg.integrable one_le_two
  obtain ⟨y, hy, hyc⟩ := InteractingSLE.Martingale.tendsto_condExpL2_iInf hle hanti hg
  have hconst : μ[g|⨅ n, F n] =ᵐ[μ] fun _ => ∫ x, g x ∂μ := by
    obtain ⟨g', hg', he⟩ := hg.1
    have h1 : Indep mΩ (⨅ n, F n) μ := by
      rw [Indep_iff]
      intro s t hs hT
      rcases ht t hT with h0 | h1
      · rw [h0, mul_zero]; exact measure_mono_null inter_subset_right h0
      · rw [h1, mul_one, measure_inter_conull]
        exact (prob_compl_eq_zero_iff (hle' _ hT)).2 h1
    refine (condExp_congr_ae he).trans ?_
    rw [integral_congr_ae he]
    exact condExp_indep_eq le_rfl hle' hg' h1
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hy).eventually (Iic_mem_nhds hε)
  filter_upwards [h2] with n hn A hA
  have hAm := hle n _ hA
  set z : Lp ℝ 2 μ := (condExpL2 ℝ ℝ (hle n) (hg.toLp g) : Lp ℝ 2 μ)
  have hz : (z : Ω → ℝ) =ᵐ[μ] μ[g|F n] := hg.condExpL2_ae_eq_condExp (hle n)
  have hi : ∀ u : Lp ℝ 2 μ, Integrable (u : Ω → ℝ) μ := fun u => (Lp.memLp u).integrable one_le_two
  have e1 : ∫ x in A, g x ∂μ = ∫ x in A, z x ∂μ := by
    rw [setIntegral_congr_ae hAm (hz.mono fun x hx _ => hx), setIntegral_condExp (hle n) hgi hA]
  have e2 : μ.real A * ∫ x, g x ∂μ = ∫ x in A, y x ∂μ := by
    rw [setIntegral_congr_ae hAm ((hyc.trans hconst).mono fun x hx _ => hx), setIntegral_const, smul_eq_mul]
  rw [e1, e2, ← integral_sub (hi z).integrableOn (hi y).integrableOn]
  calc |∫ x in A, (z x - y x) ∂μ| ≤ ∫ x in A, |z x - y x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |z x - y x| ∂μ := setIntegral_le_integral ((hi z).sub (hi y)).abs (ae_of_all _ fun _ => abs_nonneg _)
    _ = ∫ x, |(z - y : Lp ℝ 2 μ) x| ∂μ := integral_congr_ae ((Lp.coeFn_sub z y).mono fun x hx => (congrArg abs hx).symm)
    _ ≤ ‖z - y‖ := by
        have h3 := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (Lp.memLp (z - y)).1 (μ := μ)
        rw [Lp.norm_def, show ∫ x, |(z - y : Lp ℝ 2 μ) x| ∂μ = (eLpNorm (z - y : Lp ℝ 2 μ) 1 μ).toReal by
          rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (Lp.memLp (z - y)).1]; rfl]
        exact ENNReal.toReal_mono (Lp.memLp (z - y)).2.ne h3
    _ ≤ ε := hn

/-- **(c)** On σ-algebras which decrease to a trivial one a density is asymptotically `1`. -/
theorem density_germ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ ν : Measure Ω) (F : ℕ → MeasurableSpace Ω) (hμ : IsProbabilityMeasure μ)
    (hν : IsProbabilityMeasure ν) (hac : ν ≪ μ) (hanti : Antitone F) (hle : ∀ n, F n ≤ mΩ) (ht : IsTrivialSigma (⨅ n, F n) μ) :
    Tendsto (fun n => ⨆ A : {A : Set Ω // MeasurableSet[F n] A}, |ν.real A.1 - μ.real A.1|) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set f : Ω → ℝ := fun x => (ν.rnDeriv μ x).toReal
  have hf : Integrable f μ := Measure.integrable_toReal_rnDeriv
  have hfA : ∀ A, MeasurableSet A → ∫ x in A, f x ∂μ = ν.real A := fun A _ => Measure.setIntegral_toReal_rnDeriv hac A
  obtain ⟨g, hg, -⟩ := (memLp_one_iff_integrable.2 hf).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
    (ε := ENNReal.ofReal (ε / 8)) (by simpa using by positivity)
  have hgi : Integrable (⇑g) μ := g.integrable_of_isFiniteMeasure
  have hd : ∫ x, |f x - g x| ∂μ ≤ ε / 8 := by
    have h1 : ∫ x, |f x - g x| ∂μ = (eLpNorm (f - ⇑g) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (hf.sub hgi).1]; rfl
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg.le
  have hA : ∀ A, |∫ x in A, f x ∂μ - ∫ x in A, g x ∂μ| ≤ ε / 8 := fun A => by
    rw [← integral_sub hf.integrableOn hgi.integrableOn]
    exact abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hf.sub hgi).abs (ae_of_all _ fun _ => abs_nonneg _)).trans hd)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l2_step hanti hle ht (g.memLp_of_isFiniteMeasure 2 μ) (ε := ε / 8) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have key : ∀ A : {A : Set Ω // MeasurableSet[F n] A}, |ν.real A.1 - μ.real A.1| ≤ ε / 2 := fun ⟨A, hAn⟩ => by
    have h1 := hA A
    rw [hfA A (hle n _ hAn)] at h1
    have h2 := hN n hn A hAn
    have h3 := hA univ
    rw [hfA univ .univ, setIntegral_univ, probReal_univ] at h3
    have h4 : |μ.real A * ∫ x, g x ∂μ - μ.real A| ≤ ε / 8 := by
      rw [show μ.real A * ∫ x, g x ∂μ - μ.real A = μ.real A * (∫ x, g x ∂μ - 1) by ring, abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans h3
    have := abs_le.1 h1; have := abs_le.1 h2; have := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have : Nonempty {A : Set Ω // MeasurableSet[F n] A} := ⟨⟨∅, @MeasurableSet.empty _ (F n)⟩⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact (ciSup_le key).trans_lt (by linarith)

/-! ## (a) -/

/-- The field on the radius `1/(n+1)`, the chord up to its exit from the ball of this radius. -/
@[instance_reducible] def nearσ (n : ℕ) : MeasurableSpace HField :=
  MeasurableSpace.comap (near (Lib.N6_3.rad n) : HField → Fld (ballWin hWin (Lib.N6_3.rad n))) inferInstance
@[instance_reducible] def stubσ (n : ℕ) : MeasurableSpace Curve := MeasurableSpace.comap (Lib.N6_3.stubSeq n) inferInstance

/-- **(a)** The joint germ of the field `G` and of an independent chord is trivial. -/
theorem joint_germ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (l r : ℝ) (hl : -2 < l) (hr : -2 < r) :
    IsTrivialSigma (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap
      (fun p : HField × Curve => (near δ.1 p.1, p.2.stub δ.1)) inferInstance) ((modelH 0).prod (adjLaw (γ ^ 2) l r)) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) l r) :=
    Lib.StageLaw.isProbabilityMeasure_chordal hk (Lib.N7_1.legal_adj hl hr).1
  have hr0 : Tendsto Lib.N6_3.rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : IsTrivialSigma (⨅ n, nearσ n) (modelH 0) := by
    refine (S11ZG.germ_half 0).mono (le_iInf fun δ => ?_)
    obtain ⟨n, hn⟩ := (hr0.eventually (Iic_mem_nhds δ.2)).exists
    exact iInf_le_of_le n (S11ZG.comap_near_mono hWin hn)
  have h2 : IsTrivialSigma (⨅ n, stubσ n) (adjLaw (γ ^ 2) l r) := by
    intro T hT
    exact Lib.N6_3.adj_germ_zeroOne _ l r hk hl hr T fun n => MeasurableSpace.measurableSet_iInf.1 hT n
  have hm1 : ∀ n, nearσ n ≤ (inferInstance : MeasurableSpace HField) :=
    fun n => (S11ZG.measurable_near _).comap_le
  have hm2 : ∀ n, stubσ n ≤ (inferInstance : MeasurableSpace Curve) :=
    fun n => (Lib.N6_3.measurable_stub _).comap_le
  refine (isTrivialSigma_iInf_sup (P := (modelH 0).prod (adjLaw (γ ^ 2) l r))
    (𝒜 := fun n => (nearσ n).comap Prod.fst)
    (ℬ := fun n => (stubσ n).comap Prod.snd)
    (fun n => (MeasurableSpace.comap_mono (hm1 n)).trans measurable_fst.comap_le)
    (fun n => (MeasurableSpace.comap_mono (hm2 n)).trans measurable_snd.comap_le)
    (fun _ _ h => MeasurableSpace.comap_mono (S11ZG.comap_near_mono hWin (Lib.N6_3.rad_anti h)))
    (fun m n h => MeasurableSpace.comap_mono ?_) ?_
    (S11G.trivial_iInf_comap Prod.fst_surjective measurePreserving_fst hm1 h1)
    (S11G.trivial_iInf_comap Prod.snd_surjective measurePreserving_snd hm2 h2)).mono (le_iInf fun n => ?_)
  · have e : (Lib.N6_3.stubSeq n : Curve → Curve) = (fun c => c.stub (Lib.N6_3.rad n)) ∘ Lib.N6_3.stubSeq m :=
      funext fun c => (Lib.N6_3.stub_stub c (Lib.N6_3.rad_pos n) (Lib.N6_3.rad_anti h)).symm
    show MeasurableSpace.comap (Lib.N6_3.stubSeq n) inferInstance ≤ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Lib.N6_3.measurable_stub _).comap_le
  · rw [Indep_iff]
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    have hS' := hm1 _ _ hS
    have hT' := hm2 _ _ hT
    rw [← Set.prod_eq, Measure.prod_prod, measurePreserving_fst.measure_preimage hS'.nullMeasurableSet,
      measurePreserving_snd.measure_preimage hT'.nullMeasurableSet]
  · refine iInf_le_of_le ⟨Lib.N6_3.rad n, Lib.N6_3.rad_pos n⟩ (le_of_eq ?_)
    rw [show (inferInstance : MeasurableSpace (Fld (ballWin hWin (Lib.N6_3.rad n)) × Curve)) =
      MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance from rfl,
      MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    show _ = MeasurableSpace.comap Prod.fst (MeasurableSpace.comap _ _) ⊔ MeasurableSpace.comap Prod.snd (MeasurableSpace.comap _ _)
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl

end MoT.S15A6
