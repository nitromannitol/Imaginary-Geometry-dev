import IGBlueprint.Lib.N75_1FinFst
import IGBlueprint.Lib.N75_1FinAbs
import IGBlueprint.Lib.N77_2FinNeg

/-!
# Node 75.1: the symmetric law for one window

`path_disint`: the law of the ray given its path. `sym_step`: for one window `[-n,n]` a symmetric law with a density in `L²` for the law of the
path under the density `zn`, with a bound which does not depend on `n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N73_1Fin IGBlueprint.Lib.CurveBorel
open QuantumZipper (bmOsc measurable_bmOsc)

attribute [-instance] curveTopology

variable {q ρ μ : ℝ}

/-- The law of the ray given its path. -/
theorem path_disint (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ K : Kernel Curve PlaneRay, IsMarkovKernel K ∧ Disint (wpLaw q ρ μ) N24_5.pathM K := by
  obtain ⟨-, -, -, -, ⟨S, hS, hSB, Q, hQ, f, hf, he⟩⟩ := exists_disint μ hq hρ
  have hφ := N24_5.measurable_pathM
  haveI := hQ
  haveI : Nonempty S := nonempty_of_isProbabilityMeasure Q
  have hs : Measurable (N24_5.pathM ∘ f) := hφ.comp hf
  refine ⟨(condDistrib id (N24_5.pathM ∘ f) Q).map f, Kernel.IsMarkovKernel.map _ hf, ?_⟩
  unfold Disint
  rw [he, Measure.map_map hφ hf, Measure.compProd_map hf,
    compProd_map_condDistrib hs.aemeasurable measurable_id.aemeasurable,
    Measure.map_map (measurable_id.prodMap hf) (hs.prodMk measurable_id),
    Measure.map_map (measurable_graph hφ) hf]
  rfl

theorem Osc.mono {r : PlaneRay} {R K K' : ℝ} (h : Osc r R K) (hK : K ≤ K') : Osc r R K' :=
  fun θ hθ s t hs ht => (h θ hθ s t hs ht).trans hK

/-- The oscillation of the noise near the ends of the window. -/
def oo (q ρ : ℝ) (n : ℕ) (e : PlaneRay) : ℝ := bmOsc (bn q ρ (-n)) 0 3 e + 2*bmOsc (bn q ρ (-n)) (2*n-3 : ℝ).toNNReal 3 e

theorem measurable_oo (n : ℕ) : Measurable (oo q ρ n) :=
  (measurable_bmOsc (bn_meas _) (bn_cont _) _ _).add ((measurable_bmOsc (bn_meas _) (bn_cont _) _ _).const_mul _)

/-- **One window.** -/
theorem sym_step (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) (h : (wpTrace q ρ 0).map invertedReverse = wpTrace q ρ 0) {n : ℕ} (hn : 3 ≤ n)
    [IsProbabilityMeasure (weight (wpLaw q ρ 0) (zn q ρ μ n))] {M : ℝ≥0∞} (hMt : M ≠ ⊤) {L L₀ : ℝ} (hL : 0 ≤ L)
    (hM : ∫⁻ e, ENNReal.ofReal (Real.exp (2*|Real.sqrt q*μ| * oo q ρ n e)) ∂weight (wpLaw q ρ 0) (zn q ρ μ n) ≤ M)
    (hT : weight (wpLaw q ρ 0) (zn q ρ μ n) {e | L < oo q ρ n e} ≤ 1/4)
    {G : Set PlaneRay} (hG : MeasurableSet G) (hGp : weight (wpLaw q ρ 0) (zn q ρ μ n) Gᶜ ≤ 1/4)
    (hW : ∀ r r', Good (avoid q ≤ ρ) r → Good (avoid q ≤ ρ) r' → r'.path = invertedReverse r.path → r ∈ G →
      |yn q ρ (4*Real.exp (-(n : ℝ))) (4*Real.exp (-(n : ℝ)))⁻¹ r' - yn q ρ (4*Real.exp (-(n : ℝ))) (4*Real.exp (-(n : ℝ)))⁻¹ r| ≤ L₀) :
    ∃ Q : Measure Curve, IsProbabilityMeasure Q ∧ Q.map invertedReverse = Q ∧ ∃ f : Curve → ℝ≥0∞, Measurable f ∧
      Q = ((weight (wpLaw q ρ 0) (zn q ρ μ n)).map PlaneRay.path).withDensity f ∧
      ∫⁻ x, f x^2 ∂(weight (wpLaw q ρ 0) (zn q ρ μ n)).map PlaneRay.path ≤
        ((ENNReal.ofReal (Real.exp (-(|Real.sqrt q*μ| * L)))*(1/2))⁻¹)^2*(4*((1+ENNReal.ofReal (Real.exp (|Real.sqrt q*μ| * L₀)))^2*M)) := by
  set b := Real.sqrt q*μ with hb
  set R := 4*Real.exp (-(n : ℝ)) with hR
  have hRp : 0 < R := by positivity
  haveI := wp_prob (μ := 0) hq.1 hρ
  set P₀ := wpLaw q ρ 0 with hP₀
  set Pz := weight P₀ (zn q ρ μ n) with hPz
  have hac : Pz ≪ P₀ := withDensity_absolutelyContinuous _ _
  have hg : ∀ᵐ r ∂P₀, Good (avoid q ≤ ρ) r ∧ Continuous r.X := (wp_ae_good hq hρ).and ((wp_gen hq.1 hρ).mono fun _ h => h.2)
  have hyA : AEMeasurable (yn q ρ R R⁻¹) P₀ := aemeasurable_yn hg hRp (inv_pos.2 hRp)
  set Y := hyA.mk with hY
  have hYm : Measurable Y := hyA.measurable_mk
  have hYe : ∀ᵐ r ∂P₀, yn q ρ R R⁻¹ r = Y r := hyA.ae_eq_mk
  let dn (e : PlaneRay) : ℝ := ns q ρ e n - ns q ρ e (-(n : ℝ))
  have hdn : Measurable dn := (measurable_readNoise q ρ 0 _).sub (measurable_readNoise q ρ 0 _)
  let g (e : PlaneRay) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (b*(Y e - dn e)))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hYm.sub hdn).const_mul b))
  have hzm : Measurable fun e => ENNReal.ofReal (zn q ρ μ n e) := ENNReal.measurable_ofReal.comp (measurable_zn n)
  have hO : ∀ᵐ e ∂Pz, |Y e - dn e| ≤ oo q ρ n e := hac.ae_le (by
    filter_upwards [hg, hYe] with e h1 h2
    rw [← h2]
    exact yn_osc h1.1.gen h1.2 h1.1.trans hn)
  have hbO (e : PlaneRay) (L : ℝ) (h : |Y e - dn e| ≤ L) : |b*(Y e - dn e)| ≤ |b| * L := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  obtain ⟨K, hKm, hK⟩ := path_disint (q := q) (ρ := ρ) 0 hq.1 hρ
  have hφ := N24_5.measurable_pathM
  have hJ := continuous_invertedReverse.measurable
  have hinv : (P₀.map N24_5.pathM).map invertedReverse = P₀.map N24_5.pathM := by rw [← wpTrace_eq hq hρ]; exact h
  haveI : IsProbabilityMeasure (P₀.withDensity fun e => ENNReal.ofReal (zn q ρ μ n e)) := ‹IsProbabilityMeasure Pz›
  have hpath : Pz.map PlaneRay.path = Pz.map N24_5.pathM := map_path (hac.ae_le (wp_ae_good hq hρ))
  rw [hpath]
  refine sym_dom (P := P₀) (K := K) hφ hJ N77_2Fin.inv_invol hinv hK hzm hgm hMt (G := G) ?_ hG ?_ ?_ ?_
  · refine (lintegral_mono_ae ?_).trans hM
    filter_upwards [hO] with e he
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := (le_abs_self _).trans (hbO e _ he)
    push_cast
    linarith
  · have f1 : ∀ᵐ x ∂mix P₀ K (hJ.comp hφ), Good (avoid q ≤ ρ) x.1 ∧ yn q ρ R R⁻¹ x.1 = Y x.1 :=
      ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by rw [mix_fst (ν := P₀) (K := K) (hζ := hJ.comp hφ)]; exact (wp_ae_good hq hρ).and hYe)
    have f2 : ∀ᵐ x ∂mix P₀ K (hJ.comp hφ), Good (avoid q ≤ ρ) x.2 ∧ yn q ρ R R⁻¹ x.2 = Y x.2 :=
      ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by rw [coupling_snd (P := P₀) (K := K) hφ hJ hinv hK]; exact (wp_ae_good hq hρ).and hYe)
    filter_upwards [f1, f2, coupling_ae (P := P₀) (K := K) hφ hJ hinv hK] with x h1 h2 h3 hx
    have h4 := hW x.1 x.2 h1.1 h2.1 (by rw [path_eq_M h1.1, path_eq_M h2.1]; exact h3) hx
    rw [h1.2, h2.2] at h4
    have hz (e : PlaneRay) : ENNReal.ofReal (zn q ρ μ n e)*g e = ENNReal.ofReal (Real.exp (b*Y e - b^2*(2*n)/2)) := by
      refine (ENNReal.ofReal_mul (show 0 ≤ zn q ρ μ n e from (Real.exp_pos _).le)).symm.trans ?_
      unfold zn
      rw [← Real.exp_add]
      congr 2
      simp only [dn, hb]
      ring
    rw [hz, hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h5 : b*(Y x.1 - Y x.2) ≤ |b| * L₀ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    linarith
  · refine mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (by simp)
  · set A := G ∩ {e | oo q ρ n e ≤ L} with hA
    have hAm : MeasurableSet A := hG.inter (measurableSet_le (measurable_oo n) measurable_const)
    have hAc : Pz Aᶜ ≤ 1/2 := by
      have : Aᶜ ⊆ Gᶜ ∪ {e | L < oo q ρ n e} := by
        intro e he
        by_cases h1 : e ∈ G
        · exact Or.inr (show L < oo q ρ n e from not_le.1 fun h2 => he ⟨h1, h2⟩)
        · exact Or.inl h1
      refine (measure_mono this).trans ((measure_union_le _ _).trans ((add_le_add hGp hT).trans (le_of_eq ?_)))
      rw [ENNReal.div_add_div_same, one_add_one_eq_two, ENNReal.div_eq_div_iff] <;> norm_num
    have hAp : 1/2 ≤ Pz A := by
      have h1 : Pz A + Pz Aᶜ = 1 := by rw [measure_add_measure_compl hAm, measure_univ]
      have h2 : (1 : ℝ≥0∞)/2 + 1/2 ≤ Pz A + 1/2 := by
        rw [ENNReal.add_halves]
        exact h1.symm.le.trans (add_le_add le_rfl hAc)
      exact (ENNReal.add_le_add_iff_right (by norm_num)).1 h2
    calc ENNReal.ofReal (Real.exp (-(|b| * L)))*(1/2) ≤ ENNReal.ofReal (Real.exp (-(|b| * L)))*Pz A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-(|b| * L))) ∂Pz := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ e in A, g e ∂Pz := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hO, ae_restrict_mem hAm] with e h1 h2
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have := hbO e _ (h1.trans h2.2)
          linarith [(abs_le.1 this).1]
      _ ≤ ∫⁻ e in G, g e ∂Pz := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl

end IGBlueprint.Lib.N75_1Fin
