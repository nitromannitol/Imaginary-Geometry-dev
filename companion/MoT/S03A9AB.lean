import MoT.S03A3D
import MoT.S03F2C
import MoT.S03F2D

/-!
# A9a, part B: two independent fields in two disjoint disks, and the harmonic rest

`comp_zb'`, `comp_indep`: the zero boundary field on `U = D₁ ∪ D₂` (disjoint open sets) is a pair of independent zero boundary fields.
`harm_sup`: "the absolute supremum of a centered harmonic Gaussian on such a compact has Gaussian tails, by the submean inequality": one
random variable `D` with finite mean, a function of the harmonic part, dominates `e^{q |g|}` on a compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.GM QuantumZipper
open InteractingSLE.GFF (IsMarkovDecomposition IsHarmRep restrictDist bumpTest bumpMass bumpMass_pos bumpFun)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A9A

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U V W : Window}

theorem rest_eval (hV : V ≤ U) (T : Fld U) (φ : Test V) : restrictField V T φ = T (LQGMetric.GM.testIncl V U φ) := by
  rw [S03F1.restrict_eval hV]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [S03F1.asTest_apply hV]
  exact (congrFun (LQGMetric.GM.coe_testIncl hV φ) z).symm

theorem incl_zero (hV : V ≤ U) (φ : Test V) {x : ℂ} (hx : x ∉ (V : Set ℂ)) : (LQGMetric.GM.testIncl V U φ : ℂ → ℝ) x = 0 := by
  rw [LQGMetric.GM.coe_testIncl hV]
  exact image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)

omit [IsProbabilityMeasure P] in
/-- The field on a component is a zero boundary field. -/
theorem comp_zb' (hV : V ≤ U) (hs : IsOpen ((U : Set ℂ) \ V)) {g : Ω → Fld U} (hg : IsZeroBoundaryGFF U g P) :
    IsZeroBoundaryGFF V (fun ω => restrictField V (g ω)) P := by
  have hp : ∀ φ : Test V, (fun ω => restrictField V (g ω) φ) = fun ω => g ω (LQGMetric.GM.testIncl V U φ) :=
    fun φ => funext fun ω => rest_eval hV _ _
  have hz : ∀ φ : Test V, ∀ x ∈ (U : Set ℂ) \ V, (LQGMetric.GM.testIncl V U φ : ℂ → ℝ) x = 0 := fun φ x hx => incl_zero hV φ hx.2
  have hm : ∀ φ : Test V, Measurable fun ω => restrictField V (g ω) φ := fun φ => by
    rw [hp]; exact hg.process.measurable _
  refine ⟨measurable_distOn_iff.2 hm, ⟨hm, ?_, fun φ => ?_, fun φ ψ => ?_⟩⟩
  · have e : (fun (φ : Test V) ω => restrictField V (g ω) φ) = (fun (φ : Test U) ω => g ω φ) ∘ LQGMetric.GM.testIncl V U := funext hp
    rw [e]
    exact hg.process.gaussian.comp_right (LQGMetric.GM.testIncl V U)
  · rw [hp]; exact hg.process.centered _
  · rw [hp, hp, hg.process.covariance_eq, LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hV).symm V.isOpen hs
      disjoint_sdiff_right (hz φ) (hz ψ), LQGMetric.GM.coe_testIncl hV, LQGMetric.GM.coe_testIncl hV]

omit [IsProbabilityMeasure P] in
/-- The fields on two disjoint components are independent. -/
theorem comp_indep (hU : Bornology.IsBounded (U : Set ℂ)) {V : Fin 2 → Window} (hV : ∀ i, V i ≤ U)
    (hd : Pairwise fun i j => Disjoint (V i : Set ℂ) (V j)) (hs : ∀ i, IsOpen ((U : Set ℂ) \ V i)) {g : Ω → Fld U}
    (hg : IsZeroBoundaryGFF U g P) : iIndepFun (fun i ω => restrictField (V i) (g ω)) P := by
  have hadm := zbAdmissible_of_isBounded hU
  let X : (i : Fin 2) → Test (V i) → Ω → ℝ := fun i φ ω => g ω (LQGMetric.GM.testIncl (V i) U φ)
  have hX : IsGaussianProcess (fun (p : (i : Fin 2) × Test (V i)) ω => X p.1 p.2 ω) P :=
    hg.process.gaussian.comp_right fun (p : (i : Fin 2) × Test (V i)) => LQGMetric.GM.testIncl (V p.1) U p.2
  have mX : ∀ i φ, AEMeasurable (X i φ) P := fun i φ => (hg.process.measurable _).aemeasurable
  have hcov : ∀ i j, i ≠ j → ∀ (φ : Test (V i)) (ψ : Test (V j)), cov[X i φ, X j ψ; P] = 0 := by
    intro i j hij φ ψ
    refine (hg.process.covariance_eq _ _).trans ?_
    exact LQGMetric.GM.zeroGFFTestCov_eq_zero_of_split (union_sdiff_cancel (hV i)).symm (V i).isOpen (hs i) disjoint_sdiff_right
      (fun x hx => incl_zero (hV i) φ hx.2) (fun x hx => incl_zero (hV j) ψ fun h => Set.disjoint_left.1 (hd hij) hx h)
      ((hadm _).1.2.2) ((hadm _).2.2.2) ((hadm _).1.2.2) ((hadm _).2.2.2)
  refine S03F2.iIndep_fields ?_
  have h := hX.iIndepFun_of_covariance_eq_zero mX hcov
  have e : (fun (i : Fin 2) ω (φ : Test (V i)) => restrictField (V i) (g ω) φ) = fun i ω φ => X i φ ω :=
    funext fun i => funext fun ω => funext fun φ => rest_eval (hV i) _ _
  rw [e]
  exact h

/-- **Exponential moments of the harmonic rest**, uniformly on a compact set: `D` is a function of the rest. -/
theorem harm_sup [StandardBorelSpace Ω] [Nonempty Ω] (hU : Bornology.IsBounded (U : Set ℂ)) (hVU : V ≤ U) {h hV : Ω → Fld U} (hh : IsZeroBoundaryGFF U h P)
    (hd : IsMarkovDecomposition V U h hV P) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ V) (q : ℝ) :
    ∃ D : Fld U → ℝ≥0∞, Measurable D ∧ ∫⁻ ω, D (h ω - hV ω) ∂P ≠ ⊤ ∧
      ∀ᵐ ω ∂P, ∀ g, IsHarmRep V (restrictDist V (h ω - hV ω)) g → ∀ w ∈ K, ENNReal.ofReal (Real.exp (q * |g w|)) ≤ D (h ω - hV ω) := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  set δ₁ := δ / 2 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  let K' := Metric.cthickening δ₁ K
  have hK'm : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  have hK'c : IsCompact K' := hK.cthickening
  have hB : ∀ y ∈ K', Metric.closedBall y δ₁ ⊆ (V : Set ℂ) := fun y hy => by
    refine subset_trans ?_ hδV
    refine (Metric.closedBall_subset_cthickening hy δ₁).trans ?_
    refine (Metric.cthickening_cthickening_subset hδ₁0.le hδ₁0.le K).trans ?_
    rw [hδ₁, add_halves]
  have hB' : ∀ w ∈ K, Metric.closedBall w δ₁ ⊆ K' := fun w hw => Metric.closedBall_subset_cthickening hw δ₁
  have hKK : ∀ w ∈ K, Metric.closedBall w δ₁ ⊆ (V : Set ℂ) := fun w hw => hB w (hB' w hw (Metric.mem_closedBall_self hδ₁0.le))
  have hK'V : K' ⊆ (V : Set ℂ) := fun y hy => hB y hy (Metric.mem_closedBall_self hδ₁0.le)
  set R : Ω → Fld U := fun ω => h ω - hV ω with hR
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp hh.measurable).sub ((measurable_distOn_apply φ).comp hd.isZBGFFExtOn.measurable)
  have hae : ∀ᵐ T ∂(P.map R), ∃ g, IsHarmRep V (restrictDist V T) g := S03F2.ae_law hRm hd.ae_harmonic
  obtain ⟨S, G, hS, hS0, hGm, hSr, hG⟩ := InteractingSLE.GFF.exists_measurable_harmonic_version hVU measurable_id hae
  have hRS : ∀ᵐ ω ∂P, R ω ∈ S := by
    rw [Measure.map_apply hRm hS.compl] at hS0
    exact ae_iff.2 hS0
  set m : ℝ := δ₁ ^ 2 * bumpMass with hm
  have hm0 : 0 < m := mul_pos (by positivity) bumpMass_pos
  let E : ℝ → Fld U → ℝ≥0∞ := fun t T => ∫⁻ y in K', ENNReal.ofReal (Real.exp (t * G (T, y)))
  have hEj : ∀ t : ℝ, Measurable fun p : Fld U × ℂ => ENNReal.ofReal (Real.exp (t * G p)) := fun t => by fun_prop
  have hEm : ∀ t, Measurable (E t) := fun t => (hEj t).lintegral_prod_right'
  obtain ⟨C, hC0, hC⟩ := S03A3.var_le hU
  have hEf : ∀ t, ∫⁻ ω, E t (R ω) ∂P ≠ ⊤ := by
    intro t
    set b : ℝ := δ₁ ^ (1 / 4 : ℝ) with hb
    have hb0 : 0 < b := Real.rpow_pos_of_pos hδ₁0 _
    have hb4 : b ^ 4 = δ₁ := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hδ₁0.le]; norm_num
    have hpt : ∀ y ∈ K', ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G (R ω, y))) ∂P ≤
        ENNReal.ofReal (Real.exp ((t / m) ^ 2 * (C * (expNegInvGlue 1) ^ 2 * b ^ 15) / 2)) := by
      intro y hy
      have hBU := (hB y hy).trans hVU
      let ρ : Test U := bumpTest y hδ₁0 hBU
      have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G (R ω, y))) ∂P =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t / m * (h ω ρ - hV ω ρ))) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hRS] with ω hω
        obtain ⟨g, hg⟩ := hSr _ hω
        have h2 : h ω ρ - hV ω ρ = g y * m := InteractingSLE.GFF.apply_bumpTest_of_isHarmRep hVU hg hδ₁0 (hB y hy)
        rw [hG _ hω g hg y (hK'V hy), h2]
        congr 2
        field_simp
      rw [h1, InteractingSLE.GFF.lintegral_exp_sub_markov hh hd ρ
        ((InteractingSLE.GFF.tsupport_bumpFun_subset hδ₁0).trans (hB y hy))]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h3 := hC ρ y b (expNegInvGlue 1) hb0 (expNegInvGlue.nonneg 1)
        (fun x => by
          change |bumpFun y δ₁ x| ≤ _
          rw [abs_of_nonneg (InteractingSLE.GFF.bumpFun_nonneg _ _ _)]
          exact InteractingSLE.GFF.bumpFun_le _ _ _)
        (fun x hx => InteractingSLE.GFF.bumpFun_eq_zero hδ₁0 (by rw [hb4] at hx; rw [dist_eq_norm]; exact hx.le))
      have h4 : 0 ≤ zeroGFFTestCov (V : Set ℂ) (bumpFun y δ₁) (bumpFun y δ₁) :=
        zeroGFFTestCov_self_nonneg (zbAdmissible_of_isBounded (hU.subset hVU)) (bumpTest y hδ₁0 (hB y hy))
      have h5 : zeroGFFTestCov (U : Set ℂ) ρ ρ - zeroGFFTestCov (V : Set ℂ) ρ ρ ≤ C * (expNegInvGlue 1) ^ 2 * b ^ 15 :=
        (sub_le_self _ h4).trans h3
      gcongr
    have h6 : ∫⁻ ω, E t (R ω) ∂P = ∫⁻ y in K', ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G (R ω, y))) ∂P :=
      lintegral_lintegral_swap ((hEj t).comp ((hRm.comp measurable_fst).prodMk measurable_snd)).aemeasurable
    rw [h6]
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hK'm hpt)
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK'c.measure_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal (expNegInvGlue 1) / ENNReal.ofReal m with hc
  have hm1 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
  have hct : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hm1
  refine ⟨fun T => c * (E q T + E (-q) T), (((hEm q).add (hEm (-q))).const_mul c), ?_, ?_⟩
  · change ∫⁻ ω, c * (E q (R ω) + E (-q) (R ω)) ∂P ≠ ⊤
    have a1 : Measurable fun ω => E q (R ω) := (hEm q).comp hRm
    have a2 : Measurable fun ω => E (-q) (R ω) := (hEm (-q)).comp hRm
    have a3 : Measurable fun ω => E q (R ω) + E (-q) (R ω) := a1.add a2
    rw [lintegral_const_mul _ a3, lintegral_add_left a1]
    exact ENNReal.mul_ne_top hct (ENNReal.add_ne_top.2 ⟨hEf q, hEf (-q)⟩)
  · filter_upwards [hRS] with ω hω g hg w hw
    have key : ∀ t : ℝ, ENNReal.ofReal (Real.exp (t * g w)) ≤ c * E t (R ω) := fun t => by
      have h1 := InteractingSLE.GFF.ofReal_exp_mul_le_lintegral_of_harmonic V.isOpen hg.1 hδ₁0 (hKK w hw) t (hB' w hw)
      have h2 : ∫⁻ y in K', ENNReal.ofReal (Real.exp (t * g y)) = E t (R ω) :=
        setLIntegral_congr_fun hK'm fun y hy => by simp only [hG _ hω g hg y (hK'V hy)]
      rw [h2, ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
      rw [hc, ENNReal.mul_comm_div, mul_div_assoc', ENNReal.le_div_iff_mul_le (Or.inl hm1) (Or.inl ENNReal.ofReal_ne_top)]
      exact h1
    rcases abs_choice (g w) with h1 | h1
    · rw [h1]; exact (key q).trans (by gcongr; exact le_self_add)
    · rw [h1, show q * -g w = -q * g w by ring]; exact (key (-q)).trans (by gcongr; exact le_add_self)

end MoT.S03A9A
