import IGBlueprint.Lib.N4_1AmbientSpatialCoeff

/-! The tested Poisson read of a genuine continuous generated stage is
an admissible coefficient with the deterministic Green-energy bound,
including the finite closed observation cut. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Green N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

def ambientTestedPoisson (W : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (φ : HTest) (ω : Ω) (u : ℝ) : ℝ :=
  ∫ z, (-ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u)*φ z

variable {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {σ : Ω → ℝ≥0}

theorem ambient_tested_poisson_read (ω : Ω) (φ : HTest)
    (hle : (σ ω:ℝ≥0∞)≤(X ω).life)
    {u : ℝ} (hu : 0≤u) (hcut : u<(σ ω:ℝ)) :
    ambientTestedPoisson (drvW X) σ φ ω u=against (chordPoisson (X ω).toDrive u.toNNReal) φ := by
  have hlt := ofReal_lt_coe hu hcut
  have hζ := hlt.trans_le hle
  rw [against_chordPoisson_eq X univ (mem_univ ω) hu φ]
  unfold ambientTestedPoisson testPk
  rw [← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [ambientProtectedCoeff,pkW,drvζ,mem_univ,true_and,hlt,hζ,ite_true,ENNReal.ofReal_lt_top]
    by_cases hz : z∈H <;> simp [hz,hζ,mul_comm]

theorem ambient_tested_poisson_slab
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable[F t] (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) (φ : HTest) (t : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => ambientTestedPoisson W σ φ p.2 (min p.1 (t:ℝ))) := by
  have hWa : AdaptedBefore F (fun _ => ⊤) W := by
    intro u A hA
    have h : MeasurableSet[F u] {ω : Ω | (u:ℝ≥0∞)<⊤} := by
      convert (MeasurableSet.univ : MeasurableSet[F u] (univ:Set Ω)) using 1
      ext ω
      simp
    exact h.inter (hW u hA)
  letI : MeasurableSpace Ω := F t
  have hpk := ambient_protected_coeff_spatial_slab (G:=univ) hWa (fun ω _ => (hWc ω).continuousOn)
    MeasurableSet.univ hσ t
  have hj : Measurable (fun p : (ℝ × Ω) × ℂ =>
      (-ambientProtectedCoeff W (fun _ => ⊤) σ univ p.2 p.1.2 (min p.1.1 (t:ℝ)))*φ p.2) :=
    (hpk.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))).neg.mul
      (φ.continuous.measurable.comp measurable_snd)
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

theorem ambient_tested_poisson_data
    (hW : ∀ t, Measurable[F t] (drvW X t)) (hWc : ∀ ω, Continuous (drvW X · ω))
    (hW0 : ∀ ω, (X ω).W 0=0)
    (hgen : ∀ ω, IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hle : ∀ ω, (σ ω:ℝ≥0∞)≤(X ω).life)
    (φ : HTest) :
    IsIntegrand F (ambientTestedPoisson (drvW X) σ φ) (greenCov (points hWin) φ φ) := by
  let g := ambientTestedPoisson (drvW X) σ φ
  have hslab := ambient_tested_poisson_slab hW hWc hσ φ
  have hcut (ω : Ω) (u : ℝ) (hu : (σ ω:ℝ)≤u) : g ω u=0 := by
    have h : ¬ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := by
      rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
      exact not_lt_of_ge (NNReal.le_toNNReal_of_coe_le hu)
    simp [g,ambientTestedPoisson,ambientProtectedCoeff,h]
  have hm (ω : Ω) : Measurable (g ω) := by
    letI : MeasurableSpace Ω := F (σ ω)
    have h := (hslab (σ ω)).comp (measurable_id.prodMk (measurable_const (a:=ω)))
    have he : g ω=fun u => if u≤(σ ω:ℝ) then g ω (min u (σ ω:ℝ)) else 0 := by
      funext u
      by_cases hu : u≤(σ ω:ℝ)
      · simp only [hu,ite_true,min_eq_left hu]
      · rw [if_neg hu,hcut ω u (le_of_not_ge hu)]
    rw [he]
    exact Measurable.ite measurableSet_Iic h measurable_const
  have hK := greenCov_self_nonneg φ
  have hlb (ω : Ω) : ∫⁻ u in Ioi 0, ENNReal.ofReal (g ω u^2)≤ENNReal.ofReal (greenCov (points hWin) φ φ) := by
    refine lintegral_Ioi_le_of_lt (hm ω) (L:=(σ ω:ℝ≥0∞)) (fun u hu hcut' => ?_) (fun t ht => ?_)
    · rw [ENNReal.ofReal,ENNReal.coe_le_coe] at hcut'
      exact hcut ω u (by rw [←Real.coe_toNNReal _ hu.le]; exact NNReal.coe_le_coe.2 hcut')
    · have ht' : (t:ℝ≥0∞)<(X ω).life := ht.trans_le (hle ω)
      have htσ : t<σ ω := ENNReal.coe_lt_coe.1 ht
      have hgs := green_stage (X ω) (hgen ω) (hWc ω).continuousOn (hW0 ω) ht' φ φ
      have hgb := green_stage_le (X ω) (hgen ω) (hWc ω).continuousOn (hW0 ω) ht' φ
      have heq : EqOn (fun u => g ω u^2) (fun u => against (chordPoisson (X ω).toDrive u.toNNReal) φ ^ 2)
          (Ioc 0 (t:ℝ)) := fun u hu => by
        change ambientTestedPoisson (drvW X) σ φ ω u ^ 2 = _
        rw [ambient_tested_poisson_read ω φ (hle ω) hu.1.le (hu.2.trans_lt (NNReal.coe_lt_coe.2 htσ))]
      have hint : IntegrableOn (fun u => against (chordPoisson (X ω).toDrive u.toNNReal) φ ^ 2)
          (Ioc 0 (t:ℝ)) := by
        have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 hgs.1
        exact IntegrableOn.congr_fun hi (fun u _ => (sq _).symm) measurableSet_Ioc
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu => congrArg ENNReal.ofReal (heq hu)),
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun u => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((intervalIntegral.integral_of_le t.coe_nonneg).symm.trans_le hgb)
  refine isIntegrand_of_slab (fun ω => ?_) (fun ω => ?_) hslab
  · refine (memLp_two_iff_integrable_sq (hm ω).aestronglyMeasurable).2
      ⟨((hm ω).pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => sq_nonneg _)]
    exact (hlb ω).trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => sq_nonneg _)
      ((hm ω).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK (hlb ω)

end IGBlueprint.Lib.N4_1
