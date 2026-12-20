import IGBlueprint.Lib.N21_1DiskIntegrand
import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.N2_2Exp3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The actual lifetime is a stopping time of every filtration of the
stopped radial records. -/
theorem isStoppingTime_radial_life (had : Adapted F (fun t ω => (X ω).past t)) :
    IsStoppingTime F (fun ω => (X ω).life) := by
  intro t
  have he : {ω | (X ω).life ≤ (t:ℝ≥0∞)}={ω | ((X ω).past t).2.2 ≤ (t:ℝ≥0∞)} := by
    ext ω
    change (X ω).life≤(t:ℝ≥0∞) ↔ (if (X ω).life≤(t:ℝ≥0∞) then (X ω).life else ⊤)≤(t:ℝ≥0∞)
    split_ifs with h <;> simp [h]
  change MeasurableSet[F t] {ω | (X ω).life ≤ (t:ℝ≥0∞)}
  rw [he]
  exact measurableSet_le (had t).snd.snd measurable_const

/-- The frozen radial predictable sums agree samplewise with the coded
block-average sums stopped through the lifetime. After the stop the
increment is zero, even when the earlier average extends past the stop. -/
theorem radial_predictableSum_eq {G : Set Ω} {ω : Ω} (hω : ω∈G)
    (hc : Continuous (X ω).W) (hg : radialValidityEvent a.data.length (X ω))
    (hq : 0<q) (hs : (X ω).solves q (b/Real.sqrt q) a (fun t => B t ω))
    (τ : Ω → ℝ≥0∞) (ht : τ ω≤(X ω).life) (φ : DiskTest) (n : ℕ) :
    predictableSum (fun ω t => against ((X ω).poisson t) φ) (fun t ω => (X ω).innovation a q b t) τ n ω =
      predSum (stoppedProcess (WholeField.noiseOn B G) τ) (diskIntegrand a.data.length X φ) n ω := by
  rw [predictableSum_eq_predSum _ _ G τ n hω]
  simp only [predSum,elemSum,coef]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh (j : ℕ) : stoppedProcess (WholeField.noiseOn (fun t ω => (X ω).innovation a q b t) G) τ (gridT n j) ω =
      stoppedProcess (WholeField.noiseOn B G) τ (gridT n j) ω := by
    simp only [stoppedProcess,WholeField.noiseOn,hω,ite_true]
    have hne : min (gridT n j:ℝ≥0∞) (τ ω)≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have hle : ((min (gridT n j:ℝ≥0∞) (τ ω)).toNNReal:ℝ≥0∞)≤(X ω).life := by
      rw [ENNReal.coe_toNNReal hne]
      exact (min_le_right _ _).trans ht
    have he := toNNReal_eq_untopA hne
    exact (congrArg (fun t : ℝ≥0 => (X ω).innovation a q b t) he).symm.trans
      ((radial_innovation_eq hq hs hle).trans (congrArg (fun t : ℝ≥0 => B t ω) he))
  rw [hh,hh]
  by_cases hi : τ ω≤(gridT n i:ℝ≥0∞)
  · have hi' : τ ω≤(gridT n (i+1):ℝ≥0∞) := hi.trans (ENNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
    have he : min (gridT n (i+1):ℝ≥0∞) (τ ω)=min (gridT n i:ℝ≥0∞) (τ ω) :=
      (min_eq_right hi').trans (min_eq_right hi).symm
    have hzero : stoppedProcess (WholeField.noiseOn B G) τ (gridT n (i+1)) ω-
        stoppedProcess (WholeField.noiseOn B G) τ (gridT n i) ω=0 :=
      sub_eq_zero.2 (congrArg (fun x : ℝ≥0∞ => WholeField.noiseOn B G ((x : WithTop ℝ≥0).untopA) ω) he)
    rw [hzero,mul_zero,mul_zero]
  · congr 1
    unfold avgB
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hu' : ENNReal.ofReal u≤ (gridT n i:ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal,coe_gridT]
      exact ENNReal.ofReal_le_ofReal hu.2
    exact (diskIntegrand_eq hc hg ((hu'.trans_lt (not_le.1 hi)).trans_le ht) φ).symm

/-- The stochastic integral in the radial model exists in the exact
block-average approximation for every stopping time, with the
original disk Green energy as its uniform pathwise bound. -/
theorem exists_radial_predSum_limit {μ : ℝ} (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (φ : DiskTest) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ) n-I) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop I := by
  letI : IsProbabilityMeasure P := hs.1
  have hB := Ito.isFilteredBrownianReal_usualAugmentation hs.2.2.1
  have hX := isSqMart_stoppedNoise hB
    (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t)
    (G := univ) MeasurableSet.univ (by simp) (fun ω _ => hBc ω) hτ
  have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
  rw [he] at hX
  exact hX.exists_limit_predSum hτ.measurable' (isIntegrand_radial hq ha hs hLaw hc φ)

/-- In particular the frozen radial predictable sums themselves have
a square-integrable limit at every stopping time through the lifetime. -/
theorem exists_radial_predictableSum_limit (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (hT : ∀ᵐ ω ∂P,τ ω≤(X ω).life) (φ : DiskTest) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      TendstoInMeasure P (predictableSum (fun ω t => against ((X ω).poisson t) φ)
        (fun t ω => (X ω).innovation a q b t) τ) atTop I := by
  obtain ⟨I,hI,_,hlim⟩ := exists_radial_predSum_limit hq ha hs hLaw hc hBc hτ φ
  refine ⟨I,hI,hlim.congr_left fun n => ?_⟩
  have hG := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  filter_upwards [hG,hs.2.2.2.2,hT] with ω hg hsol ht
  have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
  symm
  simpa only [he] using radial_predictableSum_eq (mem_univ ω) (hc ω).1 hg hq hsol τ ht φ n

end IGBlueprint.Lib.N21_1Pair
