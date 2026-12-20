import InteractingSLE.Spec.Coupling.MartMeans2Announce
import InteractingSLE.Spec.Ito.FiltrationBasic

/-! A finite closed comparison capacity, including a killing endpoint,
is exhausted by pre-lifetime adapted stops. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {q : ℝ} {nL nR : ℕ}
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {W B : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

theorem ambient_cap_announce
    (hE : IsIntegratedSLEEvolution q xL xR ρL ρR P F W VL VR B ζ) (hq : 0<q)
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR) (hF : usualAugmentation F P=F)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hle : ∀ᵐ ω ∂P,(σ ω:ℝ≥0∞)≤ζ ω) :
    ∃ τ : ℕ → Ω → ℝ≥0, (∀ n, IsStoppingTime F (fun ω => (τ n ω:WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (τ · ω)) ∧ (∀ n, ∀ᵐ ω ∂P,(τ n ω:ℝ≥0∞)<ζ ω) ∧
      (∀ n ω, τ n ω≤σ ω) ∧
      ∀ᵐ ω ∂P,Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (σ ω:ℝ≥0∞)) := by
  obtain ⟨T,hT,_⟩ := exists_isAnnouncingSeq_le_of_adaptedBefore (𝓖:=F) hE hq hseed
    (fun S hS hS0 => by rw [← hF]; exact measurableSet_usualAugmentation_of_null hS hS0 0)
    hE.2.1 hE.2.2.1 hE.2.2.2.1
  let τ (n : ℕ) (ω : Ω) := min (T n ω) (σ ω)
  refine ⟨τ,fun n => ?_,fun ω i j hij => min_le_min_right _ (hT.2.1 ω hij),
    fun n => (hT.2.2.1 n).mono fun ω hω => (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt hω,
    fun n ω => min_le_right _ _,?_⟩
  · simpa only [τ,WithTop.coe_min] using (hT.1 n).min hσ
  · filter_upwards [ae_all_iff.2 hT.2.2.1,hT.2.2.2,hle] with ω ht hcover hle
    have hsup : (⨆ n,(T n ω:ℝ≥0∞))=ζ ω := by
      refine le_antisymm (iSup_le fun n => (ht n).le) (le_of_not_gt fun h => ?_)
      obtain ⟨c,hc,hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
      obtain ⟨n,hn⟩ := hcover c hc'
      exact (not_lt_of_ge ((ENNReal.coe_le_coe.2 hn).trans (le_iSup (fun k => (T k ω:ℝ≥0∞)) n))) hc
    have hlim := tendsto_atTop_iSup (fun i j hij => ENNReal.coe_le_coe.2 (hT.2.1 ω hij))
    rw [hsup] at hlim
    have h := hlim.min (tendsto_const_nhds (x:=(σ ω:ℝ≥0∞)))
    simpa only [τ,ENNReal.coe_min,min_eq_right hle] using h

end IGBlueprint.Lib.N4_1
