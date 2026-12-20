import IGBlueprint.ForceMeans
import InteractingSLE.Spec.Sec2.T24BrLive
import InteractingSLE.Spec.Sec7.Lemma71DUsual
import InteractingSLE.Spec.Sec7.TwoForceMain2Riemann

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

private theorem coe_untopA_of_ne_top {x : WithTop ℝ≥0} (h : x ≠ ⊤) :
    ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  obtain ⟨r,rfl⟩ := WithTop.ne_top_iff_exists.1 h
  rfl

/-- The null augmentation keeps an original martingale a martingale. -/
private theorem martingale_null {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) :
    Martingale M (nullAugmented F P) P :=
  ⟨fun t => (hM.1 t).mono (le_nullAugmented F P t),fun s t hst =>
    (Sec7.Lemma71D.condExp_nullAugmented_ae_eq (hM.integrable t) s).trans (hM.2 s t hst)⟩

/-- A bounded safe stop of the strict-localizer martingale in the frozen
Green-bracket predicate has a continuous martingale version in the null
augmentation. The bound and safety are only needed almost surely. -/
theorem stopped_martingale_of_green_local {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {ζ τ : Ω → WithTop ℝ≥0}
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContLocalMartingaleBefore F P ζ M)
    (hτ : IsStoppingTime (nullAugmented F P) τ) {T : ℝ≥0} (hτT : ∀ ω, τ ω ≤ T)
    (hτζ : ∀ᵐ ω ∂P, τ ω < ζ ω) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → |M t ω| ≤ C) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y (nullAugmented F P) P ∧
      (∀ ω, Continuous (Y · ω)) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = stoppedProcess M τ t ω := by
  obtain ⟨hc,σ,hσ,hσζ,hσlim,hσmart⟩ := hM
  let good : Set Ω := {ω | ContinuousOn (M · ω) {t | (t : WithTop ℝ≥0) < ζ ω} ∧
    (∀ r : ℝ≥0, (r : WithTop ℝ≥0) < ζ ω → ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ n ω) ∧
    τ ω < ζ ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → |M t ω| ≤ C}
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := hc.and (hσlim.and (hτζ.and hC))
  let N := toMeasurable P goodᶜ
  let G := Nᶜ
  have hN0 : P N = 0 := by dsimp only [N]; rw [measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hG0 : MeasurableSet[nullAugmented F P 0] G := (measurableSet_nullAugmented_of_null hNm hN0 0).compl
  have hG : ∀ ω ∈ G, ω ∈ good := fun ω h => by
    by_contra hn
    exact h (subset_toMeasurable _ _ hn)
  let V := fun n t => G.indicator (stoppedProcess (fun t => {ω | 0 < σ n ω}.indicator (M t)) (σ n) t)
  have hV (n : ℕ) : Martingale (V n) (nullAugmented F P) P :=
    Sec2.T24Bridge.martingale_indicator_initial (martingale_null (hσmart n)) hG0
  have hVc (n : ℕ) (ω : Ω) : Continuous (fun t => V n t ω) := by
    by_cases hω : ω ∈ G
    · by_cases hpos : 0 < σ n ω
      · have hlt := (hσζ n ω).resolve_left hpos.ne'
        obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
        have hsζ : (s : WithTop ℝ≥0) < ζ ω := hs ▸ hlt
        have he : (fun t => V n t ω) = fun t => M (min t s) ω := by
          funext t
          simp only [V,indicator_of_mem hω,stoppedProcess,indicator_of_mem (show ω ∈ {ω | 0 < σ n ω} from hpos),←hs]
          rw [←WithTop.coe_min]
          rfl
        rw [he]
        exact (hG ω hω).1.comp_continuous (continuous_id.min continuous_const)
          (fun t => (WithTop.coe_le_coe.2 (min_le_right t s)).trans_lt hsζ)
      · have he : (fun t => V n t ω) = fun _ => 0 := by funext t; simp [V,hω,stoppedProcess,hpos]
        rw [he]; exact continuous_const
    · have he : (fun t => V n t ω) = fun _ => 0 := by funext t; simp [V,hω]
      rw [he]; exact continuous_const
  let Z := fun n => stoppedProcess (V n) τ
  have hZm (n : ℕ) : Martingale (Z n) (nullAugmented F P) P :=
    Martingale.stoppedProcess_of_rightContinuous (hV n) (fun ω t => (hVc n ω).continuousAt.continuousWithinAt) hτ
  have hτne (ω : Ω) : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
  have hfinite (t : ℝ≥0) (ω : Ω) : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  let Y := fun t => G.indicator (stoppedProcess M τ t)
  have hZbd (n : ℕ) (t : ℝ≥0) (ω : Ω) : |Z n t ω| ≤ max C 0 := by
    by_cases hω : ω ∈ G
    · by_cases hpos : 0 < σ n ω
      · simp only [Z,V,stoppedProcess,indicator_of_mem hω,indicator_of_mem (show ω ∈ {ω | 0 < σ n ω} from hpos)]
        apply le_trans ((hG ω hω).2.2.2 _ ?_) (le_max_left _ _)
        rw [coe_untopA_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]
        exact (min_le_left _ _).trans (by rw [coe_untopA_of_ne_top (hfinite t ω)]; exact min_le_right _ _)
      · simp [Z,V,stoppedProcess,hω,hpos,le_max_right]
    · simp [Z,V,stoppedProcess,hω,le_max_right]
  have hlim (t : ℝ≥0) (ω : Ω) : Tendsto (fun n => Z n t ω) atTop (𝓝 (Y t ω)) := by
    by_cases hω : ω ∈ G
    · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.1 (hτne ω)
      have hlt := (hG ω hω).2.2.1
      have hev := (hG ω hω).2.1 r (hr ▸ hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hn' : τ ω < σ n ω := hr ▸ hn
      have hpos : 0 < σ n ω := (WithTop.coe_le_coe.2 (show 0 ≤ r from zero_le) : (0 : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)).trans_lt hn
      simp only [Z,V,Y,stoppedProcess,indicator_of_mem hω,indicator_of_mem (show ω ∈ {ω | 0 < σ n ω} from hpos)]
      rw [coe_untopA_of_ne_top (hfinite t ω),min_eq_left ((min_le_right _ _).trans hn'.le)]
    · have he : (fun n => Z n t ω) = fun _ => 0 := by funext n; simp [Z,V,stoppedProcess,hω]
      rw [he,show Y t ω = 0 by simp [Y,hω]]
      exact tendsto_const_nhds
  have hYa : StronglyAdapted (nullAugmented F P) Y := fun t => by
    have hm : StronglyMeasurable[nullAugmented F P t] (fun ω => limUnder atTop fun n => Z n t ω) :=
      @StronglyMeasurable.limUnder ℕ Ω ℝ (nullAugmented F P t) _ _ atTop _ _ _ _ fun n => (hZm n).1 t
    have he : (fun ω => limUnder atTop fun n => Z n t ω) = Y t := funext fun ω => (hlim t ω).limUnder_eq
    rwa [he] at hm
  have hYbd (t : ℝ≥0) (ω : Ω) : |Y t ω| ≤ max C 0 :=
    le_of_tendsto ((continuous_abs.tendsto _).comp (hlim t ω)) (Eventually.of_forall fun n => hZbd n t ω)
  have hYi (t : ℝ≥0) : Integrable (Y t) P := Integrable.of_bound ((hYa t).mono ((nullAugmented F P).le t)).aestronglyMeasurable
    (max C 0) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hYbd t ω)
  have hYm : Martingale Y (nullAugmented F P) P := by
    refine ⟨hYa,fun s t hst => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((nullAugmented F P).le s) (hYi t)
      (fun A _ _ => (hYi s).integrableOn) (fun A hA _ => ?_) (hYa s).aestronglyMeasurable).symm
    have hconv (v : ℝ≥0) : Tendsto (fun n => ∫ ω in A, Z n v ω ∂P) atTop (𝓝 (∫ ω in A, Y v ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => max C 0)
        (fun n => (((hZm n).1 v).mono ((nullAugmented F P).le v)).aestronglyMeasurable.restrict)
        (integrable_const _) (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hZbd n v ω)
        (ae_of_all _ fun ω => hlim v ω)
    have heq (n : ℕ) : ∫ ω in A, Z n t ω ∂P = ∫ ω in A, Z n s ω ∂P := ((hZm n).setIntegral_eq hst hA).symm
    have he : ∫ ω in A, Y t ω ∂P = ∫ ω in A, Y s ω ∂P :=
      tendsto_nhds_unique ((hconv t).congr heq) (hconv s)
    exact he.symm
  refine ⟨Y,hYm,fun ω => ?_,?_⟩
  · by_cases hω : ω ∈ G
    · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.1 (hτne ω)
      have he : (fun t => Y t ω) = fun t => M (min t r) ω := by
        funext t
        simp only [Y,indicator_of_mem hω,stoppedProcess,←hr]
        rw [←WithTop.coe_min]
        rfl
      rw [he]
      exact (hG ω hω).1.comp_continuous (continuous_id.min continuous_const)
        (fun t => (WithTop.coe_le_coe.2 (min_le_right t r)).trans_lt (hr ▸ (hG ω hω).2.2.1))
    · have he : (fun t => Y t ω) = fun _ => 0 := by funext t; simp [Y,hω]
      rw [he]; exact continuous_const
  · filter_upwards [show ∀ᵐ ω ∂P, ω ∈ G by rw [ae_iff]; simpa [G] using hN0] with ω hω t
    simp [Y,hω]

end IGBlueprint.Lib.N29_4
