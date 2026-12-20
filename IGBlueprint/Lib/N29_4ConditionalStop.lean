import IGBlueprint.ForceMeans
import InteractingSLE.Spec.Sec7.Lemma71DUsual
import InteractingSLE.Spec.Coupling.MartMeansCond
import InteractingSLE.Spec.Sec2.AssemblyCode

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

/-- A martingale agreeing at each deterministic time with an a.e. continuous
path process has a continuous version agreeing simultaneously with that process,
when the filtration includes the ambient null sets. -/
theorem continuous_martingale_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (hnull : ∀ t (N : Set Ω), MeasurableSet N → P N = 0 → MeasurableSet[F t] N)
    {Y M : ℝ≥0 → Ω → ℝ} (hY : Martingale Y F P)
    (hM : ∀ᵐ ω ∂P, Continuous (M · ω)) (hEq : ∀ t, Y t =ᵐ[P] M t) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z F P ∧ (∀ ω, Continuous (Z · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = M t ω := by
  open InteractingSLE.Sec2.Assembly in
  have hd : ∀ᵐ ω ∂P, ∀ n k : ℕ, Y (dyad n k) ω = M (dyad n k) ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => hEq _
  let good : Set Ω := {ω | Continuous (M · ω) ∧ ∀ n k : ℕ,
    Y (Sec2.Assembly.dyad n k) ω = M (Sec2.Assembly.dyad n k) ω}
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := hM.and hd
  let N := toMeasurable P goodᶜ
  let G := Nᶜ
  have hN0 : P N = 0 := by dsimp only [N]; rw [measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hG : ∀ ω ∈ G, ω ∈ good := fun ω h => by
    by_contra hn
    exact h (subset_toMeasurable _ _ hn)
  let Z := fun t => G.indicator (fun ω => limUnder atTop fun n : ℕ =>
    Y (Sec2.Assembly.dyad n (Sec2.Assembly.flr n t)) ω)
  have hZe (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) : Z t ω = M t ω := by
    simp only [Z,indicator_of_mem hω]
    have hlim := ((hG ω hω).1.tendsto t).comp (Sec2.Assembly.tendsto_dyad_flr t)
    exact (hlim.congr fun n => ((hG ω hω).2 n (Sec2.Assembly.flr n t)).symm).limUnder_eq
  have hZa : StronglyAdapted F Z := fun t => by
    have hm (n : ℕ) : StronglyMeasurable[F t] (Y (Sec2.Assembly.dyad n (Sec2.Assembly.flr n t))) :=
      (hY.1 _).mono (F.mono (Sec2.Assembly.dyad_flr_le n t))
    exact (@StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _ _ _ _ hm).indicator (hnull t N hNm hN0).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; simpa [G] using hN0
  have hZe' : ∀ t, Z t =ᵐ[P] Y t := fun t => by
    filter_upwards [hGae,hEq t] with ω hω he
    exact (hZe ω hω t).trans he.symm
  have hZm : Martingale Z F P := by
    refine ⟨hZa,fun s t hst => ?_⟩
    exact (condExp_congr_ae (hZe' t)).trans ((hY.2 s t hst).trans (hZe' s).symm)
  refine ⟨Z,hZm,fun ω => ?_,?_⟩
  · by_cases hω : ω ∈ G
    · exact (hG ω hω).1.congr (fun t => (hZe ω hω t).symm)
    · have he : (Z · ω) = fun _ => 0 := by funext t; simp [Z,hω]
      rw [he]; exact continuous_const
  · exact hGae.mono fun ω hω => hZe ω hω

/-- Conditional identities at deterministic cuts transfer to safe stopping
cuts of the usual augmentation, provided the explicit values and the
surviving event persist continuously from the right. -/
theorem stopped_conditional_martingale_version {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → Set Ω}
    (hdet : ∀ t, ∀ᵐ ω ∂P, ω ∈ E t → P[ξ | F t] ω = M t ω)
    (hright : ∀ ω t, ω ∈ E t → ∀ s : ℕ → ℝ≥0, Antitone s → (∀ i, t < s i) →
      Tendsto s atTop (𝓝 t) → (∀ᶠ i in atTop, ω ∈ E (s i)) ∧ Tendsto (fun i => M (s i) ω) atTop (𝓝 (M t ω)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (usualAugmentation F P) τ)
    (hsafe : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → ω ∈ E t)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => stoppedProcess M τ t ω)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stoppedProcess M τ t ω := by
  let Y := fun t => P[ξ | (hτ.min_const t).measurableSpace]
  have hYa : StronglyAdapted (usualAugmentation F P) Y := fun t =>
    stronglyMeasurable_condExp.mono ((hτ.min_const t).measurableSpace_le_of_le_const (fun _ => min_le_right _ _))
  have hYm : Martingale Y (usualAugmentation F P) P :=
    Coupling.MartMeans.martingale_of_ae_eq_condExp_min_const hτ (hξ.integrable one_le_two) hYa (fun _ => Filter.EventuallyEq.rfl)
  have hEq (t : ℝ≥0) : Y t =ᵐ[P] stoppedProcess M τ t := by
    have hσ := hτ.min_const t
    have he := Sec7.Lemma71D.ae_condExp_stopping_eq_of_forall_const hξ hdet hright hσ
    filter_upwards [he,hsafe] with ω hω hsω
    have hfin : min (τ ω) (t : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    let s := (min (τ ω) (t : WithTop ℝ≥0)).untopA
    have hs : (s : WithTop ℝ≥0) = min (τ ω) (t : WithTop ℝ≥0) := coe_untopA_of_ne_top hfin
    have heq := hω s hs.symm (hsω s (hs ▸ min_le_left _ _))
    change Y t ω = M ((min (t : WithTop ℝ≥0) (τ ω)).untopA) ω
    rw [min_comm]
    exact heq
  exact continuous_martingale_version (fun t N hN h0 => measurableSet_usualAugmentation_of_null hN h0 t) hYm hc hEq

end IGBlueprint.Lib.N29_4
