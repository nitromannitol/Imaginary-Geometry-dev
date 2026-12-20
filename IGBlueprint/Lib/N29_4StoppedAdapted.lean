import IGBlueprint.Lib.N29_4ExteriorLimit
import InteractingSLE.Spec.Sec2.AssemblyCode
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Ito InteractingSLE.Sec2.Assembly

/-- Deterministic-time measurable versions of an observable suffice to
read it at a bounded stopping cut, provided its path is continuous
through that cut. -/
theorem stopped_adapted_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    {M : ℝ≥0 → Ω → ℝ} (hm : ∀ t, ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ M t =ᵐ[P] Z)
    (hc : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → ContinuousOn (M · x) (Iic t))
    (t : ℝ≥0) :
    ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ (fun x => M (cutAt τ t x) x) =ᵐ[P] Z := by
  have hex (n k : ℕ) := hm (dyad n k)
  choose Y hYm hYe using hex
  let k := fun n x => flr n (cutAt τ t x)
  have hk (n : ℕ) : Measurable[F t] (k n) := by
    have hcut : Measurable[F t] (cutAt τ t) := by
      have he : cutAt τ t = fun x => (min (τ x) (t : WithTop ℝ≥0)).untopA := by
        funext x
        unfold cutAt
        rw [min_comm]
      rw [he]
      exact ((hτ.min_const t).measurable_of_le (fun _ => min_le_right _ _)).untopA
    letI : MeasurableSpace Ω := F t
    exact Nat.measurable_floor.comp (hcut.mul_const _)
  have hkle (n : ℕ) (x : Ω) : dyad n (k n x) ≤ t :=
    (dyad_flr_le _ _).trans (WithTop.coe_le_coe.1 (by rw [coe_cutAt]; exact min_le_left _ _))
  let Y' := fun n k => if dyad n k ≤ t then Y n k else 0
  have hY'm (n k : ℕ) : Measurable[F t] (Y' n k) := by
    dsimp [Y']
    split_ifs with h
    · exact (hYm n k).mono (F.mono h) le_rfl
    · exact measurable_const
  have hstep (n : ℕ) : StronglyMeasurable[F t] (fun x => Y' n (k n x) x) := by
    letI : MeasurableSpace Ω := F t
    have hp : Measurable (fun p : Ω × ℕ => Y' n p.2 p.1) :=
      measurable_from_prod_countable_left fun k => hY'm n k
    exact (hp.comp (measurable_id.prodMk (hk n))).stronglyMeasurable
  let Z := fun x => limUnder atTop fun n => Y' n (k n x) x
  refine ⟨Z,(@StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _ _ _ _ hstep).measurable,?_⟩
  have hAll := ae_all_iff.2 fun n => ae_all_iff.2 (hYe n)
  filter_upwards [hc,hAll] with x hx he
  have hCut := hx (cutAt τ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
  have hlim := (hCut _ (mem_Iic.2 le_rfl)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_dyad_flr _,Eventually.of_forall fun n => dyad_flr_le n _⟩)
  have hl : Tendsto (fun n => Y' n (k n x) x) atTop (𝓝 (M (cutAt τ t x) x)) := by
    refine hlim.congr fun n => ?_
    rw [show Y' n (k n x) = Y n (k n x) by simp [Y',hkle]]
    exact he n (k n x)
  exact hl.limUnder_eq.symm

/-- A continuous process with adapted versions at each deterministic time
has a continuous strongly adapted simultaneous version in the usual augmentation. -/
theorem continuous_adapted_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, ∃ Z : Ω → ℝ, Measurable[usualAugmentation F P t] Z ∧ M t =ᵐ[P] Z)
    (hc : ∀ᵐ x ∂P, Continuous (M · x)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted (usualAugmentation F P) Y ∧
      (∀ x, Continuous (Y · x)) ∧ ∀ᵐ x ∂P, ∀ t, Y t x = M t x := by
  choose Z hZm hZe using hm
  have hd : ∀ᵐ x ∂P, ∀ n k : ℕ, Z (dyad n k) x = M (dyad n k) x :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => (hZe _).symm
  let good : Set Ω := {x | Continuous (M · x) ∧ ∀ n k : ℕ, Z (dyad n k) x = M (dyad n k) x}
  let D := toMeasurable P goodᶜ
  let G := Dᶜ
  have hD : P D = 0 := by dsimp [D]; rw [measure_toMeasurable]; exact ae_iff.1 (hc.and hd)
  have hDm := measurableSet_toMeasurable P goodᶜ
  have hG (x : Ω) (hx : x ∈ G) : x ∈ good := by
    by_contra hn; exact hx (subset_toMeasurable _ _ hn)
  let Y := fun t => G.indicator (fun x => limUnder atTop fun n : ℕ => Z (dyad n (flr n t)) x)
  have hYe (x : Ω) (hx : x ∈ G) (t : ℝ≥0) : Y t x = M t x := by
    simp only [Y,indicator_of_mem hx]
    have h := ((hG x hx).1.tendsto t).comp (tendsto_dyad_flr t)
    exact (h.congr fun n => ((hG x hx).2 n (flr n t)).symm).limUnder_eq
  have hYa : StronglyAdapted (usualAugmentation F P) Y := fun t => by
    have hm (n : ℕ) : StronglyMeasurable[usualAugmentation F P t] (Z (dyad n (flr n t))) :=
      (hZm _).stronglyMeasurable.mono ((usualAugmentation F P).mono (dyad_flr_le n t))
    exact (@StronglyMeasurable.limUnder ℕ Ω ℝ (usualAugmentation F P t) _ _ atTop _ _ _ _ hm).indicator
      (measurableSet_usualAugmentation_of_null hDm hD t).compl
  refine ⟨Y,hYa,?_,?_⟩
  · intro x
    by_cases hx : x ∈ G
    · exact (hG x hx).1.congr fun t => (hYe x hx t).symm
    · have he : (Y · x) = fun _ => 0 := by funext t; simp [Y,hx]
      rw [he]; exact continuous_const
  · have hGa : ∀ᵐ x ∂P, x ∈ G := by rw [ae_iff]; simpa [G] using hD
    exact hGa.mono fun x hx => hYe x hx

end IGBlueprint.Lib.N29_4
