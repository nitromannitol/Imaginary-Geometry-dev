import IGBlueprint.Lib.N21_1PairGlobalRadial
import InteractingSLE.Spec.Sec7.Aux122DisintMart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec7.Aux122Disint

/-- The finite clock observation is a continuous coordinate of a radial
path, including when the actual lifetime is infinite. -/
def radialClock (r : Radial) (t : ℝ≥0) : ℝ :=
  ((min r.life (t:ℝ≥0∞)).toNNReal:ℝ)

theorem continuous_radialClock (r : Radial) : Continuous (radialClock r) := by
  by_cases h : r.life=⊤
  · have he : radialClock r=fun t : ℝ≥0 => (t:ℝ) := by
      funext t
      unfold radialClock
      rw [h,min_eq_right (show (t:ℝ≥0∞) ≤ ⊤ from le_top),ENNReal.toNNReal_coe]
    rw [he]
    exact NNReal.continuous_coe
  · have he : radialClock r=fun t => ((min r.life.toNNReal t:ℝ≥0):ℝ) := by
      funext t
      unfold radialClock
      rw [← ENNReal.coe_toNNReal h,← ENNReal.coe_min,ENNReal.toNNReal_coe]
      simp only [ENNReal.toNNReal_coe]
    rw [he]
    exact NNReal.continuous_coe.comp (continuous_const.min continuous_id)

theorem measurable_radialClock_adapted {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t)) (t : ℝ≥0) :
    Measurable[F t] (fun ω => radialClock (X ω) t) := by
  have hm := (hX t).snd.snd
  change Measurable[F t] (fun ω => if (X ω).life ≤ (t:ℝ≥0∞) then (X ω).life else ⊤) at hm
  have he : (fun ω => radialClock (X ω) t)=
      fun ω => ((min (if (X ω).life ≤ (t:ℝ≥0∞) then (X ω).life else ⊤) (t:ℝ≥0∞)).toNNReal:ℝ) := by
    funext ω
    by_cases h : (X ω).life ≤ (t:ℝ≥0∞)
    · simp [radialClock,h]
    · simp [radialClock,h,min_eq_right (le_of_not_ge h)]
  rw [he]
  exact NNReal.continuous_coe.measurable.comp (ENNReal.measurable_toNNReal.comp (hm.min measurable_const))

/-- Conditional Brownian data include all continuous angular
coordinates and the continuously clipped lifetime. -/
def radialConditionalData {Ω : Type} (X : Ω → Radial) : Option (Option ℕ) → ℝ≥0 → Ω → ℝ
  | none => fun t ω => radialClock (X ω) t
  | some none => fun t ω => (X ω).W t
  | some (some i) => fun t ω => (X ω).V i t

theorem radial_adapted_of_clock {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : Ω → Radial}
    (hX : ∀ i t, Measurable[F t] (radialConditionalData X i t)) :
    Adapted (usualAugmentation F P) (fun t ω => (X ω).past t) := by
  refine adapted_radial_of_coordinates (fun t => (hX (some none) t).mono (Ito.le_usualAugmentation F P t) le_rfl)
    (fun i t => (hX (some (some i)) t).mono (Ito.le_usualAugmentation F P t) le_rfl) (fun t => ?_)
  apply Measurable.of_comap_le
  rw [Ito.usualAugmentation_apply]
  refine le_iInf fun u => le_iInf fun hu => ?_
  have hm : Measurable[F u] (fun ω => radialClock (X ω) u) := hX none u
  have hcm : Measurable[F u] (fun ω => (radialClock (X ω) u).toNNReal) :=
    continuous_real_toNNReal.measurable.comp hm
  have he : (fun ω => if (X ω).life ≤ (t:ℝ≥0∞) then (X ω).life else ⊤)=
      fun ω => if (radialClock (X ω) u).toNNReal ≤ t then
        ((radialClock (X ω) u).toNNReal:ℝ≥0∞) else ⊤ := by
    funext ω
    have hcu : (radialClock (X ω) u).toNNReal=(min (X ω).life (u:ℝ≥0∞)).toNNReal := by
      simp [radialClock]
    rw [hcu]
    have hfin : min (X ω).life (u:ℝ≥0∞)≠⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have hc : ((min (X ω).life (u:ℝ≥0∞)).toNNReal:ℝ≥0∞)=min (X ω).life (u:ℝ≥0∞) :=
      ENNReal.coe_toNNReal hfin
    by_cases h : (X ω).life ≤ (t:ℝ≥0∞)
    · have hh : (X ω).life ≤ (u:ℝ≥0∞) := h.trans (ENNReal.coe_le_coe.2 hu.le)
      have ht : (min (X ω).life (u:ℝ≥0∞)).toNNReal ≤ t := ENNReal.coe_le_coe.1 (hc.trans_le (by simpa only [min_eq_left hh] using h))
      rw [if_pos h,if_pos ht,hc,min_eq_left hh]
    · have ht : ¬(min (X ω).life (u:ℝ≥0∞)).toNNReal ≤ t := by
        intro hh
        have hm' : min (X ω).life (u:ℝ≥0∞) ≤ (t:ℝ≥0∞) := hc.symm.trans_le (ENNReal.coe_le_coe.2 hh)
        rcases min_le_iff.1 hm' with h'|h'
        · exact h h'
        · exact (not_le_of_gt hu) (ENNReal.coe_le_coe.1 h')
      simp only [h,ht,ite_false]
  rw [he]
  exact (Measurable.ite (measurableSet_le hcm measurable_const)
    (measurable_coe_nnreal_ennreal.comp hcm) measurable_const).comap_le.trans le_sup_left

/-- The radial equation with an initially measurable lifted state
continues to define a genuine fixed-word radial law under almost every
regular conditional probability given that initial information. -/
theorem ae_radialLaw_condExpKernel {Ω : Type} {𝓔 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (h𝓔 : 𝓔 ≤ F 0)
    {q μ : ℝ} {a : CircleWord} {z : Ω → RawState a} (hz : Measurable[𝓔] z)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω,B 0 ω=0)
    {X : Ω → Radial} (hXm : Measurable X) (hXa : Adapted F (fun t ω => (X ω).past t))
    (hXc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hX : ∀ᵐ ω ∂P, (X ω).solves q μ (rawStateWord a (z ω)) (B · ω)) :
    ∀ᵐ ω₀ ∂P, RadialLaw q μ (rawStateWord a (z ω₀)) ((condExpKernel P 𝓔 ω₀).map X) := by
  let Y := radialConditionalData X
  let ζ : Ω → ℝ≥0∞ := fun _ => ⊤
  have hYm (i : Option (Option ℕ)) (t : ℝ≥0) : Measurable[F t] (Y i t) := by
    rcases i with _|_|i
    · exact measurable_radialClock_adapted hXa t
    · exact (radial_adapted_coordinates hXa).1 t
    · exact (radial_adapted_coordinates hXa).2 i t
  have hYc (ω : Ω) (i : Option (Option ℕ)) : Continuous (fun t => Y i t ω) := by
    rcases i with _|_|i
    · exact continuous_radialClock (X ω)
    · exact (hXc ω).1
    · exact (hXc ω).2 i
  have hS : DisintSetting P 𝓔 F B ∅ ζ Y := by
    refine ⟨h𝓔,hB,MeasurableSet.empty,by simp,fun ω _ => hBc ω,fun ω _ => hB₀ ω,fun t => ?_,fun i t => ?_⟩
    · simp [ζ]
    · have he : killAt ζ (Y i) t=Y i t := by
        funext ω
        simp only [killAt,ζ,ENNReal.coe_lt_top,ite_true]
      rw [he]
      exact hYm i t
  let G := dataFilt ∅ ζ B Y
  have hYa (i : Option (Option ℕ)) (t : ℝ≥0) : Measurable[G t] (Y i t) := by
    have h := hS.dataMeas.adaptedBefore_zeroOn (fun ω _ i => (hYc ω i).continuousOn) i
    intro A hA
    have he : {ω | (t:ℝ≥0∞) < ζ ω ∧ zeroOn ∅ (Y i) t ω∈A}=Y i t ⁻¹' A := by
      ext ω
      simp [ζ,zeroOn]
    rw [← he]
    exact h t A hA
  have heB : zeroOn (∅ : Set Ω) B=B := by
    funext t ω
    simp [zeroOn]
  have hBrown : ∀ᵐ ω₀ ∂P, IsFilteredBrownianReal G B (condExpKernel P 𝓔 ω₀) := by
    simpa only [heB] using hS.ae_isFilteredBrownianReal
  filter_upwards [hBrown,ae_ae_condExpKernel_eq (𝓔 := 𝓔) hS.le_mΩ hz,ae_ae_condExpKernel (𝓔 := 𝓔) hS.le_mΩ hX] with ω₀ hB' hz' hX'
  let Q := condExpKernel P 𝓔 ω₀
  letI : IsProbabilityMeasure Q := inferInstance
  let G' := usualAugmentation G Q
  have hB'' : IsFilteredBrownianReal G' B Q := Ito.isFilteredBrownianReal_usualAugmentation hB'
  have hX'': ∀ᵐ ω ∂Q, (X ω).solves q μ (rawStateWord a (z ω₀)) (B · ω) := by
    filter_upwards [hz',hX'] with ω he hs
    simpa only [he] using hs
  exact ⟨⟨Ω,mΩ,Q⟩,G',X,B,⟨inferInstance,hXm,hB'',radial_adapted_of_clock hYa,hX''⟩,hXm.aemeasurable,rfl⟩

end IGBlueprint.Lib.N21_1Pair
