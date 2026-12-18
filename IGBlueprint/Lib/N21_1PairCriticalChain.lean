import IGBlueprint.Lib.N21_1PairReciprocalLimit
import IGBlueprint.Lib.N21_1PairRadialReflect
import InteractingSLE.Spec.Supplement.GW2SdfScale

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

theorem truncated_reciprocal_prefix_le {a : CircleWord} {X Y : Radial} {i : a.Idx}
    (hX : X.frozen a) (hY : Y.frozen a) {s t : ℝ≥0} (hst : s ≤ t)
    (he : ∀ u ≤ s,X.W u=Y.W u ∧ ∀ n,X.V n u=Y.V n u)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    (∫ r in (0:ℝ)..s,xlogxReg'' ε (X.gap a i r.toNNReal)) ≤ ∫ r in (0:ℝ)..t,xlogxReg'' δ (Y.gap a i r.toNNReal) := by
  have hXc : Continuous (X.gap a i) := ((hX.2.1 _).add continuous_const).sub hX.1
  have hYc : Continuous (Y.gap a i) := ((hY.2.1 _).add continuous_const).sub hY.1
  have hI₁ := ((continuous_xlogxReg'' hε).comp (hXc.comp continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 s
  have hI₂ := ((continuous_xlogxReg'' hδ).comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 s
  have hI₃ := ((continuous_xlogxReg'' hδ).comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 t
  refine (intervalIntegral.integral_mono_on s.2 hI₁ hI₂ ?_).trans
    (intervalIntegral.integral_mono_interval le_rfl s.2 (NNReal.coe_le_coe.2 hst)
      (ae_of_all _ fun r => (xlogxReg''_pos hδ (Y.gap a i r.toNNReal)).le) hI₃)
  intro r hr
  have hrt := Real.toNNReal_le_iff_le_coe.2 hr.2
  have hg : X.gap a i r.toNNReal=Y.gap a i r.toNNReal := by
    unfold Radial.gap
    rw [(he _ hrt).1,(he _ hrt).2]
  change xlogxReg'' ε (X.gap a i r.toNNReal)≤xlogxReg'' δ (Y.gap a i r.toNNReal)
  rw [hg]
  unfold xlogxReg''
  apply (inv_le_inv₀ (hε.trans_le (le_max_right _ _)) (hδ.trans_le (le_max_right _ _))).2
  exact max_le_max le_rfl hδε

namespace BoundedRadialSegment

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}
  {z : Ω → RawState a} {H : ℝ≥0}

local notation "Seg" => BoundedRadialSegment P F q μ a B z H

theorem ae_chain_coherent {f : ℕ → Seg} (hf : Monotone f) :
    ∀ᵐ ω ∂P, ∀ n m : ℕ,n ≤ m → (f n).τ ω ≤ (f m).τ ω ∧
      ∀ t ≤ (f n).τ ω, ((f n).X ω).W t=((f m).X ω).W t ∧
        ∀ i,((f n).X ω).V i t=((f m).X ω).V i t := by
  apply ae_all_iff.2
  intro n
  apply ae_all_iff.2
  intro m
  by_cases h : n ≤ m
  · exact (hf h).mono fun _ hh _ => hh
  · exact ae_of_all _ fun _ h' => (h h').elim

/-- Every coherent chain of bounded critical radial segments has
almost surely a uniform bound on the integrated reciprocal of its
outermost lower gap. -/
theorem critical_chain_outer_bound (hq : 0 < q) (hρ : a.total= -2)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω, B 0 ω=0)
    (f : ℕ → Seg) (hf : Monotone f) {j : a.Idx} (hj : ∀ i : a.Idx,i ≤ j) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ n,
      (∫ r in (0:ℝ)..(f n).τ ω, (((f n).X ω).gap a j r.toNNReal)⁻¹) ≤ K := by
  let Y (n : ℕ) (ω : Ω) := ∫ r in (0:ℝ)..(f n).τ ω,
    xlogxReg'' (reciprocalCutoff n) (((f n).X ω).gap a j r.toNNReal)
  have hYE (n : ℕ) := critical_outer_reciprocal_expectation hq hρ hj hB hBc hB₀
    (f n).adapted_X (f n).frozen_X (f n).stop (f n).cap ((f n).through.mono fun _ h => h.2)
    (reciprocalCutoff_pos n) (reciprocalCutoff_le_one n)
  have hYnon (n : ℕ) : 0 ≤ᵐ[P] Y n := ae_of_all _ fun ω =>
    intervalIntegral.integral_nonneg ((f n).τ ω).2 (fun r _ => (xlogxReg''_pos (reciprocalCutoff_pos n) _).le)
  have hcoh := ae_chain_coherent hf
  have hYm : ∀ᵐ ω ∂P, Monotone (fun n => Y n ω) := hcoh.mono fun ω hw n m hnm =>
    truncated_reciprocal_prefix_le ((f n).frozen_X ω) ((f m).frozen_X ω) (hw n m hnm).1
      (hw n m hnm).2 (reciprocalCutoff_pos n) (reciprocalCutoff_pos m) (reciprocalCutoff_antitone hnm)
  have hBound := ae_bounded_of_monotone_expectation (fun n => (hYE n).1) hYnon hYm (fun n => (hYE n).2)
  filter_upwards [hBound,hcoh,ae_all_iff.2 (fun n => (f n).through)] with ω hK hw hthrough
  obtain ⟨K,hK⟩ := hK
  refine ⟨K,fun n => ?_⟩
  have hXc : Continuous (((f n).X ω).gap a j) :=
    ((((f n).frozen_X ω).2.1 _).add continuous_const).sub ((f n).frozen_X ω).1
  apply reciprocal_integral_le_of_truncated hXc (((hthrough n).2 ((f n).τ ω) le_rfl).2.2.1 j).1
  intro k
  let m := max n k
  exact (truncated_reciprocal_prefix_le ((f n).frozen_X ω) ((f m).frozen_X ω)
    (hw n m (le_max_left _ _)).1 (hw n m (le_max_left _ _)).2
    (reciprocalCutoff_pos k) (reciprocalCutoff_pos m) (reciprocalCutoff_antitone (le_max_right _ _))).trans (hK m)

end BoundedRadialSegment

end IGBlueprint.Lib.N21_1Pair
