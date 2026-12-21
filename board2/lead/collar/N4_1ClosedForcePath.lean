import IGBlueprint.Lib.N4_1ClosedPrimitive
import InteractingSLE.Spec.Sec2.AddMarksPath

/-! The original stopped SLE force paths have their ordinary integral
and absolute-continuity equations on the closed time interval, including
when the right endpoint is the continuation threshold. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE Sec2
namespace IGBlueprint.Lib.N4_1

structure ClosedForce (W V : ℝ → ℝ) (T : ℝ) : Prop where
  integral : IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 T
  eq : ∀ t ∈ Icc 0 T, V t = V 0+∫ u in (0:ℝ)..t, 2/(V u-W u)
  ac : AbsolutelyContinuousOnInterval V 0 T
  ode : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → W t ≠ V t ∧ HasDerivAt V (2/(V t-W t)) t

theorem closed_force {W V : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hV : ContinuousOn V (Icc 0 T))
    (hi : ∀ t ∈ Ico 0 T, IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 t)
    (he : ∀ t ∈ Ico 0 T, V t = V 0+∫ u in (0:ℝ)..t, 2/(V u-W u))
    (hs : (∀ t ∈ Ico 0 T, V t ≤ W t) ∨ (∀ t ∈ Ico 0 T, W t ≤ V t))
    (hn : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → W t ≠ V t) : ClosedForce W V T := by
  have hs' : (∀ t ∈ Ico 0 T, 0 ≤ 2/(V t-W t)) ∨ (∀ t ∈ Ico 0 T, 2/(V t-W t) ≤ 0) := by
    rcases hs with h|h
    · exact Or.inr fun t ht => div_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 (h t ht))
    · exact Or.inl fun t ht => div_nonneg (by norm_num) (sub_nonneg.2 (h t ht))
  obtain ⟨hint,heq,hac⟩ := close_signed_primitive hT hV hi he hs'
  refine ⟨hint,heq,hac,?_⟩
  filter_upwards [hint.ae_hasDerivAt_integral,hn] with t ht hnt hti
  have hmem : t ∈ uIcc (0:ℝ) T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hti
  have hh := (ht hmem 0 left_mem_uIcc).const_add (V 0)
  refine ⟨hnt hti,hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
  exact heq u (Ioo_subset_Icc_self hu)

variable {nL nR : ℕ} {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {w b : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {T : ℝ≥0}

set_option maxHeartbeats 500000 in
theorem closed_forces_of_local_path (hT : 0<T) (hp : IsSLEPathUpTo q xL xR ρL ρR w vL vR b T)
    (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j)) :
    (∀ i, ClosedForce (w ∘ Real.toNNReal) (vL i ∘ Real.toNNReal) T) ∧
    (∀ j, ClosedForce (w ∘ Real.toNNReal) (vR j ∘ Real.toNNReal) T) := by
  have hlt (t : ℝ) (ht : t ∈ Ico 0 (T : ℝ)) : (t.toNNReal : ℝ≥0∞)<T :=
    ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe ht.1).2 ht.2)
  have hn {v : ℝ≥0 → ℝ}
      (h : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞)<T ∧ w s.toNNReal=v s.toNNReal}=0) :
      ∀ᵐ t : ℝ, t ∈ Ioo 0 (T : ℝ) → w t.toNNReal ≠ v t.toNNReal := by
    have hh : ∀ᵐ t : ℝ, ¬ (0 ≤ t ∧ (t.toNNReal : ℝ≥0∞)<T ∧ w t.toNNReal=v t.toNNReal) :=
      ae_iff.2 (by simpa only [not_not] using h)
    filter_upwards [hh] with t ht ht' he
    exact ht ⟨ht'.1.le,hlt t ⟨ht'.1.le,ht'.2⟩,he⟩
  have hInt {v : ℝ≥0 → ℝ} (t : ℝ) (ht : t ∈ Ico 0 (T : ℝ))
      (hi : IntervalIntegrable (fun s : ℝ => (w s.toNNReal-v s.toNNReal)⁻¹) volume 0 t.toNNReal) :
      IntervalIntegrable (fun s : ℝ => 2/(v s.toNNReal-w s.toNNReal)) volume 0 t := by
    have h := hi.const_mul (-2)
    rw [Real.coe_toNNReal _ ht.1] at h
    apply h.congr
    intro s _
    change -2 * (w s.toNNReal-v s.toNNReal)⁻¹ = 2/(v s.toNNReal-w s.toNNReal)
    rw [← neg_sub (w s.toNNReal) (v s.toNNReal),div_neg,div_eq_mul_inv]
    ring
  constructor
  · intro i
    apply closed_force (NNReal.coe_pos.2 hT) ((hLc i).comp continuous_real_toNNReal).continuousOn
    · intro t ht
      exact hInt t ht (hp.integrable_gapL (hlt t ht) i)
    · intro t ht
      have h := hp.vL_eq (hlt t ht) i
      simpa only [Function.comp_apply,Real.toNNReal_zero,hp.vL_zero i,Real.coe_toNNReal _ ht.1] using h
    · exact Or.inl fun t ht => hp.vL_le_w (hlt t ht) i
    · exact hn (hp.volume_collisionL i)
  · intro j
    apply closed_force (NNReal.coe_pos.2 hT) ((hRc j).comp continuous_real_toNNReal).continuousOn
    · intro t ht
      exact hInt t ht (hp.integrable_gapR (hlt t ht) j)
    · intro t ht
      have h := hp.vR_eq (hlt t ht) j
      simpa only [Function.comp_apply,Real.toNNReal_zero,hp.vR_zero j,Real.coe_toNNReal _ ht.1] using h
    · exact Or.inr fun t ht => hp.w_le_vR (hlt t ht) j
    · exact hn (hp.volume_collisionR j)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_forces_of_local_path
