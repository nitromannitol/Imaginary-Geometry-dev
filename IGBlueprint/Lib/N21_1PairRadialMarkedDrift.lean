import IGBlueprint.Lib.N21_1PairMarkedPath
import IGBlueprint.Lib.N21_1PairRadialOneContact
import IGBlueprint.Lib.N21_1PairInitial

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The interior force labels remain ordinary angle coordinates on a
double-contact window. For the two contact groups the redundant regular
coordinates are identically zero. -/
def markedRadialState (a : CircleWord) (i₀ i₁ : a.Idx) (R : Radial) (t : ℝ≥0) : MarkedPairState a.Idx :=
  (2*π-R.gap a i₁ t,(R.gap a i₀ t,(R.W t,fun i =>
    if a.gap i=0 ∨ a.gap i=2*π then 0 else R.V i.val t+a.offset i)))

def markedRadialStart (a : CircleWord) : MarkedPairState a.Idx :=
  (0,(0,(a.w,fun i => if a.gap i=0 ∨ a.gap i=2*π then 0 else a.v i+a.offset i)))

theorem continuous_markedRadialState {a : CircleWord} {i₀ i₁ : a.Idx} {R : Radial}
    (h : R.frozen a) : Continuous (markedRadialState a i₀ i₁ R) := by
  have hg (i : a.Idx) : Continuous (R.gap a i) := ((h.2.1 i.val).add continuous_const).sub h.1
  refine (continuous_const.sub (hg i₁)).prodMk ((hg i₀).prodMk (h.1.prodMk ?_))
  apply continuous_pi
  intro i
  by_cases hi : a.gap i=0 ∨ a.gap i=2*π
  · simp only [hi,if_true]; exact continuous_const
  · simp only [hi,if_false]; exact (h.2.1 i.val).add continuous_const

theorem markedRadialState_zero {a : CircleWord} {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    {q μ : ℝ} {R : Radial} {B : Angle} (hs : R.solves q μ a B) (hB0 : B 0=0) :
    markedRadialState a i₀ i₁ R 0=markedRadialStart a := by
  obtain ⟨hW,hV⟩ := radial_initial_state hs hB0
  simp only [markedRadialState,markedRadialStart,radial_gap_zero hs hB0,hi₀,hi₁,sub_self,hW,hV]

/-- The regular drift from every additional label can be extended globally
by the same bounded Lipschitz cotangent cutoff. The active endpoint forces
occur only in the singular two-gap terms. -/
theorem exists_markedRadialDrifts (a : CircleWord) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ dr : MarkedPairDrifts a.Idx,
      (∀ v, dr.driver v=-(∑ i : a.Idx, (a.ρ i/2)*dr.marks v i)) ∧
      (∀ v i, (a.gap i=0 ∨ a.gap i=2*π) → dr.marks v i=0) ∧
      ∀ v i, ¬(a.gap i=0 ∨ a.gap i=2*π) →
        v.2.2.2 i-v.2.2.1 ∈ Icc ε (2*π-ε) → dr.marks v i=Real.cot ((v.2.2.2 i-v.2.2.1)/2) := by
  classical
  let c := GapPath.gDrift 1 0 ε
  obtain ⟨⟨L,hL⟩,M,hM⟩ := GapPath.admissible_gDrift (a := 1) (m := 0) zero_le_one hε hεπ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let g (v : MarkedPairState a.Idx) (i : a.Idx) := if a.gap i=0 ∨ a.gap i=2*π then 0 else c (v.2.2.2 i-v.2.2.1)
  let f (v : MarkedPairState a.Idx) := -(∑ i, (a.ρ i/2)*g v i)
  let S : ℝ≥0 := ∑ i : a.Idx, |a.ρ i/2|.toNNReal
  have hS : (S:ℝ) = ∑ i : a.Idx, |a.ρ i/2| := by
    simp only [S,NNReal.coe_sum,Real.coe_toNNReal _ (abs_nonneg _)]
  have hgi (v v' : MarkedPairState a.Idx) (i : a.Idx) : |g v i-g v' i| ≤ (2*(L:ℝ))*‖v-v'‖ := by
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π
    · simp [g,hi,mul_nonneg]
    · have hd := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v-v'‖)).2).2)
      have hW : |v.2.2.1-v'.2.2.1| ≤ ‖v-v'‖ := hd.1
      have hV : |v.2.2.2 i-v'.2.2.2 i| ≤ ‖v-v'‖ := by
        have h : |v.2.2.2 i-v'.2.2.2 i| ≤ ‖v.2.2.2-v'.2.2.2‖ := by
          simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v.2.2.2-v'.2.2.2) i
        exact h.trans hd.2
      have hgap : |(v.2.2.2 i-v.2.2.1)-(v'.2.2.2 i-v'.2.2.1)| ≤ 2*‖v-v'‖ := by
        rw [show (v.2.2.2 i-v.2.2.1)-(v'.2.2.2 i-v'.2.2.1) =
          (v.2.2.2 i-v'.2.2.2 i)-(v.2.2.1-v'.2.2.1) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hh := hL.dist_le_mul (v.2.2.2 i-v.2.2.1) (v'.2.2.2 i-v'.2.2.1)
      simp only [Real.dist_eq] at hh
      simp only [g,hi,if_false]
      have hmul : (L:ℝ)*(2*‖v-v'‖)=(2*(L:ℝ))*‖v-v'‖ := by ring
      exact hh.trans ((mul_le_mul_of_nonneg_left hgap L.2).trans_eq hmul)
  have hgb (v : MarkedPairState a.Idx) (i : a.Idx) : |g v i| ≤ M := by
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π
    · simp [g,hi,hM0]
    · exact (by simpa only [g,hi,if_false,c] using hM (v.2.2.2 i-v.2.2.1))
  refine ⟨⟨f,g,2*L*S,2*L,M.toNNReal*S,M.toNNReal,?_,?_,?_,?_⟩,fun _ => rfl,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro v v'
    simp only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_mul,NNReal.coe_ofNat]
    unfold f
    rw [neg_sub_neg,abs_sub_comm,← Finset.sum_sub_distrib,hS]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : a.Idx, |a.ρ i/2| *((2*(L:ℝ))*‖v-v'‖) :=
        Finset.sum_le_sum fun i _ => by rw [← mul_sub,abs_mul]; exact mul_le_mul_of_nonneg_left (hgi v v' i) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  · apply LipschitzWith.of_dist_le_mul
    intro v v'
    simp only [dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using hgi v v' i
  · intro v
    simp only [f,abs_neg,NNReal.coe_mul,Real.coe_toNNReal _ hM0,hS]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgb v i) (abs_nonneg (a.ρ i/2))).trans_eq (by rw [← Finset.sum_mul]; ring)
  · intro v
    rw [Real.coe_toNNReal _ hM0]
    apply (pi_norm_le_iff_of_nonneg hM0).2
    intro i
    simpa only [Real.norm_eq_abs] using hgb v i
  · intro v i hi
    simp only [g,hi,if_true]
  · intro v i hi hgap
    simp only [g,hi,if_false,c,GapPath.gDrift,one_mul,sub_zero,GapPath.clampE_of_mem hgap]

end IGBlueprint.Lib.N21_1Pair
