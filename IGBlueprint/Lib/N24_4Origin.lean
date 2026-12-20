import IGBlueprint.Lib.N24_4Annulus

/-! A disk version follows by removing smaller and smaller central disks.
The omitted point has zero planar area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P Real

theorem center_sq {b : ℝ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ)
    (hz : ∀ r ∈ Ioc 0 b, ∃ z, ‖z‖ = r ∧ f z = 0) :
    (∫ z in Metric.closedBall (0 : ℂ) b, f z ^ 2) ≤
      4 * π ^ 2 * b ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2) := by
  let a (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  let S (n : ℕ) := ann 0 (a n) b
  have ha (n) : 0 < a n := by unfold a; positivity
  have hm : Monotone S := by
    intro n m h z hz
    have he : a m ≤ a n := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1)
    exact ⟨he.trans hz.1,hz.2⟩
  have hS : (⋃ n, S n) =ᵐ[volume] Metric.closedBall (0 : ℂ) b := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z h
    apply propext
    rw [mem_iUnion,Metric.mem_closedBall,dist_eq_norm]
    constructor
    · rintro ⟨n,hn⟩
      exact hn.2
    · intro hb
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr h))
      exact ⟨n,hn.le,hb⟩
  have hi := (compact_mem hf.1.continuous hf.2.1).integrable_sq
  have ht := tendsto_setIntegral_of_monotone (fun n => (isClosed_ann 0 (a n) b).measurableSet)
    hm hi.integrableOn
  rw [← setIntegral_congr_set hS]
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  exact annulus_sq (ha n) hf fun r h => hz r ⟨(ha n).trans_le h.1,h.2⟩

end IGBlueprint.Lib.N24_4
