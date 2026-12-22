import IGBlueprint.Lib.N8_1_Types

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! Exact dilation of words, stages and stage laws (8.1, card 01). -/

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

theorem wdil_atSide (d : ℝ) (w : Word) (s : Side) :
    (N61_1.wdil d w).atSide s = (w.atSide s).map fun m => (d * m.1, m.2) := by
  cases s <;> rfl

theorem wdil_cum {d : ℝ} (hd : 0 < d) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil d w).cum s (d * r) = w.cum s r := by
  unfold Word.cum
  let l := w.atSide s
  have hlen : ((N61_1.wdil d w).atSide s).length = l.length := N61_1.length_atSide d w s
  refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (fun _ => by simp) fun i _ => ?_
  have hget : ((N61_1.wdil d w).atSide s).get i = (d * (l.get (Fin.cast hlen i)).1, (l.get (Fin.cast hlen i)).2) := by
    simp only [wdil_atSide, List.get_eq_getElem, List.getElem_map]; rfl
  simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hget, abs_mul,
    abs_of_pos hd, mul_le_mul_iff_right₀ hd]
  rfl

theorem wdil_ready {d : ℝ} (hd : 0 < d) {w : Word} (hw : w.ready) :
    (N61_1.wdil d w).ready := by
  refine ⟨N61_1.ordered_wdil hd hw.1, ?_⟩
  intro hthr
  apply hw.2
  simp only [InteractingSLE.ForceWord.ThresholdCondition, Finset.sum_filter] at hthr ⊢
  rcases hthr with hL | hR
  · left
    have hEq : (∑ i : Fin (N61_1.wdil d w).left.length,
          if (N61_1.wdil d w).xL i = 0 then (N61_1.wdil d w).ρL i else 0) =
        ∑ i : Fin w.left.length, if w.xL i = 0 then w.ρL i else 0 := by
      refine Finset.sum_equiv (Fin.castOrderIso (N61_1.length_left d w).symm).toEquiv
        (fun _ => by simp) fun i _ => ?_
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        N61_1.xL_wdil, N61_1.ρL_wdil, mul_eq_zero, hd.ne', false_or]
    exact hEq ▸ hL
  · right
    have hEq : (∑ i : Fin (N61_1.wdil d w).right.length,
          if (N61_1.wdil d w).xR i = 0 then (N61_1.wdil d w).ρR i else 0) =
        ∑ i : Fin w.right.length, if w.xR i = 0 then w.ρR i else 0 := by
      refine Finset.sum_equiv (Fin.castOrderIso (N61_1.length_right d w).symm).toEquiv
        (fun _ => by simp) fun i _ => ?_
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        N61_1.xR_wdil, N61_1.ρR_wdil, mul_eq_zero, hd.ne', false_or]
    exact hEq ▸ hR

theorem wdil_limited (d : ℝ) {w : Word} {n : ℕ} {B : ℝ} (hw : w.limited n B) :
    (N61_1.wdil d w).limited n B := by
  refine ⟨by simpa [N61_1.wdil] using hw.1, fun s m hm => ?_⟩
  rw [wdil_atSide, List.mem_map] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := hm
  exact hw.2 s m₀ hm₀

/-- Exact pushforward of `stageLaw k w` under `N61_1.sdil c` (`c > 0`):
equals `stageLaw k (N61_1.wdil (√c)⁻¹ w)` by uniqueness of `IsStageLaw` (`n2_3.1`)! -/
theorem map_sdil_stageLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {c : ℝ≥0} (hc : c ≠ 0) :
    (stageLaw k w).map (N61_1.sdil c) = stageLaw k (N61_1.wdil (√(c : ℝ))⁻¹ w) := by
  have hpos : 0 < (√(c : ℝ))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)))
  have hS := N2_6.isStageLaw_stageLaw hk hw
  have hS' := N61_1.isStageLaw_sdil hc hS
  have hS_t := N2_6.isStageLaw_stageLaw hk (N61_1.ordered_wdil hpos hw)
  exact (n2_3.1 k hk _ (N61_1.ordered_wdil hpos hw)).2.unique hS' hS_t

/-- Convenience specialization `c = (d⁻¹)^2` (`(√c)⁻¹ = d`): scales `stageLaw k w` by `d > 0`. -/
theorem inv_sqrt_inv_sq {d : ℝ≥0} (hd : 0 < d) :
    (√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ = (d : ℝ) := by
  push_cast
  rw [Real.sqrt_sq (inv_nonneg.2 d.coe_nonneg), inv_inv]

theorem map_sdil_inv_sq_stageLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {d : ℝ≥0} (hd : 0 < d) :
    (stageLaw k w).map (N61_1.sdil (d⁻¹ ^ 2)) = stageLaw k (N61_1.wdil (d : ℝ) w) := by
  have hc : d⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd.ne')
  have h := map_sdil_stageLaw hk hw hc
  rwa [inv_sqrt_inv_sq hd] at h

/-- Explicit-scale version of `align_of_same_path_sdil` preserving the exact scale `d > 0`. -/
theorem align_of_same_path_sdil_explicit {a b₀ : Stage}
    (ha : a.generated) (hb : b₀.generated)
    (hsa : N2_8.SimpleStage a) (hsb : N2_8.SimpleStage b₀)
    (hWa : Continuous a.W) (hWb : Continuous b₀.W)
    (hWa0 : a.W 0 = 0) (hWb0 : b₀.W 0 = 0)
    (hpath : a.path = b₀.path)
    {d : ℝ≥0} (hd : 0 < d) :
    (N61_1.sdil (d⁻¹ ^ 2) b₀).life = (d : ℝ≥0∞) ^ 2 * a.life ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      (N61_1.sdil (d⁻¹ ^ 2) b₀).η (d ^ 2 * t) = (d : ℂ) * a.η t ∧
      (N61_1.sdil (d⁻¹ ^ 2) b₀).W (d ^ 2 * t) = d * a.W t := by
  obtain ⟨hl, hηlt⟩ :=
    N4_5CapacityRead.life_eta_eq_of_path_eq ha hb hsa.1 hsb.1 hWa hWb hWa0 hWb0 hpath
  have hWlt := N4_5CapacityRead.driver_eq_before_end ha hb hWa hWb hWa0 hWb0 hl hηlt
  have hηa : Continuous a.η := N2_5.continuous_eta_of_generated ha
  have hηb : Continuous b₀.η := N2_5.continuous_eta_of_generated hb
  have hηle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.η t = b₀.η t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hηlt hlt
    · by_cases ht0 : t = 0
      · subst ht0; rw [ha.1.1, hb.1.1]
      · have hcl : t ∈ closure (Iio t) := by
          rw [closure_Iio' (a := t) ⟨0, pos_iff_ne_zero.2 ht0⟩]; exact Set.mem_Iic.2 le_rfl
        exact (isClosed_eq hηa hηb).closure_subset_iff.2
          (fun s hs => hηlt ((ENNReal.coe_lt_coe.2 hs).trans_eq heq)) hcl
  have hWle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.W t = b₀.W t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hWlt hlt
    · by_cases ht0 : t = 0
      · subst ht0; rw [hWa0, hWb0]
      · have hcl : t ∈ closure (Iio t) := by
          rw [closure_Iio' (a := t) ⟨0, pos_iff_ne_zero.2 ht0⟩]; exact Set.mem_Iic.2 le_rfl
        exact (isClosed_eq hWa hWb).closure_subset_iff.2
          (fun s hs => hWlt ((ENNReal.coe_lt_coe.2 hs).trans_eq heq)) hcl
  have hsqrt := inv_sqrt_inv_sq hd
  refine ⟨?_, fun t ht => ?_⟩
  · show b₀.life / ((d⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) = (d : ℝ≥0∞) ^ 2 * a.life
    rw [← hl, ENNReal.coe_pow, ENNReal.coe_inv hd.ne', ← ENNReal.inv_pow, div_eq_mul_inv, inv_inv, mul_comm]
  · have hmul : d⁻¹ ^ 2 * (d ^ 2 * t) = t := by
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul]
    refine ⟨?_, ?_⟩
    · show (((√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ : ℝ) : ℂ) * b₀.η (d⁻¹ ^ 2 * (d ^ 2 * t)) = (d : ℂ) * a.η t
      rw [hsqrt, hmul, ← hηle t ht]
    · show (√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ * b₀.W (d⁻¹ ^ 2 * (d ^ 2 * t)) = (d : ℝ) * a.W t
      rw [hsqrt, hmul, ← hWle t ht]

/-- If two generated simple stages `a, b₀` share the same directed curve `a.path = b₀.path`,
then `a` and `N61_1.sdil (d⁻¹ ^ 2) b₀` satisfy `Align |(d : ℝ) - 1|`! -/
theorem align_of_same_path_sdil {a b₀ : Stage}
    (ha : a.generated) (hb : b₀.generated)
    (hsa : N2_8.SimpleStage a) (hsb : N2_8.SimpleStage b₀)
    (hWa : Continuous a.W) (hWb : Continuous b₀.W)
    (hWa0 : a.W 0 = 0) (hWb0 : b₀.W 0 = 0)
    (hpath : a.path = b₀.path)
    {d : ℝ≥0} (hd : 0 < d) {ε : ℝ} (hε : |(d : ℝ) - 1| ≤ ε) :
    Align ε a (N61_1.sdil (d⁻¹ ^ 2) b₀) :=
  let ⟨hl, hηW⟩ := align_of_same_path_sdil_explicit ha hb hsa hsb hWa hWb hWa0 hWb0 hpath hd
  ⟨d, hd, hε, hl, hηW⟩

end IGBlueprint.Lib.N8_1StageAlign
