import IGBlueprint.S42FirstData
import IGBlueprint.Lib.N14_1OpeningMatch

/-! Every ordinary plan, also with the two extreme through tests added, is permitted on the
wall data of a legal word. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

def Fits422 (K : ℝ) (v : Word) (b : Steps) :=
  v.legal ∧ b.valid ∧ ∀ y ∉ b.changes, y ∉ (v.outerSteps K).changes →
    b.value y = (v.outerSteps K).value y

def test422 (θ : ℝ) : BoundaryTurn :=
  ⟨θ,.left,fun _ _ => ⊤,fun _ _ => ⊤⟩

def both422 (u : BoundaryPlan) : BoundaryPlan :=
  u ++ [test422 (-(π/2)), test422 (π/2)]

theorem outer_reading (K : ℝ) (hK : 4 < K) (v : Word) (hv : v.legal) (θ : ℝ)
    (hθ : θ ∈ Icc (-(π/2)) (π/2)) (s : Side) (y : ℝ) (hy : y ∈ s.ray)
    (hm : -y⁻¹ ∉ v.marks) :
    avoid (dual K) - 2 < (v.outerSteps K).reading (dual K) θ s y := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 2 < t ∧ K = t^2 := by
    refine ⟨√K, ?_, (Real.sq_sqrt (by linarith)).symm⟩
    have : √4 < √K := Real.sqrt_lt_sqrt (by norm_num) hK
    rwa [show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have ht0 : 0 < t := by linarith
  have ht4 : 4 < t^2 := by nlinarith
  have hsq : √(dual (t^2)) = 4/t := by
    rw [dual, Real.sqrt_div (by norm_num), Real.sqrt_sq ht0.le,
      show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlamk : lam (dual (t^2)) = π*t/4 := by
    show π / √(dual (t^2)) = _
    rw [hsq]
    field_simp
  have hlamK : lam (t^2) = π/t := by
    show π / √(t^2) = _
    rw [Real.sqrt_sq ht0.le]
  have hchi : chi (dual (t^2)) = t/2 - 2/t := by
    show 2/√(dual (t^2)) - √(dual (t^2))/2 = _
    rw [hsq]
    field_simp
    ring
  have hfac : 0 < 2 - 8/t^2 := by
    have : 8/t^2 < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hπ := Real.pi_pos
  have key : ∀ c τ : ℝ, -2 < c → -(1/2) ≤ τ →
      0 < 4*(1+c)/t^2 + 1 + τ*(2-8/t^2) := by
    intro c τ hc hτ
    have h1 : -(1/2)*(2-8/t^2) ≤ τ*(2-8/t^2) := mul_le_mul_of_nonneg_right hτ hfac.le
    have h2 : 0 < 4*(2+c)/t^2 := div_pos (by linarith) (by positivity)
    have h3 : 4*(1+c)/t^2 + 1 + (-(1/2)*(2-8/t^2)) = 4*(2+c)/t^2 := by
      field_simp
      ring
    linarith
  have hθ1 : -(1/2) ≤ θ/π := by
    rw [le_div_iff₀ hπ]
    linarith [hθ.1]
  have hθ2 : -(1/2) ≤ -θ/π := by
    rw [le_div_iff₀ hπ]
    linarith [hθ.2]
  have hh := N14_1.heights_of_unmarked_cum hv.1 (t^2) hm
  have hval : (v.outerSteps (t^2)).value y = -(v.heights (t^2) (-y⁻¹)) +
      (if y < 0 then -(-π*chi (dual (t^2))) else -π*chi (dual (t^2))) := rfl
  show avoid (dual (t^2)) - 2 <
    -1 + s.sign*((v.outerSteps (t^2)).value y + θ*chi (dual (t^2)))/lam (dual (t^2))
  have hav : avoid (dual (t^2)) = 8/t^2 - 2 := by
    unfold avoid dual
    ring
  rw [hav, hval, hh, hlamk, hchi, hlamK]
  cases s with
  | left =>
    have hy0 : y < 0 := by
      have : 0 < (-1:ℝ)*y := hy
      linarith
    have hpos : ¬ -y⁻¹ < 0 := by
      have : y⁻¹ < 0 := inv_lt_zero.2 hy0
      linarith
    rw [if_neg hpos, if_pos hy0]
    have hc := hv.2 .right |(-y⁻¹)| (abs_nonneg _)
    have e : -1 + Side.left.sign*(-(π/t*(1+v.cum .right |(-y⁻¹)|)) +
          -(-π*(t/2-2/t)) + θ*(t/2-2/t))/(π*t/4)
        = 8/t^2 - 2 - 2 +
          (4*(1+v.cum .right |(-y⁻¹)|)/t^2 + 1 + (-θ/π)*(2-8/t^2)) := by
      show -1 + (-1:ℝ)*_/(π*t/4) = _
      field_simp
      ring
    rw [e]
    linarith [key _ _ hc hθ2]
  | right =>
    have hy0 : 0 < y := by
      have : 0 < (1:ℝ)*y := hy
      linarith
    have hneg : -y⁻¹ < 0 := by
      have : 0 < y⁻¹ := inv_pos.2 hy0
      linarith
    rw [if_pos hneg, if_neg (not_lt.2 hy0.le)]
    have hc := hv.2 .left |(-y⁻¹)| (abs_nonneg _)
    have e : -1 + Side.right.sign*(-(-(π/t)*(1+v.cum .left |(-y⁻¹)|)) +
          -π*(t/2-2/t) + θ*(t/2-2/t))/(π*t/4)
        = 8/t^2 - 2 - 2 +
          (4*(1+v.cum .left |(-y⁻¹)|)/t^2 + 1 + (θ/π)*(2-8/t^2)) := by
      show -1 + (1:ℝ)*_/(π*t/4) = _
      field_simp
      ring
    rw [e]
    linarith [key _ _ hc hθ1]

theorem fits_reading (K : ℝ) (v : Word) (b : Steps) (hK : 4 < K) (hm : Fits422 K v b)
    (θ : ℝ) (hθ : θ ∈ Icc (-(π/2)) (π/2)) (s : Side) (x : ℝ) (hx : x ∈ s.ray)
    (hxb : x ∉ b.changes) : avoid (dual K) - 2 < b.reading (dual K) θ s x := by
  have hray : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hU : {z | b.value z = b.value x} ∩ s.ray ∈ 𝓝 x :=
    inter_mem (hm.2.1 x hxb) (hray.mem_nhds hx)
  have hmarks : v.marks.Finite := by
    unfold Word.marks InteractingSLE.forceJumpSet
    exact ((finite_range _).union (finite_range _)).insert _
  have hfin : ((b.changes : Set ℝ) ∪ ((v.outerSteps K).changes : Set ℝ) ∪
      (fun y : ℝ => -y⁻¹) ⁻¹' v.marks).Finite :=
    (b.changes.finite_toSet.union (v.outerSteps K).changes.finite_toSet).union
      (hmarks.preimage (neg_injective.comp inv_injective).injOn)
  obtain ⟨z, hz, hzn⟩ := ((infinite_of_mem_nhds x hU).diff hfin).nonempty
  simp only [mem_union, not_or, Finset.mem_coe] at hzn
  have hval : b.value x = (v.outerSteps K).value z := by
    rw [← hz.1]
    exact hm.2.2 z hzn.1.1 hzn.1.2
  have e : b.reading (dual K) θ s x = (v.outerSteps K).reading (dual K) θ s z := by
    unfold Steps.reading
    rw [hval]
  rw [e]
  exact outer_reading K hK v hm.1 θ hθ s z hz.2 hzn.2

theorem permits422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan)
    (hK : 4 < K) (hm : Fits422 K v b) (hu : u.strict) :
    flowing (dual K) ∧ b.permits (dual K) u ∧
    (both422 u).valid ∧ b.permits (dual K) (both422 u) := by
  have hπ := Real.pi_pos
  have hin : ∀ i ∈ u, i.θ ∈ Icc (-(π/2)) (π/2) := fun i hi =>
    Ioo_subset_Icc_self (hu.2 i hi)
  have hboth : ∀ i ∈ both422 u, i.θ ∈ Icc (-(π/2)) (π/2) ∧ BoundaryTurn.valid i := by
    intro i hi
    have htest : ∀ θ : ℝ, BoundaryTurn.valid (test422 θ) := fun θ =>
      ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩
    simp only [both422, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | rfl | rfl
    · exact ⟨hin i hi, hu.1.2.1 i hi⟩
    · exact ⟨⟨le_rfl, by show -(π/2) ≤ π/2; linarith⟩, htest _⟩
    · exact ⟨⟨by show -(π/2) ≤ π/2; linarith, le_rfl⟩, htest _⟩
  have hp : ∀ w : BoundaryPlan, (∀ i ∈ w, i.θ ∈ Icc (-(π/2)) (π/2)) →
      b.permits (dual K) w := fun w hw i hi s x hx hxb =>
    fits_reading K v b hK hm i.θ (hw i hi) s x hx hxb
  have hK0 : 0 < K := by linarith
  refine ⟨⟨div_pos (by norm_num) hK0, ?_⟩, hp u hin, ⟨?_, fun i hi => (hboth i hi).2,
    fun i hi j hj => ?_⟩, hp _ fun i hi => (hboth i hi).1⟩
  · show 16/K < 4
    rw [div_lt_iff₀ hK0]
    linarith
  · simp [both422]
  · have h1 := (hboth i hi).1
    have h2 := (hboth j hj).1
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end IGBlueprint.Lib.N42_2
