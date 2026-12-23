import IGBlueprint.Lib.GFFField

/-!
# Node 16.1: the words of step data and the four weights

* `flowWord_two`, `flowWord_three`: the flow-line word at `0` of data with two values (jump at `0`), and
  of data with three values (jumps at `0` and at one positive point);
* the values of the returned data of the adjacent word (`returnData_adj`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open InteractingSLE InteractingSLE.Sec7.StripSysField PiecewiseConstantBoundaryData
open QuantumZipper (chiC)

theorem leftLim_of_eq {g : ℝ → ℝ} {y u A : ℝ} (hu : u < y) (h : ∀ x ∈ Ioo u y, g x = A) :
    leftLim g y = A := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hu] with x hx using (h x hx).symm

theorem rightLim_of_eq {g : ℝ → ℝ} {y v A : ℝ} (hv : y < v) (h : ∀ x ∈ Ioo y v, g x = A) :
    rightLim g y = A := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hv] with x hx using (h x hx).symm

theorem jumpSet_ne {g : ℝ → ℝ} {J : Finset ℝ} {y u v A : ℝ} (hu : u < y) (hv : y < v)
    (h : ∀ x ∈ Ioo u v, x ≠ y → g x = A) : y ∉ jumpSet g J := by
  intro hy
  refine (Finset.mem_filter.1 hy).2 ?_
  rw [leftLim_of_eq hu fun x hx => h x ⟨hx.1, hx.2.trans hv⟩ hx.2.ne,
    rightLim_of_eq hv fun x hx => h x ⟨hu.trans hx.1, hx.2⟩ hx.1.ne']

/-- **Two values.** -/
theorem flowWord_two {κ θ A B : ℝ} {g : ℝ → ℝ} {J : Finset ℝ} (hA : ∀ x < 0, g x = A)
    (hB : ∀ x > 0, g x = B) :
    flowWord κ g J θ = Word.adjacent (-(A + θ * chiC κ) / sleLambda κ - 1)
      ((B + θ * chiC κ) / sleLambda κ - 1) := by
  have hS : ∀ y ∈ jumpSet g J, y = 0 := by
    intro y hy
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h | h
    · exact jumpSet_ne (u := y - 1) (v := 0) (A := A) (by linarith) h (fun x hx _ => hA x hx.2) hy
    · exact jumpSet_ne (u := 0) (v := y + 1) (A := B) h (by linarith) (fun x hx _ => hB x hx.1) hy
  have hl : (jumpSet g J).filter (· < 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun y hy h => by rw [hS y hy] at h; exact lt_irrefl _ h
  have hr : (jumpSet g J).filter (0 < ·) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun y hy h => by rw [hS y hy] at h; exact lt_irrefl _ h
  rw [flowWord_eq_flowWordOf, flowWordOf_of_empty hl hr,
    leftLim_of_eq (u := -1) (by norm_num) fun x hx => hA x hx.2,
    rightLim_of_eq (v := 1) (by norm_num) fun x hx => hB x hx.1]
  rfl

theorem flowWordOf_of_single {κ θ y : ℝ} {S : Finset ℝ} {L R : ℝ → ℝ} (hl : S.filter (· < 0) = ∅)
    (hr : S.filter (0 < ·) = {y}) :
    flowWordOf κ θ S L R =
      ⟨[(0, -(L 0 + θ * chiC κ) / sleLambda κ - 1)],
        [(0, (R 0 + θ * chiC κ) / sleLambda κ - 1), (y, (R y - L y) / sleLambda κ)]⟩ := by
  have key : ∀ T : Finset ℝ, T = {y} →
      (List.ofFn fun i : Fin T.card => (T.orderEmbOfFin rfl i - 0,
        (R (T.orderEmbOfFin rfl i) - L (T.orderEmbOfFin rfl i)) / sleLambda κ)) =
        [(y, (R y - L y) / sleLambda κ)] := by
    rintro _ rfl
    have e : ∀ i : Fin ({y} : Finset ℝ).card, ({y} : Finset ℝ).orderEmbOfFin rfl i = y := fun i =>
      Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
    simp only [e, sub_zero]
    show (List.ofFn fun i : Fin 1 => (y, (R y - L y) / sleLambda κ)) = _
    simp
  have key' : ∀ T : Finset ℝ, T = ∅ →
      (List.ofFn fun i : Fin T.card => (T.orderEmbOfFin rfl (Fin.rev i) - 0,
        (R (T.orderEmbOfFin rfl (Fin.rev i)) - L (T.orderEmbOfFin rfl (Fin.rev i))) / sleLambda κ)) =
        [] := by
    rintro _ rfl
    rfl
  simp only [flowWordOf, wordOf, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Word.mk.injEq,
    List.cons.injEq]
  exact ⟨⟨trivial, key' _ hl⟩, trivial, key _ hr⟩

/-- **Three values.** -/
theorem flowWord_three {κ θ A B C y : ℝ} {g : ℝ → ℝ} {J : Finset ℝ} (hy : 0 < y) (hyJ : y ∈ J)
    (hBC : B ≠ C) (hA : ∀ x < 0, g x = A) (hB : ∀ x ∈ Ioo 0 y, g x = B) (hC : ∀ x > y, g x = C) :
    flowWord κ g J θ = ⟨[(0, -(A + θ * chiC κ) / sleLambda κ - 1)],
      [(0, (B + θ * chiC κ) / sleLambda κ - 1), (y, (C - B) / sleLambda κ)]⟩ := by
  have l1 : leftLim g y = B := leftLim_of_eq hy hB
  have r1 : rightLim g y = C := rightLim_of_eq (v := y + 1) (by linarith) fun x hx => hC x hx.1
  have hmem : y ∈ jumpSet g J := Finset.mem_filter.2 ⟨hyJ, by rw [l1, r1]; exact hBC⟩
  have hS : ∀ z ∈ jumpSet g J, z = 0 ∨ z = y := by
    intro z hz
    by_contra h0
    push Not at h0
    rcases lt_or_gt_of_ne h0.1 with h | h
    · exact jumpSet_ne (u := z - 1) (v := 0) (A := A) (by linarith) h (fun x hx _ => hA x hx.2) hz
    rcases lt_or_gt_of_ne h0.2 with h' | h'
    · exact jumpSet_ne (u := 0) (v := y) (A := B) h h' (fun x hx _ => hB x hx) hz
    · exact jumpSet_ne (u := y) (v := z + 1) (A := C) h' (by linarith) (fun x hx _ => hC x hx.1) hz
  have hl : (jumpSet g J).filter (· < 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun z hz h => by rcases hS z hz with rfl | rfl <;> linarith
  have hr : (jumpSet g J).filter (0 < ·) = {y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, h⟩
      rcases hS z hz with rfl | rfl
      · exact absurd h (lt_irrefl _)
      · rfl
    · rintro rfl; exact ⟨hmem, hy⟩
  rw [flowWord_eq_flowWordOf, flowWordOf_of_single hl hr, l1, r1,
    leftLim_of_eq (u := -1) (by norm_num) fun x hx => hA x hx.2, rightLim_of_eq hy hB]

/-! ### The returned data of the adjacent word -/

section Data

variable {k : ℝ}

/-- The data of the flow field in which the counterflow of `adjWord q l r` runs from `∞` to `0`. -/
def adjData (k q l r : ℝ) : ℝ → ℝ :=
  returnData (Real.pi * chiC k - 2 * Real.pi * chiC k) (-chiC k) (adjWord q l r).fn

theorem adjData_pos {q l r x : ℝ} (hx : 0 < x) :
    adjData k q l r x = sleLambda q * (1 + l) - Real.pi * chiC k := by
  have h : ¬ 0 < -x⁻¹ := not_lt.2 (neg_nonpos.2 (inv_nonneg.2 hx.le))
  simp only [adjData, returnData, liftBoundary, fn_adjWord, h, not_lt.2 hx.le, ↓reduceIte]
  ring

theorem adjData_neg {q l r x : ℝ} (hx : x < 0) :
    adjData k q l r x = Real.pi * chiC k - sleLambda q * (1 + r) := by
  have h : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 hx)
  simp only [adjData, returnData, liftBoundary, fn_adjWord, h, hx, ↓reduceIte]
  ring

end Data

/-! ### Constants -/

theorem lam_dual {k q : ℝ} (hk : 0 < k) (hq : q = 16 / k) : sleLambda q = k / 4 * sleLambda k := by
  have h1 : Real.sqrt q = 4 / Real.sqrt k := by
    rw [hq, Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h3 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  unfold sleLambda
  rw [h1]
  field_simp
  nlinarith [h3]

theorem pi_chi {k : ℝ} (hk : 0 < k) : Real.pi * chiC k = (2 - k / 2) * sleLambda k := by
  have h2 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h3 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  unfold sleLambda chiC
  field_simp
  nlinarith [h3]

end IGBlueprint.Lib.N16_1Fin
