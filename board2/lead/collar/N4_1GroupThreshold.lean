import IGBlueprint.Lib.N4_1GroupTransport
import InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition

/-! A common word may reach a threshold. Removing remote marks which do
not collide, then collecting the weights of coincident initial marks,
preserves the threshold condition before the stopped lifetime. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem colliding_group_sum_eq (X r V : ι → ℝ) (g b Z : κ → ℝ) (W U : ℝ)
    (hg : Function.Injective g)
    (hb : ∀ j, b j = ∑ i ∈ univ.filter (fun i => X i = g j), r i)
    (hremote : ∀ i, X i ∉ range g → V i ≠ W)
    (hgroup : ∀ i j, X i = g j → (V i = W ↔ Z j = U)) :
    (∑ i ∈ univ.filter (fun i => V i = W), r i) = ∑ j ∈ univ.filter (fun j => Z j = U), b j := by
  let S : Finset ℝ := univ.image g
  have hs : (S : Set ℝ) = range g := by ext x; simp [S]
  let P := fun i => if V i = W then (1 : ℝ) else 0
  have hsum : (∑ i ∈ univ.filter (fun i => V i = W), r i) =
      ∑ i ∈ univ.filter (fun i => X i ∈ S), r i * P i := by
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases h : V i = W
    · have hx : X i ∈ S := by
        rw [← mem_coe,hs]
        exact not_not.1 fun hn => hremote i hn h
      simp [h,hx,P]
    · simp [h,P]
  rw [hsum,← sum_fiberwise_eq_sum_filter univ S X (fun i => r i * P i)]
  unfold S
  rw [sum_image (fun _ _ _ _ e => hg e),sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [hb]
  by_cases h : Z j = U
  · rw [if_pos h]
    apply sum_congr rfl
    intro i hi
    have he := (hgroup i j (mem_filter.1 hi).2).2 h
    simp [P,he]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    have he := fun e => h ((hgroup i j (mem_filter.1 hi).2).1 e)
    rw [show P i = 0 from if_neg he,mul_zero]

theorem grouped_threshold_iff {nL nR mL mR : ℕ}
    (xL ρL vL : Fin nL → ℝ) (xR ρR vR : Fin nR → ℝ)
    (gL bL zL : Fin mL → ℝ) (gR bR zR : Fin mR → ℝ) (W U : ℝ)
    (hgL : Function.Injective gL) (hgR : Function.Injective gR)
    (hbL : ∀ j, bL j = ∑ i ∈ univ.filter (fun i => xL i = gL j), ρL i)
    (hbR : ∀ j, bR j = ∑ i ∈ univ.filter (fun i => xR i = gR j), ρR i)
    (hrL : ∀ i, xL i ∉ range gL → vL i ≠ W)
    (hrR : ∀ i, xR i ∉ range gR → vR i ≠ W)
    (hcL : ∀ i j, xL i = gL j → (vL i = W ↔ zL j = U))
    (hcR : ∀ i j, xR i = gR j → (vR i = W ↔ zR j = U)) :
    ForceWord.ThresholdCondition ρL ρR W vL vR ↔ ForceWord.ThresholdCondition bL bR U zL zR := by
  unfold ForceWord.ThresholdCondition
  rw [colliding_group_sum_eq xL ρL vL gL bL zL W U hgL hbL hrL hcL,
      colliding_group_sum_eq xR ρR vR gR bR zR W U hgR hbR hrR hcR]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.colliding_group_sum_eq
#print axioms IGBlueprint.Lib.N4_1.grouped_threshold_iff
