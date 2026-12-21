import InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition

/-! Retaining only the nearby original force labels preserves the
sum at each collision, even when several labels have the same
initial position. Remote labels remain separated from the driver. -/
set_option autoImplicit false
noncomputable section
open Set Finset InteractingSLE
open scoped Classical
namespace IGBlueprint.Lib.N4_1

theorem retained_weight_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ↪ ι) (ρ : ι → ℝ) (P : ι → Prop) (Q : κ → Prop)
    (hr : ∀ i, i∉range e → ¬ P i) (he : ∀ j, P (e j) ↔ Q j) :
    (∑ i∈univ.filter (P),ρ i)=
      ∑ j∈univ.filter (Q),ρ (e j) := by
  let S : Finset ι := univ.image e
  have hS : (S : Set ι)=range e := by ext i; simp [S]
  rw [sum_filter,sum_filter]
  calc
    _ = ∑ i∈S, if P i then ρ i else 0 := by
      symm
      refine sum_subset (subset_univ _) fun i hi hn => ?_
      rw [if_neg (hr i (by rw [← hS];exact hn))]
    _ = ∑ j : κ, if P (e j) then ρ (e j) else 0 :=
      sum_image (fun i _ j _ h => e.injective h)
    _ = _ := sum_congr rfl fun j _ => if_congr (he j) rfl rfl

theorem retained_collision_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ↪ ι) (ρ V : ι → ℝ) (Z : κ → ℝ) (w W : ℝ)
    (hr : ∀ i, i∉range e → V i≠w) (he : ∀ j, V (e j)=w ↔ Z j=W) :
    (∑ i∈univ.filter (fun i => V i=w),ρ i)=
      ∑ j∈univ.filter (fun j => Z j=W),ρ (e j) :=
  retained_weight_sum e ρ (fun i => V i=w) (fun j => Z j=W) hr he

theorem retained_threshold_iff {nL nR mL mR : ℕ}
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (ρL vL : Fin nL → ℝ) (ρR vR : Fin nR → ℝ)
    (VL : Fin mL → ℝ) (VR : Fin mR → ℝ) (w W : ℝ)
    (hrL : ∀ i, i∉range eL → vL i≠w) (hrR : ∀ i, i∉range eR → vR i≠w)
    (heL : ∀ j, vL (eL j)=w ↔ VL j=W) (heR : ∀ j, vR (eR j)=w ↔ VR j=W) :
    ForceWord.ThresholdCondition ρL ρR w vL vR ↔
      ForceWord.ThresholdCondition (ρL ∘ eL) (ρR ∘ eR) W VL VR := by
  unfold ForceWord.ThresholdCondition
  rw [retained_collision_sum eL ρL vL VL w W hrL heL,
      retained_collision_sum eR ρR vR VR w W hrR heR]
  rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.retained_threshold_iff
