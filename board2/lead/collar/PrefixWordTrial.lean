import IGBlueprint.Chordal
import InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import Mathlib.Data.Fin.Embedding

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

/-! Retain the finite prefix of force labels facing the buffered
cap, and record their images in the normalized common chart. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

def prefixWord (w : Word) {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length)
    (g : ℝ → ℝ) : Word :=
  ⟨List.ofFn (fun i : Fin nL => (g (w.xL (Fin.castLE hL i)),w.ρL (Fin.castLE hL i))),
    List.ofFn (fun i : Fin nR => (g (w.xR (Fin.castLE hR i)),w.ρR (Fin.castLE hR i)))⟩

variable {w : Word} {nL nR : ℕ} {hL : nL≤w.left.length} {hR : nR≤w.right.length} {g : ℝ → ℝ}
@[simp] theorem prefixWord_left_length : (prefixWord w hL hR g).left.length=nL := List.length_ofFn
@[simp] theorem prefixWord_right_length : (prefixWord w hL hR g).right.length=nR := List.length_ofFn

theorem prefixWord_ordered (hw : w.ordered) {l r : ℝ} (h0 : (0:ℝ)∈Icc l r)
    (hg : MonotoneOn g (Icc l r)) (hg0 : g 0=0)
    (hmL : ∀ i : Fin nL, w.xL (Fin.castLE hL i)∈Icc l r)
    (hmR : ∀ i : Fin nR, w.xR (Fin.castLE hR i)∈Icc l r) :
    (prefixWord w hL hR g).ordered := by
  let u := prefixWord w hL hR g
  let eL : Fin u.left.length → Fin nL := Fin.cast prefixWord_left_length
  let eR : Fin u.right.length → Fin nR := Fin.cast prefixWord_right_length
  have hxL (i : Fin u.left.length) : u.xL i=g (w.xL (Fin.castLE hL (eL i))) := by
    exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
  have hxR (i : Fin u.right.length) : u.xR i=g (w.xR (Fin.castLE hR (eR i))) := by
    exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    change u.xL j≤u.xL i
    rw [hxL,hxL]
    exact hg (hmL _) (hmL _) (hw.1 (show Fin.castLE hL (eL i)≤Fin.castLE hL (eL j) from hij))
  · intro i
    change u.xL i≤0
    rw [hxL,← hg0]
    exact hg (hmL _) h0 (hw.2.1 _)
  · intro i j hij
    change u.xR i≤u.xR j
    rw [hxR,hxR]
    exact hg (hmR _) (hmR _) (hw.2.2.1 (show Fin.castLE hR (eR i)≤Fin.castLE hR (eR j) from hij))
  · intro i
    change 0≤u.xR i
    rw [hxR,← hg0]
    exact hg h0 (hmR _) (hw.2.2.2 _)

theorem prefixWord_cum_left (r : ℝ) :
    (prefixWord w hL hR g).cum .left r=
      ∑ i : Fin nL, if |g (w.xL (Fin.castLE hL i))|≤r then w.ρL (Fin.castLE hL i) else 0 := by
  let l := List.ofFn (fun i : Fin nL => (g (w.xL (Fin.castLE hL i)),w.ρL (Fin.castLE hL i)))
  change (∑ i : Fin l.length, if |(l.get i).1|≤r then (l.get i).2 else 0)=_
  simp only [l,List.get_ofFn]
  exact Fin.sum_congr' (fun i : Fin nL => if |g (w.xL (Fin.castLE hL i))|≤r then w.ρL (Fin.castLE hL i) else 0) List.length_ofFn

theorem prefixWord_cum_right (r : ℝ) :
    (prefixWord w hL hR g).cum .right r=
      ∑ i : Fin nR, if |g (w.xR (Fin.castLE hR i))|≤r then w.ρR (Fin.castLE hR i) else 0 := by
  let l := List.ofFn (fun i : Fin nR => (g (w.xR (Fin.castLE hR i)),w.ρR (Fin.castLE hR i)))
  change (∑ i : Fin l.length, if |(l.get i).1|≤r then (l.get i).2 else 0)=_
  simp only [l,List.get_ofFn]
  exact Fin.sum_congr' (fun i : Fin nR => if |g (w.xR (Fin.castLE hR i))|≤r then w.ρR (Fin.castLE hR i) else 0) List.length_ofFn

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.prefixWord_ordered
#print axioms IGBlueprint.Lib.N4_1.prefixWord_cum_left
