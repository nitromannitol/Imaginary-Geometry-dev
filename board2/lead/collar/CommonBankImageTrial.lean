import InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import Mathlib.Topology.Order.IntermediateValue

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

/-! The common chart determines the retained cumulative weights on
each bank, including zero-weight labels and repeated initial marks.
The comparison is expressed in increasing distances from the seed. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

theorem common_retained_cumulative {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (eA : κ ↪ ι) (eB : κ' ↪ ι')
    (XA ρA : ι → ℝ) (XB ρB : ι' → ℝ) (ZA : κ → ℝ) (ZB : κ' → ℝ)
    {L : ℝ} (hL : 0≤L) {a b c : ℝ → ℝ}
    (ha : MonotoneOn a (Icc 0 L)) (hb : MonotoneOn b (Icc 0 L))
    (hc : ContinuousOn c (Icc 0 L)) (hc0 : c 0=0) (hcL : 0≤c L)
    (hA : ∀ i, i∉range eA → a L<XA i) (hB : ∀ i, i∉range eB → b L<XB i)
    (hZA : ∀ j, ZA j≤c L) (hZB : ∀ j, ZB j≤c L)
    (hreadA : ∀ x∈Icc 0 L, ∀ j, ZA j≤c x ↔ XA (eA j)≤a x)
    (hreadB : ∀ x∈Icc 0 L, ∀ j, ZB j≤c x ↔ XB (eB j)≤b x)
    (hmatch : ∀ x∈Icc 0 L, (∑ i∈univ.filter (fun i => XA i≤a x),ρA i)=
      ∑ i∈univ.filter (fun i => XB i≤b x),ρB i)
    (r : ℝ) (hr : 0≤r) :
    (∑ j∈univ.filter (fun j => ZA j≤r),ρA (eA j))=
      ∑ j∈univ.filter (fun j => ZB j≤r),ρB (eB j) := by
  have hmatch' (x : ℝ) (hx : x∈Icc 0 L) :
      (∑ j∈univ.filter (fun j => ZA j≤c x),ρA (eA j))=
        ∑ j∈univ.filter (fun j => ZB j≤c x),ρB (eB j) := by
    have hA' := retained_weight_sum eA ρA (fun i => XA i≤a x) (fun j => ZA j≤c x)
      (fun i hi => not_le.2 ((ha hx ⟨hL,le_rfl⟩ hx.2).trans_lt (hA i hi)))
      (fun j => (hreadA x hx j).symm)
    have hB' := retained_weight_sum eB ρB (fun i => XB i≤b x) (fun j => ZB j≤c x)
      (fun i hi => not_le.2 ((hb hx ⟨hL,le_rfl⟩ hx.2).trans_lt (hB i hi)))
      (fun j => (hreadB x hx j).symm)
    rw [← hA',← hB',hmatch x hx]
  by_cases he : r≤c L
  · have hr' : r∈Icc (c 0) (c L) := ⟨by rwa [hc0],he⟩
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc hL hc hr'
    exact hmatch' x hx
  · have h := hmatch' L ⟨hL,le_rfl⟩
    have hle : c L≤r := (lt_of_not_ge he).le
    have eqA : univ.filter (fun j => ZA j≤r)=univ.filter (fun j => ZA j≤c L) := by
      ext j
      simp [hZA j,(hZA j).trans hle]
    have eqB : univ.filter (fun j => ZB j≤r)=univ.filter (fun j => ZB j≤c L) := by
      ext j
      simp [hZB j,(hZB j).trans hle]
    rwa [eqA,eqB]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.common_retained_cumulative

/-! Continuous increasing common real coordinates transfer the
initial cumulative weights of the retained marks. This formulation
applies to either positive-distance bank. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

theorem common_bank_image {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (eA : κ ↪ ι) (eB : κ' ↪ ι') (XA ρA : ι → ℝ) (XB ρB : ι' → ℝ)
    {L : ℝ} (hL : 0≤L) {a b c gA gB : ℝ → ℝ}
    (ha : MonotoneOn a (Icc 0 L)) (hb : MonotoneOn b (Icc 0 L))
    (ha0 : a 0=0) (hb0 : b 0=0)
    (hc : ContinuousOn c (Icc 0 L)) (hc0 : c 0=0) (hcL : 0≤c L)
    (hgA : StrictMonoOn gA (Icc 0 (a L))) (hgB : StrictMonoOn gB (Icc 0 (b L)))
    (hca : ∀ x∈Icc 0 L, gA (a x)=c x) (hcb : ∀ x∈Icc 0 L, gB (b x)=c x)
    (hXA : ∀ j, XA (eA j) ∈ Icc 0 (a L)) (hXB : ∀ j, XB (eB j)∈Icc 0 (b L))
    (hA : ∀ i, i∉range eA → a L<XA i) (hB : ∀ i, i∉range eB → b L<XB i)
    (hmatch : ∀ x∈Icc 0 L, (∑ i∈univ.filter (fun i => XA i≤a x),ρA i)=
      ∑ i∈univ.filter (fun i => XB i≤b x),ρB i)
    (r : ℝ) (hr : 0≤r) :
    (∑ j∈univ.filter (fun j => gA (XA (eA j))≤r),ρA (eA j))=
      ∑ j∈univ.filter (fun j => gB (XB (eB j))≤r),ρB (eB j) := by
  have hleft : (0:ℝ)∈Icc 0 L := ⟨le_rfl,hL⟩
  have hright : L∈Icc 0 L := ⟨hL,le_rfl⟩
  have haI (x : ℝ) (hx : x∈Icc 0 L) : a x∈Icc 0 (a L) :=
    ⟨(ha0 ▸ ha hleft hx hx.1),ha hx hright hx.2⟩
  have hbI (x : ℝ) (hx : x∈Icc 0 L) : b x∈Icc 0 (b L) :=
    ⟨(hb0 ▸ hb hleft hx hx.1),hb hx hright hx.2⟩
  refine common_retained_cumulative eA eB XA ρA XB ρB (gA ∘ XA ∘ eA) (gB ∘ XB ∘ eB)
    hL ha hb hc hc0 hcL hA hB (fun j => ?_) (fun j => ?_) (fun x hx j => ?_) (fun x hx j => ?_) hmatch r hr
  · rw [← hca L hright]
    exact hgA.monotoneOn (hXA j) (haI L hright) (hXA j).2
  · rw [← hcb L hright]
    exact hgB.monotoneOn (hXB j) (hbI L hright) (hXB j).2
  · rw [← hca x hx]
    exact hgA.le_iff_le (hXA j) (haI x hx)
  · rw [← hcb x hx]
    exact hgB.le_iff_le (hXB j) (hbI x hx)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.common_bank_image
