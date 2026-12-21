import InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprint.Chordal
import Mathlib.Data.Fin.Embedding
import Mathlib.Topology.Order.IntermediateValue
import IGBlueprint.Lib.N4_1WallWeights
import IGBlueprint.Lib.N14_1Cum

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

/-! The initial continuation threshold is preserved by retaining
the nearby labels and using an injective real chart fixing zero. -/
set_option autoImplicit false
noncomputable section
open Set
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem prefixWord_ready {w : Word} (hw : w.ready) {nL nR : ℕ}
    (hL : nL≤w.left.length) (hR : nR≤w.right.length) {g : ℝ → ℝ}
    {l r : ℝ} (hl : l<0) (hr : 0<r) (hg : StrictMonoOn g (Icc l r)) (hg0 : g 0=0)
    (hmL : ∀ i : Fin nL, w.xL (Fin.castLE hL i)∈Icc l r)
    (hmR : ∀ i : Fin nR, w.xR (Fin.castLE hR i)∈Icc l r)
    (hoL : ∀ i, i∉range (Fin.castLEEmb hL) → w.xL i<l)
    (hoR : ∀ i, i∉range (Fin.castLEEmb hR) → r<w.xR i) :
    (prefixWord w hL hR g).ready := by
  let u := prefixWord w hL hR g
  have h0 : (0:ℝ)∈Icc l r := ⟨hl.le,hr.le⟩
  have hlenL : u.left.length=nL := prefixWord_left_length
  have hlenR : u.right.length=nR := prefixWord_right_length
  let eL : Fin u.left.length ↪ Fin w.left.length := (Fin.castLEEmb (hlenL.le.trans hL))
  let eR : Fin u.right.length ↪ Fin w.right.length := (Fin.castLEEmb (hlenR.le.trans hR))
  have hcastL (i : Fin u.left.length) : eL i=Fin.castLE hL (Fin.cast hlenL i) := rfl
  have hcastR (i : Fin u.right.length) : eR i=Fin.castLE hR (Fin.cast hlenR i) := rfl
  have hxL (i : Fin u.left.length) : u.xL i=g (w.xL (eL i)) := by
    rw [hcastL]
    exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
  have hxR (i : Fin u.right.length) : u.xR i=g (w.xR (eR i)) := by
    rw [hcastR]
    exact congrArg Prod.fst (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
  have hρL : u.ρL=w.ρL ∘ eL := by
    funext i
    change u.ρL i=w.ρL (eL i)
    rw [hcastL]
    have he := congrArg Prod.snd (List.get_ofFn (fun j : Fin nL => (g (w.xL (Fin.castLE hL j)),w.ρL (Fin.castLE hL j))) i)
    exact he
  have hρR : u.ρR=w.ρR ∘ eR := by
    funext i
    change u.ρR i=w.ρR (eR i)
    rw [hcastR]
    have he := congrArg Prod.snd (List.get_ofFn (fun j : Fin nR => (g (w.xR (Fin.castLE hR j)),w.ρR (Fin.castLE hR j))) i)
    exact he
  have heL : range eL=range (Fin.castLEEmb hL) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenL j,(hcastL j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenL.symm j,Fin.ext rfl⟩
  have heR : range eR=range (Fin.castLEEmb hR) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenR j,(hcastR j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hlenR.symm j,Fin.ext rfl⟩
  refine ⟨prefixWord_ordered hw.1 h0 hg.monotoneOn hg0 hmL hmR,?_⟩
  change ¬ ForceWord.ThresholdCondition u.ρL u.ρR 0 u.xL u.xR
  rw [hρL,hρR]
  refine fun h => hw.2 ((retained_threshold_iff eL eR w.ρL w.xL w.ρR w.xR u.xL u.xR 0 0 ?_ ?_ ?_ ?_).2 h)
  · intro i hi
    exact ((hoL i (heL ▸ hi)).trans hl).ne
  · intro i hi
    exact ((hoR i (heR ▸ hi)).trans' hr).ne'
  · intro i
    rw [hxL]
    constructor
    · intro h
      rw [h,hg0]
    · intro h
      apply hg.injOn (by rw [hcastL]; exact hmL _) h0
      rwa [hg0]
  · intro i
    rw [hxR]
    constructor
    · intro h
      rw [h,hg0]
    · intro h
      apply hg.injOn (by rw [hcastR]; exact hmR _) h0
      rwa [hg0]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.prefixWord_ready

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

/-! For two matching launches, the retained image words have identical
cumulatives once their real charts use a common normalization. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

theorem common_image_word_law {N : Nest} {A B : Launch} {q : ℝ}
    (hq : 0<q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    {L R : ℝ} (hL : L<0) (hR : 0<R) (hI : Icc L R⊆Ioo N.outer.l N.outer.r)
    {nAL nAR nBL nBR : ℕ}
    (hAL : nAL≤A.word.left.length) (hAR : nAR≤A.word.right.length)
    (hBL : nBL≤B.word.left.length) (hBR : nBR≤B.word.right.length)
    {gA gB : ℝ → ℝ}
    (hgA : StrictMonoOn gA (Icc (A.wall L) (A.wall R)))
    (hgB : StrictMonoOn gB (Icc (B.wall L) (B.wall R)))
    (hgA0 : gA 0=0) (hgB0 : gB 0=0)
    (hgcA : ContinuousOn gA (Icc (A.wall L) (A.wall R)))
    (hagree : ∀ y∈Icc L R, gA (A.wall y)=gB (B.wall y))
    (hmAL : ∀ i : Fin nAL, A.word.xL (Fin.castLE hAL i)∈Icc (A.wall L) (A.wall R))
    (hmAR : ∀ i : Fin nAR, A.word.xR (Fin.castLE hAR i)∈Icc (A.wall L) (A.wall R))
    (hmBL : ∀ i : Fin nBL, B.word.xL (Fin.castLE hBL i)∈Icc (B.wall L) (B.wall R))
    (hmBR : ∀ i : Fin nBR, B.word.xR (Fin.castLE hBR i)∈Icc (B.wall L) (B.wall R))
    (hoAL : ∀ i, i∉range (Fin.castLEEmb hAL) → A.word.xL i<A.wall L)
    (hoAR : ∀ i, i∉range (Fin.castLEEmb hAR) → A.wall R<A.word.xR i)
    (hoBL : ∀ i, i∉range (Fin.castLEEmb hBL) → B.word.xL i<B.wall L)
    (hoBR : ∀ i, i∉range (Fin.castLEEmb hBR) → B.wall R<B.word.xR i) :
    let u := prefixWord A.word hAL hAR gA
    let v := prefixWord B.word hBL hBR gB
    u.ready ∧ v.ready ∧ (∀ s r, u.cum s r=v.cum s r) ∧ chordal q u=chordal q v := by
  intro u v
  have hzero : (0:ℝ)∈Icc L R := ⟨hL.le,hR.le⟩
  have hLR := hL.trans hR
  have hleft : L∈Icc L R := ⟨le_rfl,hLR.le⟩
  have hright : R∈Icc L R := ⟨hLR.le,le_rfl⟩
  have hm (E : Launch) (hE : E.valid N) : StrictMonoOn E.wall (Icc L R) :=
    hE.2.2.2.2.2.2.2.2.1.mono (fun _ hz => Ioo_subset_Icc_self (hI hz))
  have hAL0 : A.wall L<0 := (hm A hA hleft hzero hL).trans_eq (wall_origin hA)
  have hAR0 : 0<A.wall R := (wall_origin hA).symm.trans_lt (hm A hA hzero hright hR)
  have hBL0 : B.wall L<0 := (hm B hB hleft hzero hL).trans_eq (wall_origin hB)
  have hBR0 : 0<B.wall R := (wall_origin hB).symm.trans_lt (hm B hB hzero hright hR)
  have hread (E : Launch) (hE : E.valid N) : MapsTo E.wall (Icc L R) (Icc (E.wall L) (E.wall R)) :=
    fun x hx => ⟨(hm E hE).monotoneOn hleft hx hx.1,(hm E hE).monotoneOn hx hright hx.2⟩
  have hgc : ContinuousOn (gA ∘ A.wall) (Icc L R) :=
    hgcA.comp (fun y hy => (wall_continuous hN hA (hI hy)).continuousWithinAt) (hread A hA)
  have hmonoA : StrictMonoOn (gA ∘ A.wall) (Icc L R) :=
    hgA.comp (hm A hA) (hread A hA)
  have hc0 : (gA ∘ A.wall) 0=0 := by simp [Function.comp_def,wall_origin hA,hgA0]
  have hu : u.ready := prefixWord_ready hA.1 hAL hAR hAL0 hAR0 hgA hgA0 hmAL hmAR hoAL hoAR
  have hv : v.ready := prefixWord_ready hB.1 hBL hBR hBL0 hBR0 hgB hgB0 hmBL hmBR hoBL hoBR
  have hright' : Icc (0:ℝ) R ⊆ Icc L R := fun x hx => ⟨hL.le.trans hx.1,hx.2⟩
  have hneg : ∀ y∈Icc (0:ℝ) (-L), -y∈Icc L R := fun y hy =>
    ⟨by linarith [hy.2], (neg_nonpos.2 hy.1).trans hR.le⟩
  have hmR (E : Launch) (hE : E.valid N) (y : ℝ) (hy : y∈Icc 0 R) :
      E.wall y∈Icc 0 (E.wall R) := by
    refine ⟨(wall_origin hE ▸ (hm E hE).monotoneOn hzero (hright' hy) hy.1),
      (hread E hE (hright' hy)).2⟩
  have hc (s : Side) (r : ℝ) : u.cum s r=v.cum s r := by
    by_cases hr : 0≤r
    · cases s with
      | right =>
        have hAimg (i : Fin nAR) : 0≤gA (A.word.xR (Fin.castLE hAR i)) := by
          rw [←hgA0]
          exact hgA.monotoneOn ⟨hAL0.le,hAR0.le⟩ (hmAR i) (hA.1.1.2.2.2 _)
        have hBimg (i : Fin nBR) : 0≤gB (B.word.xR (Fin.castLE hBR i)) := by
          rw [←hgB0]
          exact hgB.monotoneOn ⟨hBL0.le,hBR0.le⟩ (hmBR i) (hB.1.1.2.2.2 _)
        have he := common_bank_image (Fin.castLEEmb hAR) (Fin.castLEEmb hBR) A.word.xR A.word.ρR B.word.xR B.word.ρR
          hR.le ((hm A hA).monotoneOn.mono hright') ((hm B hB).monotoneOn.mono hright')
          (wall_origin hA) (wall_origin hB) (hgc.mono hright') hc0
          (hc0 ▸ hmonoA.monotoneOn hzero hright hR.le)
          (hgA.mono (fun y hy => ⟨hAL0.le.trans hy.1,hy.2⟩))
          (hgB.mono (fun y hy => ⟨hBL0.le.trans hy.1,hy.2⟩))
          (fun _ _ => rfl) (fun y hy => (hagree y (hright' hy)).symm)
          (fun i => ⟨hA.1.1.2.2.2 _,(hmAR i).2⟩) (fun i => ⟨hB.1.1.2.2.2 _,(hmBR i).2⟩)
          hoAR hoBR (fun y hy => (matched_right_sums hq hN hA hB hAB (hI (hright' hy)) hy.1).1) r hr
        dsimp [u,v]
        rw [prefixWord_cum_right,prefixWord_cum_right]
        simp_rw [abs_of_nonneg (hAimg _),abs_of_nonneg (hBimg _)]
        rw [← Finset.sum_filter,← Finset.sum_filter]
        convert he using 1 <;> apply Finset.sum_congr
        · ext i
          simp [Fin.coe_castLEEmb]
        · intro i hi
          rfl
        · ext i
          simp [Fin.coe_castLEEmb]
        · intro i hi
          rfl
      | left =>
        let a := fun y : ℝ => -A.wall (-y)
        let b := fun y : ℝ => -B.wall (-y)
        let c := fun y : ℝ => -(gA (A.wall (-y)))
        let fA := fun y : ℝ => -gA (-y)
        let fB := fun y : ℝ => -gB (-y)
        have hnA : MonotoneOn a (Icc 0 (-L)) := fun x hx y hy hxy =>
          neg_le_neg ((hm A hA).monotoneOn (hneg y hy) (hneg x hx) (neg_le_neg hxy))
        have hnB : MonotoneOn b (Icc 0 (-L)) := fun x hx y hy hxy =>
          neg_le_neg ((hm B hB).monotoneOn (hneg y hy) (hneg x hx) (neg_le_neg hxy))
        have ha0 : a 0=0 := by simp [a,wall_origin hA]
        have hb0 : b 0=0 := by simp [b,wall_origin hB]
        have hc0' : c 0=0 := by simp [c,wall_origin hA,hgA0]
        have hc' : ContinuousOn c (Icc 0 (-L)) := (hgc.comp continuous_neg.continuousOn hneg).neg
        have hcL : 0≤c (-L) := by
          have h := hmonoA.monotoneOn hleft hzero hL.le
          rw [hc0] at h
          simpa [c,Function.comp_def,wall_origin hA,hgA0] using neg_nonneg.mpr h
        have hFA : StrictMonoOn fA (Icc 0 (a (-L))) := by
          intro x hx y hy hxy
          apply neg_lt_neg
          apply hgA
          · exact ⟨by simpa [a] using neg_le_neg hy.2,(neg_nonpos.2 hy.1).trans hAR0.le⟩
          · exact ⟨by simpa [a] using neg_le_neg hx.2,(neg_nonpos.2 hx.1).trans hAR0.le⟩
          · exact neg_lt_neg hxy
        have hFB : StrictMonoOn fB (Icc 0 (b (-L))) := by
          intro x hx y hy hxy
          apply neg_lt_neg
          apply hgB
          · exact ⟨by simpa [b] using neg_le_neg hy.2,(neg_nonpos.2 hy.1).trans hBR0.le⟩
          · exact ⟨by simpa [b] using neg_le_neg hx.2,(neg_nonpos.2 hx.1).trans hBR0.le⟩
          · exact neg_lt_neg hxy
        have hAimg (i : Fin nAL) : gA (A.word.xL (Fin.castLE hAL i))≤0 := by
          rw [←hgA0]
          exact hgA.monotoneOn (hmAL i) ⟨hAL0.le,hAR0.le⟩ (hA.1.1.2.1 _)
        have hBimg (i : Fin nBL) : gB (B.word.xL (Fin.castLE hBL i))≤0 := by
          rw [←hgB0]
          exact hgB.monotoneOn (hmBL i) ⟨hBL0.le,hBR0.le⟩ (hB.1.1.2.1 _)
        have he := common_bank_image (Fin.castLEEmb hAL) (Fin.castLEEmb hBL)
          (fun i => -A.word.xL i) A.word.ρL (fun i => -B.word.xL i) B.word.ρL
          (neg_nonneg.2 hL.le) hnA hnB ha0 hb0 hc' hc0' hcL hFA hFB
          (fun y _ => by simp [fA,a,c]) (fun y hy => by simp [fB,b,c,hagree (-y) (hneg y hy)])
          (fun i => ⟨neg_nonneg.2 (hA.1.1.2.1 _),by simpa [a] using neg_le_neg (hmAL i).1⟩)
          (fun i => ⟨neg_nonneg.2 (hB.1.1.2.1 _),by simpa [b] using neg_le_neg (hmBL i).1⟩)
          (fun i hi => by simpa [a] using neg_lt_neg (hoAL i hi))
          (fun i hi => by simpa [b] using neg_lt_neg (hoBL i hi))
          (fun y hy => by simpa only [a,b,neg_le_neg_iff] using
            (matched_left_sums hq hN hA hB hAB (hI (hneg y hy)) (neg_nonpos.2 hy.1)).1) r hr
        dsimp [u,v]
        rw [prefixWord_cum_left,prefixWord_cum_left]
        simp_rw [abs_of_nonpos (hAimg _),abs_of_nonpos (hBimg _)]
        rw [← Finset.sum_filter,← Finset.sum_filter]
        convert he using 1 <;> apply Finset.sum_congr
        · ext i
          simp [Fin.coe_castLEEmb,fA,neg_neg]
        · intro i hi
          rfl
        · ext i
          simp [Fin.coe_castLEEmb,fB,neg_neg]
        · intro i hi
          rfl
    · have hr' := lt_of_not_ge hr
      have hzero' (w : Word) : w.cum s r=0 := by
        cases s <;> unfold Word.cum <;> simp [Word.atSide,Side.select,show ∀ a : ℝ, ¬ |a|≤r from
          fun a h => hr'.not_ge ((abs_nonneg a).trans h)]
      rw [hzero' u,hzero' v]
  exact ⟨hu,hv,hc,N14_1.chordal_eq_of_cum hq hu.1 hv.1 (fun s r _ => hc s r)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.common_image_word_law
