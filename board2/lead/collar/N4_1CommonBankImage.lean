import IGBlueprint.Lib.N4_1CommonCumulatives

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
