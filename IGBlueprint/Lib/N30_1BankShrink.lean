import IGBlueprint.Lib.N30_1Disk
import Mathlib.Topology.Order.IntermediateValue

/-! A smaller straightened boundary interval follows a single subarc in the original
recorded parametrization. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open InteractingSLE.Foundations.ThetaCurve (arc arcInt arcInt_subset_arc)

namespace IGBlueprint.Lib.N30_1BankShrink

/-- The open image of the affine parametrization of a subarc is the image of the corresponding
open parameter interval. -/
theorem arcInt_sub {w : ℝ → ℂ} {s t : ℝ} (hst : s < t) :
    arcInt (N30_1Disk.sub w s t) = w '' Ioo s t := by
  let g : ℝ → ℝ := fun u => s + u * (t - s)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmap : MapsTo g (Ioo 0 1) (Ioo s t) := by
    intro x hx
    change s < s + x * (t - s) ∧ s + x * (t - s) < t
    constructor
    · linarith [mul_pos hx.1 (sub_pos.mpr hst)]
    · linarith [mul_lt_mul_of_pos_right hx.2 (sub_pos.mpr hst)]
  have he : g '' Ioo 0 1 = Ioo s t := by
    refine (image_subset_iff.mpr hmap).antisymm ?_
    have h0 : g 0 = s := by simp [g]
    have h1 : g 1 = t := by simp [g]
    simpa only [h0, h1] using intermediate_value_Ioo zero_le_one hg.continuousOn
  change (fun x => w (g x)) '' Ioo 0 1 = _
  rw [← image_image, he]

/-- An injective continuous interval contained in a simple arc's open trace is exactly a
subarc of that trace, up to reversal of orientation. -/
theorem exists_subarc_of_embedded_interval {w e : ℝ → ℂ} {a b : ℝ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1)) (hab : a < b)
    (hec : ContinuousOn e (Icc a b)) (hei : InjOn e (Icc a b))
    (hsub : MapsTo e (Icc a b) (arcInt w)) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ e '' Ioo a b = arcInt (N30_1Disk.sub w s t) := by
  classical
  let S := Icc (0 : ℝ) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : S → arc w := fun x => ⟨w x, mem_image_of_mem w x.2⟩
  have hfc : Continuous f := hwc.domRestrict.subtype_mk _
  have hfb : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hwi x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  let φ := (Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hfc hfc.isClosedMap
  let g (x : ℝ) : ℝ := if h : e x ∈ arc w then (φ.symm ⟨e x, h⟩ : S).1 else 0
  have hgVal : ∀ x (hx : x ∈ Icc a b), g x = (φ.symm ⟨e x, arcInt_subset_arc (hsub hx)⟩ : S).1 :=
    fun x hx => dite_eq_left (arcInt_subset_arc (hsub hx))
  have hgS : MapsTo g (Icc a b) S := fun x hx => hgVal x hx ▸ (φ.symm ⟨e x,
    arcInt_subset_arc (hsub hx)⟩ : S).2
  have hgEq : ∀ x ∈ Icc a b, w (g x) = e x := by
    intro x hx
    rw [hgVal x hx]
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨e x, arcInt_subset_arc (hsub hx)⟩)
  have hgc : ContinuousOn g (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let E : Icc a b → arc w := fun x => ⟨e x, arcInt_subset_arc (hsub x.2)⟩
    have hE : Continuous E := hec.domRestrict.subtype_mk _
    have h : Continuous fun x : Icc a b => (φ.symm (E x) : S).1 :=
      continuous_subtype_val.comp (φ.symm.continuous.comp hE)
    exact h.congr fun x => (hgVal x x.2).symm
  have hgi : InjOn g (Icc a b) := by
    intro x hx y hy h
    apply hei hx hy
    rw [← hgEq x hx, ← hgEq y hy, h]
  have heImage : e '' Ioo a b = w '' g '' Ioo a b := by
    rw [image_image]
    exact image_congr fun x hx => (hgEq x (Ioo_subset_Icc_self hx)).symm
  rw [heImage]
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  rcases hgc.strictMonoOn_of_injOn_Icc' hab.le hgi with hm | hm
  · have hlt := hm ha hb hab
    refine ⟨g a, g b, (hgS ha).1, hlt, (hgS hb).2, ?_⟩
    rw [hgc.image_Ioo_of_strictMonoOn hab.le hm, arcInt_sub hlt]
  · have hlt := hm ha hb hab
    refine ⟨g b, g a, (hgS hb).1, hlt, (hgS ha).2, ?_⟩
    rw [hgc.image_Ioo_of_strictAntiOn hab.le hm, arcInt_sub hlt]

end IGBlueprint.Lib.N30_1BankShrink
