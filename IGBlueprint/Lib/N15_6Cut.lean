import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N9_8D

/-!
# Node 15.6: dilations of the half-plane and cut-off charts

The contiguous block `### Dilations of the half-plane` of `N15_6Q` (from `dil_pt` through `image_cut`,
with its local variables), moved verbatim with unchanged namespace, names, types and bodies, so that
it is available below `N15_6P` and its later imports. `N15_6Q` imports it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_6P

open IGBlueprint IGBlueprint.Lib

/-! ### Dilations of the half-plane -/

theorem dil_pt (r : ℝ) (z : ℂ) : dilation r (pt z) = pt ((r : ℂ) * z) := rfl

theorem dil_half {r : ℝ} (hr : 0 < r) : BijOn (dilation r) half half := by
  refine ⟨?_, (N61_1.dilation_injective hr.ne').injOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(r : ℂ) * z, ?_, rfl⟩
    show 0 < ((r : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hr hz
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨pt (w / r), ⟨w / r, ?_, rfl⟩, ?_⟩
    · show 0 < (w / (r : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos hw hr
    · rw [dil_pt]
      congr 1
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp

theorem dil_closure {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) (closure half) (closure half) :=
  fun z hz => closure_mono (dil_half hr).mapsTo.image_subset
    (image_closure_subset_closure_image (N17_2Rev.continuous_dilation hr) ⟨z, hz, rfl⟩)

open scoped Classical in
/-- The chart precomposed with a dilation, cut off outside `closure half`. -/
def cut (f : SphereMap) (r : ℝ) : SphereMap :=
  fun z => if z ∈ closure half then f (dilation r z) else pole

variable {f : SphereMap} {r : ℝ}

theorem cut_eq {z : Sph} (hz : z ∈ closure half) : cut f r z = f (dilation r z) := by
  simp only [cut, if_pos hz]

theorem cut_off {z : Sph} (hz : z ∉ closure half) : cut f r z = pole := by
  simp only [cut, if_neg hz]

theorem eqOn_cut : EqOn (cut f r) (f ∘ dilation r) (closure half) := fun _ hz => cut_eq hz

theorem pt0_mem : pt 0 ∈ closure half := by
  have h := N9_8.realPt_mem_closure_half 0
  rwa [realPt, Complex.ofReal_zero] at h

theorem stripChart_cut {U : Region} {x y : Sph} (hf : StripChart f U x y) (hr : 0 < r) :
    StripChart (cut f r) U x y := by
  obtain ⟨⟨⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩, hx, hy⟩, hinj⟩ := hf
  have hE : EqOn (cut f r) (f ∘ dilation r) half := eqOn_cut.mono subset_closure
  have hD := dil_half hr
  have hDc := N17_2Rev.continuous_dilation hr
  refine ⟨⟨⟨⟨hRh, hRU, (hbij.comp hD).congr hE.symm,
    (hcont.comp hDc.continuousOn hD.mapsTo).congr hE, ?_⟩,
    (hcl.comp hDc.continuousOn (dil_closure hr)).congr eqOn_cut⟩, ?_, ?_⟩,
    (hinj.comp (N61_1.dilation_injective hr.ne').injOn (dil_closure hr)).congr eqOn_cut.symm⟩
  · intro z hz hne
    have hz' : pt ((r : ℂ) * z) ∈ half := hD.mapsTo hz
    have hne' : f (pt ((r : ℂ) * z)) ≠ pole := by
      rwa [cut_eq (subset_closure hz)] at hne
    have hm : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) z := by fun_prop
    have hd := (hdiff _ hz' hne').comp z hm
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [N4_5.isOpen_QH.mem_nhds (N4_5.mem_H_of_pt hz)] with w hw
    show value (cut f r (pt w)) = value (f (pt ((r : ℂ) * w)))
    rw [cut_eq (subset_closure (N4_5.pt_mem_half hw))]
    rfl
  · rw [cut_eq pt0_mem, dil_pt, mul_zero]
    exact hx
  · rw [cut_eq N17_2Chart.pole_mem]
    exact hy

theorem image_cut (hr : 0 < r) (s : Side) : cut f r '' s.physicalRay = f '' s.physicalRay := by
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨realPt (r * t), ⟨r * t, ?_, rfl⟩, ?_⟩
    · have h : 0 < s.sign * t := ht
      show 0 < s.sign * (r * t)
      have : s.sign * (r * t) = r * (s.sign * t) := by ring
      rw [this]
      exact mul_pos hr h
    · rw [cut_eq (N9_8.realPt_mem_closure_half t), N61_1.dilation_realPt]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨realPt (t / r), ⟨t / r, ?_, rfl⟩, ?_⟩
    · have h : 0 < s.sign * t := ht
      show 0 < s.sign * (t / r)
      rw [← mul_div_assoc]
      exact div_pos h hr
    · rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt,
        mul_div_cancel₀ t hr.ne']

end IGBlueprint.Lib.N15_6P
