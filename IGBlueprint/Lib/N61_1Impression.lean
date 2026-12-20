import IGBlueprint.Lib.N61_1W
import InteractingSLE.WangWu.ReverseContactBdry

/-! A nonzero force image has real impression. If its impression is an
exposed point, it must be the original mark. This uses the actual
infimum or supremum in the geometric force image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open QuantumZipper (fwdMap fwdMapInv)
local notation "HH" => QuantumZipper.H

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ}
  (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W)
  (h0 : W 0 = 0) (ht : 0 ≤ t)

include hη hW h0 ht

theorem impression_limit {S : Set ℝ} {z : ℝ}
    (hz : z ∈ closure (bmap W t '' (S ∩ alive W t))) :
    ∃ r ∈ closure S, extendFrom HH (fwdMapInv W t) (z : ℂ) = (r : ℂ) ∧
      (r ∈ alive W t → bmap W t r = z) := by
  let F := fun u : ℝ => extendFrom HH (fwdMapInv W t) (u : ℂ)
  have hc : Continuous F := (hη.hasBdryLimits hW h0 ht).continuousOn.comp_continuous
    Complex.continuous_ofReal (fun u => show 0 ≤ (u : ℂ).im by simp)
  let C := {u : ℝ | (F u).im = 0} ∩ (fun u => (F u).re) ⁻¹' closure S
  have hC : IsClosed C :=
    (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
      (isClosed_closure.preimage (Complex.continuous_re.comp hc))
  have hsub : bmap W t '' (S ∩ alive W t) ⊆ C := by
    rintro _ ⟨x,⟨hx,v,hv⟩,rfl⟩
    have hh : F (bmap W t x) = (x : ℂ) :=
      InteractingSLE.Theorem14.WalkNorm.extendFrom_fwdMap_real hη hW h0 ht hv
    simp only [C,mem_inter_iff,mem_preimage,mem_setOf_eq,hh,Complex.ofReal_re,
      Complex.ofReal_im,true_and]
    exact subset_closure hx
  have hz' := closure_minimal hsub hC hz
  have he : F z = ((F z).re : ℂ) := Complex.ext (by simp) (by
    rw [Complex.ofReal_im]; exact hz'.1)
  refine ⟨(F z).re,hz'.2,he,?_⟩
  rintro ⟨v,hv⟩
  have hh := InteractingSLE.WangWu.eq_of_extendFrom_eq_of_isForwardSol hW h0 ht hv hη
    (show 0 ≤ (z : ℂ).im by simp) he
  rw [bmap,InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht,le_rfl⟩,← hh,Complex.ofReal_re]

theorem impression_right (m : ℝ) {z : ℝ} (hne : z ≠ 0)
    (hz : z = sInf (bmap W t '' (Ioi m ∩ alive W t))) :
    ∃ r : ℝ, extendFrom HH (fwdMapInv W t) (z : ℂ) = (r : ℂ) ∧
      (r ∈ alive W t → r = m) := by
  let S := bmap W t '' (Ioi m ∩ alive W t)
  have hS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hne (hz.trans (by change sInf S = 0; rw [h,Real.sInf_empty]))
  have hb : BddBelow S := by
    by_contra h
    exact hne (hz.trans (Real.sInf_of_not_bddBelow h))
  obtain ⟨r,hr,hF,hbmap⟩ := impression_limit hη hW h0 ht
    (S := Ioi m) (z := z) (hz.symm ▸ csInf_mem_closure hS hb)
  rw [closure_Ioi] at hr
  refine ⟨r,hF,fun ha => le_antisymm (le_of_not_gt ?_) hr⟩
  intro hmr
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_Ioi.inter (isOpen_alive hW ht)).mem_nhds
    ⟨hmr,ha⟩)
  obtain ⟨x,hlx,hxr⟩ := exists_between hlu.1
  have hx : x ∈ Ioo l u := ⟨hlx,hxr.trans hlu.2⟩
  have he := strictMonoOn_bmap hW ht (convex_Ioo l u) (hsub.trans inter_subset_right) hx hlu hxr
  rw [hbmap ha,hz] at he
  exact (not_lt.mpr (csInf_le hb ⟨x,hsub hx,rfl⟩)) he

theorem impression_left (m : ℝ) {z : ℝ} (hne : z ≠ 0)
    (hz : z = sSup (bmap W t '' (Iio m ∩ alive W t))) :
    ∃ r : ℝ, extendFrom HH (fwdMapInv W t) (z : ℂ) = (r : ℂ) ∧
      (r ∈ alive W t → r = m) := by
  let S := bmap W t '' (Iio m ∩ alive W t)
  have hS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hne (hz.trans (by change sSup S = 0; rw [h,Real.sSup_empty]))
  have hb : BddAbove S := by
    by_contra h
    exact hne (hz.trans (Real.sSup_of_not_bddAbove h))
  obtain ⟨r,hr,hF,hbmap⟩ := impression_limit hη hW h0 ht
    (S := Iio m) (z := z) (hz.symm ▸ csSup_mem_closure hS hb)
  rw [closure_Iio] at hr
  refine ⟨r,hF,fun ha => le_antisymm hr (le_of_not_gt ?_)⟩
  intro hmr
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_Iio.inter (isOpen_alive hW ht)).mem_nhds
    ⟨hmr,ha⟩)
  obtain ⟨x,hrx,hxu⟩ := exists_between hlu.2
  have hx : x ∈ Ioo l u := ⟨hlu.1.trans hrx,hxu⟩
  have he := strictMonoOn_bmap hW ht (convex_Ioo l u) (hsub.trans inter_subset_right) hlu hx hrx
  rw [hbmap ha,hz] at he
  exact (not_lt.mpr (le_csSup hb ⟨x,hsub hx,rfl⟩)) he

end IGBlueprint.Lib.N61_1
