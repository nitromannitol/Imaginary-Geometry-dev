import IGBlueprint.Lib.N3_2BankTransitionCut
import InteractingSLE.Spec.Sec7.Lemma71POrient
import InteractingSLE.Spec.Supplement.BHMeanReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper Sec7 Lemma71O

/-- The real transition values of an interval of exposed bank have
one sign when its landings avoid the active tip. The sign is inherited
from the actual untouched real anchor in that same interval. -/
theorem transition_bank_sign {W : ℝ→ℝ} {η : ℝ→ℂ}
    (htr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0=0)
    {t : ℝ} (ht : 0≤t) {c : Chart} (hc : c.IsConformal)
    (hsub : (c.dom:Set ℂ)⊆H\fwdHull W t)
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hland : ∀ x∈I,∃ p : ℂ,p∉H\fwdHull W t ∧ p≠η t ∧
      Tendsto c.2.1 (𝓝[H] (x:ℂ)) (𝓝 p))
    {a s : ℝ} (ha : a∈I)
    (hanchor : ∃ u : ℝ,0<s*u ∧
      Tendsto (fun z=>fwdMap W t (c.2.1 z)) (𝓝[H] (a:ℂ)) (𝓝 (u:ℂ))) :
    ∀ x∈I,∃ v : ℝ,0<s*v ∧
      Tendsto (fun z=>fwdMap W t (c.2.1 z)) (𝓝[H] (x:ℂ)) (𝓝 (v:ℂ)) := by
  let T := fun z=>fwdMap W t (c.2.1 z)
  let E := extendFrom H T
  have hlim (x : ℝ) (hx : x∈I) : Tendsto T (𝓝[H] (x:ℂ)) (𝓝 (E x)) ∧
      (E x).im=0 ∧ E x≠0 := by
    obtain ⟨p,hp,hpt,hL⟩ := hland x hx
    obtain ⟨v,hv,hFv,hT⟩ := exists_tendsto_fwdMap_comp htr hW hW0 ht hc hsub
      (mem_Hbar_of_im_eq_zero (by simp)) hL
    have he : E x=v := extendFrom_eq (closure_H ▸ mem_Hbar_of_im_eq_zero (by simp)) hT
    refine ⟨he.symm ▸ hT,he.symm ▸ im_eq_zero_of_land hW hW0 ht hv hFv hp,?_⟩
    intro hn
    rw [he] at hn
    rw [hn,ZhanGT4.extendFrom_zero_eq htr hW hW0 ht] at hFv
    exact hpt hFv.symm
  have hcont : ContinuousOn (fun x : ℝ=>s*(E x).re) I := by
    intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hIo x hx
    have hconf := isRealBoundaryConformal_extendFrom hc rfl hsub
      (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW ht)
      (QuantumZipper.FwdHolo.injOn_fwdMap hW ht)
      (QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht) (x:=x) (r:=r) (by
        intro z hz hz0
        have he : z=(z.re:ℂ) := eq_ofReal_re_of_im_eq_zero hz0
        rw [he] at hz ⊢
        have hzi : z.re∈I := hball (by simpa [mem_ball,dist_ofReal_ofReal] using hz)
        exact ⟨E z.re,(hlim _ hzi).2.1,(hlim _ hzi).1⟩)
    obtain ⟨d,hd,hder⟩ := Lemma71P.hasDerivAt_re_of_isRealBoundaryConformal hconf hr
    exact (hder.const_mul s).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hua⟩ := hanchor
  have haEq : E a=(u:ℂ) := by
    letI := nhdsWithin_H_ofReal_neBot a
    exact tendsto_nhds_unique (hlim a ha).1 hua
  have haPos : 0<s*(E a).re := by simpa [haEq] using hu
  have hs : s≠0 := fun h=>by simp [h] at hu
  have hne (x : ℝ) (hx : x∈I) : s*(E x).re≠0 := by
    apply mul_ne_zero hs
    intro hz
    exact (hlim x hx).2.2 (Complex.ext hz (by simpa using (hlim x hx).2.1))
  intro x hx
  have hpos : 0<s*(E x).re := by
    by_contra hneg
    have hz : (0:ℝ)∈(fun x : ℝ=>s*(E x).re) '' I :=
      (hIc.image _ hcont).ordConnected.out (mem_image_of_mem _ hx) (mem_image_of_mem _ ha)
        ⟨le_of_not_gt hneg,haPos.le⟩
    obtain ⟨b,hb,he⟩ := hz
    exact hne b hb he
  refine ⟨(E x).re,hpos,?_⟩
  rw [←eq_ofReal_re_of_im_eq_zero (hlim x hx).2.1]
  exact (hlim x hx).1

end IGBlueprint.Lib.N3_2
