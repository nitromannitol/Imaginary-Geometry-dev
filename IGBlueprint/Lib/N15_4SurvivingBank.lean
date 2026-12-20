import IGBlueprint.Lib.N4_1ClosedInverseRealContact
import InteractingSLE.WangWu.ReverseContactBdryChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N15_4
open InteractingSLE MartChar.RealFlow
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- A stopping hull in a disk leaves an open left bank containing the
original opening. The inverse chart on this bank is strictly increasing,
real, and stays completely outside that disk. -/
theorem surviving_bank {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {t r x s : ℝ}
    (ht : 0 ≤ t) (hr : 0<r) (hrs : r<s) (hsx : s<x)
    (hHull : closure (fwdHull W t)⊆closedBall 0 r)
    {F : ℂ→ℂ} (hF : ContinuousOn F Hbar) (hFe : EqOn F (fwdMapInv W t) H) :
    let p₀ := (fwdMap W t ((-x:ℝ):ℂ)).re
    let b := (fwdMap W t ((-s:ℝ):ℂ)).re
    p₀<b ∧ b<0 ∧ b≤ -rightImg (fun s=> -W s) 0 t-W t ∧ F b=(-s:ℝ) ∧ F p₀=(-x:ℝ) ∧
      (∀ q ≤ b,∃ y≤ -s,F q=(y:ℂ) ∧ fwdMap W t y=(q:ℂ)) ∧
      StrictMonoOn (fun q : ℝ=>(F q).re) (Iic b) := by
  intro p₀ b
  have hs0 : 0<s := hr.trans hrs
  have hx0 : 0<x := hs0.trans hsx
  have hclear (y : ℝ) (hy : y≤ -s) : (y:ℂ)∉closure (fwdHull W t) := by
    intro hK
    have h := hHull hK
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)] at h
    linarith
  have halive (y : ℝ) (hy : y≤ -s) : ∃ v, QuantumZipper.IsForwardSol W (y:ℂ) t v :=
    Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht (hclear y hy) (by linarith)
  obtain ⟨v,hv⟩ := halive (-x) (by linarith)
  obtain ⟨u,hu⟩ := halive (-s) le_rfl
  have hpb : p₀<b := WangWu.re_fwdMap_lt_re_fwdMap hW hW0 ht (by linarith : -x< -s) (Or.inr (by linarith)) hv hu
  have hb0 : b<0 := by
    change (fwdMap W t ((-s:ℝ):ℂ)).re<0
    rw [fwdMap_eq_of_isForwardSol hW hu ⟨ht,le_rfl⟩]
    exact QuantumZipper.re_neg_isForwardSol_real hW ht hu (by rw [hW0]; linarith) t ⟨ht,le_rfl⟩
  have hbbound : b≤ -rightImg (fun s=> -W s) 0 t-W t := WangWu.re_fwdMap_le_neg_rightImg hW hW0 ht (by linarith) hu
  have hbg : fwdMap W t ((-s:ℝ):ℂ)=(b:ℂ) := by
    apply Complex.ext
    · simp [b]
    · rw [fwdMap_eq_of_isForwardSol hW hu ⟨ht,le_rfl⟩]
      simp [im_eq_zero_of_isForwardSol_real hW hu ⟨ht,le_rfl⟩]
  have hbF0 := IGBlueprint.Lib.N4_1.closed_inverse_at_surviving_real hW hW0 ht hFe hF hu hbg
  have hp₀g : fwdMap W t ((-x:ℝ):ℂ)=(p₀:ℂ) := by
    apply Complex.ext
    · simp [p₀]
    · rw [fwdMap_eq_of_isForwardSol hW hv ⟨ht,le_rfl⟩]
      simp [im_eq_zero_of_isForwardSol_real hW hv ⟨ht,le_rfl⟩]
  have hp₀F := IGBlueprint.Lib.N4_1.closed_inverse_at_surviving_real hW hW0 ht hFe hF hv hp₀g
  have hbF (q : ℝ) (hq : q ≤ b) : ∃ y≤ -s,F q=(y:ℂ) ∧ fwdMap W t y=(q:ℂ) := by
    obtain ⟨y,hy,⟨u,hu⟩,he⟩ := Aux10.exists_eq_of_le hW hW0 ht (show -s<0 by linarith) hclear hq
    exact ⟨y,hy,IGBlueprint.Lib.N4_1.closed_inverse_at_surviving_real hW hW0 ht hFe hF hu he,he⟩
  refine ⟨hpb,hb0,hbbound,hbF0,hp₀F,hbF,?_⟩
  intro q hq q' hq' hlt
  obtain ⟨y,hy,he,hg⟩ := hbF q hq
  obtain ⟨y',hy',he',hg'⟩ := hbF q' hq'
  change (F q).re<(F q').re
  rw [he,he',Complex.ofReal_re,Complex.ofReal_re]
  by_contra! h
  rcases h.eq_or_lt with h | h
  · rw [←h,hg'] at hg
    exact hlt.ne (Complex.ofReal_injective hg.symm)
  · obtain ⟨v,hv⟩ := halive y hy
    obtain ⟨v',hv'⟩ := halive y' hy'
    have horder := WangWu.re_fwdMap_lt_re_fwdMap hW hW0 ht h (Or.inr (by linarith)) hv' hv
    rw [hg,hg',Complex.ofReal_re,Complex.ofReal_re] at horder
    exact hlt.not_gt horder

end IGBlueprint.Lib.N15_4
