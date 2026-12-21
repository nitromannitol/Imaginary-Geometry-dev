import InteractingSLE.Foundations.Complex.Kernel
import QuantumZipper.Proofs.Complex.KernelBasic
import Mathlib.Analysis.Calculus.Deriv.Star
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Metric Topology Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper.CA InteractingSLE

/-- A conjugation-invariant proper domain which is simply connected
has a normalized symmetric Riemann parametrization at zero. -/
theorem symmetric_disk {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hsc : IsSimplyConnected U) (hne : U ≠ univ) (h0 : 0∈U)
    (hsym : MapsTo conj U U) :
    ∃ L : ℂ → ℂ, BijOn L (ball 0 1) U ∧ DifferentiableOn ℂ L (ball 0 1) ∧
      L 0=0 ∧ 0<deriv L 0 ∧ ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z) := by
  obtain ⟨L,hL,hL0,hpos⟩ := exists_isConformalBijection_ball_onto ho ⟨⟨0,h0⟩,hc⟩ hsc hne h0
  obtain ⟨hLd,hLm,hLi,hLs⟩ := hL
  let R := conj ∘ L ∘ conj
  have hbar : MapsTo conj (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.mp hz
  have hRd : DifferentiableOn ℂ R (ball 0 1) := by
    intro z hz
    have h := (hLd.differentiableAt (isOpen_ball.mem_nhds (hbar hz))).conj_conj
    rw [conj_conj] at h
    exact h.differentiableWithinAt
  have hRi : InjOn R (ball 0 1) := by
    intro z hz w hw he
    have h := congrArg conj he
    simp only [R,Function.comp_apply,conj_conj] at h
    have hh := congrArg conj (hLi (hbar hz) (hbar hw) h)
    simpa using hh
  have hRm : MapsTo R (ball 0 1) U := hsym.comp (hLm.comp hbar)
  have hRs : SurjOn R (ball 0 1) U := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hLs (hsym hz)
    exact ⟨conj w,hbar hw,by simp [R,he]⟩
  have hR0 : R 0=L 0 := by simp [R,hL0]
  have h00 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hRder : deriv R 0=deriv L 0 := by
    have h := (hLd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt.conj_conj
    rw [map_zero] at h
    change deriv R 0=deriv L 0
    rw [h.deriv]
    exact conj_eq_iff_im.mpr (Complex.pos_iff.mp hpos).2.symm
  have heq : EqOn L R (ball 0 1) := Kernel.eqOn_of_image_eq_of_deriv_pos hLd hLi hRd hRi
    (show L '' ball 0 1=R '' ball 0 1 from (hLm.image_subset.antisymm hLs).trans
      (hRm.image_subset.antisymm hRs).symm) hR0.symm hpos (by rw [hRder]; exact hpos)
  refine ⟨L,⟨hLm,hLi,hLs⟩,hLd,hL0,hpos,?_⟩
  intro z hz
  simpa [R] using heq (hbar hz)

/-- A normalized symmetric univalent disk map preserves the open upper
half of its source. -/
theorem symmetric_disk_upper {L : ℂ → ℂ}
    (hd : DifferentiableOn ℂ L (ball 0 1)) (hi : InjOn L (ball 0 1))
    (hp : 0<deriv L 0) (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z)) :
    MapsTo L (ball (0:ℂ) 1 ∩ QuantumZipper.H) QuantumZipper.H := by
  let A := ball (0:ℂ) 1 ∩ QuantumZipper.H
  have hc : IsPreconnected A := ((convex_ball (0:ℂ) 1).inter
    (convex_halfSpace_im_gt 0)).isPreconnected
  have hbar : MapsTo conj (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.mp hz
  have hn (z : ℂ) (hz : z∈A) : (L z).im≠0 := by
    intro h
    have he := hi (hbar hz.1) hz.1 ((hs z hz.1).trans (conj_eq_iff_im.mpr h))
    exact (ne_of_gt (show 0<z.im from hz.2)) (conj_eq_iff_im.mp he)
  have hreal (z : ℂ) (hz : z∈ball (0:ℂ) 1) (h : z.im=0) : (L z).im=0 := by
    have he := hs z hz
    rw [conj_eq_iff_im.mpr h] at he
    exact conj_eq_iff_im.mp he.symm
  intro x hx
  by_contra h
  have hxneg : (L x).im<0 := lt_of_le_of_ne (le_of_not_gt h) (hn x hx)
  have hneg : ∀ z∈A,(L z).im<0 := by
    intro z hz
    by_contra hz'
    have hcont : ContinuousOn (fun z=>(L z).im) A :=
      continuous_im.comp_continuousOn (hd.continuousOn.mono inter_subset_left)
    obtain ⟨y,hy,he⟩ := hc.intermediate_value hx hz hcont ⟨hxneg.le,le_of_not_gt hz'⟩
    exact hn y hy he
  have hm : MapsTo (fun z=>-L z) A QuantumZipper.H := by
    intro z hz
    change 0<(-L z).im
    rw [neg_im]
    exact neg_pos.mpr (hneg z hz)
  obtain ⟨d,hd0,hder⟩ := N4_6PositiveReal.reflected_deriv_positive (x:=0) (r:=1) zero_lt_one
    (by simpa using hd.neg) (fun z hz hz0=>by simp [hreal z (by simpa using hz) hz0])
    (by simpa using hm) (fun z hz w hw he=>hi (by simpa using hz.1) (by simpa using hw.1) (neg_injective he))
  have hD : -(deriv L 0)=(d:ℂ) := by simpa [deriv.neg] using hder
  have hN : 0< -(deriv L 0) := hD.symm ▸ (Complex.pos_iff.mpr ⟨by simpa using hd0,by simp⟩ : 0<(d:ℂ))
  exact (not_lt_of_ge (neg_nonpos.mpr hp.le)) hN

end IGBlueprint.Lib.N62_4
