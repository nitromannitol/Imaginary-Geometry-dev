import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.RadSewC
import QuantumZipper.Proofs.Complex.KoebeBasic
import Mathlib.Topology.Algebra.Module.LocallyConvex

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- Extend a nonvanishing continuous function on the closed disk to
a continuous logarithm there, with a prescribed branch at zero. -/
theorem exists_log_closedDisk {F : ℂ → ℂ} (hc : ContinuousOn F (closure D))
    (hn : ∀ z ∈ closure D, F z ≠ 0) {c : ℂ} (h0 : Complex.exp c = F 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closure D) ∧ L 0 = c ∧
      ∀ z ∈ closure D, Complex.exp (L z) = F z := by
  classical
  have hclosed : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  letI : ContractibleSpace (closure D) := by rw [hclosed]; exact contractibleSpace_closedBall zero_le_one
  letI : LocallyPathConnectedSpace (closure D) := by rw [hclosed]; exact (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let x0 : closure D := ⟨0,subset_closure (mem_ball_self one_pos)⟩
  let f : C(closure D,ℂ) := ⟨fun x => F x,continuousOn_iff_continuous_restrict.1 hc⟩
  obtain ⟨g,⟨hg0,hge⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := x0) h0 (fun x => hn x x.2)
  let L : ℂ → ℂ := fun z => if hz : z ∈ closure D then g ⟨z,hz⟩ else 0
  have hL (z : closure D) : L z = g z := dif_pos z.2
  have hLc : ContinuousOn L (closure D) := by
    rw [continuousOn_iff_continuous_restrict]
    exact g.continuous.congr fun z => (hL z).symm
  refine ⟨L,hLc,(hL x0).trans hg0,fun z hz => ?_⟩
  rw [hL ⟨z,hz⟩]
  exact congrFun hge ⟨z,hz⟩

/-- The normalized radial ratio is continuous and zero-free on the
whole closed disk, including the center and all original accesses. -/
theorem radial_ratio_closed {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t) :
    let F := radialInv W t
    let R : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else F z/z
    ContinuousOn R (closure D) ∧ (∀ z ∈ closure D, R z ≠ 0) ∧
      DifferentiableOn ℂ R D ∧ R 0 = Complex.exp (-(t : ℝ)) := by
  let F := radialInv W t
  let R : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else F z/z
  have hW' : ContinuousOn (fun s : ℝ => W s.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have ⟨hRd,hRne⟩ := radialInv_quot hW'
  have hF0 : F 0 = 0 := radialInv_zero hW'
  have hFne (z : ℂ) (hz : z ∈ closure D) (hne : z ≠ 0) : F z ≠ 0 := by
    by_cases hzD : z ∈ D
    · exact radialInv_ne_zero hW' hzD hne
    · have hOpen (s : Set ℂ) (hs : s ⊆ D) (ho : IsOpen s) : IsOpen (F '' s) :=
        QuantumZipper.CA.isOpen_image_of_injOn' ho (hg.2.1.mono hs) (hg.2.2.1.injOn.mono hs)
      intro he
      exact RadSew.not_mem_image_of_frontier hg.1 hg.2.2.1.injOn hOpen hz hzD
        ⟨0,mem_ball_self one_pos,hF0.trans he.symm⟩
  refine ⟨?_,?_,hRd,?_⟩
  · intro z hz
    by_cases he : z = 0
    · subst z
      exact (hRd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.continuousWithinAt
    · have hdiv := (hg.1 z hz).div continuousWithinAt_id he
      refine hdiv.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds he)] with x hx
        exact if_neg hx
      · exact if_neg he
  · intro z hz
    by_cases he : z = 0
    · subst z
      exact hRne 0 (mem_ball_self one_pos)
    · change (if z = 0 then deriv F 0 else F z/z) ≠ 0
      rw [if_neg he]
      exact div_ne_zero (hFne z hz he) he
  · change (if (0 : ℂ) = 0 then deriv F 0 else F 0 / 0) = _
    rw [if_pos rfl,(radialInv_hasDerivAt_zero hW').deriv]

/-- The unique normalized continuous branch of the radial ratio
on the closed disk. -/
def radialCoverLog (W : Angle) (t : ℝ≥0) : ℂ → ℂ :=
  Classical.epsilon fun L => ContinuousOn L (closure D) ∧
    L 0 = (-(t : ℝ) : ℂ) ∧ ∀ z ∈ closure D,
      Complex.exp (L z) = if z = 0 then deriv (radialInv W t) 0 else radialInv W t z/z

theorem radialCoverLog_spec {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t) :
    ContinuousOn (radialCoverLog W t) (closure D) ∧ radialCoverLog W t 0 = (-(t : ℝ) : ℂ) ∧
      ∀ z ∈ closure D, Complex.exp (radialCoverLog W t z) =
        if z = 0 then deriv (radialInv W t) 0 else radialInv W t z/z := by
  obtain ⟨hRc,hRn,hRd,hR0⟩ := radial_ratio_closed hW hg
  exact Classical.epsilon_spec (exists_log_closedDisk hRc hRn hR0.symm)

/-- The inverse chart as an actual continuous map of the logarithmic
cover, with the branch fixed by the radial capacity at zero. -/
def radialCoverInv (W : Angle) (t : ℝ≥0) (z : ℂ) : ℂ :=
  z-Complex.I*radialCoverLog W t (Complex.exp (Complex.I*z))

/-- The lifted inverse disk chart in the exponential cover of the
punctured disk has an actual continuous extension to the closed
upper half-plane, is holomorphic and injective in the open half-plane,
and commutes with all integral deck translations. -/
theorem radialCoverInv_spec {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t) :
    let L := radialCoverInv W t
    ContinuousOn L {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ L H ∧
      MapsTo L {z | 0 ≤ z.im} {z | 0 ≤ z.im} ∧ MapsTo L H H ∧ InjOn L H ∧
      (∀ z : ℂ, 0 ≤ z.im → Complex.exp (Complex.I * L z) = radialInv W t (Complex.exp (Complex.I*z))) ∧
      ∀ (z : ℂ) (n : ℤ), L (z+2*π*n) = L z+2*π*n := by
  let F := radialInv W t
  let R : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else F z/z
  obtain ⟨hRc,hRn,hRd,hR0⟩ := radial_ratio_closed hW hg
  let g := radialCoverLog W t
  have ⟨hgc,hg0,hge⟩ := radialCoverLog_spec hW hg
  have hgd : DifferentiableOn ℂ g D := fun z hz =>
    (differentiableAt_of_exp_eq isOpen_ball hRd (hgc.mono subset_closure)
      (fun u hu => hge u (subset_closure hu)) hz).differentiableWithinAt
  let E : ℂ → ℂ := fun z => Complex.exp (Complex.I*z)
  have hEn (z : ℂ) : E z ≠ 0 := Complex.exp_ne_zero _
  have hEnorm (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by
    dsimp [E]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hEcl (z : ℂ) (hz : 0 ≤ z.im) : E z ∈ closure D :=
    by rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,hEnorm,Real.exp_le_one_iff]; linarith
  have hED (z : ℂ) (hz : z ∈ H) : E z ∈ D := by
    apply mem_ball_zero_iff.2
    rw [hEnorm,Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz
  have hEc : Continuous E := Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  have hEd : Differentiable ℂ E := ((differentiable_const _).mul differentiable_id).cexp
  let L : ℂ → ℂ := fun z => z-Complex.I*g (E z)
  have hLexp (z : ℂ) (hz : 0 ≤ z.im) : Complex.exp (Complex.I*L z) = F (E z) := by
    have he : Complex.I*(z-Complex.I*g (E z)) = Complex.I*z + g (E z) := by
      ring_nf
      simp [Complex.I_sq]
    change Complex.exp (Complex.I*(z-Complex.I*g (E z))) = _
    rw [he,Complex.exp_add,show Complex.exp (Complex.I*z) = E z from rfl,hge _ (hEcl z hz)]
    change E z * (if E z = 0 then deriv F 0 else F (E z)/E z) = _
    rw [if_neg (hEn z)]
    field_simp [hEn z]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_,hLexp,?_⟩
  · exact continuous_id.continuousOn.sub (continuousOn_const.mul
      (hgc.comp hEc.continuousOn (fun z hz => hEcl z hz)))
  · exact differentiableOn_id.sub ((differentiableOn_const _).mul
      (hgd.comp hEd.differentiableOn hED))
  · intro z hz
    have he := hLexp z hz
    have hnorm := congrArg norm he
    rw [show Complex.exp (Complex.I*L z) = E (L z) from rfl,hEnorm] at hnorm
    have hcl := RadSew.radialInv_mem_closure hW hg.1 (hEcl z hz)
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,← hnorm,Real.exp_le_one_iff] at hcl
    exact neg_nonpos.1 hcl
  · intro z hz
    have he := hLexp z hz.le
    have hnorm := congrArg norm he
    rw [show Complex.exp (Complex.I * L z) = E (L z) from rfl,hEnorm] at hnorm
    have hDom : F (E z) ∈ D := RadSew.radialInv_mem_D hW (hED z hz)
    have hh : Real.exp (-(L z).im) < 1 := by rw [hnorm]; exact mem_ball_zero_iff.1 hDom
    change 0 < (L z).im
    linarith [Real.exp_lt_one_iff.1 hh]
  · intro z hz u hu he
    change L z = L u at he
    have h1 := hLexp z hz.le
    have h2 := hLexp u hu.le
    rw [he,h2] at h1
    have hEU := hg.2.2.1.injOn (hED z hz) (hED u hu) h1.symm
    change z-Complex.I*g (E z) = u-Complex.I*g (E u) at he
    rw [hEU] at he
    linear_combination he
  · intro z n
    have hEeq : E (z+2*π*n) = E z := by
      change Complex.exp (Complex.I*(z+2*π*n)) = Complex.exp (Complex.I*z)
      rw [show Complex.I*(z+2*π*n) = Complex.I*z+(n : ℂ)*(2*π*Complex.I) by ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    change z+2*π*n-Complex.I*g (E (z+2*π*n)) = (z-Complex.I*g (E z))+2*π*n
    rw [hEeq]
    ring

end IGBlueprint.Lib.N23_1
