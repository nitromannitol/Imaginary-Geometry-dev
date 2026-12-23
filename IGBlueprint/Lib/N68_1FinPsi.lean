import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N56_9FinMap
import InteractingSLE.Foundations.Complex.DerivLog
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# Node 68.1: the chart of the cell in the disc

`F` is a chart of a cell in the half-plane which takes `q` to `u`. In the discs around `q` and `u` it is a map `psi` which fixes `0`.
`exists_log`: `psi z = z * exp (L z)` with `L` continuous on the plane and holomorphic in the open disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd hd_dh dh_im diskToHalf_pt sub_star_ne sub_star_ne')
open IGBlueprint.Lib.N47_2Fin (roundIn_pt roundIn_self continuousOn_roundIn dth_roundIn pole_cdisc mem_cdisc mem_chalf injOn_roundIn norm_hd norm_hd_lt)

/-- The chart `F` of a cell in the half-plane, which takes `q` to `u`. -/
structure Cht (F : SphereMap) (U : Region) (q u : ℂ) : Prop where
  strip : StripChart F U (F (pt 0)) (F pole)
  sub : U ⊆ half
  hq : q ∈ H
  hu : u ∈ H
  at' : F (pt q) = pt u

variable {F : SphereMap} {U : Region} {q u : ℂ}

/-- The chart in the discs. -/
def psi (F : SphereMap) (q u : ℂ) (z : ℂ) : ℂ := value (roundIn u (F (diskToHalf q (pt z))))

theorem dth_cl (hq : q ∈ H) {z : ℂ} (hz : ‖z‖ ≤ 1) : diskToHalf q (pt z) ∈ closure half := N47_2Fin.dth_mem hq hz

theorem dth_half (hq : q ∈ H) {z : ℂ} (hz : ‖z‖ < 1) : diskToHalf q (pt z) = pt (dh q z) ∧ dh q z ∈ H := by
  have h1 : z ≠ 1 := fun e => by rw [e] at hz; simp at hz
  refine ⟨diskToHalf_pt h1, ?_⟩
  show 0 < (dh q z).im
  rw [dh_im]
  have h2 : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  exact div_pos (mul_pos hq (by linarith)) (Complex.normSq_pos.2 (sub_ne_zero.2 h1.symm))

namespace Cht

variable (h : Cht F U q u)
include h

theorem fmap : MapsTo F (closure half) (closure half) := fun x hx => by
  have h1 : F x ∈ closure (F '' half) := h.strip.1.1.2.image_closure ⟨x, hx, rfl⟩
  rw [h.strip.1.1.1.2.2.1.image_eq] at h1
  exact closure_mono h.sub h1

theorem fhalf : MapsTo F half half := fun _ hx => h.sub (h.strip.1.1.1.2.2.1.mapsTo hx)

theorem psi_pt {z : ℂ} (hz : ‖z‖ ≤ 1) : pt (psi F q u z) = roundIn u (F (diskToHalf q (pt z))) :=
  N59_2Fin.pt_value fun e => pole_cdisc (e ▸ (dth_roundIn h.hu (h.fmap (dth_cl h.hq hz))).1)

theorem psi_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖psi F q u z‖ ≤ 1 :=
  mem_cdisc.1 (h.psi_pt hz ▸ (dth_roundIn h.hu (h.fmap (dth_cl h.hq hz))).1)

/-- Back to the half-plane. -/
theorem psi_dth {z : ℂ} (hz : ‖z‖ ≤ 1) : diskToHalf u (pt (psi F q u z)) = F (diskToHalf q (pt z)) := by
  rw [h.psi_pt hz]; exact (dth_roundIn h.hu (h.fmap (dth_cl h.hq hz))).2

theorem psi_cont : ContinuousOn (psi F q u) (closedBall 0 1) := by
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz => mem_closedBall_zero_iff.1 hz
  refine ContinuousOn.comp (t := closure disc) (fun x hx => (N59_2Fin.continuousAt_value' fun e => pole_cdisc (e ▸ hx)).continuousWithinAt) ?_
    fun z hz => (dth_roundIn h.hu (h.fmap (dth_cl h.hq (h1 z hz)))).1
  refine (continuousOn_roundIn h.hu).comp (h.strip.1.1.2.comp ?_ fun z hz => dth_cl h.hq (h1 z hz)) fun z hz => h.fmap (dth_cl h.hq (h1 z hz))
  exact ((N59_2Fin.continuous_diskToHalf q h.hq).comp OnePoint.continuous_coe).continuousOn

theorem psi_inj : InjOn (psi F q u) (closedBall 0 1) := fun x hx y hy e => by
  have hx' := mem_closedBall_zero_iff.1 hx
  have hy' := mem_closedBall_zero_iff.1 hy
  have h1 := h.psi_dth hx'
  rw [e, h.psi_dth hy'] at h1
  exact OnePoint.coe_injective (N47_2Fin.injOn_dth h.hq (mem_cdisc.2 hx') (mem_cdisc.2 hy') (h.strip.2 (dth_cl h.hq hy') (dth_cl h.hq hx') h1).symm)

theorem psi_zero : psi F q u 0 = 0 := by
  have h1 := h.psi_pt (z := 0) (by simp)
  have h2 : diskToHalf q (pt 0) = pt q := by
    rw [(dth_half h.hq (z := 0) (by simp)).1]; unfold dh; simp
  rw [h2, h.at', roundIn_self h.hu] at h1
  exact OnePoint.coe_injective h1

theorem psi_eq {z : ℂ} (hz : ‖z‖ < 1) : psi F q u z = hd u (localCoord F (dh q z)) ∧ localCoord F (dh q z) ∈ H := by
  obtain ⟨h1, h2⟩ := dth_half h.hq hz
  have h3 : F (pt (dh q z)) ∈ half := h.fhalf ⟨_, h2, rfl⟩
  have h4 : F (pt (dh q z)) = pt (localCoord F (dh q z)) := (N59_2Fin.pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ h3)).symm
  have h5 : localCoord F (dh q z) ∈ H := N4_5.mem_H_of_pt (h4 ▸ h3)
  refine ⟨?_, h5⟩
  show value (roundIn u (F (diskToHalf q (pt z)))) = _
  rw [h1, h4, roundIn_pt h.hu (le_of_lt h5)]; rfl

theorem psi_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖psi F q u z‖ < 1 := by
  obtain ⟨e, h1⟩ := h.psi_eq hz
  rw [e]; exact norm_hd_lt h.hu h1

theorem psi_diff : DifferentiableOn ℂ (psi F q u) (ball 0 1) := fun z hz => by
  have hz' := mem_ball_zero_iff.1 hz
  obtain ⟨h1, h2⟩ := dth_half h.hq hz'
  obtain ⟨-, h3⟩ := h.psi_eq hz'
  have hz1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 fun e => by rw [← e] at hz'; simp at hz'
  have hF : F (pt (dh q z)) ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h.fhalf ⟨_, h2, rfl⟩)
  have d1 : DifferentiableAt ℂ (dh q) z := by unfold dh; fun_prop (disch := assumption)
  have d2 : DifferentiableAt ℂ (localCoord F) (dh q z) := h.strip.1.1.1.2.2.2.2 _ ⟨_, h2, rfl⟩ hF
  have d3 : DifferentiableAt ℂ (hd u) (localCoord F (dh q z)) := by
    have h4 : localCoord F (dh q z) - star u ≠ 0 := sub_star_ne' h.hu (subset_closure h3)
    unfold hd; fun_prop (disch := assumption)
  have d4 : DifferentiableAt ℂ (fun w => hd u (localCoord F (dh q w))) z := DifferentiableAt.comp (g := hd u) z d3 (DifferentiableAt.comp (g := localCoord F) z d2 d1)
  refine (d4.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (h.psi_eq (mem_ball_zero_iff.1 hw)).1

/-- **The logarithm of the chart.** -/
theorem exists_log : ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧ DifferentiableOn ℂ L (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, psi F q u z = z * Complex.exp (L z) := by
  set g := dslope (psi F q u) 0 with hg
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have h0' : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ one_pos
  have hd0 : DifferentiableAt ℂ (psi F q u) 0 := h.psi_diff.differentiableAt h0
  have g1 : ContinuousOn g (closedBall 0 1) := (continuousOn_dslope h0').2 ⟨h.psi_cont, hd0⟩
  have g2 : DifferentiableOn ℂ g (ball 0 1) := (Complex.differentiableOn_dslope h0).2 h.psi_diff
  have g3 : ∀ z, psi F q u z = z * g z := fun z => by
    have := sub_smul_dslope (psi F q u) 0 z
    rw [h.psi_zero, sub_zero, sub_zero] at this; exact this.symm
  have g4 : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0 := fun z hz e => by
    by_cases hz0 : z = 0
    · rw [hz0, hg, dslope_same] at e
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.psi_diff (h.psi_inj.mono ball_subset_closedBall) (mem_ball_self one_pos) e
    · have h1 := g3 z
      rw [e, mul_zero, ← h.psi_zero] at h1
      exact hz0 (h.psi_inj hz (mem_closedBall_self zero_le_one) h1)
  -- the retraction onto the closed disc
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖ : ℝ)⁻¹ : ℂ) * z with hr
  have hm : ∀ z : ℂ, (0 : ℝ) < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have r1 : Continuous r := by
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun z => ?_) continuous_id
    exact_mod_cast (hm z).ne'
  have r2 : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, hr]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm z)]
    rw [inv_mul_le_iff₀ (hm z), mul_one]; exact le_max_right _ _
  have r3 : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    have h1 : max 1 ‖z‖ = 1 := max_eq_left (mem_closedBall_zero_iff.1 hz)
    simp only [hr, h1]; simp
  obtain ⟨L, l1, l2⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℂ) (U := univ) (by have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty; exact SimplyConnectedSpace.ofContractible _) isOpen_univ (g := g ∘ r)
    (g1.comp_continuous r1 r2).continuousOn (by rintro ⟨z, -, e⟩; exact g4 _ (r2 z) e)
  have l3 : ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (L z) = g z := fun z hz => by
    have := l2 (mem_univ z); simp only [Function.comp, r3 z hz] at this; exact this
  refine ⟨L, l1.mono (subset_univ _), ?_, fun z hz => by rw [l3 z hz]; exact g3 z⟩
  exact InteractingSLE.differentiableOn_of_continuousOn_of_exp_eq isOpen_ball (l1.mono (subset_univ _)) g2 fun z hz => l3 z (ball_subset_closedBall hz)

end Cht

end IGBlueprint.Lib.N68_1Fin
