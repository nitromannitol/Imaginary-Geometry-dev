import IGBlueprint.Lib.N24_3DiskEnergy
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3

/-- Finite smooth gluing of local extensions on a compact set. The
normalizing denominator is positive on an open neighborhood of the
entire compact set, and the resulting function keeps its exact values. -/
theorem exists_smooth_compact_extension {K : Set ℂ} (hK : IsCompact K) {G : ℂ→ℝ}
    (hLocal : ∀ z∈K,∃ r>0,∃ g : ℂ→ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ball z r) ∧ EqOn g G (K∩ball z r)) :
    ∃ A : Set ℂ,IsOpen A ∧ K⊆A ∧ ∃ g : ℂ→ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g A ∧ EqOn g G K := by
  classical
  choose r hr g hg he using fun z : K=>hLocal z z.2
  let b (z : K) : ContDiffBump (z:ℂ) := ⟨r z/4,r z/2,div_pos (hr z) (by norm_num),by linarith [hr z]⟩
  have hcov : K⊆⋃ z : K,ball (z:ℂ) (r z/4) := by
    intro z hz
    exact mem_iUnion.2 ⟨⟨z,hz⟩,mem_ball_self (div_pos (hr ⟨z,hz⟩) (by norm_num))⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun z : K=>ball (z:ℂ) (r z/4))
    (fun _=>isOpen_ball) hcov
  let S (w : ℂ) := ∑ z∈T,b z w
  let N (w : ℂ) := ∑ z∈T,b z w*g z w
  have hB (z : K) : tsupport (b z)⊆ball (z:ℂ) (r z) := by
    rw [(b z).tsupport_eq]
    exact closedBall_subset_ball (by dsimp [b];linarith [hr z])
  have hTerm (z : K) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w=>b z w*g z w) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w∈tsupport (b z)
    · exact (b z).contDiffAt.mul ((hg z).contDiffAt (isOpen_ball.mem_nhds (hB z hw)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with u hu
      change b z u*g z u=0
      rw [hu,Pi.zero_apply,zero_mul]
  have hN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N := ContDiff.sum fun z _=>hTerm z
  have hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S := ContDiff.sum fun z _=>(b z).contDiff
  let A := {w|0<S w}
  have hA : IsOpen A := isOpen_lt continuous_const hS.continuous
  have hSA : K⊆A := by
    intro w hw
    obtain ⟨z,hz,hzw⟩ := mem_iUnion₂.1 (hT hw)
    have hb : b z w=1 := (b z).one_of_mem_closedBall (ball_subset_closedBall hzw)
    have hle : b z w≤S w := Finset.single_le_sum (fun y _=>(b y).nonneg) hz
    change 0<S w
    linarith
  refine ⟨A,hA,hSA,fun w=>N w/S w,hN.contDiffOn.div hS.contDiffOn (fun w hw=>(show 0<S w from hw).ne'),?_⟩
  intro w hw
  have h : N w=S w*G w := by
    dsimp [N,S]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hb : b z w=0
    · simp [hb]
    · rw [he z ⟨hw,hB z (subset_tsupport _ hb)⟩]
  apply (div_eq_iff (show 0<S w from hSA hw).ne').2
  rw [h,mul_comm]

end IGBlueprint.Lib.N24_3
