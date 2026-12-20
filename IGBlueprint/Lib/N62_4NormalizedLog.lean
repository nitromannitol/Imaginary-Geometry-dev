import IGBlueprint.Lib.N62_4SymmetricDisk
import IGBlueprint.Lib.N5_3LiftDivide
import QuantumZipper.Proofs.Complex.KoebeBasic

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper.CA

/-- A function symmetric on the unit disk has symmetric complex
derivatives there, including every Taylor jet at zero. -/
theorem symmetric_deriv {L : ℂ → ℂ}
    (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z)) :
    ∀ z∈ball (0:ℂ) 1,deriv L (conj z)=conj (deriv L z) := by
  have hbar : MapsTo conj (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.mp hz
  have he : EqOn L (conj ∘ L ∘ conj) (ball 0 1) := by
    intro z hz
    simp [hs z hz]
  intro z hz
  have h := he.deriv isOpen_ball (hbar hz)
  rwa [deriv_conj_conj,Function.comp_apply,Function.comp_apply,conj_conj] at h

theorem symmetric_real_jets {L : ℂ → ℂ}
    (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z)) :
    ∀ n : ℕ,(iteratedDeriv n L 0).im=0 := by
  have h (n : ℕ) : ∀ z∈ball (0:ℂ) 1,
      iteratedDeriv n L (conj z)=conj (iteratedDeriv n L z) := by
    induction n with
    | zero => simpa [iteratedDeriv_zero] using hs
    | succ n ih => rw [iteratedDeriv_succ]; exact symmetric_deriv ih
  intro n
  have he := h n 0 (mem_ball_self one_pos)
  rw [map_zero] at he
  exact conj_eq_iff_im.mp he.symm

/-- The actual holomorphic log derivative normalized to be real at zero
is conjugation symmetric, and has only real Taylor jets. -/
theorem exists_normalized_log {L : ℂ → ℂ}
    (hd : DifferentiableOn ℂ L (ball 0 1)) (hi : InjOn L (ball 0 1))
    (hp : 0<deriv L 0) (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z)) :
    ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball 0 1) ∧
      (∀ z∈ball (0:ℂ) 1,exp (θ z)=deriv L z) ∧
      (∀ z∈ball (0:ℂ) 1,θ (conj z)=conj (θ z)) ∧
      (∀ n : ℕ,(iteratedDeriv n θ 0).im=0) := by
  have h00 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hnd (z : ℂ) (hz : z∈ball (0:ℂ) 1) : deriv L z≠0 := deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  have hdd := (hd.analyticOnNhd isOpen_ball).deriv.differentiableOn
  obtain ⟨f,hfd,hf⟩ := Koebe.exists_log_of_ne_zero_ball hdd hnd
  obtain ⟨d,hd0,he⟩ := Kernel.exists_ofReal_of_pos hp
  let θ (z : ℂ) := f z-f 0+(Real.log d:ℂ)
  have hθd : DifferentiableOn ℂ θ (ball 0 1) := (hfd.sub_const _).add_const _
  have hθ (z : ℂ) (hz : z∈ball (0:ℂ) 1) : exp (θ z)=deriv L z := by
    change exp (f z-f 0+(Real.log d:ℂ))=_
    rw [exp_add,exp_sub,hf z hz,hf 0 h00,he,←ofReal_exp,Real.exp_log hd0]
    field_simp
  have hθ0 : θ 0=(Real.log d:ℂ) := by simp [θ]
  let R := conj ∘ θ ∘ conj
  have hbar : MapsTo conj (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.mp hz
  have hRd : DifferentiableOn ℂ R (ball 0 1) := by
    intro z hz
    have h := (hθd.differentiableAt (isOpen_ball.mem_nhds (hbar hz))).conj_conj
    rw [conj_conj] at h
    exact h.differentiableWithinAt
  have hR (z : ℂ) (hz : z∈ball (0:ℂ) 1) : exp (R z)=deriv L z := by
    change exp (conj (θ (conj z)))=_
    rw [exp_conj,hθ _ (hbar hz),symmetric_deriv hs _ hz,conj_conj]
  have heExp : EqOn (fun z=>exp (θ z)) (fun z=>exp (R z)) (ball (0:ℂ) 1) := fun z hz=>(hθ z hz).trans (hR z hz).symm
  have hDerEq : EqOn (deriv θ) (deriv R) (ball 0 1) := by
    intro z hz
    have h := heExp.deriv isOpen_ball hz
    rw [((hθd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv,
      ((hRd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv,hθ z hz,hR z hz] at h
    exact mul_left_cancel₀ (hnd z hz) h
  have hEq : EqOn θ R (ball 0 1) := isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
    hθd hRd hDerEq h00 (by simp [R,hθ0])
  have hsym (z : ℂ) (hz : z∈ball (0:ℂ) 1) : θ (conj z)=conj (θ z) := by
    simpa [R] using hEq (hbar hz)
  exact ⟨θ,hθd,hθ,hsym,symmetric_real_jets hsym⟩

end IGBlueprint.Lib.N62_4
