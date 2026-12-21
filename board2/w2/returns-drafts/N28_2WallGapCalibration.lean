import IGBlueprint.Lib.N28_2ContactBranches
import IGBlueprint.Lib.N4_3
import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The zero-gap constant-wall trial fixes its actual terminal
integer: zero on the left wall and one on the right wall. -/
theorem wall_zero_terminal_index {k x : ℝ} (hk : flowing k) (e : Side)
    {b : Passage} (hoff : b.offset=0)
    (hGap : b.wallGap k x (e.sign*lam k) e 0) :
    b.terminalIndex x (e.select (0:ℤ) 1) := by
  obtain ⟨j,hj,h⟩ := hGap
  have hλ := N4_3.lam_pos hk.1
  have hper : 0<period k := by
    rw [(div_eq_iff hλ.ne').1 (N4_3.period_div_lam hk.1)]
    exact mul_pos (sub_pos.2 hk.2) hλ
  have hJ : j=e.select (0:ℤ) 1 := by
    cases e
    · simp [hoff,Side.sign,Side.select] at h ⊢
      have hz : (j:ℝ)*period k=0 := by linarith
      exact_mod_cast (mul_eq_zero.1 hz).resolve_right hper.ne'
    · simp [hoff,Side.sign,Side.select] at h ⊢
      have hz : ((j:ℝ)-1)*period k=0 := by nlinarith
      have h1 := (mul_eq_zero.1 hz).resolve_right hper.ne'
      exact_mod_cast (sub_eq_zero.1 h1)
  rwa [hJ] at hj

/-- Equality of the two actual weighted one-sided bank limits
forces the zero signed contact. The flattened branches are already
known to be constant integers; the limit calculation therefore
fixes the exact height, including any absolute deck contribution. -/
theorem signed_zero_of_calibrated_bank_limits {k s t h : ℝ} {a b : Passage} {e : Side}
    {F : Flattening} (hPair : a.pairedAt b s t) (hF : F.straight a s)
    (hIn : ∀ᶠ u in 𝓝[<] t,0<F.height e b u)
    (hForward : Tendsto (fun u=>a.offset+chi k*F.angle a s u) (𝓝[>] s) (𝓝 h))
    (hIncoming : Tendsto (fun u=>b.offset+chi k*(F.angle b u t-Flattening.halfArg e (-F.F (b.pos u))))
      (𝓝[<] t) (𝓝 h)) :
    a.signed b k s t e 0 := by
  obtain ⟨m,n,hBranches⟩ := strict_contact_branches hPair hF hIn
  have hOutEq : (fun u=>a.offset+chi k*F.angle a s u)=ᶠ[𝓝[>] s]
      fun _=>a.offset+chi k*(fullTurn*(m:ℝ)) := by
    filter_upwards [hBranches.1] with u hu
    rw [hu]
  have hInEq : (fun u=>b.offset+chi k*(F.angle b u t-Flattening.halfArg e (-F.F (b.pos u))))=ᶠ[𝓝[<] t]
      fun _=>b.offset+chi k*(fullTurn*(n:ℝ)) := by
    filter_upwards [hBranches.2] with u hu
    rw [hu,add_sub_cancel_left]
  have haEq : a.offset+chi k*(fullTurn*(m:ℝ))=h :=
    tendsto_nhds_unique tendsto_const_nhds (hForward.congr' hOutEq)
  have hbEq : b.offset+chi k*(fullTurn*(n:ℝ))=h :=
    tendsto_nhds_unique tendsto_const_nhds (hIncoming.congr' hInEq)
  refine ⟨hPair,F,hF,⟨hIn.mono fun _ hu=>hu.le,hIn.frequently⟩,m,n,hBranches,?_⟩
  push_cast
  unfold period fullTurn at *
  nlinarith

end IGBlueprint.Lib.N28_2
