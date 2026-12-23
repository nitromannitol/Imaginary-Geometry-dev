import IGBlueprint.Lib.N48_2FinTrf

/-!
# Node 48.2, step 14: the chart of the half-plane onto the disk

`iv_data`: the signed field of a disk is minus the plane field in the chart `Iv`, with a harmonic summand. `Sc.ex_iv`: the exterior of the piece
is the preimage of the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (prj arl)

theorem iv_data {k : ℝ} (hk : 0 < k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) : ∃ (V : Window) (β : ℂ → ℝ),
    points V = points (l.window z) ∧ IsConformalBijection (Iv l z) (hWin : Set ℂ) (V : Set ℂ) ∧ Harmonic H β ∧
      ∀ T : PlaneField, signedIn k (l.unsigned k z T) = -pullAdd hWin (Iv l z) β T := by
  obtain ⟨V, h1, C⟩ := iv_conf hv hi z
  have h2 := N43_3Fin.Rst.lift_harm C.fd (τ := fun w => arl l (-w⁻¹) + -2 * w.arg) ⟨C.acont, C.arg⟩
  refine ⟨V, fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg) + -(chi k * π), h1, ⟨C.fd, C.bij⟩,
    (InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi k) h2).add fun _ _ => InnerProductSpace.harmonicAt_const _, fun T => ?_⟩
  rw [← pull_shift (β := fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg)) C.fd C.bij.injOn (continuousOn_const.mul C.acont), ← read_iv hk hv hi z T C, neg_neg]

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens} {B : Curve} {ℓ : ℂ}

theorem ex_iv (S : Sc k q u L R c i m l B ℓ) : Ex (B.byLabel ℓ) = {w | w ∈ H ∧ Iv l (q i) w ∈ Dm l (q i) (B.byLabel ℓ)} := by
  have hi : InjOn (Iv l (q i)) H := S.prj_inj.comp inv_inj fun w hw => inv_H hw
  have hE : Ex (B.byLabel ℓ) ⊆ H := by rw [S.cut.ex]; exact sdiff_subset
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := S.cut.conf.2.surjOn hw
    exact ⟨hE hw, v, hv, S.ps_eq hv⟩
  · rintro ⟨hw, v, hv, h⟩
    have h1 := S.cut.conf.2.mapsTo hv
    rw [hi hw (hE h1) (h.symm.trans (S.ps_eq hv))]
    exact h1

end IGBlueprint.Lib.N48_2Fin.Prj
