import IGBlueprint.Lib.N3_2ZhanFieldJets

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- Physical one-time factor, with the two actual force position paths
and the derivative of the original Loewner map at the old target. -/
def oneTimeLog (k ρ : ℝ) (P Q D : ℝ→ℝ) (t x : ℝ) : ℝ :=
  intermediateOneLog k ρ (x-P t) (x-Q t) (P t-Q t) (D t)

/-- Exact time and space jets at the actual driver, using the ordinary
force-point ODE on the original physical paths. -/
theorem oneTimeLog_actual_jets {k ρ t x : ℝ} (hk : k≠0) {P Q D : ℝ→ℝ} {I : Set ℝ}
    (hP : x≠P t) (hQ : x≠Q t) (hPQ : P t≠Q t) (hD : D t≠0)
    (hp : HasDerivWithinAt P (2/(P t-x)) I t)
    (hq : HasDerivWithinAt Q (2/(Q t-x)) I t)
    (hd : HasDerivWithinAt D (-2*D t/(Q t-x)^2) I t) :
    let X := x-P t
    let Y := x-Q t
    let l := ρ/X+(k-6-ρ)/Y
    ∃ rx rxx rt : ℝ,
      HasDerivAt (oneTimeLog k ρ P Q D t) rx x ∧
      HasDerivAt (deriv (oneTimeLog k ρ P Q D t)) rxx x ∧
      HasDerivWithinAt (fun s=>oneTimeLog k ρ P Q D s x) rt I t ∧
      rx= -l/k ∧ rt+l*rx+k/2*(rxx+rx^2)=ρ*(k-4-ρ)/(2*k*X^2) := by
  intro X Y l
  have hX : X≠0 := sub_ne_zero.mpr hP
  have hY : Y≠0 := sub_ne_zero.mpr hQ
  have hZ : P t-Q t≠0 := sub_ne_zero.mpr hPQ
  obtain ⟨h₁,h₂⟩ := intermediateOneLog_space (k:=k) (ρ:=ρ) (Z:=P t-Q t) (A:=D t) hP hQ
  have hx : HasDerivWithinAt (fun s=>x-P s) (0+2/X) I t := by
    apply ((hasDerivWithinAt_const t I x).sub hp).congr_deriv
    dsimp [X]
    field_simp [sub_ne_zero.mpr hP,sub_ne_zero.mpr hP.symm] <;> ring
  have hy : HasDerivWithinAt (fun s=>x-Q s) (0+2/Y) I t := by
    apply ((hasDerivWithinAt_const t I x).sub hq).congr_deriv
    dsimp [Y]
    field_simp [sub_ne_zero.mpr hQ,sub_ne_zero.mpr hQ.symm] <;> ring
  have hz : HasDerivWithinAt (fun s=>P s-Q s) ((P t-Q t)*(-2/(X*Y))) I t := by
    apply (hp.sub hq).congr_deriv
    dsimp [X,Y]
    field_simp [sub_ne_zero.mpr hP,sub_ne_zero.mpr hP.symm,sub_ne_zero.mpr hQ,sub_ne_zero.mpr hQ.symm] <;> ring
  have hd' : HasDerivWithinAt D (D t*(-2/Y^2)) I t := by
    apply hd.congr_deriv
    dsimp [Y]
    field_simp [sub_ne_zero.mpr hQ,sub_ne_zero.mpr hQ.symm] <;> ring
  have h₃ := intermediateOneLog_time hX hY hZ hD hx hy hz hd'
  refine ⟨_,_,_,h₁,h₂,h₃,?_ ,?_⟩
  · dsimp [l]
    ring
  · simpa only [zero_div,zero_add] using one_factor_drift_generator hk hX hY

end IGBlueprint.Lib.N3_2
