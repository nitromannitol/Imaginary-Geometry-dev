import IGBlueprint.Lib.N79_1RulPstCndFam

/-!
# `CondStep`: the change to the half-plane

`up`: a test of the half-plane, pushed by the conformal map `γ` onto a part `V` of the window.
`up_seq`: it is a limit of tests of the countable family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric
open IGBlueprint.Lib.N4_7Inv (fam)
open IGBlueprint.Lib.N25_1Fin (egau)
open IGBlueprint.Lib.N48_2Fin (psh incl_apply psh_cov psh_supp)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {γ : ℂ → ℂ} {U V : Window}

/-- The pushed test, as a test of the window. -/
def up (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (U : Window) : HTest →L[ℝ] Test U := (N2_3R.incl V U).comp (confPushTest hγ)

section
variable (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (hVU : V ≤ U)
include hVU

theorem up_psh (φ : HTest) : (up hγ U φ : ℂ → ℝ) = psh hγ φ := by
  funext z
  exact (incl_apply hVU _ z).trans (incl_apply le_top _ z).symm

theorem up_supp (φ : HTest) : tsupport (up hγ U φ : ℂ → ℝ) ⊆ γ '' tsupport (φ : ℂ → ℝ) := by
  have : (up hγ U φ : ℂ → ℝ) = confPushTest hγ φ := funext fun z => incl_apply hVU _ z
  rw [this]; exact N48_2Fin.Prj.push_supp hγ φ

theorem up_cov {O : Window} (hO : ZBAdmissible O) (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) (φ : HTest) :
    greenCov (points O) (up hγ U φ) (up hγ U φ) = greenCov {w | w ∈ H ∧ γ w ∈ points O} φ φ := by
  rw [up_psh hγ hVU]; exact psh_cov hγ hO hcl φ

theorem up_rule {b : ℂ → ℝ} (hb : ContinuousOn b H) :
    (∀ (h : Fld U) (φ : HTest), pullAdd hWin γ b h φ = h (up hγ U φ) + ∫ z, b z * φ z) ∧
      ∀ (a : ℂ → ℝ) (φ : HTest), ∫ y, a y * up hγ U φ y = ∫ z, a (γ z) * φ z := by
  obtain ⟨P, h1, h2, h3, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := hWin) (f := γ) (b := b) hγ.1 hγ.2.injOn
    (fun z hz => hVU (hγ.2.mapsTo hz)) hb
  have e : ∀ φ, P φ = up hγ U φ := fun φ => by
    have k1 : N21_2Fin.IsPush γ hWin φ (P φ) := ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (h1 φ h), h4 φ⟩
    have k2 := N48_2Fin.psh_push hγ φ
    refine DFunLike.coe_injective ?_
    rw [up_psh hγ hVU]; exact k1.unique hγ.1 hγ.2.injOn k2
  exact ⟨fun h φ => by rw [← e]; exact h2 h φ, fun a φ => by rw [← e]; exact h3 a φ⟩

theorem up_seq {N : Window} (hN : N ≤ V) {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ {w | w ∈ H ∧ γ w ∈ points N}) :
    ∃ (i : ℕ → ℕ) (ψ : ℕ → HTest), Tendsto ψ atTop (𝓝 φ) ∧ ∀ n, up hγ U (ψ n) = tfam U (i n) ∧ tsupport (tfam U (i n) : ℂ → ℝ) ⊆ points N := by
  obtain ⟨i, ψ, h1, h2⟩ := N48_2Fin.Prj.seq_in hγ hN hφ
  have h3 : ∀ n, (tfam U (i n) : ℂ → ℝ) = fam (i n) := fun n => tfam_eq ((h2 n).2.trans (hN.trans hVU))
  refine ⟨i, ψ, h1, fun n => ⟨DFunLike.coe_injective ?_, by rw [h3]; exact (h2 n).2⟩⟩
  rw [up_psh hγ hVU, h3, (h2 n).1]

theorem up_all (φ : HTest) : ∃ (i : ℕ → ℕ) (ψ : ℕ → HTest), Tendsto ψ atTop (𝓝 φ) ∧ ∀ n, up hγ U (ψ n) = tfam U (i n) := by
  obtain ⟨i, ψ, h1, h2⟩ := up_seq hγ hVU le_rfl (φ := φ) fun w hw => ⟨φ.tsupport_subset hw, hγ.2.mapsTo (φ.tsupport_subset hw)⟩
  exact ⟨i, ψ, h1, fun n => (h2 n).1⟩

/-- The factor of `ev2`, in the half-plane. -/
theorem ev2_up {O : Window} (hO : ZBAdmissible O) (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) (χ ψ : HTest) :
    ev2 O (up hγ U χ) (up hγ U ψ) =
      egau (greenCov {w | w ∈ H ∧ γ w ∈ points O} (χ + ψ : HTest) (χ + ψ : HTest) - greenCov {w | w ∈ H ∧ γ w ∈ points O} ψ ψ) := by
  unfold ev2
  rw [← map_add, up_cov hγ hVU hO hcl, up_cov hγ hVU hO hcl]

theorem ev2_lim {O : Window} (hO : ZBAdmissible O) (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) {χ ψ : HTest} {χ' ψ' : ℕ → HTest}
    (h1 : Tendsto χ' atTop (𝓝 χ)) (h2 : Tendsto ψ' atTop (𝓝 ψ)) :
    Tendsto (fun n => ev2 O (up hγ U (χ' n)) (up hγ U (ψ' n))) atTop (𝓝 (ev2 O (up hγ U χ) (up hγ U ψ))) := by
  simp_rw [ev2_up hγ hVU hO hcl]
  have hB : IsOpen {w | w ∈ H ∧ γ w ∈ points O} := hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H O.isOpen
  have hBH : {w | w ∈ H ∧ γ w ∈ points O} ⊆ H := fun w hw => hw.1
  have hq : ∀ {ρ : HTest} {ρ' : ℕ → HTest}, Tendsto ρ' atTop (𝓝 ρ) →
      Tendsto (fun n => greenCov {w | w ∈ H ∧ γ w ∈ points O} (ρ' n) (ρ' n)) atTop (𝓝 (greenCov {w | w ∈ H ∧ γ w ∈ points O} ρ ρ)) := fun {ρ ρ'} hρ =>
    (N42_1Fin.cov_tendsto hB hBH (N42_1Fin.tendsto_cov_gen hρ hB hBH) ρ).1
  exact (continuous_egau.tendsto _).comp ((hq (h1.add h2)).sub (hq h2))

/-- A bound of the factor which does not depend on the window. -/
theorem ev2_bd {O : Window} (hO : ZBAdmissible O) (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) (χ ψ : HTest) :
    ‖ev2 O (up hγ U χ) (up hγ U ψ)‖ ≤ Real.exp (greenCov H ψ ψ / 2) := by
  rw [ev2_up hγ hVU hO hcl, norm_egau]
  have hB : IsOpen {w | w ∈ H ∧ γ w ∈ points O} := hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H O.isOpen
  have hBH : {w | w ∈ H ∧ γ w ∈ points O} ⊆ H := fun w hw => hw.1
  have h1 := N42_1Fin.cov_nonneg hB hBH (χ + ψ)
  have h2 := N42_1Fin.cov_mono hB QuantumZipper.isOpen_H hBH subset_rfl ψ
  change _ ≤ greenCov H ψ ψ at h2
  refine Real.exp_le_exp.2 ?_
  unfold N42_1Fin.gc at h1 h2
  linarith

end

end IGBlueprint.Lib.N79_1RulPst
