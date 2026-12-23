import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 26.1 from node 22.1 and the passivity of the exit separators

`main`: the two clauses of node 26.1 for data whose exit prescriptions have unique laws with a passive
separator.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

theorem flow_r (k : ℝ) (hk : flowing k) : (Seed.flow k 0 0).r = period k := by
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.1.le
  simp only [Seed.r, Seed.flow, period, chi, QuantumZipper.chiC, lam,
    InteractingSLE.sleLambda, mul_zero, zero_div, add_zero]
  field_simp
  rw [hsq]
  ring

theorem flow_good (k : ℝ) (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  show -2 < 2 - k + fullTurn * 0 / lam k
  rw [mul_zero, zero_div, add_zero]
  linarith [hk.2]

theorem r_pos {p : Seed} (hp : p.good) : 0 < p.r := by
  have h1 : 0 < p.ρ + 2 := by linarith [hp.2]
  have h2 : 0 < lam p.q := by
    unfold lam InteractingSLE.sleLambda
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  exact mul_pos h1 h2

theorem main {p : Seed} (hp : p.good) {U : Window} {m : ℂ → ℝ} (hU : properData U m)
    (h22 : ∀ V, exitWindow V U → ∃! J' : Measure (ExitPair U), ExitPrescription p m V J')
    (hP : ∀ V, exitWindow V U → ∀ᵐ x ∂exitJoint p m V U, x.1.passiveTo (x.1.exitTime V)) :
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ p.r m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) := by
  have hE : ∀ V, exitWindow V U → ExitPrescription p m V (exitJoint p m V U) := fun V hV =>
    exitJoint_spec (h22 V hV).exists
  have hQ : ∀ V, exitWindow V U → UniqueExit p U m V := fun V hV J J' h h' =>
    (h22 V hV).unique h h'
  constructor
  · intro V O hV _ hVO J τ hτ g hg
    have hg' : plateau (closure (points V)) U g 1 := by
      obtain ⟨h1, h2, h3, W, hW, hKW, hgW⟩ := hg
      exact ⟨h1, h2, h3, W, hW, (hVO.2.trans subset_closure).trans hKW, hgW⟩
    exact bank_posterior hU hV hp.1 (hE V hV) (hQ V hV) (hP V hV)
      (label_geometric hU hV hp.1 (hE V hV) (hQ V hV) hg' hτ) hg'
  · intro V hV J hJ
    exact recover hU hp.1 (r_pos hp) hV (fun i => hE _ (hV.1 i).1) (fun i => hQ _ (hV.1 i).1)
      (fun i => hP _ (hV.1 i).1) hJ

end IGBlueprint.Lib.N26_1Fin
