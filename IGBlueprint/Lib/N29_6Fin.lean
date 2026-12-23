import IGBlueprint.Lib.N29_6FinTip
import IGBlueprint.Lib.N29_6FinStop

/-! Node 29.6. The plane ray part has no open input. The compact exit part
uses node 22.1, and of it only the uniqueness of the exit law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint

/-- The plane ray part of node 29.6, with no open input. -/
theorem ae_banksAt {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t :=
  (N28_1Fin.ae_goodPlane hp hk).mono fun _ h _ hf => banksAt_of_good h hf

/-- The exit part of node 29.6 for one window with a unique exit law. -/
theorem ae_banksAt_exit {p : Seed} (hp : p.good) (hk : p.q < 4) {U V : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) (hQ : N22_1Fin.UniqueExit p U m V) :
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t :=
  transfer hp hU hV hQ (P := BanksTo V) (fun _ hl => bare_banks hl)
    ((ae_banksAt hp hk).mono fun _ h t _ hf => h t hf)

/-- **Node 29.6** from the uniqueness of the exit laws alone. -/
theorem n29_6_of_unique
    (hQ : ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → properData U m → exitWindow V U →
      N22_1Fin.UniqueExit p U m V)
    (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t :=
  ⟨ae_banksAt hp hk,fun U m hU V hV => ae_banksAt_exit hp hk hU hV (hQ p U V m hp hU hV)⟩

/-- **Node 29.6** from the frozen statement of node 22.1. -/
theorem n29_6_of
    (h22 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m))
    (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t :=
  n29_6_of_unique (fun p U V m hp hU hV _ _ h1 h2 => ((h22 p U m hp hU).1 V hV).1.unique h1 h2) p hp hk

end IGBlueprint.Lib.N29_6Fin
