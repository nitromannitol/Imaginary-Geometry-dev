import IGBlueprint.Lib.N65_3FinDefs
import IGBlueprint.Lib.N51_1FinRotBlk
import IGBlueprint.Lib.N51_1FinLst

/-!
# Node 65.3: the intrinsic banks are rooted (`RootStep`), from 57.2
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib

/-- A property of the rooted fields holds for the field of the cell. -/
theorem root_law (h35 : Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {p : Side → HField → Prop}
    (hp : ∀ s, ∀ᵐ h ∂Side.rootLaw s K, p s h) : ∀ᵐ g ∂w.field K, p (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u)) :=
  N51_1Fin.cell_law h35 N51_1Fin.lawStep hK hw hu hp

/-- **The intrinsic banks are rooted.** -/
theorem rootStep : RootStep := by
  intro h35 h57 K w u hK hw hu

  refine root_law h35 hK hw hu (p := fun s h => ∀ e, (N57_2Fin.rootBanks K s Complex.I h e).Simple ∧ (N57_2Fin.rootBanks K s Complex.I h e).start = pt 0 ∧
    (N57_2Fin.rootBanks K s Complex.I h e).finish = pole ∧ (N57_2Fin.rootBanks K s Complex.I h e).trace ⊆ closure half) fun s => ?_
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  obtain ⟨hE, hL, -⟩ := ((h57 K hK).1 s Complex.I hI).1
  have h5 : ∀ᵐ g ∂(s.rootLaw K).map (rootSigned K 0),
      N57_2Fin.properShape K (s.rootWord K) (-Complex.I⁻¹) g (N57_2Fin.geometricBanks K (s.rootWord K) (-Complex.I⁻¹) g) := by
    rw [hL.2]; exact hE.1.2.2.mono fun g hg => hg.1
  filter_upwards [ae_of_ae_map hL.1 h5] with h hh e
  obtain ⟨h1, h2, -, -, h4⟩ := hh
  obtain ⟨c1, c2, c3⟩ := h4.1.1.1 e
  exact ⟨c1, c2.trans h2, c3.trans h1.2.1, fun x hx => h4.1.2.2.1 (Or.inr (by cases e; exacts [Or.inl hx, Or.inr hx]))⟩

end IGBlueprint.Lib.N65_3Fin
