import IGBlueprint.Lib.N78_MwcDat
import IGBlueprint.Lib.N78_MufTri
import IGBlueprint.Lib.N78_1FinCutF
import IGBlueprint.Lib.N78_1FinCutS
import IGBlueprint.Lib.N78_1FinOnc

/-!
# Node 78.1: `CoverStep`

**`coverStep`**: on success there is no complete chamber, or the last chamber lies in a lens of the held path and is entered at its gate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_Muf (wOf Hit lensGate CoverStep Facts suc_facts)

attribute [-instance] IGBlueprint.curveTopology

/-- Every component of the gap of the held path is a scaled lens. -/
def Comps (A : Curve) : Prop := ∀ U, IsComp ((heldLift A).gapRegion ((heldLift A).translate 1)) U →
  ∃ l : Lens, (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ points l.dom = U

theorem comps_ae {p : PairParameters} {P : Measure DirectedPair} {F G : DirectedPair → Curve} (hF : Measurable F) (h : Conditional P F G (pairComponents p)) :
    ∀ᵐ x ∂P, Comps (F x) := by
  obtain ⟨K, -, h⟩ := h
  refine (ae_of_ae_map hF.aemeasurable h).mono fun x hx U hU => ?_
  obtain ⟨l, hl, e⟩ := hx.1 U hU
  exact ⟨l, hl, e⟩

/-- **`CoverStep`.** -/
theorem coverStep : CoverStep := by
  intro p P hp hP u hu δ hδ e D j
  filter_upwards [comps_ae measurable_fst hP.2.2.1, comps_ae measurable_snd hP.2.2.2, ae_all_iff.2 fun k : ℕ => tip_level hu k] with x c1 c2 ht γ hS ⟨D₀, hD, hl⟩
  have hF := suc_facts hS 0
  have hB : Base e x γ := hS.1
  obtain ⟨hx1, hx2, hab, -⟩ := id hB
  set τ : ℝ := u - (cutLevel u D (obs e δ x γ) : ℝ) with hτ
  obtain ⟨f1, f2, -, hI, hs, hsm, hc, -⟩ := hF
  set T := trialMap e δ u D x γ 0 with hT
  have hM : (obs e δ x γ).good := f1 ▸ hI.1
  have t1 := N78_FlfFin.tail_line hB hM
  have t2 := N78_SexFin.tail_second hB hM
  rw [(N78_FlfFin.exit_facts hB hM).2.2.1, ← f1] at t1
  rw [← (N78_SexFin.exit_second hB hM).2.2.2.2.2.2, ← f1] at t2
  obtain ⟨⟨β₁, θ₁, s₂, R1⟩, β₂, θ₂, r₁, r₂, R2⟩ := roles hI hs hsm hx1 hx2 f2 (ht _) hab hc t1 t2
  suffices h : full T.data (pr T.crossing j) (!j) = ∅ ∨ ∃ m ∈ lensIdx (pr x j), T.data.logPoint (value D₀.enter) = lensGate (pr x j) m by
    refine h.imp id fun ⟨m, hm, hg⟩ => ⟨_, m, hS, rfl, hm, D₀, hD, hl, hg⟩
  cases j
  · exact hit_first hI hs hsm hx1 hx2 f2 (ht _) hab hc.1.1 R1 R2 c1 hD hl
  · exact hit_second hI hs hsm hx1 hx2 hab hc.1.1 R1 R2 c2 hD hl

end IGBlueprint.Lib.N78_Mwc
