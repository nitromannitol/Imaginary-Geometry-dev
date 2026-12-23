import IGBlueprint.Lib.ExtYuChart

/-!
# Measurability of the entry and exit times, of the clock and of the path in the chart
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region

section Graph

variable {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β] [StandardBorelSpace β]

/-- A function with a measurable graph is measurable. -/
theorem measurable_of_graph {f : Ω → β} {Γ : Set (Ω × β)} (hΓ : MeasurableSet Γ)
    (h : ∀ ω b, (ω, b) ∈ Γ ↔ b = f ω) : Measurable f := fun A hA => by
  have e : f ⁻¹' A = Prod.fst '' (Γ ∩ Prod.snd ⁻¹' A) := by
    ext ω
    constructor
    · exact fun hω => ⟨(ω, f ω), ⟨(h ω _).2 rfl, hω⟩, rfl⟩
    · rintro ⟨⟨ω', b⟩, ⟨h1, h2⟩, rfl⟩
      rw [mem_preimage, ← (h ω' b).1 h1]; exact h2
  rw [e]
  refine (hΓ.inter (measurable_snd hA)).image_of_measurable_injOn measurable_fst ?_
  rintro ⟨ω, b⟩ h1 ⟨ω', b'⟩ h2 (rfl : ω = ω')
  rw [(h ω b).1 h1.1, (h ω b').1 h2.1]

end Graph

/-- A supremum over the unit interval is countable. -/
theorem sSup_Icc_eq {φ : ℝ≥0 → ℝ≥0∞} (hφ : Continuous φ) :
    sSup (φ '' Icc 0 1) = ⨆ n : ℕ, φ (min 1 (TopologicalSpace.denseSeq ℝ≥0 n)) := by
  refine le_antisymm (sSup_le ?_) (iSup_le fun n => le_sSup ⟨_, ⟨zero_le, min_le_left _ _⟩, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  have hc : IsClosed {v : ℝ≥0 | φ (min 1 v) ≤ ⨆ n : ℕ, φ (min 1 (TopologicalSpace.denseSeq ℝ≥0 n))} :=
    isClosed_le (hφ.comp (continuous_const.min continuous_id)) continuous_const
  have h1 : closure (range (TopologicalSpace.denseSeq ℝ≥0)) ⊆
      {v : ℝ≥0 | φ (min 1 v) ≤ ⨆ n : ℕ, φ (min 1 (TopologicalSpace.denseSeq ℝ≥0 n))} := by
    refine hc.closure_subset_iff.2 ?_
    rintro _ ⟨n, rfl⟩
    exact le_iSup (fun n => φ (min 1 (TopologicalSpace.denseSeq ℝ≥0 n))) n
  have h2 := h1 ((TopologicalSpace.denseRange_denseSeq ℝ≥0) u)
  rwa [mem_ofPred_eq, min_eq_right hu.2] at h2

variable {c : Curve} {p : Pocket}

/-- The inverse chart, with the value `0` off the image. -/
def uno (p : Pocket) (w : ℂ) : ℂ := if w ∈ localCoord p.chart '' QuantumZipper.Hbar then undo p w else 0

theorem measurable_uno {L R : ℝ≥0 → ℂ} (S : Pair c L R) (hp : p.ofChord c) : Measurable (uno p) := by
  have hcl : MeasurableSet QuantumZipper.Hbar := measurableSet_le measurable_const Complex.measurable_im
  have hF : Measurable (QuantumZipper.Hbar.piecewise (localCoord p.chart) fun _ => 0) :=
    (S.coord_continuousOn hp).measurable_piecewise continuousOn_const hcl
  have hB : MeasurableSet (localCoord p.chart '' QuantumZipper.Hbar) :=
    hcl.image_of_continuousOn_injOn (S.coord_continuousOn hp) (S.coord_injOn hp)
  have hinv : ∀ z ∈ QuantumZipper.Hbar, undo p (localCoord p.chart z) = z := fun z hz => by
    have h1 : pt (localCoord p.chart z) ∈ closure (onSphere p.dom) := by
      rw [← S.chart_coord hp hz, ← N6_6Branch.closed_image hp]
      exact mem_image_of_mem _ (mem_Hbar_iff.2 hz)
    have h2 := N6_6Branch.inverse_at hp (mem_Hbar_iff.2 hz)
    rw [undo, ← S.chart_coord hp hz, h2]; rfl
  refine measurable_of_graph (Γ := {x : ℂ × ℂ | (x.2 ∈ QuantumZipper.Hbar ∧
      QuantumZipper.Hbar.piecewise (localCoord p.chart) (fun _ => 0) x.2 = x.1) ∨
      (x.1 ∉ localCoord p.chart '' QuantumZipper.Hbar ∧ x.2 = 0)}) ?_ fun w z => ?_
  · exact ((measurable_snd hcl).inter (measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst)).union
      ((measurable_fst hB).compl.inter (measurableSet_eq_fun measurable_snd measurable_const))
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simp only at h1 h2
        rw [piecewise_eq_of_mem _ _ _ h1] at h2
        rw [uno, ite_eq_left (h2 ▸ mem_image_of_mem _ h1), ← h2, hinv z h1]
      · simp only at h1 h2; rw [uno, ite_eq_right h1, h2]
    · rintro rfl
      by_cases h : w ∈ localCoord p.chart '' QuantumZipper.Hbar
      · obtain ⟨z, hz, rfl⟩ := h
        refine Or.inl ?_
        rw [uno, ite_eq_left (mem_image_of_mem _ hz), hinv z hz]
        exact ⟨hz, piecewise_eq_of_mem _ _ _ hz⟩
      · exact Or.inr ⟨h, by rw [uno, ite_eq_right h]⟩

theorem uno_pull {L R : ℝ≥0 → ℂ} (S : Pair c L R) (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞}
    (hT : Pair.Times R p e l) {t : ℝ≥0} (h1 : e ≤ t) (h2 : (t : ℝ≥0∞) < l) : uno p (R t) = pull p R t := by
  obtain ⟨h3, -, h4⟩ := S.pull_spec hp hs hT h1 h2
  rw [uno, ite_eq_left ⟨_, h3, h4⟩]; rfl

end IGBlueprint.Lib.ExtYu
