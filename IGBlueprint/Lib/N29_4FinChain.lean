import IGBlueprint.Lib.N29_4FinIdApp
import IGBlueprint.Lib.N29_4FinGrow
import IGBlueprint.Lib.N29_4FinTc

/-! # Node 29.4: almost surely the path is a Loewner chain of its driver -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

theorem Pre.W0 (h : Pre P F X w G Wb e) (hω : ω ∈ G) : Wb ω 0 = 0 := by
  have ha := h.val ω hω
  have := h.Wi ω hω 0
  rw [edge_flat ha (cap_zero ha), edge_flat ha (cap_zero ha)] at this
  exact le_antisymm this.2 this.1

/-- Along every good sample the path is the Loewner chain of the driver. -/
def Chain (X : Ω → HalfPath) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ ω ∈ G, ∀ T, ∃ u, Drv (X ω) u (Wb ω) T

theorem ae_chain [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hf : FlatW X G Wb)
    (hw : w.legal) (hq : 0 < q) : ∀ᵐ ω ∂P, ∀ T, ∃ u, Drv (X ω) u (Wb ω) T := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ v ∈ D, A0 w ≤ n → 200 * (n : ℝ) ≤ v.im →
      ∀ t ≤ Sg X w G Wb e n ω, (Gf (X ω) t v).im = v.im + (Ih (X ω) (Wb ω) v t).im := by
    refine ae_all_iff.2 fun n => (ae_ball_iff hDc).2 fun v _ => ?_
    by_cases hn : A0 w ≤ n ∧ 200 * (n : ℝ) ≤ v.im
    · filter_upwards [im_loewner hc hf hw hq hn.1 hn.2] with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h2 h3 => absurd ⟨h2, h3⟩ hn
  filter_upwards [h1, hc.ae] with ω h2 hω T
  obtain ⟨M₀, hM₀⟩ := hc.exhaust hw ω T
  obtain ⟨n, hn⟩ := exists_nat_ge (max M₀ (A0 w))
  have hnA : A0 w ≤ n := (le_max_right _ _).trans hn
  have hTn := hM₀ n ((le_max_left _ _).trans hn)
  exact ⟨_, Drv.of (hc.val ω hω) (hc.Wc ω hω) (hf ω hω) ((A0_ge w).trans hnA)
    (fun s hs => (hc.bd hw hω hnA (hs.trans hTn)).1) (hc.W0 hω) (hc.Wi ω hω) hDd
    fun v hv hv2 t ht => h2 n v hv hnA hv2 t (ht.trans hTn)⟩

theorem FlatW.sub {G' : Set Ω} (h : FlatW X G Wb) (hs : G' ⊆ G) : FlatW X G' Wb :=
  fun ω hω => h ω (hs hω)

theorem exists_chain [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hf : FlatW X G Wb)
    (hw : w.legal) (hq : 0 < q) :
    ∃ G' ⊆ G, Core P F X q w b G' Wb e ∧ FlatW X G' Wb ∧ Chain X G' Wb := by
  obtain ⟨G', hs, h1, h2⟩ := hc.refine hw (ae_chain hc hf hw hq)
  exact ⟨G', hs, h1, hf.sub hs, h2⟩

end IGBlueprint.Lib.N29_4Fin
