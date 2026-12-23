import IGBlueprint.Lib.N29_7FinUp
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N28_4FinRkA

/-! The three properties of the lenses of two rays with ordered lines, and their almost sure form. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- **The banks of the lenses, for two fine rays.** -/
theorem banks_of_partition {e e₂ : PlaneRay} (hf : Fine e) (hf₂ : Fine e₂) (p : Seed) (θ φ : ℝ)
    (hP : logPartition (sheets p θ e.sequence 0) (sheets p φ e₂.sequence 0) (sheets p θ e.sequence 1)) :
    ∀ l : Lens, l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1) →
      (∃ j : Lens, j.based p θ e.sequence ∧ j.dom = l.dom ∧ j.scaled) ∧
      (∃ j : Lens, j.based p θ e.sequence ∧ j.dom = l.dom ∧ j.chart = l.chart) ∧
      (l.calibrated (sheets p θ e.sequence 0) (sheets p θ e.sequence 1) →
        l.upright (sheets p φ e₂.sequence 0) (sheets p φ e₂.sequence 0).packedLine) := by
  intro l hl
  obtain ⟨n, hn⟩ := exists_based hf p θ hP hl
  obtain ⟨hL, -⟩ := exists_cellmap hf p θ hn.1
  obtain ⟨j, h1, h2, h3⟩ := exists_scaled hL hn
  exact ⟨⟨j, h1, h2, h3⟩, ⟨turnBy l n, hn, rfl, rfl⟩, upright_middle hf hf₂ p θ φ hP hl⟩

/-- The line order does not see the angles. -/
theorem partition_angle (p : Seed) (θ θ' φ φ' : ℝ) (γ δ : Ray)
    (h : logPartition (sheets p θ γ 0) (sheets p φ δ 0) (sheets p θ γ 1)) :
    logPartition (sheets p θ' γ 0) (sheets p φ' δ 0) (sheets p θ' γ 1) := h

variable {Ω : Type} [MeasurableSpace Ω]

/-- Both rays are fine after any common deck change, with the ordered lines. -/
theorem ae_partition_all
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, ∀ n : ℤ, logPartition (sheets p (θ 0) ((γ x 0).addIndex n) 0) (sheets p (θ 1) ((γ x 1).addIndex n) 0)
      (sheets p (θ 0) ((γ x 0).addIndex n) 1) := by
  rw [ae_all_iff]
  intro n
  have hσ : p.σ ≠ 0 := fun h0 => by rw [h0, div_zero] at hd; exact absurd (hd.1.trans hd.2) (lt_irrefl _)
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated :=
    N28_4Fin.Rk.ae_entrance_fst hp ((N28_1Fin.ae_goodPlane hp hk).mono fun e he => he.gen)
  have h1 : conicPair p P (fun i => θ i + ((fun _ => n : Fin 2 → ℤ) i : ℝ) * (p.r / p.σ)) h
      (fun ω i => Ray.addIndex (γ ω i) ((fun _ => n : Fin 2 → ℤ) i)) := N29_2.rayFamily_reindex hp hσ hg hgen _
  filter_upwards [h29_5 p P _ h _ hp hk h1 (by simpa using hd)] with x hx
  exact partition_angle p _ _ _ _ _ _ hx

theorem ae_fine {p : Seed} (hp : p.good) (hk : p.q < 4) : ∀ᵐ e ∂p.rayLaw, Fine e := by
  filter_upwards [N28_1Fin.ae_goodPlane hp hk, N28_4Fin.Rk.ae_logProps hp hk] with e h1 h2 using ⟨h1, h2⟩

/-- **Node 29.7, second part.** -/
theorem ae_absoluteBanks
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground ((γ x 0).companion (γ x 1)) := by
  filter_upwards [ae_partition_all h29_5 hp hk hg hd, N28_4Fin.Rk.ae_sample_shift hp hg (ae_fine hp hk)] with x h1 h2
  obtain ⟨e, he, i, hi⟩ := h2 0
  obtain ⟨e₂, he₂, i₂, hi₂⟩ := h2 1
  have h3 := h1 (γ x 0).groundIndex
  set n := (γ x 0).groundIndex
  have e1 : (γ x 0).ground = ((e.addIndex i).addIndex n).sequence := by
    show (γ x 0).addIndex n = _
    rw [hi, PlaneTurn.sequence_addIndex (e.addIndex i)]
  have e2 : (γ x 0).companion (γ x 1) = ((e₂.addIndex i₂).addIndex n).sequence := by
    show (γ x 1).addIndex n = _
    rw [hi₂, PlaneTurn.sequence_addIndex (e₂.addIndex i₂)]
  have e1' : (γ x 0).addIndex n = ((e.addIndex i).addIndex n).sequence := e1
  have e2' : (γ x 1).addIndex n = ((e₂.addIndex i₂).addIndex n).sequence := e2
  rw [e1', e2'] at h3
  rw [e1, e2]
  exact banks_of_partition ((he.addIndex i).addIndex n) ((he₂.addIndex i₂).addIndex n) p _ _ h3

end IGBlueprint.Lib.N29_7Fin
