import MoT.S08HD
import MoT.S08HF
import MoT.S06O4

/-!
# 8h.

No difference from the plan. Used from other prefixes: 6.O4 (`S06O4.beyond_cut`), 3.A2 (`S03A2.area_class`), 3.A5
(`S03A5.diffuse_support`), 3.A8 (`S03A8.sections_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc6 Sk08

variable {D : Anc6.Frame} {Ω : Type} [mΩ : MeasurableSpace Ω] {R : Run D Ω}

/-- **8h1, the observations** (lines 344 to 397): they form a filtration; the field on the left half-strip is progressive; on the event that `t`
is in an open gap, everything observed through `t` is known from the geometry and the field on the exterior at the time `t` alone. -/
theorem observations (G : R.Geom) (hm : ∀ t, Measurable (R.field t))
    {γ : ℝ} (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) :
    ∃ 𝒪 : Filtration ℝ≥0 mΩ, (∀ t, 𝒪 t = R.obs t) ∧
      Prog 𝒪 (fun t ω => if R.stop 0 ω ≤ t ∧ 0 < R.sep t ω then some (restrictField leftStrip (R.strip γ t ω)) else none) ∧
      ∀ t A, MeasurableSet[𝒪 t] A →
        ∃ A', MeasurableSet[seen (R.info t) D (R.chart t) (R.field t)] A' ∧
          A ∩ {ω | R.Active t ω} = A' ∩ {ω | R.Active t ω} := by
  obtain ⟨𝒪, h𝒪⟩ := exists_filt G hm
  exact ⟨𝒪, h𝒪, left_prog G hc h𝒪, fun t A hA => mem_trace (obs_le_trace G hc t A (h𝒪 t ▸ hA))⟩

/-- **8h2, regularity of the component fields** (lines 404 to 416), at all times in open gaps at once. -/
theorem regularity {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {ρ : Test D.win} (G : R.Geom) (L : R.Law γ w P ρ) :
    ∀ᵐ ω ∂P, ∀ t, R.Active t ω →
      GoodModes (R.strip γ t ω) ∧
      QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ (R.strip γ t ω)) (qArea γ (R.strip γ t ω)) ∧
      diffuseSupport (points quantumStrip) (qArea γ (R.strip γ t ω)) ∧
      ∀ x : ℝ, qArea γ (R.strip γ t ω) {z | z.re = x} = 0 :=
  (fine_all hγ G L).mono fun _ h t ht => ⟨S06O3.goodModes_of_modeGood (h t ht).modes, (h t ht).lim, (h t ht).supp, (h t ht).sect⟩

/-- **8h3, the conditional law beyond the cut** (lines 399 to 404): Lemma 6.2 at a deterministic time in an open gap. -/
theorem beyond {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {ρ : Test D.win} (G : R.Geom) (L : R.Law γ w P ρ) (t : ℝ≥0) :
    AEMeasurable (fun ω => fresh (wedgeDrift γ w) (R.strip γ t ω)) (P.restrict {ω | R.Active t ω}) ∧
    ∀ A, MeasurableSet[seen (R.info t) D (R.chart t) (R.field t)] A → ∀ B, MeasurableSet B →
      P (A ∩ {ω | R.Active t ω} ∩ {ω | fresh (wedgeDrift γ w) (R.strip γ t ω) ∈ B}) =
        P (A ∩ {ω | R.Active t ω}) * mixField B :=
  (S06O4.beyond_cut hγ D (L.law t)
    (fun z hz => S05M6.KnownBy.of_measurable (by
      refine (congrArg (@Measurable _ _ (R.info t) _) (funext fun ω => ?_)).mp (meas_chart_at G t hz)
      simp only [indicator_apply]))
    (ae_of_all _ fun ω h => G.free ω t h)
    ((fine_at hγ G L t).mono fun _ h hω => S06O3.goodModes_of_modeGood (h hω).modes)
    fun A hA => known_pin G L.move L.mass L.pin t P A hA).2

/-- **8h, from the geometry to the conditions of Theorem 6.3** (`11-geometry.tex`, lines 329 to 420). A `Run` with
`Geom`, `Law` and finite area in each block is an exploration in the sense of Theorem 6.3, for the observations `Run.obs`. -/
theorem exploration {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {P : Measure Ω} {ρ : Test D.win} (G : R.Geom) (L : R.Law γ w P ρ)
    (hfin : ∀ᵐ ω ∂P, ∀ j, (∑' g : Gap R.sep R.stop ω, if g.1.2 ≤ R.stop j ω then g.area γ (R.strip γ) else 0) < ⊤) :
    ∃ 𝒪 : Filtration ℝ≥0 mΩ, (∀ t, 𝒪 t = R.obs t) ∧ Exploration γ w P 𝒪 R.sep R.stop (R.strip γ) R.pos := by
  obtain ⟨𝒪, h𝒪, hleft, hknown⟩ := observations G L.meas L.move
  have hle : ∀ t, R.info t ≤ 𝒪 t := fun t => by
    rw [h𝒪 t]; exact le_sup_left.trans le_sup_left
  have hreg := regularity hγ G L
  refine ⟨𝒪, h𝒪, ?_⟩
  exact
    { adapted := fun t => (G.adapted t).mono (hle t) le_rfl
      cont := ae_of_all _ G.cont
      nonneg := ae_of_all _ fun ω t => G.nonneg t ω
      stop := fun j t => hle t _ (G.stopping j t)
      mono := ae_of_all _ G.mono
      zero := ae_of_all _ fun ω j => G.zero j ω
      exhaust := ae_of_all _ G.exhaust
      chart := ae_of_all _ fun ω s t h => by
        rcases le_total s t with hst | hst
        · exact strip_move G L.move hst h
        · exact strip_back G L.move hst ⟨by rw [min_comm]; exact h.1, by rw [uIcc_comm]; exact h.2⟩
      cut := ae_of_all _ G.cut
      left := hleft
      shift := fun T => (G.shift T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (hle T))) le_rfl
      modes := hreg.mono fun ω h t h0 h1 => (h t ⟨h0, h1⟩).1
      area := hreg.mono fun ω h t h0 h1 => (h t ⟨h0, h1⟩).2
      finite := hfin
      future := fun t => by
        obtain ⟨h1, h2⟩ := beyond hγ G L t
        refine ⟨h1, fun A hA B hB => ?_⟩
        obtain ⟨A', hA', e⟩ := hknown t A hA
        have := h2 A' hA' B hB
        rw [← e] at this
        exact this }

end MoT.S08H
