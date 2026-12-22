import IGBlueprint.Lib.N5_4FinCouple
import IGBlueprint.Lib.N5_4FinTrace
import IGBlueprint.Lib.N5_4FinLand
import IGBlueprint.Lib.N6_1Law

/-!
# Node 5.4: samples of a chordal law and the change of weights

* `Sample k w P X η`: on `(Ω, P)` a frozen drive `X` of the word `w` with its trace `η`.
* `Sample.chordal_land`: the chordal law of a landing is the probability that the trace lands.
* `Sample.reweight`: the change of weights of `exists_reweight`, for words.
* **`land_reweight`**: if the chordal law of `w` charges the landings with trace in a ball of
  radius `R`, so does the chordal law of every word with the same positions whose changed marks lie
  beyond `5 R + 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint InteractingSLE InteractingSLE.Sec2 IGBlueprint.Lib.StageLaw
  IGBlueprint.Lib.N61_1

/-- A sample of the chordal law: a frozen drive with its trace. -/
structure Sample (k : ℝ) (w : Word) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Drive) (η : Ω → ℝ≥0 → ℂ) : Prop where
  ev : ∃ F B, Evolves k w P F X B
  mX : Measurable X
  mη : Measurable η
  cont : ∀ ω, Continuous (X ω).W ∧ ∀ s i, Continuous ((X ω).V s i)
  frozen : ∀ᵐ ω ∂P, (X ω).frozen w
  gen : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩

variable {k : ℝ} {w : Word}

theorem exists_sample (hk : 0 < k) (hw : w.ordered) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Drive) (η : Ω → ℝ≥0 → ℂ),
      Sample k w P X η := by
  obtain ⟨Ω, mΩ, P, X, hX, ⟨F, B, hE⟩, hc, hf⟩ := exists_frozen_drive hk hw
  obtain ⟨η, hη, -, hg⟩ := traceStep hk hw Ω mΩ P F X B hX hE hf
  exact ⟨Ω, mΩ, P, X, η, ⟨F, B, hE⟩, hX, hη, hc, hf, hg⟩

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Drive}
  {η : Ω → ℝ≥0 → ℂ}

theorem Sample.prob (S : Sample k w P X η) : IsProbabilityMeasure P := S.ev.choose_spec.choose_spec.1

/-- The good samples. -/
theorem Sample.ae_path (S : Sample k w P X η) : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧
    (X ω).W 0 = 0 ∧ ∃ b : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (X ω).W
      ((X ω).left w) ((X ω).right w) b (X ω).life := by
  obtain ⟨F, B, hE⟩ := S.ev
  filter_upwards [S.gen, hE.2.2.2.2.2] with ω hg hp
  exact ⟨hg, hp.1, _, hp⟩

/-- **The law of a landing.** -/
theorem Sample.chordal_land (hk : ordinary k) (hw : w.ready) (S : Sample k w P X η) {J : Set ℝ}
    {F : Set ℂ} (hJ : IsCompact J) (hJne : J.Nonempty) (hJ0 : (0 : ℝ) ∉ J) (hF : IsCompact F) :
    chordal k w (Land J F) = P {ω | SLand J F ⟨X ω, η ω⟩} := by
  obtain ⟨F', B, hE⟩ := S.ev
  have hm : Measurable fun ω => (X ω).killed w := N2_1.measurable_killed w S.mX fun ω => S.cont ω
  have e : chordal k w = P.map fun ω => pathOf ((X ω).killed w) := by
    rw [N6_1.chordal_eq_of_evolves hk.1 hw.1 hE, Measure.map_map measurable_pathOf hm]
    rfl
  have h0 : ∀ᵐ c ∂chordal k w, c.run 0 = pt 0 :=
    (N4_5ZY.ae_rooted_noPole hk hw).mono fun c hc => hc.1
  have hnull := nullMeasurableSet_land hJ hJne hJ0 hF h0
  rw [e] at hnull ⊢
  have hm2 : Measurable fun ω => pathOf ((X ω).killed w) := measurable_pathOf.comp hm
  rw [Measure.map_apply₀ hm2.aemeasurable hnull]
  refine measure_congr ?_
  filter_upwards [S.ae_path] with ω hω
  obtain ⟨hg, hW0, -⟩ := hω
  refine propext ?_
  show pathOf ((X ω).killed w) ∈ Land J F ↔ SLand J F ⟨X ω, η ω⟩
  rw [pathOf_killed (a := ⟨X ω, η ω⟩) w hg (S.cont ω).1 hW0]
  exact path_mem_land hg

/-- Moving an evolution to a word with the same marks. -/
theorem evolution_cast {nL nR : ℕ} {v : Word} (hl : nL = v.left.length)
    (hr : nR = v.right.length) {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    (hxL : ∀ i, v.xL (Fin.cast hl i) = xL i) (hρL : ∀ i, v.ρL (Fin.cast hl i) = ρL i)
    (hxR : ∀ i, v.xR (Fin.cast hr i) = xR i) (hρR : ∀ i, v.ρR (Fin.cast hr i) = ρR i)
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k xL xR ρL ρR P F W VL VR B ζ) :
    IsIntegratedSLEEvolution k v.xL v.xR v.ρL v.ρR P F W (fun i => VL (Fin.cast hl.symm i))
      (fun i => VR (Fin.cast hr.symm i)) B ζ := by
  subst hl hr
  have e1 : v.xL = xL := funext hxL
  have e2 : v.ρL = ρL := funext hρL
  have e3 : v.xR = xR := funext hxR
  have e4 : v.ρR = ρR := funext hρR
  rw [e1, e2, e3, e4]
  exact h

/-- **The change of weights for samples.** The word `v` has the positions of `w`, and the marks whose
weights change are not at `0`. -/
theorem Sample.reweight (hk : 0 < k) (hw : w.ready) (S : Sample k w P X η) {v : Word}
    (hv : v.ordered) (hl : w.left.length = v.left.length) (hr : w.right.length = v.right.length)
    (hxL : ∀ i, v.xL (Fin.cast hl i) = w.xL i) (hxR : ∀ i, v.xR (Fin.cast hr i) = w.xR i)
    (hL : ∀ i, v.ρL (Fin.cast hl i) ≠ w.ρL i → w.xL i ≠ 0)
    (hR : ∀ i, v.ρR (Fin.cast hr i) ≠ w.ρR i → w.xR i ≠ 0) {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    ∃ (Q : Measure Ω) (X' : Ω → Drive) (η' : Ω → ℝ≥0 → ℂ), P ≪ Q ∧ Sample k v Q X' η' ∧
      ∀ᵐ ω ∂P, ∀ s₀ : ℝ≥0, s₀ ≤ T → (s₀ : ℝ≥0∞) ≤ (X ω).life →
        (∀ t < s₀, (∀ i, v.ρL (Fin.cast hl i) ≠ w.ρL i → δ ≤ |(X ω).W t - (X ω).left w i t|) ∧
          ∀ i, v.ρR (Fin.cast hr i) ≠ w.ρR i → δ ≤ |(X ω).W t - (X ω).right w i t|) →
        (s₀ : ℝ≥0∞) ≤ (X' ω).life ∧ ∀ t < s₀, (X' ω).W t = (X ω).W t := by
  obtain ⟨F, B, hE⟩ := S.ev
  have hP : IsProbabilityMeasure P := hE.1
  obtain ⟨Q, 𝓖, B', gW, gL, gR, ζG, hQ, -, hPQ, hG, hag⟩ := exists_reweight hk hw.1 hw.2 hE.2
    (ρL' := fun i => v.ρL (Fin.cast hl i)) (ρR' := fun i => v.ρR (Fin.cast hr i)) hL hR hδ T
  have hG' := evolution_cast hl hr hxL (fun _ => rfl) hxR (fun _ => rfl) hG
  obtain ⟨hEv, hfr⟩ := evolves_driveOf hk hG'
  have hXm := measurable_driveOf hG'.2.1 hG'.2.2.1 hG'.2.2.2.1
  obtain ⟨η', hη', -, hg'⟩ := traceStep hk hv Ω mΩ Q _ _ _ hXm hEv hfr
  refine ⟨Q, _, η', hPQ, ⟨⟨_, _, hEv⟩, hXm, hη', fun ω => continuous_driveOf ω, hfr, hg'⟩, ?_⟩
  filter_upwards [hag, hPQ.ae_le (N6_1.ae_driveOf_eq hk hG')] with ω h1 h2 s₀ hT hs hgap
  obtain ⟨h3, h4⟩ := h1 s₀ hT hs hgap
  refine ⟨h3, fun t ht => ?_⟩
  rw [(h2 t (lt_of_lt_of_le (by exact_mod_cast ht) h3)).1]
  exact (h4 t ht).1.symm

/-- **Landings survive a change of the weights of far marks.** -/
theorem land_reweight (hk : ordinary k) (hw : w.ready) {v : Word}
    (hv : v.ready) (hl : w.left.length = v.left.length) (hr : w.right.length = v.right.length)
    (hxL : ∀ i, v.xL (Fin.cast hl i) = w.xL i) (hxR : ∀ i, v.xR (Fin.cast hr i) = w.xR i)
    {R : ℝ} (hR : 0 < R)
    (hfL : ∀ i, v.ρL (Fin.cast hl i) ≠ w.ρL i → w.xL i ≤ -(5 * R + 1))
    (hfR : ∀ i, v.ρR (Fin.cast hr i) ≠ w.ρR i → 5 * R + 1 ≤ w.xR i) {J : Set ℝ}
    {F : Set ℂ} (hJ : IsCompact J) (hJne : J.Nonempty) (hJ0 : (0 : ℝ) ∉ J) (hF : IsCompact F)
    (hFR : F ⊆ closedBall 0 R) (hpos : 0 < chordal k w (Land J F)) :
    0 < chordal k v (Land J F) := by
  obtain ⟨Ω, mΩ, P, X, η, S⟩ := exists_sample hk.1 hw.1
  obtain ⟨Q, X', η', hPQ, S', hag⟩ := S.reweight hk.1 hw hv.1 hl hr hxL hxR
    (fun i hi => by have := hfL i hi; linarith) (fun i hi => by have := hfR i hi; linarith)
    one_pos (R ^ 2).toNNReal
  rw [S.chordal_land hk hw hJ hJne hJ0 hF] at hpos
  rw [S'.chordal_land hk hv hJ hJne hJ0 hF]
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_
  have h1 := hPQ h0
  refine measure_mono_null_ae ?_ h1
  filter_upwards [S.ae_path, hag, hPQ.ae_le S'.ae_path] with ω hω hagω hω' hland
  obtain ⟨hg, hW0, b, hp⟩ := hω
  obtain ⟨hg', hW0', -⟩ := hω'
  obtain ⟨s₀, hs₀, hx, hF₀⟩ := hland
  have hWc := (S.cont ω).1
  have hWc' := (S'.cont ω).1
  have hball : ∀ s ≤ s₀, η ω s ∈ closedBall (0 : ℂ) R := fun s hs => hFR (hF₀ s hs)
  have hW5 : ∀ t < s₀, |(X ω).W t| ≤ 5 * R := fun t ht =>
    abs_W_le_of_trace (a := ⟨X ω, η ω⟩) hg hWc hW0
      (lt_of_lt_of_le (by exact_mod_cast ht) hs₀) hR fun s hs => hball s (hs.trans ht.le)
  have ht2 : ∀ t < s₀, (t : ℝ) ≤ R ^ 2 := fun t ht => by
    have := time_le_of_trace (a := ⟨X ω, η ω⟩) hg hWc hW0
      (lt_of_lt_of_le (by exact_mod_cast ht) hs₀) hR fun s hs => hball s (hs.trans ht.le)
    linarith [t.coe_nonneg]
  have hT : s₀ ≤ (R ^ 2).toNNReal := by
    by_contra hlt
    obtain ⟨t, h2, h3⟩ := exists_between (not_le.1 hlt)
    exact absurd (ht2 t h3) (not_le.2 (Real.toNNReal_lt_iff_lt_coe (sq_nonneg R) |>.1 h2))
  have hpu := hp.isSLEPathUpTo (le_refl (X ω).life)
  obtain ⟨hl', hW'⟩ := hagω s₀ hT hs₀ fun t ht => by
    have htl : (t : ℝ≥0∞) < (X ω).life := lt_of_lt_of_le (by exact_mod_cast ht) hs₀
    have hWt := abs_le.1 (hW5 t ht)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h2 : (X ω).left w i t ≤ w.xL i := LocalExt.vL_le_of_lt hpu i htl
      have h3 := hfL i hi
      exact le_trans (by linarith) (le_abs_self _)
    · have h2 : w.xR i ≤ (X ω).right w i t := LocalExt.le_vR_of_lt hpu i htl
      have h3 := hfR i hi
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have he := eta_congr (a := ⟨X' ω, η' ω⟩) (b := ⟨X ω, η ω⟩) hg' hWc' hW0' hg hWc hW0 hl' hs₀ hW'
  refine ⟨s₀, hl', ?_, fun s hs => ?_⟩
  · obtain ⟨x, hxJ, hxe⟩ := hx
    exact ⟨x, hxJ, (he s₀ le_rfl).trans hxe⟩
  · show η' ω s ∈ F
    rw [show η' ω s = η ω s from he s hs]
    exact hF₀ s hs

end

end IGBlueprint.Lib.N5_4Fin
