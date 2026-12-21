import IGBlueprint.Lib.N8_2Prox
import IGBlueprint.Lib.N8_2Up

/-!
# 8.2: one-sided total variation along record chains

`TVLe μ ν δ`: every measurable `[0,1]`-valued test function has `∫ f dμ ≤ ∫ f dν + δ`. This is the
form in which the 8.2 core compares the changed and the original upward walks (C1):

* `tvLe_of_coupling`: a coupling that agrees on a measurable set `G` of pairs costs `J Gᶜ`. This is
  how `N8_2Up.FarStage` (stages agree within a radius except with small probability) enters;
* `tvLe_map`: images under one measurable map (the deterministic step `N8_2Lift.stepWith` and the
  far lift);
* `tvLe_bind`: mixtures. The error is the one of the mixing laws plus the averaged error of the
  kernels. With `N8_2Chain.stage_given` (the stage given the history has law `stageLaw k word`)
  this is the induction step along the record chain;
* `tvLe_trans`, `tvLe_mono`, `tvLe_refl`;
* `near_of_tvLe`: total variation gives `N8_2Prox.Near` at every positive radius. It also feeds
  `N8_2Split.RecordNearTV`, whose total-variation clause is `TVLe` unfolded.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_2TV
open IGBlueprint IGBlueprint.Lib

section
variable {S A : Type} [MeasurableSpace S] [MeasurableSpace A]

/-- One-sided total variation `δ` of `μ` against `ν`, tested by measurable `[0,1]`-valued functions. -/
def TVLe (μ ν : Measure S) (δ : ℝ≥0∞) : Prop :=
  ∀ f : S → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) → ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + δ

theorem tvLe_refl (μ : Measure S) : TVLe μ μ 0 := fun f _ _ => by rw [add_zero]

theorem tvLe_mono {μ ν : Measure S} {δ δ' : ℝ≥0∞} (h : δ ≤ δ') (hμ : TVLe μ ν δ) :
    TVLe μ ν δ' :=
  fun f hf hf1 => (hμ f hf hf1).trans (add_le_add_left h _)

theorem tvLe_trans {μ ν ρ : Measure S} {δ δ' : ℝ≥0∞} (h1 : TVLe μ ν δ) (h2 : TVLe ν ρ δ') :
    TVLe μ ρ (δ + δ') := fun f hf hf1 => by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + δ := h1 f hf hf1
    _ ≤ (∫⁻ x, f x ∂ρ + δ') + δ := add_le_add_right (h2 f hf hf1) _
    _ = ∫⁻ x, f x ∂ρ + (δ + δ') := by ring

/-- **Images under one measurable map.** -/
theorem tvLe_map {μ ν : Measure S} {δ : ℝ≥0∞} {T : S → A} (hT : Measurable T)
    (h : TVLe μ ν δ) : TVLe (μ.map T) (ν.map T) δ := fun f hf hf1 => by
  rw [lintegral_map hf hT, lintegral_map hf hT]
  exact h (f ∘ T) (hf.comp hT) fun x => hf1 (T x)

/-- **Couplings.** A coupling of `μ` and `ν` whose coordinates agree on a measurable set `G` of pairs
gives total variation `J Gᶜ`. -/
theorem tvLe_of_coupling {μ ν : Measure S} {J : Measure (S × S)} (h1 : J.map Prod.fst = μ)
    (h2 : J.map Prod.snd = ν) {G : Set (S × S)} (hG : MeasurableSet G)
    (hdiag : ∀ p ∈ G, p.1 = p.2) : TVLe μ ν (J Gᶜ) := fun f hf hf1 => by
  subst h1
  subst h2
  rw [lintegral_map hf measurable_fst, lintegral_map hf measurable_snd,
    ← lintegral_add_compl (fun p : S × S => f p.1) hG]
  have e1 : ∫⁻ p in G, f p.1 ∂J = ∫⁻ p in G, f p.2 ∂J :=
    setLIntegral_congr_fun hG fun p hp => by
      show f p.1 = f p.2
      rw [hdiag p hp]
  have e2 : ∫⁻ p in Gᶜ, f p.1 ∂J ≤ J Gᶜ := by
    calc ∫⁻ p in Gᶜ, f p.1 ∂J ≤ ∫⁻ _ in Gᶜ, 1 ∂J := lintegral_mono fun p => hf1 p.1
      _ = J Gᶜ := by rw [setLIntegral_const, one_mul]
  rw [e1]
  exact add_le_add (setLIntegral_le_lintegral G _) e2

/-- **Mixtures.** The error of the mixing laws plus the averaged error of the kernels. The comparison
kernel `κ` is measurable with mass at most one (a Markov version); the compared kernel `κ'` need only
be a.e. measurable, and the kernel bound need only hold a.e. (A version a.e. equal for two laws at
once comes from `AEMeasurable.add_measure`.) -/
theorem tvLe_bind {μ' μ : Measure S} {δ : ℝ≥0∞} (hμ : TVLe μ' μ δ) {κ' κ : S → Measure A}
    (hκ' : AEMeasurable κ' μ') (hκ : Measurable κ) (hκ1 : ∀ s, κ s univ ≤ 1) {τ : S → ℝ≥0∞}
    (hκκ : ∀ᵐ s ∂μ', TVLe (κ' s) (κ s) (τ s)) :
    TVLe (μ'.bind κ') (μ.bind κ) (∫⁻ s, τ s ∂μ' + δ) := fun f hf hf1 => by
  rw [Measure.lintegral_bind hκ' hf.aemeasurable,
    Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  have hg : Measurable fun s => ∫⁻ a, f a ∂(κ s) := (Measure.measurable_lintegral hf).comp hκ
  have hg1 : ∀ s, ∫⁻ a, f a ∂(κ s) ≤ 1 := fun s =>
    calc ∫⁻ a, f a ∂(κ s) ≤ ∫⁻ _, 1 ∂(κ s) := lintegral_mono fun a => hf1 a
      _ = κ s univ := by rw [lintegral_const, one_mul]
      _ ≤ 1 := hκ1 s
  calc ∫⁻ s, ∫⁻ a, f a ∂(κ' s) ∂μ' ≤ ∫⁻ s, (∫⁻ a, f a ∂(κ s) + τ s) ∂μ' :=
        lintegral_mono_ae (hκκ.mono fun s hs => hs f hf hf1)
    _ = ∫⁻ s, ∫⁻ a, f a ∂(κ s) ∂μ' + ∫⁻ s, τ s ∂μ' := lintegral_add_left hg _
    _ ≤ (∫⁻ s, ∫⁻ a, f a ∂(κ s) ∂μ + δ) + ∫⁻ s, τ s ∂μ' := add_le_add_right (hμ _ hg hg1) _
    _ = ∫⁻ s, ∫⁻ a, f a ∂(κ s) ∂μ + (∫⁻ s, τ s ∂μ' + δ) := by ring

/-- **Observables of coupled laws.** An observable that is equal off a set `E` of pairs moves by at
most `J E` (outer measure; `E` need not be measurable), in either direction. -/
theorem tvLe_of_agree {Y : Type} [MeasurableSpace Y] [MeasurableEq Y] {μ ν : Measure S}
    {J : Measure (S × S)} (hJ : Coupling J μ ν) {O : S → Y} (hO : Measurable O) {E : Set (S × S)}
    (hE : ∀ p ∉ E, O p.1 = O p.2) : TVLe (μ.map O) (ν.map O) (J E) := by
  have hm : Measurable fun p : S × S => (O p.1, O p.2) :=
    (hO.comp measurable_fst).prodMk (hO.comp measurable_snd)
  have h1 : (J.map fun p => (O p.1, O p.2)).map Prod.fst = μ.map O := by
    rw [Measure.map_map measurable_fst hm, ← hJ.1, Measure.map_map hO measurable_fst]
    try rfl
  have h2 : (J.map fun p => (O p.1, O p.2)).map Prod.snd = ν.map O := by
    rw [Measure.map_map measurable_snd hm, ← hJ.2, Measure.map_map hO measurable_snd]
    try rfl
  refine tvLe_mono ?_ (tvLe_of_coupling h1 h2 measurableSet_diagonal fun p hp => hp)
  rw [Measure.map_apply hm measurableSet_diagonal.compl]
  refine measure_mono fun p hp => ?_
  by_contra hpE
  exact hp (hE p hpE)

/-- `tvLe_of_agree` in the other direction. -/
theorem tvLe_of_agree' {Y : Type} [MeasurableSpace Y] [MeasurableEq Y] {μ ν : Measure S}
    {J : Measure (S × S)} (hJ : Coupling J μ ν) {O : S → Y} (hO : Measurable O) {E : Set (S × S)}
    (hE : ∀ p ∉ E, O p.1 = O p.2) : TVLe (ν.map O) (μ.map O) (J E) := by
  have hm : Measurable fun p : S × S => (O p.2, O p.1) :=
    (hO.comp measurable_snd).prodMk (hO.comp measurable_fst)
  have h1 : (J.map fun p => (O p.2, O p.1)).map Prod.fst = ν.map O := by
    rw [Measure.map_map measurable_fst hm, ← hJ.2, Measure.map_map hO measurable_snd]
    try rfl
  have h2 : (J.map fun p => (O p.2, O p.1)).map Prod.snd = μ.map O := by
    rw [Measure.map_map measurable_snd hm, ← hJ.1, Measure.map_map hO measurable_fst]
    try rfl
  refine tvLe_mono ?_ (tvLe_of_coupling h1 h2 measurableSet_diagonal fun p hp => hp)
  rw [Measure.map_apply hm measurableSet_diagonal.compl]
  refine measure_mono fun p hp => ?_
  by_contra hpE
  exact hp (hE p hpE).symm

end

/-- **FarStage in total variation.** Under the stage-level C1 input `N8_2Up.FarStage`, every stage
observable that is equal on stages agreeing within the radius `R` has a changed law within `δ n` of
the original one in total variation, with `δ n → 0`. -/
theorem farStage_tv {k : ℝ} (hfar : N8_2Up.FarStage k) {w : Word} {c : ℝ} {x : ℕ → ℝ}
    (hw : w.ready) (hx : ∀ n, (N8_2Up.farLeft w (x n) c).ready) (hxl : Tendsto x atTop atBot)
    (R : ℝ) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
      ∀ (Y : Type) [MeasurableSpace Y] [MeasurableEq Y] (O : Stage → Y), Measurable O →
        (∀ a b, N8_2Up.AgreeWithin w R a b → O a = O b) → ∀ n,
          TVLe ((stageLaw k (N8_2Up.farLeft w (x n) c)).map O) ((stageLaw k w).map O) (δ n) := by
  obtain ⟨J, hJ, hlim⟩ := hfar w c x hw hx hxl R
  refine ⟨fun n => J n {p | ¬ N8_2Up.AgreeWithin w R p.1 p.2}, hlim, ?_⟩
  intro Y _ _ O hO hag n
  refine tvLe_of_agree' (hJ n) hO fun p hp => hag p.1 p.2 ?_
  by_contra h
  exact hp h

/-- **FarStage in total variation, on a good set of original stages.** IG: each original upward launch
before the last connector has finite threshold (2.6, outercluster), hence a compact hull; on fixed
capacity and driver bounds the far drift vanishes. So the record step is read only on a measurable
set `G` of original stages (finite life, trace within `R`), and the cost of leaving it,
`stageLaw k w Gᶜ`, goes to zero as `R → ∞` (exhaustion). -/
theorem farStage_tv_on {k : ℝ} (hfar : N8_2Up.FarStage k) {w : Word} {c : ℝ} {x : ℕ → ℝ}
    (hw : w.ready) (hx : ∀ n, (N8_2Up.farLeft w (x n) c).ready) (hxl : Tendsto x atTop atBot)
    (R : ℝ) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
      ∀ (G : Set Stage), MeasurableSet G →
      ∀ (Y : Type) [MeasurableSpace Y] [MeasurableEq Y] (O : Stage → Y), Measurable O →
        (∀ a b, a ∈ G → N8_2Up.AgreeWithin w R a b → O a = O b) → ∀ n,
          TVLe ((stageLaw k (N8_2Up.farLeft w (x n) c)).map O) ((stageLaw k w).map O)
            (δ n + stageLaw k w Gᶜ) := by
  obtain ⟨J, hJ, hlim⟩ := hfar w c x hw hx hxl R
  refine ⟨fun n => J n {p | ¬ N8_2Up.AgreeWithin w R p.1 p.2}, hlim, ?_⟩
  intro G hG Y _ _ O hO hag n
  have h := tvLe_of_agree' (hJ n) hO
    (E := {p | ¬ N8_2Up.AgreeWithin w R p.1 p.2} ∪ Prod.fst ⁻¹' Gᶜ) fun p hp => by
      have h1 : N8_2Up.AgreeWithin w R p.1 p.2 := by
        by_contra h
        exact hp (Or.inl h)
      have h2 : p.1 ∈ G := by
        by_contra h
        exact hp (Or.inr h)
      exact hag p.1 p.2 h2 h1
  refine tvLe_mono ?_ h
  have hfst : J n (Prod.fst ⁻¹' Gᶜ) = stageLaw k w Gᶜ := by
    rw [← Measure.map_apply measurable_fst hG.compl, (hJ n).1]
  calc J n ({p | ¬ N8_2Up.AgreeWithin w R p.1 p.2} ∪ Prod.fst ⁻¹' Gᶜ)
      ≤ J n {p | ¬ N8_2Up.AgreeWithin w R p.1 p.2} + J n (Prod.fst ⁻¹' Gᶜ) :=
        measure_union_le _ _
    _ = J n {p | ¬ N8_2Up.AgreeWithin w R p.1 p.2} + stageLaw k w Gᶜ := by rw [hfst]

/-- **Finite threshold of the original left launches (open input, traced).** IG (proof of
`lem:inwardshieldlimit`): "each original upward launch has final totals `-2-w, t`, so Lemma
outercluster forces finite threshold, since swallowing the last left mark itself kills". The frozen
`n2_6` and its consequence `N5_2.ae_finite_life_of_right_total` concern the outermost *right* mark.
The left pass needs the mirror statement below, the exact left mirror of
`N5_2.ae_finite_life_of_right_total`. It follows from them by the reflection symmetry of stage laws
(`z ↦ -z̄`, exchanging the sides: `N15_3.isStageLaw_swap` with `N2_3.isStageLaw_unique`). It is
proved for every `q > 0` as `N8_2Mirror.leftFiniteLife`. -/
def LeftFiniteLife (q : ℝ) : Prop :=
  ∀ w : Word, w.ready → ∀ i : Fin w.left.length, w.xL i < 0 → (∀ j : Fin w.left.length, j ≤ i) →
    w.total .left ≤ -2 → -2 < w.total .right → ∀ᵐ a ∂stageLaw q w, a.life < ⊤

/-- **Total variation gives `Near`** at every positive radius. -/
theorem near_of_tvLe {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {ρ : ℝ}
    (hρ : 0 < ρ) {μ ν : Measure X} {δ : ℝ≥0∞} (h : TVLe μ ν δ) : N8_2Prox.Near ρ δ μ ν :=
  N8_2Prox.near_of_le hρ fun B hB => by
    have h1 : ∀ x, B.indicator (1 : X → ℝ≥0∞) x ≤ 1 := fun x => by
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact le_rfl
      · rw [Set.indicator_of_notMem hx]
        exact zero_le_one
    have h2 := h (B.indicator 1) (measurable_one.indicator hB) h1
    rwa [lintegral_indicator_one hB, lintegral_indicator_one hB] at h2

end IGBlueprint.Lib.N8_2TV
