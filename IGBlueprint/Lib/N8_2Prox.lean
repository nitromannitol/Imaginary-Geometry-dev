import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N1_1Cond
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Proximity of laws for the 8.2 core: one-sided Lévy–Prokhorov bounds

`Near ρ η μ ν`: every measurable `B` has `μ B ≤ ν (thickening ρ B) + η`. The steps of the 8.2
core (IG.tex 3263-3374) give bounds of three kinds, and all three are `Near`:
* couplings within `ρ` except with probability `η` (`near_of_coupling`): matched records and the
  extra arc shrinking to the top;
* total variation `η` (`near_of_le`): bounded Girsanov changes of drift, at cost `O(δ)`;
* images under maps moving `ρ`-close points `ρ'`-close (`near_map`): the converging inverse charts.

`Near` composes (`near_trans`). It passes to mixtures over a common record with an averaged error
(`near_bind`), which is how the proof resumes by each conditional law given its matched record;
no measurable choice of couplings is needed. `near_of_given` is the form with records:
conditional laws given by `Given`, a coupling of the record laws, and a measurable matched set.
`given_comp_pair` gives the conditional law of a measurable reading `Φ (F, N)` of the record and
fresh data (here, the down walk read from the up record and the fresh noise, 7.3). `eventually_near_of_approx` removes errors `η₀ δ`,
`η₁ δ → 0` as `δ ↓ 0`, taken after `i` is large. `weakFor_of_near` turns vanishing bounds into
`WeakFor`: Lévy–Prokhorov convergence implies weak convergence with no separability assumption
(Mathlib `LevyProkhorov.continuous_toMeasure_probabilityMeasure`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N8_2Prox

open IGBlueprint

section Generic
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- One-sided Lévy–Prokhorov bound at radius `ρ` and mass `η`. -/
def Near (ρ : ℝ) (η : ℝ≥0∞) (μ ν : Measure X) : Prop :=
  ∀ B : Set X, MeasurableSet B → μ B ≤ ν (thickening ρ B) + η

theorem near_mono {ρ ρ' : ℝ} {η η' : ℝ≥0∞} {μ ν : Measure X} (hρ : ρ ≤ ρ') (hη : η ≤ η')
    (h : Near ρ η μ ν) : Near ρ' η' μ ν := fun B hB =>
  (h B hB).trans (add_le_add (measure_mono (thickening_mono hρ B)) hη)

/-- **Total variation** bounds give `Near` at every positive radius. -/
theorem near_of_le {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ≥0∞} {μ ν : Measure X}
    (h : ∀ B : Set X, MeasurableSet B → μ B ≤ ν B + η) : Near ρ η μ ν := fun B hB =>
  (h B hB).trans (add_le_add (measure_mono (self_subset_thickening hρ B)) le_rfl)

/-- A law is near itself. -/
theorem near_refl {ρ : ℝ} (hρ : 0 < ρ) (μ : Measure X) : Near ρ 0 μ μ :=
  near_of_le hρ fun B _ => by rw [add_zero]

/-- **Couplings**: marginals of `π` are near within `ρ` up to the mass of `{ρ ≤ dist}`. -/
theorem near_of_coupling {π : Measure (X × X)} {μ ν : Measure X} (h1 : π.map Prod.fst = μ)
    (h2 : π.map Prod.snd = ν) (ρ : ℝ) : Near ρ (π {p | ρ ≤ dist p.1 p.2}) μ ν := by
  intro B hB
  subst h1
  subst h2
  rw [Measure.map_apply measurable_fst hB,
    Measure.map_apply measurable_snd isOpen_thickening.measurableSet]
  have hsub : Prod.fst ⁻¹' B ⊆
      Prod.snd ⁻¹' thickening ρ B ∪ {p : X × X | ρ ≤ dist p.1 p.2} := by
    intro p hp
    by_cases hd : ρ ≤ dist p.1 p.2
    · exact Or.inr hd
    · refine Or.inl (mem_thickening_iff.2 ⟨p.1, hp, ?_⟩)
      rw [dist_comm]
      exact not_le.1 hd
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Composition** of bounds. -/
theorem near_trans {ρ₁ ρ₂ : ℝ} {η₁ η₂ : ℝ≥0∞} {μ ν κ : Measure X} (h1 : Near ρ₁ η₁ μ ν)
    (h2 : Near ρ₂ η₂ ν κ) : Near (ρ₁ + ρ₂) (η₁ + η₂) μ κ := by
  intro B hB
  have hsub : thickening ρ₂ (thickening ρ₁ B) ⊆ thickening (ρ₁ + ρ₂) B := by
    rw [add_comm ρ₁ ρ₂]
    exact thickening_thickening_subset ρ₂ ρ₁ B
  calc μ B ≤ ν (thickening ρ₁ B) + η₁ := h1 B hB
    _ ≤ (κ (thickening ρ₂ (thickening ρ₁ B)) + η₂) + η₁ :=
        add_le_add (h2 _ isOpen_thickening.measurableSet) le_rfl
    _ ≤ (κ (thickening (ρ₁ + ρ₂) B) + η₂) + η₁ :=
        add_le_add (add_le_add (measure_mono hsub) le_rfl) le_rfl
    _ = κ (thickening (ρ₁ + ρ₂) B) + (η₁ + η₂) := by rw [add_assoc, add_comm η₂ η₁]

/-- **Images** under a measurable map moving `ρ`-close points `ρ'`-close. -/
theorem near_map {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (hf : Measurable f) {ρ ρ' : ℝ} (hu : ∀ x y, dist x y < ρ → dist (f x) (f y) < ρ')
    {η : ℝ≥0∞} {μ ν : Measure X} (h : Near ρ η μ ν) : Near ρ' η (μ.map f) (ν.map f) := by
  intro B hB
  rw [Measure.map_apply hf hB, Measure.map_apply hf isOpen_thickening.measurableSet]
  refine (h _ (hf hB)).trans (add_le_add (measure_mono ?_) le_rfl)
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  exact mem_thickening_iff.2 ⟨f z, hz, hu x z hxz⟩

/-- **Mixtures over a common record**: conditional bounds average. -/
theorem near_bind {Λ : Type} [MeasurableSpace Λ] (m : Measure Λ) {κ₁ κ₂ : Λ → Measure X}
    (h₁ : AEMeasurable κ₁ m) (h₂ : AEMeasurable κ₂ m) {ρ : ℝ} {η : Λ → ℝ≥0∞}
    (hη : AEMeasurable η m) (h : ∀ᵐ l ∂m, Near ρ (η l) (κ₁ l) (κ₂ l)) :
    Near ρ (∫⁻ l, η l ∂m) (m.bind κ₁) (m.bind κ₂) := by
  intro B hB
  rw [Measure.bind_apply hB h₁, Measure.bind_apply isOpen_thickening.measurableSet h₂,
    ← lintegral_add_right' (fun l => κ₂ l (thickening ρ B)) hη]
  exact lintegral_mono_ae (h.mono fun l hl => hl B hB)

/-- **Errors vanishing after the limit.** Bounds with errors `η₁ δ` in radius and `η₀ δ` in mass,
`η₀, η₁ → 0` as `δ ↓ 0`, for each `δ > 0` once `i` is large, give bounds at every scale. -/
theorem eventually_near_of_approx {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (η₀ η₁ : ℝ → ℝ) (h0 : Tendsto η₀ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto η₁ (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L,
      Near (ε + η₁ δ) (ENNReal.ofReal (ε + η₀ δ)) (μ i) ν)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in L, Near ε (ENNReal.ofReal ε) (μ i) ν := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := ((h0.eventually (gt_mem_nhds (half_pos hε))).and
    ((h1.eventually (gt_mem_nhds (half_pos hε))).and hpos)).exists
  filter_upwards [h δ hδ (ε / 2) (half_pos hε)] with i hi
  exact near_mono (by linarith) (ENNReal.ofReal_le_ofReal (by linarith)) hi

/-! ### Resuming by the conditional laws given a matched record -/

section Mixture
variable {H : Type} [MeasurableSpace H]

/-- **The law of an observation is the mixture of its conditional laws.** -/
theorem map_eq_bind_of_given {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → H}
    {G : Ω → X} {K : H → Measure X} (h : Given P F G K) : P.map G = (P.map F).bind K := by
  ext B hB
  have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  rw [Measure.map_apply_of_aemeasurable h.2.1 hB, Measure.bind_apply hB h.2.2.1,
    lintegral_map' hKB h.1]
  have e := h.2.2.2.2 univ B MeasurableSet.univ hB
  rw [preimage_univ, Measure.restrict_univ] at e
  rw [← e]
  congr 1
  ext ω
  simp

/-- Mixing over an image law is mixing the composed kernel. -/
theorem bind_map_eq {Λ : Type} [MeasurableSpace Λ] {J : Measure Λ} {f : Λ → H}
    (hf : Measurable f) {K : H → Measure X} (hK : AEMeasurable K (J.map f)) :
    (J.map f).bind K = J.bind (K ∘ f) := by
  ext B hB
  have hKB : AEMeasurable (fun x => K x B) (J.map f) :=
    (Measure.measurable_coe hB).comp_aemeasurable hK
  rw [Measure.bind_apply hB hK, Measure.bind_apply hB (hK.comp_measurable hf),
    lintegral_map' hKB hf.aemeasurable]
  try rfl

/-- **Resume by each conditional law given its matched record.** Observations `D`, `D'` with
conditional laws `K`, `K'` given records `F`, `F'`; a probability coupling `J` of the two record
laws; on a measurable set `G` of matched pairs the conditional laws are near. Then the observation
laws are near, with the mass of the unmatched pairs added. -/
theorem near_of_given {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {F : Ω → H} {F' : Ω' → H} {D : Ω → X} {D' : Ω' → X}
    {K K' : H → Measure X} (hg : Given P F D K) (hg' : Given P' F' D' K')
    {J : Measure (H × H)} [IsProbabilityMeasure J] (hJ1 : J.map Prod.fst = P'.map F')
    (hJ2 : J.map Prod.snd = P.map F) {G : Set (H × H)} (hG : MeasurableSet G) {ρ : ℝ}
    {η : ℝ≥0∞} (hnear : ∀ l ∈ G, Near ρ η (K' l.1) (K l.2)) :
    Near ρ (η + J Gᶜ) (P'.map D') (P.map D) := by
  have hK' : AEMeasurable K' (J.map Prod.fst) := by rw [hJ1]; exact hg'.2.2.1
  have hK : AEMeasurable K (J.map Prod.snd) := by rw [hJ2]; exact hg.2.2.1
  have hprob : ∀ᵐ l ∂J, IsProbabilityMeasure (K' l.1) := by
    have h1 := hg'.2.2.2.1
    rw [← hJ1] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hind : Measurable (Gᶜ.indicator fun _ : H × H => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hG.compl
  have hmix := near_bind J (hK'.comp_measurable measurable_fst)
    (hK.comp_measurable measurable_snd) (η := fun l => Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) l + η)
    (hind.add measurable_const).aemeasurable (ρ := ρ) (by
      filter_upwards [hprob] with l hl
      by_cases hlG : l ∈ G
      · exact near_mono le_rfl le_add_self (hnear l hlG)
      · intro B _
        have e1 : Gᶜ.indicator (fun _ : H × H => (1 : ℝ≥0∞)) l = 1 :=
          Set.indicator_of_mem (show l ∈ Gᶜ from hlG) _
        show K' l.1 B ≤ K l.2 (thickening ρ B) + (Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) l + η)
        rw [e1]
        calc K' l.1 B ≤ 1 := prob_le_one
          _ ≤ 1 + η := le_self_add
          _ ≤ K l.2 (thickening ρ B) + (1 + η) := le_add_self)
  have hmass : ∫⁻ l, (Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) l + η) ∂J = η + J Gᶜ := by
    rw [lintegral_add_left hind, lintegral_indicator_const hG.compl, lintegral_const,
      measure_univ, one_mul, mul_one, add_comm]
  rw [hmass, ← bind_map_eq measurable_fst hK', ← bind_map_eq measurable_snd hK, hJ1, hJ2,
    ← map_eq_bind_of_given hg', ← map_eq_bind_of_given hg] at hmix
  exact hmix

/-- **Conditional laws of a measurable reading (G1).** If `N` has conditional law `K` given `F`, then
`Φ (F, N)` has conditional law `x ↦ (κ x).map (Φ (x, ·))` given `F`, for a Markov version `κ` of `K`. -/
theorem given_comp_pair {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → H} {N : Ω → Y} {K : H → Measure Y}
    (h : Given P F N K) (hF : Measurable F) {Φ : H × Y → X} (hΦ : Measurable Φ) :
    ∃ κ : Kernel H Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      Given P F (fun ω => Φ (F ω, N ω)) (fun x => (κ x).map fun y => Φ (x, y)) := by
  obtain ⟨κ, hκ, hκK, hjoint⟩ := N1_1.map_pair_eq_compProd h
  haveI := hκ
  have hsec : ∀ (x : H) {B : Set X}, MeasurableSet B →
      ((κ x).map fun y => Φ (x, y)) B = κ x (Prod.mk x ⁻¹' (Φ ⁻¹' B)) := fun x B hB =>
    Measure.map_apply (hΦ.comp measurable_prodMk_left) hB
  have hmeasK : Measurable fun x => (κ x).map fun y => Φ (x, y) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun x => ((κ x).map fun y => Φ (x, y)) B) =
        fun x => κ x (Prod.mk x ⁻¹' (Φ ⁻¹' B)) := funext fun x => hsec x hB
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hΦ hB)
  refine ⟨κ, hκ, hκK, hF.aemeasurable, hΦ.comp_aemeasurable (hF.aemeasurable.prodMk h.2.1),
    hmeasK.aemeasurable, Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
  have hS : MeasurableSet (A ×ˢ (univ : Set Y) ∩ Φ ⁻¹' B) :=
    (hA.prod MeasurableSet.univ).inter (hΦ hB)
  have hset : {ω | F ω ∈ A ∧ Φ (F ω, N ω) ∈ B} =
      (fun ω => (F ω, N ω)) ⁻¹' (A ×ˢ (univ : Set Y) ∩ Φ ⁻¹' B) := by
    ext ω
    simp
  have hint : ∀ x, κ x (Prod.mk x ⁻¹' (A ×ˢ (univ : Set Y) ∩ Φ ⁻¹' B)) =
      A.indicator (fun x => κ x (Prod.mk x ⁻¹' (Φ ⁻¹' B))) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext y
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have e : Prod.mk x ⁻¹' (A ×ˢ (univ : Set Y) ∩ Φ ⁻¹' B) = ∅ := by
        ext y
        simp [hx]
      rw [e, measure_empty]
  have hmeas : Measurable fun x => κ x (Prod.mk x ⁻¹' (Φ ⁻¹' B)) :=
    Kernel.measurable_kernel_prodMk_left (hΦ hB)
  rw [hset, ← Measure.map_apply_of_aemeasurable (hF.aemeasurable.prodMk h.2.1) hS, hjoint,
    Measure.compProd_apply hS, lintegral_congr hint, lintegral_indicator hA,
    setLIntegral_map hA hmeas hF]
  exact lintegral_congr fun ω => (hsec (F ω) hB).symm

end Mixture

variable [PolishSpace X]

/-- A one-sided bound between probability laws bounds their Lévy–Prokhorov distance. -/
theorem levyProkhorovDist_le_of_near {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε) (h : Near ε (ENNReal.ofReal ε) μ ν) :
    levyProkhorovDist μ ν ≤ ε :=
  levyProkhorovDist_le_of_forall_le μ ν hε fun ε' B hε' hB =>
    (h B hB).trans (add_le_add (measure_mono (thickening_mono hε'.le B))
      (ENNReal.ofReal_le_ofReal hε'.le))

/-- **Vanishing bounds give `WeakFor`.** -/
theorem weakFor_of_near {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) [IsProbabilityMeasure ν]
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, Near ε (ENNReal.ofReal ε) (μ i) ν) :
    WeakFor dist L μ ν := by
  have hLP : Tendsto (β := LevyProkhorov (ProbabilityMeasure X))
      (fun i => LevyProkhorov.ofMeasure (α := ProbabilityMeasure X) ⟨μ i, hμ i⟩) L
      (𝓝 (LevyProkhorov.ofMeasure (α := ProbabilityMeasure X) ⟨ν, inferInstance⟩)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h (ε / 2) (half_pos hε)] with i hi
    haveI := hμ i
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    exact (levyProkhorovDist_le_of_near (half_pos hε).le hi).trans_lt (half_lt_self hε)
  have hW : Tendsto (β := ProbabilityMeasure X) (fun i => (⟨μ i, hμ i⟩ : ProbabilityMeasure X)) L
      (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure X)) :=
    ((LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := X)).tendsto
      (LevyProkhorov.ofMeasure (α := ProbabilityMeasure X) ⟨ν, inferInstance⟩)).comp hLP
  exact N8_2Couple.weakFor_of_tendsto hμ hW

/-- **Approximate bounds give `WeakFor`.** -/
theorem weakFor_of_near_approx {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) [IsProbabilityMeasure ν]
    (η₀ η₁ : ℝ → ℝ) (h0 : Tendsto η₀ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto η₁ (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L,
      Near (ε + η₁ δ) (ENNReal.ofReal (ε + η₀ δ)) (μ i) ν) :
    WeakFor dist L μ ν :=
  weakFor_of_near hμ (eventually_near_of_approx η₀ η₁ h0 h1 h)

end Generic

end IGBlueprint.Lib.N8_2Prox
