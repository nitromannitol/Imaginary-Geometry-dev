import IGBlueprint.Lib.N27_3Bridge
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.CurveBorel
import LQGMetric.Field.StandardBorelRange

/-!
# Node 27.3 — Fresh Seed Avoidance & Standard-Borel Localization Lift (`N27_3CorridorChart`)

Strict standard-only helper module (zero `sorry`s) providing the measure-theoretic
and geometric bridge between localized `Opening.reference` / `Corridor.comparison`
marginals and full `paired k w` / `g.steps.law` comparison theorems:

1. `fresh_pos_ne_seed`: any fresh visit `a.fresh s` of a regular ray `a` avoids its
   starting seed `z = lim_{τ → -∞} a.pos τ`.
2. `condKernel_lift_ac` & `condKernel_product_lift_ac`: Standard-Borel disintegration
   lifts turning localized absolute continuity `P.map Xᵢ ≪ μᵢ.map πᵢ` into a joint
   coupling `J` on `α₁ × α₂` with `J.map Prod.fst ≪ μ₁`, `J.map Prod.snd ≪ μ₂`, and
   exact projection `J.map (π₁ × π₂) = P.map (X₁, X₂)`.
3. `ae_persistence_of_localReference_ac`: lifts localized `Opening.reference k`
   marginals (from `n24_1`) to full `paired k w` marginals and applies `n4_6` +
   `N14_1LocalField.coordField_restrict_ambient` to deduce `BankView.agreesPast`
   directly on the localized variables.
4. `ae_corridor_pullback_of_ac`: lifts `P.map H_obs ≪ g.steps.law.map (restrictField C.obs)`
   (from `n4_1` conjunct 2) back to `g.steps.law` so any a.s. property of `g.steps.law`
   that depends on `restrictField C.obs` transfers to `H_obs`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 0: Acyclic local field pullback helpers (strictly below `S27Arrival`) -/

/-- The frozen distributional pullback is determined by the chart and additive correction
on its actual open observation window (acyclic copy of `N14_1.pullAdd_congrOn`). -/
theorem pullAdd_congrOn' {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ}
    (hfg : EqOn f g (points V)) (hab : EqOn a b (points V)) (h : Fld U) :
    pullAdd V f a h = pullAdd V g b h := by
  have him : f '' points V = g '' points V := image_congr hfg
  have hd : EqOn (deriv f) (deriv g) (points V) := fun z hz =>
    (Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hz) hfg).deriv_eq
  have hint (φ : Test V) : (∫ z, a z * φ z) = ∫ z, b z * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change a z * φ z = b z * φ z
    by_cases hz : z ∈ points V
    · rw [hab hz]
    · rw [φ.zero_on_compl hz]; simp
  have he : PullAdd f a h = (PullAdd g b h : Fld V → Prop) := by
    funext k
    apply propext
    constructor
    · intro hk φ
      obtain ⟨ψ, hψs, hψd, hψ⟩ := hk φ
      refine ⟨ψ, him ▸ hψs, fun z hz => ?_, ?_⟩
      · rw [← hfg hz, ← hd hz]; exact hψd z hz
      · rw [← hint φ]; exact hψ
    · intro hk φ
      obtain ⟨ψ, hψs, hψd, hψ⟩ := hk φ
      refine ⟨ψ, him.symm ▸ hψs, fun z hz => ?_, ?_⟩
      · rw [hfg hz, hd hz]; exact hψd z hz
      · rw [hint φ]; exact hψ
  unfold pullAdd
  rw [he]

/-- Reading a conformal cap field only uses the restriction of the physical field to any
ambient window containing the entire image of the cap (acyclic copy of `N14_1.coordField_restrict_ambient`). -/
theorem coordField_restrict_ambient' {V M : Window} (hM : M ≤ hWin)
    {f : ℂ → ℂ} {a : ℂ → ℝ} (σ : ℝ) (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points M))
    (ha : ContinuousOn a (points V)) (h : HField) :
    coordField V f a σ (restrictField M h) = coordField V f a σ h := by
  have hzero : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points M) := continuousOn_const
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (points M) := differentiableOn_id
  have him : MapsTo (fun z : ℂ => z) (points M) (points hWin) := hM
  have hb : ContinuousOn (fun z => -σ * a z) (points V) := continuousOn_const.mul ha
  have he := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := M) (W := V)
    hid (fun _ _ _ _ he => he) him hzero hd hi hm hb h
  rw [N4_6.pullAdd_id hM _ (fun _ => rfl)] at he
  simpa only [Function.comp_def, zero_add, coordField] using he

/-! ## Section 1: Fresh visits avoid the ray seed -/

/-- For any `Passage` with downward-closed domain `a.I` and initial limit
`Tendsto a.pos atBot (𝓝 z)`, every fresh time `s` satisfies `a.pos s ≠ z`. -/
theorem fresh_pos_ne_seed {a : Passage} {z : ℂ} {s : ℝ}
    (hdown : ∀ u v, u ≤ v → v ∈ a.I → u ∈ a.I)
    (hlim : Tendsto a.pos atBot (𝓝 z))
    (hfr : a.fresh s) : a.pos s ≠ z := by
  obtain ⟨hloc, hsI, hisol⟩ := hfr
  obtain ⟨d, hd, _, _, _, _⟩ := hloc
  have hnot_cl : a.pos s ∉ closure (a.pos '' ((a.I ∩ Iic s) \ Ioo (s - d) (s + d))) :=
    hisol (Ioo (s - d) (s + d)) (Ioo_mem_nhds (by linarith) (by linarith))
  intro heq
  apply hnot_cl
  rw [heq]
  refine mem_closure_of_tendsto hlim ?_
  refine Filter.eventually_atBot.2 ⟨s - d, fun τ hτ => ?_⟩
  refine ⟨τ, ⟨⟨hdown τ s (by linarith) hsI, by linarith⟩, fun h => by linarith [h.1]⟩, rfl⟩

/-- At any `a.firstAt b T s t` between two regular rays starting at `z₀, z₁`,
the contact point avoids both seeds `z₀` and `z₁`. -/
theorem firstAt_pos_ne_seeds {a b : Passage} {z₀ z₁ : ℂ} {T s t : ℝ}
    (ha_down : ∀ u v, u ≤ v → v ∈ a.I → u ∈ a.I)
    (hb_down : ∀ u v, u ≤ v → v ∈ b.I → u ∈ b.I)
    (ha_lim : Tendsto a.pos atBot (𝓝 z₀))
    (hb_lim : Tendsto b.pos atBot (𝓝 z₁))
    (hfa : a.firstAt b T s t) : a.pos s ≠ z₀ ∧ a.pos s ≠ z₁ :=
  ⟨fresh_pos_ne_seed ha_down ha_lim hfa.2.2.1,
   hfa.2.2.2.2.1 ▸ fresh_pos_ne_seed hb_down hb_lim hfa.2.2.2.1⟩

/-- At any `a.freshAt b s t` between two regular rays starting at `z₀, z₁`,
the split point avoids both seeds `z₀` and `z₁`. -/
theorem freshAt_pos_ne_seeds {a b : Passage} {z₀ z₁ : ℂ} {s t : ℝ}
    (ha_down : ∀ u v, u ≤ v → v ∈ a.I → u ∈ a.I)
    (hb_down : ∀ u v, u ≤ v → v ∈ b.I → u ∈ b.I)
    (ha_lim : Tendsto a.pos atBot (𝓝 z₀))
    (hb_lim : Tendsto b.pos atBot (𝓝 z₁))
    (hfr : a.freshAt b s t) : a.pos s ≠ z₀ ∧ a.pos s ≠ z₁ :=
  ⟨fresh_pos_ne_seed ha_down ha_lim hfr.1,
   hfr.2.2 ▸ fresh_pos_ne_seed hb_down hb_lim hfr.2.1⟩

/-! ## Section 2: Standard-Borel disintegration lift for localized AC marginals -/

/-- For a probability measure `μ` on a standard Borel space `α` and a measurable map
`π : α → β`, the conditional kernel `κ` of `μ.map (fun a => (π a, a))` satisfies:
1. `(μ.map π).bind κ = μ`,
2. For `μ.map π`-a.e. `b`, `κ b`-a.e. `a` satisfies `π a = b`,
3. If `ν ≪ μ.map π` is a probability measure on `β`, then `ν.bind κ` is a probability
   measure on `α` with `ν.bind κ ≪ μ` and `(ν.bind κ).map π = ν`! -/
theorem condKernel_lift_ac {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure α} [IsProbabilityMeasure μ] {π : α → β} (hπ : Measurable π)
    {ν : Measure β} [IsProbabilityMeasure ν] (hν : ν ≪ μ.map π) :
    ∃ (κ : Kernel β α), IsMarkovKernel κ ∧
      (μ.map π).bind κ = μ ∧
      (∀ᵐ b ∂(μ.map π), ∀ᵐ a ∂(κ b), π a = b) ∧
      IsProbabilityMeasure (ν.bind κ) ∧
      ν.bind κ ≪ μ ∧
      (ν.bind κ).map π = ν := by
  let ρ : Measure (β × α) := μ.map (fun a => (π a, a))
  have hpair_m : Measurable (fun a : α => (π a, a)) := hπ.prodMk measurable_id
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hpair_m.aemeasurable
  let κ : Kernel β α := ρ.condKernel
  haveI : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ρ.condKernel)
  have hfst : ρ.fst = μ.map π := by
    dsimp only [ρ, Measure.fst]
    rw [Measure.map_map measurable_fst hpair_m]; rfl
  have hsnd : ρ.snd = μ := by
    dsimp only [ρ, Measure.snd]
    rw [Measure.map_map measurable_snd hpair_m]; exact Measure.map_id
  have hbind_μ : (μ.map π).bind κ = μ := by
    rw [← hfst, ← Measure.snd_compProd, ρ.disintegrate κ, hsnd]
  have hae_fib : ∀ᵐ b ∂(μ.map π), ∀ᵐ a ∂(κ b), π a = b := by
    have hdiag : ∀ᵐ p ∂ρ, π p.2 = p.1 :=
      ae_map_of_ae hpair_m.aemeasurable (Eventually.of_forall fun _ => rfl)
    rw [← ρ.disintegrate κ, hfst] at hdiag
    exact Measure.ae_ae_of_ae_compProd hdiag
  haveI hprob_bind : IsProbabilityMeasure (ν.bind κ) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]
    simp [measure_univ]
  have hac_bind : ν.bind κ ≪ μ := by
    intro s hs
    have h0 : (μ.map π).bind κ s = 0 := by rw [hbind_μ]; exact hs
    by_cases hsm : MeasurableSet s
    · rw [Measure.bind_apply hsm κ.measurable.aemeasurable] at h0 ⊢
      have hae0 : ∀ᵐ b ∂(μ.map π), κ b s = 0 := (lintegral_eq_zero_iff (κ.measurable_coe hsm)).1 h0
      exact lintegral_eq_zero_iff (κ.measurable_coe hsm) |>.2 (hν.ae_le hae0)
    · obtain ⟨t, hst, htm, hμt⟩ := exists_measurable_superset_of_null hs
      refine measure_mono_null hst ?_
      have h0t : (μ.map π).bind κ t = 0 := by rw [hbind_μ]; exact hμt
      rw [Measure.bind_apply htm κ.measurable.aemeasurable] at h0t ⊢
      have hae0 : ∀ᵐ b ∂(μ.map π), κ b t = 0 := (lintegral_eq_zero_iff (κ.measurable_coe htm)).1 h0t
      exact lintegral_eq_zero_iff (κ.measurable_coe htm) |>.2 (hν.ae_le hae0)
  have hmap_ν : (ν.bind κ).map π = ν := by
    ext s hs
    rw [Measure.map_apply hπ hs, Measure.bind_apply (hπ hs) κ.measurable.aemeasurable]
    have hκ_ind : ∀ᵐ b ∂ν, κ b (π ⁻¹' s) = s.indicator (fun _ => (1 : ℝ≥0∞)) b := by
      filter_upwards [hν.ae_le hae_fib] with b hb
      by_cases hbs : b ∈ s
      · rw [indicator_of_mem hbs]
        have : ∀ᵐ a ∂(κ b), a ∈ π ⁻¹' s := hb.mono fun a ha => by simpa [mem_preimage, ha] using hbs
        rw [← measure_univ (μ := κ b)]
        exact measure_congr (EventuallyEq.of_ae_iff.2 (this.mono fun a ha => by simp [ha])) |>.symm
      · rw [indicator_of_notMem hbs]
        have : ∀ᵐ a ∂(κ b), a ∉ π ⁻¹' s := hb.mono fun a ha => by simpa [mem_preimage, ha] using hbs
        exact measure_mono_null (fun _ h => h) (ae_iff.1 this)
    rw [lintegral_congr_ae hκ_ind, lintegral_indicator_one hs]
  exact ⟨κ, inferInstance, hbind_μ, hae_fib, hprob_bind, hac_bind, hmap_ν⟩

/-- **Product disintegration lift for two localized AC marginals**:
Given probability measures `μ₁` on standard Borel `α₁`, `μ₂` on standard Borel `α₂`,
measurable projections `π₁ : α₁ → β₁`, `π₂ : α₂ → β₂`, and a probability measure `P` on `Ω`
with `X₁ : Ω → β₁`, `X₂ : Ω → β₂` satisfying `P.map X₁ ≪ μ₁.map π₁` and `P.map X₂ ≪ μ₂.map π₂`,
there exists a probability measure `J` on `α₁ × α₂` such that:
- `J.map Prod.fst ≪ μ₁`,
- `J.map Prod.snd ≪ μ₂`,
- `J.map (fun p => (π₁ p.1, π₂ p.2)) = P.map (fun ω => (X₁ ω, X₂ ω))`! -/
theorem condKernel_product_lift_ac
    {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α₁] [StandardBorelSpace α₁]
    [Nonempty α₁] [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₁ : Measure α₁} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure α₂} [IsProbabilityMeasure μ₂]
    {π₁ : α₁ → β₁} {π₂ : α₂ → β₂} (hπ₁ : Measurable π₁) (hπ₂ : Measurable π₂)
    {X₁ : Ω → β₁} {X₂ : Ω → β₂} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hac₁ : P.map X₁ ≪ μ₁.map π₁) (hac₂ : P.map X₂ ≪ μ₂.map π₂) :
    ∃ J : Measure (α₁ × α₂), IsProbabilityMeasure J ∧
      J.map Prod.fst ≪ μ₁ ∧ J.map Prod.snd ≪ μ₂ ∧
      J.map (fun p => (π₁ p.1, π₂ p.2)) = P.map (fun ω => (X₁ ω, X₂ ω)) := by
  haveI : IsProbabilityMeasure (P.map X₁) := Measure.isProbabilityMeasure_map hX₁
  haveI : IsProbabilityMeasure (P.map X₂) := Measure.isProbabilityMeasure_map hX₂
  obtain ⟨κ₁, hM₁, hbind₁, hfib₁, _, hac_bind₁, _⟩ := condKernel_lift_ac hπ₁ hac₁
  obtain ⟨κ₂, hM₂, hbind₂, hfib₂, _, hac_bind₂, _⟩ := condKernel_lift_ac hπ₂ hac₂
  let ν : Measure (β₁ × β₂) := P.map (fun ω => (X₁ ω, X₂ ω))
  have hX₁₂ : AEMeasurable (fun ω => (X₁ ω, X₂ ω)) P := hX₁.prodMk hX₂
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX₁₂
  have hν_fst : ν.map Prod.fst = P.map X₁ := by
    dsimp only [ν]; rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX₁₂]; rfl
  have hν_snd : ν.map Prod.snd = P.map X₂ := by
    dsimp only [ν]; rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX₁₂]; rfl
  -- Product Markov kernel `κ₁₂ (b₁, b₂) = (κ₁ b₁).prod (κ₂ b₂)`
  let κ₁₂ : Kernel (β₁ × β₂) (α₁ × α₂) :=
    (κ₁.comap Prod.fst measurable_fst) ×ₖ (κ₂.comap Prod.snd measurable_snd)
  haveI : IsMarkovKernel κ₁₂ := inferInstance
  let J : Measure (α₁ × α₂) := ν.bind κ₁₂
  haveI hJ_prob : IsProbabilityMeasure J := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ κ₁₂.measurable.aemeasurable]
    simp [measure_univ]
  have hJ_fst : J.map Prod.fst = (P.map X₁).bind κ₁ := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs,
      Measure.bind_apply (measurable_fst hs) κ₁₂.measurable.aemeasurable,
      Measure.bind_apply hs κ₁.measurable.aemeasurable, ← hν_fst,
      lintegral_map (κ₁.measurable_coe hs) measurable_fst]
    refine lintegral_congr fun p => ?_
    change ((κ₁ p.1).prod (κ₂ p.2)) (s ×ˢ univ) = κ₁ p.1 s
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hJ_snd : J.map Prod.snd = (P.map X₂).bind κ₂ := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs,
      Measure.bind_apply (measurable_snd hs) κ₁₂.measurable.aemeasurable,
      Measure.bind_apply hs κ₂.measurable.aemeasurable, ← hν_snd,
      lintegral_map (κ₂.measurable_coe hs) measurable_snd]
    refine lintegral_congr fun p => ?_
    change ((κ₁ p.1).prod (κ₂ p.2)) (univ ×ˢ s) = κ₂ p.2 s
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hJ_proj : J.map (fun p => (π₁ p.1, π₂ p.2)) = ν := by
    have hπ₁₂ : Measurable (fun p : α₁ × α₂ => (π₁ p.1, π₂ p.2)) :=
      (hπ₁.comp measurable_fst).prodMk (hπ₂.comp measurable_snd)
    have hfib_ν : ∀ᵐ b ∂ν, ∀ᵐ a ∂(κ₁₂ b), (π₁ a.1, π₂ a.2) = b := by
      have hf1 : ∀ᵐ b ∂ν, ∀ᵐ a₁ ∂(κ₁ b.1), π₁ a₁ = b.1 :=
        ae_of_ae_map measurable_fst.aemeasurable (hν_fst.symm ▸ hac₁.ae_le hfib₁)
      have hf2 : ∀ᵐ b ∂ν, ∀ᵐ a₂ ∂(κ₂ b.2), π₂ a₂ = b.2 :=
        ae_of_ae_map measurable_snd.aemeasurable (hν_snd.symm ▸ hac₂.ae_le hfib₂)
      filter_upwards [hf1, hf2] with b h1 h2
      change ∀ᵐ a ∂((κ₁ b.1).prod (κ₂ b.2)), (π₁ a.1, π₂ a.2) = (b.1, b.2)
      have h1' : ∀ᵐ a ∂((κ₁ b.1).prod (κ₂ b.2)), π₁ a.1 = b.1 :=
        Measure.ae_of_ae_map measurable_fst.aemeasurable (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact h1)
      have h2' : ∀ᵐ a ∂((κ₁ b.1).prod (κ₂ b.2)), π₂ a.2 = b.2 :=
        Measure.ae_of_ae_map measurable_snd.aemeasurable (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact h2)
      filter_upwards [h1', h2'] with a ha1 ha2
      exact Prod.ext ha1 ha2
    ext s hs
    rw [Measure.map_apply hπ₁₂ hs, Measure.bind_apply (hπ₁₂ hs) κ₁₂.measurable.aemeasurable]
    have hκ_ind : ∀ᵐ b ∂ν, κ₁₂ b ((fun p : α₁ × α₂ => (π₁ p.1, π₂ p.2)) ⁻¹' s) =
        s.indicator (fun _ => (1 : ℝ≥0∞)) b := by
      filter_upwards [hfib_ν] with b hb
      by_cases hbs : b ∈ s
      · rw [indicator_of_mem hbs]
        have : ∀ᵐ a ∂(κ₁₂ b), a ∈ (fun p : α₁ × α₂ => (π₁ p.1, π₂ p.2)) ⁻¹' s :=
          hb.mono fun a ha => by simpa [mem_preimage, ha] using hbs
        rw [← measure_univ (μ := κ₁₂ b)]
        exact (measure_congr (EventuallyEq.of_ae_iff.2 (this.mono fun a ha => by simp [ha]))).symm
      · rw [indicator_of_notMem hbs]
        have : ∀ᵐ a ∂(κ₁₂ b), a ∉ (fun p : α₁ × α₂ => (π₁ p.1, π₂ p.2)) ⁻¹' s :=
          hb.mono fun a ha => by simpa [mem_preimage, ha] using hbs
        exact measure_mono_null (fun _ h => h) (ae_iff.1 this)
    rw [lintegral_congr_ae hκ_ind, lintegral_indicator_one hs]
  exact ⟨J, hJ_prob, hJ_fst ▸ hac_bind₁, hJ_snd ▸ hac_bind₂, hJ_proj⟩

/-! ## Section 3: Localized `Opening.reference` lift for `n4_6` (`BankView.agreesPast`) -/

/-- **Lifting localized `Opening.reference k` marginals to `n4_6` (`BankView.agreesPast`)**:
Given localized observables `X₁ : Ω → Curve × Fld (hCap (2*R₁))` and `X₂ : Ω → Curve × Fld (hCap (2*R₂))`
whose marginals are absolutely continuous with respect to `o₁.reference k` and `o₂.reference k`
(the exact output of `n24_1`!), and valid `BankView`s `A, B` on a `Cap C` with
`A.w = o₁.word`, `B.w = o₂.word`, `A.f '' points C.inside ⊆ points (hCap (2*R₁))`,
`B.f '' points C.inside ⊆ points (hCap (2*R₂))`, if `through (outerCircle R_i)` preserves
`clear`/`piece`/`agreesPast` inside `A.neighborhood C` / `B.neighborhood C`, then a.s.
whenever the localized `coordField` reads agree, `BankView.agreesPast C A B` holds! -/
theorem ae_agreesPast_of_localReference_ac {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    {C : Cap} {A B : BankView} {e : Side} {o₁ o₂ : Opening}
    (hC : C.valid) (hA : A.good C 0 e) (hB : B.good C 0 e)
    (hw₁ : A.w = o₁.word) (hw₂ : B.w = o₂.word)
    (hlift : ∀ x ∈ Ioo C.l C.r, ∃ l,
      Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l))
    (hmaps₁ : MapsTo (localCoord A.f) (points C.inside) (points (hCap (2 * o₁.R))))
    (hmaps₂ : MapsTo (localCoord B.f) (points C.inside) (points (hCap (2 * o₂.R))))
    (hX₁ : Ω → Curve × Fld (hCap (2 * o₁.R)))
    (hX₂ : Ω → Curve × Fld (hCap (2 * o₂.R)))
    (hX₁_m : AEMeasurable hX₁ P) (hX₂_m : AEMeasurable hX₂ P)
    (hac₁ : P.map hX₁ ≪ o₁.reference k) (hac₂ : P.map hX₂ ≪ o₂.reference k)
    -- Measurability of the localization maps `π₁, π₂`
    (hπ₁_m : Measurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o₁.R), restrictField (hCap (2 * o₁.R)) x.2)))
    (hπ₂_m : Measurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o₂.R), restrictField (hCap (2 * o₂.R)) x.2)))
    -- Measurable singleton instances on localized spaces (from StandardBorelSpace!)
    [MeasurableSingletonClass (Curve × Fld (hCap (2 * o₁.R)))]
    [MeasurableSingletonClass (Curve × Fld (hCap (2 * o₂.R)))]
    -- Probability measures on `paired k o_i.word`
    [IsProbabilityMeasure (paired k o₁.word)]
    [IsProbabilityMeasure (paired k o₂.word)]
    -- Transfer of `agreesPast` from `(c₁, c₂)` to `(c₁.through (outerCircle o₁.R), c₂.through (outerCircle o₂.R))`
    (hthru_transfer : ∀ c₁ c₂ : Curve,
      BankView.agreesPast C A B c₁ c₂ →
      BankView.agreesPast C A B (c₁.through (outerCircle o₁.R)) (c₂.through (outerCircle o₂.R))) :
    ∀ᵐ ω ∂P,
      coordField C.inside (localCoord A.f) A.a (chi k) (hX₁ ω).2 =
        coordField C.inside (localCoord B.f) B.a (chi k) (hX₂ ω).2 →
      BankView.agreesPast C A B (hX₁ ω).1 (hX₂ ω).1 := by
  letI : StandardBorelSpace (Curve × HField) := StandardBorelSpace.prod
  haveI : Nonempty (Curve × HField) := ⟨(default, 0)⟩
  let π₁ : Curve × HField → Curve × Fld (hCap (2 * o₁.R)) := fun x =>
    (x.1.through (outerCircle o₁.R), restrictField (hCap (2 * o₁.R)) x.2)
  let π₂ : Curve × HField → Curve × Fld (hCap (2 * o₂.R)) := fun x =>
    (x.1.through (outerCircle o₂.R), restrictField (hCap (2 * o₂.R)) x.2)
  obtain ⟨J, hJ_prob, hJ1, hJ2, hJ_proj⟩ :=
    condKernel_product_lift_ac hπ₁_m hπ₂_m hX₁_m hX₂_m hac₁ hac₂
  haveI := hJ_prob
  have h46 := (n4_6 k hk.1 e 0 (by norm_num)).2 C A B hC hA hB hlift J hJ_prob
    (hw₁ ▸ hJ1) (hw₂ ▸ hJ2)
  have hcap₁ : hCap (2 * o₁.R) ≤ hWin := fun w hw => (interior_subset hw).1
  have hcap₂ : hCap (2 * o₂.R) ≤ hWin := fun w hw => (interior_subset hw).1
  have hA_inj : InjOn (localCoord A.f) (points C.inside) := fun x hx y hy hxy => by
    have hfx := hA.2.2.2.1 (mem_image_of_mem pt hx)
    have hfy := hA.2.2.2.1 (mem_image_of_mem pt hy)
    have hpe : A.f (pt x) = A.f (pt y) := by
      have hx' : A.f (pt x) ≠ pole := fun h => hA.2.2.2.2.1 ⟨pt x, subset_closure (mem_image_of_mem pt hx), h⟩
      have hy' : A.f (pt y) ≠ pole := fun h => hA.2.2.2.2.1 ⟨pt y, subset_closure (mem_image_of_mem pt hy), h⟩
      exact (pt_value_eq_self hx').symm.trans ((congrArg pt hxy).trans (pt_value_eq_self hy'))
    have hpt := hA.2.2.1 (subset_closure (mem_image_of_mem pt hx))
      (subset_closure (mem_image_of_mem pt hy)) hpe
    exact pt_injective hpt
  have hB_inj : InjOn (localCoord B.f) (points C.inside) := fun x hx y hy hxy => by
    have hpe : B.f (pt x) = B.f (pt y) := by
      have hx' : B.f (pt x) ≠ pole := fun h => hB.2.2.2.2.1 ⟨pt x, subset_closure (mem_image_of_mem pt hx), h⟩
      have hy' : B.f (pt y) ≠ pole := fun h => hB.2.2.2.2.1 ⟨pt y, subset_closure (mem_image_of_mem pt hy), h⟩
      exact (pt_value_eq_self hx').symm.trans ((congrArg pt hxy).trans (pt_value_eq_self hy'))
    have hpt := hB.2.2.1 (subset_closure (mem_image_of_mem pt hx))
      (subset_closure (mem_image_of_mem pt hy)) hpe
    exact pt_injective hpt
  have hJ_loc : ∀ᵐ p ∂J,
      coordField C.inside (localCoord A.f) A.a (chi k) (π₁ p.1).2 =
        coordField C.inside (localCoord B.f) B.a (chi k) (π₂ p.2).2 →
      BankView.agreesPast C A B (π₁ p.1).1 (π₂ p.2).1 := by
    filter_upwards [h46] with p hp hread
    have h1 := coordField_restrict_ambient' hcap₁ (chi k) hA.2.2.2.2.2.1 hA_inj hmaps₁
      hA.2.2.2.2.2.2.1.1 p.1.2
    have h2 := coordField_restrict_ambient' hcap₂ (chi k) hB.2.2.2.2.2.1 hB_inj hmaps₂
      hB.2.2.2.2.2.2.1.1 p.2.2
    exact hthru_transfer p.1.1 p.2.1 (hp (by
      change coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
        coordField C.inside (localCoord B.f) B.a (chi k) p.2.2
      rw [← h1, ← h2]; exact hread))
  -- Push down along `J.map (π₁ × π₂) = P.map (hX₁, hX₂)`!
  have hmap_ae : ∀ᵐ q ∂(P.map (fun ω => (hX₁ ω, hX₂ ω))),
      coordField C.inside (localCoord A.f) A.a (chi k) q.1.2 =
        coordField C.inside (localCoord B.f) B.a (chi k) q.2.2 →
      BankView.agreesPast C A B q.1.1 q.2.1 := by
    rw [← hJ_proj]
    have hπ₁₂ : Measurable (fun p : (Curve × HField) × (Curve × HField) => (π₁ p.1, π₂ p.2)) :=
      (hπ₁_m.comp measurable_fst).prodMk (hπ₂_m.comp measurable_snd)
    exact ae_map_of_ae hπ₁₂.aemeasurable hJ_loc
  exact ae_of_ae_map (hX₁_m.prodMk hX₂_m) hmap_ae

/-! ## Section 4: Localized `Corridor` lift for `g.steps.law` -/

/-- **Lifting a localized corridor field `H_obs : Ω → Fld C.obs` back to `g.steps.law`**:
If `P.map H_obs ≪ g.steps.law.map (restrictField C.obs)` (as produced by `n4_1` conjunct 2
via `N27_3Realization.corridor_comparison_steps`), then any measurable property of
`restrictField C.obs h` that holds `g.steps.law`-a.e. transfers to `H_obs ω` `P`-a.e.! -/
theorem ae_corridor_pullback_of_ac {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : GatePair} {C : Corridor}
    {H_obs : Ω → Fld C.obs} (hH_m : AEMeasurable H_obs P)
    (hac : P.map H_obs ≪ g.steps.law.map (restrictField C.obs))
    {Q : Fld C.obs → Prop}
    (hQ : ∀ᵐ h ∂g.steps.law, Q (restrictField C.obs h))
    (hres_m : Measurable (restrictField C.obs : HField → Fld C.obs)) :
    ∀ᵐ ω ∂P, Q (H_obs ω) :=
  ae_of_ae_map hH_m (hac.ae_le (ae_map_of_ae hres_m.aemeasurable hQ))

end IGBlueprint.Lib.N27_3
