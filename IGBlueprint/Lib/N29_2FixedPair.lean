import IGBlueprint.Lib.N29_2CanonicalPair
import IGBlueprint.Lib.N29_2CanonicalSandwich
import IGBlueprint.Lib.N29_2Comparability

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- Strict comparison can be transported to the law of the observations because its
rational-coordinate test is Borel on proper pairs. -/
theorem ae_comparable_of_observations {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {μ : Measure Ξ} {Y : Ω → Ξ} (hY : HasLawOn P Y μ)
    (f g : Ξ → ℝ → ℂ) (hfm : ∀ q : ℚ, Measurable fun y => f y q)
    (hgm : ∀ q : ℚ, Measurable fun y => g y q)
    (hf : ∀ᵐ y ∂μ, ProperLine (f y)) (hg : ∀ᵐ y ∂μ, ProperLine (g y))
    (hc : ∀ᵐ ω ∂P, Lt (f (Y ω)) (g (Y ω)) ∨ Lt (g (Y ω)) (f (Y ω))) :
    ∀ᵐ y ∂μ, Lt (f y) (g y) ∨ Lt (g y) (f y) := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_lt_of_rational_evals hfm hgm
  obtain ⟨G, hG, hg'⟩ := exists_measurableSet_lt_of_rational_evals hgm hfm
  have hfY : ∀ᵐ ω ∂P, ProperLine (f (Y ω)) :=
    ae_of_ae_map hY.1 (p := fun y => ProperLine (f y)) (by rwa [hY.2])
  have hgY : ∀ᵐ ω ∂P, ProperLine (g (Y ω)) :=
    ae_of_ae_map hY.1 (p := fun y => ProperLine (g y)) (by rwa [hY.2])
  have hU : ∀ᵐ ω ∂P, Y ω ∈ E ∪ G := by
    filter_upwards [hfY, hgY, hc] with ω hfω hgω hcω
    exact hcω.imp (he _ hfω hgω).2 (hg' _ hgω hfω).2
  have hU' : ∀ᵐ y ∂μ, y ∈ E ∪ G := by
    rw [← hY.2]
    exact (ae_map_iff hY.1 (p := fun y => y ∈ E ∪ G) (hE.union hG)).2 hU
  filter_upwards [hf, hg, hU'] with y hf' hg'' hy
  exact hy.imp (he y hf' hg'').1 (hg' y hg'' hf').1

private theorem lt_deck_iff {f g : ℝ → ℂ} (hf : ProperLine f) (j : ℤ) :
    Lt (deck j ∘ f) (deck j ∘ g) ↔ Lt f g := by
  refine lt_iff_of_translated_ranges hf (properLine_deck hf j) (w := (fullTurn : ℂ) * j * Complex.I) ?_ ?_
  · rw [range_comp]; rfl
  · rw [range_comp]; rfl

private theorem above_deck {f g : ℝ → ℂ} (h : Above f g) (j : ℤ) :
    Above (deck j ∘ f) (deck j ∘ g) := by
  simpa only [deck, Function.comp_def, Complex.ofReal_mul, Complex.ofReal_intCast] using above_translate (fullTurn * j) h

/-- A fixed actual conic pair obeys the correctly indexed betweenness if its 29.1 comparison
conclusions hold and the canonical lifts have common-translation covariance under the
dyadic field shift. The normalized-ray regularity and the field version are explicit inputs. -/
theorem fixed_pair_between_of_comparison_covariance {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hd : (θ 1 - θ 0) * p.σ ∈ Ioo 0 p.r)
    (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog)
    (hMix : Mixing (entrance p) (dyadicJoint p))
    (hcompare : ∀ᵐ ω ∂P,
      let a := (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos
      let b := (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos
      let A := (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos
      (Lt a b ∨ Lt b a) ∧ (Lt b A ∨ Lt A b))
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hprop : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → ProperLine (F y).tipLog → ProperLine (L y))
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (htrans : let d := (θ 1 - θ 0) * p.σ
      ∀ᵐ y ∂wpField p.r, ∃ w : ℂ,
        range (L (dyadicField p y)) = (fun z => z + w) '' range (L y) ∧
        range (deck (angleOffset p d (dyadicField p y)) ∘ L ((dyadicField p y).raise d)) =
          (fun z => z + w) '' range (deck (angleOffset p d y) ∘ L (y.raise d))) :
    ∀ᵐ ω ∂P, range (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos) ∩
      closure (downSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos) := by
  let d := (θ 1 - θ 0) * p.σ
  let H := fun ω => moveField ⊤ 0 (θ 0 * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  let G := fun y : WPField p.r => deck (angleOffset p d y) ∘ L (y.raise d)
  let K := fun y : WPField p.r => deck 1 ∘ L y
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hr := N21_2.seed_r_pos hp
  have hL : ∀ᵐ y ∂wpField p.r, ProperLine (L y) := by
    filter_upwards [ae_planeVersion_of_property hp hF hreg] with y hy
    exact hprop y hy.1 hy.2.1.ne ⟨hy.2.2, injective_tipLog hy.2.1 hy.2.2,
      tendsto_re_tipLog_atBot hy.2.1, tendsto_re_tipLog_atTop hy.2.1⟩
  have hLr : ∀ᵐ y ∂wpField p.r, ProperLine (L (y.raise d)) := by
    refine ae_of_ae_map (measurable_modField_raise hr d).aemeasurable
      (p := fun y => ProperLine (L y)) ?_
    rwa [wpField_map_raise hp d]
  have hG : ∀ᵐ y ∂wpField p.r, ProperLine (G y) := hLr.mono fun _ h => properLine_deck h _
  have hK : ∀ᵐ y ∂wpField p.r, ProperLine (K y) := hL.mono fun _ h => properLine_deck h 1
  have hLY : ∀ᵐ ω ∂P, ProperLine (L (Y ω)) :=
    ae_of_ae_map hY.1 (p := fun y => ProperLine (L y)) (by rwa [hY.2])
  have hGY : ∀ᵐ ω ∂P, ProperLine (G (Y ω)) :=
    ae_of_ae_map hY.1 (p := fun y => ProperLine (G y)) (by rwa [hY.2])
  have hKY : ∀ᵐ ω ∂P, ProperLine (K (Y ω)) :=
    ae_of_ae_map hY.1 (p := fun y => ProperLine (K y)) (by rwa [hY.2])
  have hmG (q : ℚ) : Measurable fun y => G y q := by
    have hk := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp (measurable_angleOffset hp d)
    exact ((hLm q).comp (measurable_modField_raise hr d)).add ((hk.const_mul _).mul_const _)
  have hmK (q : ℚ) : Measurable fun y => K y q := (hLm q).add measurable_const
  have hsample := ae_canonical_pair_readout hp hg hF L hread (hreg.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hcY : ∀ᵐ ω ∂P,
      (Lt (L (Y ω)) (G (Y ω)) ∨ Lt (G (Y ω)) (L (Y ω))) ∧
      (Lt (G (Y ω)) (K (Y ω)) ∨ Lt (K (Y ω)) (G (Y ω))) := by
    filter_upwards [hcompare, hsample, hLY, hGY, hKY] with ω hc hs hl hg hk
    let m := ⌊H ω (unitTest ⊤) / p.r⌋
    change (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos = deck m ∘ L (Y ω) ∧
      (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos = deck m ∘ G (Y ω) ∧
      (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos = deck m ∘ K (Y ω) at hs
    dsimp only at hc
    rw [hs.1, hs.2.1, hs.2.2, lt_deck_iff hl, lt_deck_iff hg, lt_deck_iff hg, lt_deck_iff hk] at hc
    exact hc
  have hc0 := ae_comparable_of_observations hY L G (fun q => hLm q) hmG hL hG (hcY.mono fun _ h => h.1)
  have hc1 := ae_comparable_of_observations hY G K hmG hmK hG hK (hcY.mono fun _ h => h.2)
  have hc := ae_canonical_sandwich hp d hd L (fun q => hLm q) hL hMix (hc0.and hc1) htrans
  have hbetY : ∀ᵐ ω ∂P, range (G (Y ω)) ⊆ closure (upSet (L (Y ω))) ∩ closure (downSet (K (Y ω))) := by
    refine ae_of_ae_map hY.1 (p := fun y => range (G y) ⊆ closure (upSet (L y)) ∩ closure (downSet (K y))) ?_
    rw [hY.2]
    exact hc
  filter_upwards [hbetY, hsample, hGY, hKY] with ω hb hs hg hk
  let m := ⌊H ω (unitTest ⊤) / p.r⌋
  change (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos = deck m ∘ L (Y ω) ∧
    (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos = deck m ∘ G (Y ω) ∧
    (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos = deck m ∘ K (Y ω) at hs
  rw [hs.1, hs.2.1, hs.2.2]
  have h0 : Above (L (Y ω)) (G (Y ω)) := hb.trans inter_subset_left
  have h1 : Above (G (Y ω)) (K (Y ω)) := above_of_below hg hk (hb.trans inter_subset_right)
  exact between_of_above (properLine_deck hg m) (properLine_deck hk m) (above_deck h0 m) (above_deck h1 m)

/-- The geometric conclusions of 29.1 for the given pair provide the two strict comparisons
in the fixed-pair covariance reduction. -/
theorem fixed_pair_between_of_covariance {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hd : (θ 1 - θ 0) * p.σ ∈ Ioo 0 p.r)
    (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog)
    (hMix : Mixing (entrance p) (dyadicJoint p))
    (horder : ∀ᵐ ω ∂P,
      (∀ i j : ℤ, IsLine (Passage.logLine ⊤ (γ ω 0) p (θ 0) i) ∧ IsLine (Passage.logLine ⊤ (γ ω 1) p (θ 1) j)) ∧
      ¬ ((Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).project 0).sharedAny ((Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).project 0) ∧
      ∃ i : ℤ, range (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) i).pos) ∩
        closure (downSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) (i+1)).pos))
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hprop : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → ProperLine (F y).tipLog → ProperLine (L y))
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (htrans : let d := (θ 1 - θ 0) * p.σ
      ∀ᵐ y ∂wpField p.r, ∃ w : ℂ,
        range (L (dyadicField p y)) = (fun z => z + w) '' range (L y) ∧
        range (deck (angleOffset p d (dyadicField p y)) ∘ L ((dyadicField p y).raise d)) =
          (fun z => z + w) '' range (deck (angleOffset p d y) ∘ L (y.raise d))) :
    ∀ᵐ ω ∂P, range (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos) ∩
      closure (downSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos) := by
  refine fixed_pair_between_of_comparison_covariance hp hg hF hd hreg hMix ?_ L hLm hprop hread htrans
  filter_upwards [horder] with ω ho
  exact strict_comparisons_of_between ho.1 ho.2.1 ho.2.2

end IGBlueprint.Lib.N29_2
