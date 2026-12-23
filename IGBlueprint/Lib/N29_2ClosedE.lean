import IGBlueprint.Lib.N29_2ClosedD
import IGBlueprint.Lib.N29_2CalibratedOrdering

/-!
# Nodes 29.1 and 29.2 from 27.5 and 28.2: the index of the order

The declarations of the named modules, word for word, with the proved versions of 21.2, 21.3, 22.1,
23.1, 24.1, 24.4 and 28.3 (`N24_5Closed`, `N28_4FinRkA` to `RkE`) in place of the frozen ones, and
with the exact frozen 27.5 and 28.2 as hypotheses where they are used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_2Closed

/-! From `N29_2MixingOrder`. -/

section

open IGBlueprint.Lib.N29_2
open Filter MeasureTheory Set Topology
open IGBlueprint N29_1

/-- The field quotient inherits dyadic mixing from the joint entrance coupling. -/
theorem wpField_mixing_of_joint {p : Seed} (hp : p.good) (hT : Mixing (entrance p) (dyadicJoint p)) :
    Mixing (wpField p.r) (dyadicField p) := by
  have hm : Measurable (dyadicField p) :=
    N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  refine ⟨⟨hm.aemeasurable, wpField_map_dyadic hp hT.1⟩, fun A B hA hB => ?_⟩
  have hs : Function.Semiconj Prod.snd (dyadicJoint p) (dyadicField p) := fun _ => rfl
  have hAm : MeasurableSet ((Prod.snd : PlanePair p → WPField p.r) ⁻¹' A) := hA.preimage measurable_snd
  have hBm : MeasurableSet ((Prod.snd : PlanePair p → WPField p.r) ⁻¹' B) := hB.preimage measurable_snd
  have hlim := hT.2 (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' B) hAm hBm
  have he (n : ℕ) : ((dyadicJoint p)^[n]) ⁻¹' (Prod.snd ⁻¹' B) =
      Prod.snd ⁻¹' (((dyadicField p)^[n]) ⁻¹' B) := by
    ext x
    change Prod.snd ((dyadicJoint p)^[n] x) ∈ B ↔ (dyadicField p)^[n] x.2 ∈ B
    rw [hs.iterate_right n x]
  have hmap (S : Set (WPField p.r)) (hS : MeasurableSet S) :
      (entrance p).real (Prod.snd ⁻¹' S) = (wpField p.r).real S := by
    rw [measureReal_def, measureReal_def, ← N24_5.Closed.map_snd_entrance hp, Measure.map_apply measurable_snd hS]
  simp only [he, ← preimage_inter, hmap _ (hA.inter (hB.preimage (hm.iterate _))), hmap _ hA, hmap _ hB] at hlim
  exact hlim

end


/-! From `N29_2CanonicalSandwich`. -/

section

open IGBlueprint.Lib.N29_2
open Filter MeasureTheory Set Topology
open IGBlueprint N29_1

/-- For a fixed pair, strict comparability and the common-translation invariance of the
selected log ranges suffice for the correctly indexed betweenness. -/
theorem ae_canonical_sandwich {p : Seed} (hp : p.good) (d : ℝ) (hd : d ∈ Ioo 0 p.r)
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ q : ℚ, Measurable fun h => L h q)
    (hprop : ∀ᵐ h ∂wpField p.r, ProperLine (L h))
    (hMix : Mixing (entrance p) (dyadicJoint p))
    (hcomp : ∀ᵐ h ∂wpField p.r,
      let G := deck (angleOffset p d h) ∘ L (h.raise d)
      (Lt (L h) G ∨ Lt G (L h)) ∧ (Lt G (deck 1 ∘ L h) ∨ Lt (deck 1 ∘ L h) G))
    (htrans : ∀ᵐ h ∂wpField p.r, ∃ w : ℂ,
      range (L (dyadicField p h)) = (fun z => z + w) '' range (L h) ∧
      range (deck (angleOffset p d (dyadicField p h)) ∘ L ((dyadicField p h).raise d)) =
        (fun z => z + w) '' range (deck (angleOffset p d h) ∘ L (h.raise d))) :
    ∀ᵐ h ∂wpField p.r, range (deck (angleOffset p d h) ∘ L (h.raise d)) ⊆
      closure (upSet (L h)) ∩ closure (downSet (deck 1 ∘ L h)) := by
  have hr := N21_2.seed_r_pos hp
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hwp.1
  let G := fun h : WPField p.r => deck (angleOffset p d h) ∘ L (h.raise d)
  let K := fun h : WPField p.r => deck 1 ∘ L h
  have hgm (q : ℚ) : Measurable fun h => G h q := by
    have hk := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp (measurable_angleOffset hp d)
    exact ((hLm q).comp (measurable_modField_raise hr d)).add ((hk.const_mul _).mul_const _)
  have hkm (q : ℚ) : Measurable fun h => K h q := (hLm q).add measurable_const
  have hpr : ∀ᵐ h ∂wpField p.r, ProperLine (L (h.raise d)) := by
    refine ae_of_ae_map (measurable_modField_raise hr d).aemeasurable (p := fun h => ProperLine (L h)) ?_
    rwa [wpField_map_raise hp d]
  have hG : ∀ᵐ h ∂wpField p.r, ProperLine (G h) := hpr.mono fun h hh => properLine_deck hh _
  have hK : ∀ᵐ h ∂wpField p.r, ProperLine (K h) := hprop.mono fun _ hh => properLine_deck hh 1
  have hD := wpField_mixing_of_joint hp hMix
  have hDm : Measurable (dyadicField p) := N24_5.measurable_inChart_scale hr two_ne_zero _
  have hd0 := deterministic_order_of_mixing hD hDm L G hLm hgm hprop hG htrans
  have htrans' : ∀ᵐ h ∂wpField p.r, ∃ w : ℂ,
      range (G (dyadicField p h)) = (fun z => z + w) '' range (G h) ∧
      range (K (dyadicField p h)) = (fun z => z + w) '' range (K h) := by
    filter_upwards [htrans] with h ht
    obtain ⟨w, hf, hg⟩ := ht
    refine ⟨w, hg, ?_⟩
    change range (deck 1 ∘ L (dyadicField p h)) = (fun z => z + w) '' range (deck 1 ∘ L h)
    rw [range_comp, range_comp, hf, image_image, image_image]
    congr 1
    funext z
    simp [Function.comp_def, deck, add_right_comm]
  have hd1 := deterministic_order_of_mixing hD hDm G K hgm hkm hG hK htrans'
  have hinc : ∀ᵐ h ∂wpField p.r, Lt (L h) (G h) := by
    refine hd0.resolve_right fun hn => no_downward_order_of_positive_height hp d hd.1 L hLm hprop ?_
    filter_upwards [hcomp, hn] with h hc hn'
    exact (hc.1.resolve_left hn').1
  have hupper : ∀ᵐ h ∂wpField p.r, Lt (G h) (K h) := by
    refine hd1.resolve_right fun hn => no_order_above_next_deck_of_subperiod_height hp d hd.2 L hLm hprop ?_
    filter_upwards [hcomp, hn] with h hc hn'
    exact (hc.2.resolve_left hn').1
  filter_upwards [hinc, hupper, hG, hK] with h hi hu hg hk
  exact between_of_above hg hk hi.1 hu.1

end


/-! From `N29_2FixedPair`. -/

section

open IGBlueprint.Lib.N29_2
open Filter MeasureTheory Set Topology
open IGBlueprint N29_1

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

end


/-! From `N29_2Assembly`. -/

section

open IGBlueprint.Lib.N29_2
open Filter MeasureTheory Set Topology
open IGBlueprint N29_1

/-- Reduction of 29.2 on the actual given pair to the normalized comparison conclusions of
29.1, ordinary normalized-ray regularity and joint mixing, and a single relative-driver
transport identity for the canonical selected indices. -/
theorem fixed_pair_between_of_relative_driver {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) (hk : p.q < 4) {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog)
    (hMix : Mixing (entrance p) (dyadicJoint p))
    (hordered : ∀ (φ : Fin 2 → ℝ) (δ : Ω → Fin 2 → Ray),
      RayFamily (.plane p.r) p P (fun _ => 0) φ h δ →
      0 ≤ φ 0 → φ 0 < φ 1 → φ 1 < p.r/p.σ →
      ∀ᵐ ω ∂P,
        (∀ i j : ℤ, IsLine (Passage.logLine ⊤ (δ ω 0) p (φ 0) i) ∧ IsLine (Passage.logLine ⊤ (δ ω 1) p (φ 1) j)) ∧
        ¬ ((Passage.logLine ⊤ (δ ω 0) p (φ 0) 0).project 0).sharedAny ((Passage.logLine ⊤ (δ ω 1) p (φ 1) 0).project 0) ∧
        ∀ j : ℤ, ∃ i : ℤ, range (Passage.logLine ⊤ (δ ω 1) p (φ 1) j).pos ⊆
          closure (upSet (Passage.logLine ⊤ (δ ω 0) p (φ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (δ ω 0) p (φ 0) (i+1)).pos))
    (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hshape : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (hdiff : let d := (θ 1 - θ 0) * p.σ
      ∀ᵐ y ∂wpField p.r,
      let e := F y
      let f := F (y.raise d)
      let c := Real.log 2
      let j := J (y.raise d) + angleOffset p d y
      let j' := J ((dyadicField p y).raise d) + angleOffset p d (dyadicField p y)
      fracTurn (e.U c) + (J (dyadicField p y) : ℝ) * fullTurn - (e.U c + (J y : ℝ) * fullTurn) =
      fracTurn (f.U c) + (j' : ℝ) * fullTurn - (f.U c + (j : ℝ) * fullTurn)) :
    ∀ᵐ ω ∂P, range (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos) ∩
      closure (downSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos) := by
  let d := (θ 1 - θ 0) * p.σ
  have hσ := seed_sigma_pos hp hk
  have hd' : d ∈ Ioo 0 p.r := ⟨mul_pos hd.1 hσ, (lt_div_iff₀ hσ).1 hd.2⟩
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated := N28_4Fin.Rk.ae_entrance_fst hp (hreg.mono fun _ h => h.1)
  have hcomp := ae_comparable_from_basic_interval hp hk hg hd hgen fun φ δ hδ h0 h1 h2 => by
    filter_upwards [hordered φ δ hδ h0 h1 h2] with ω ho
    intro i j
    exact strict_comparable_at_decks i j ho.1 ho.2.1 (ho.2.2 j)
  have hgen' : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0 :=
    ae_planeVersion_of_property hp hF (Q := fun e => e.generated ∧ ∀ t, e.η t ≠ 0)
      (hreg.mono fun _ he => ⟨he.1, he.2.1.ne⟩)
  have htrans := canonical_covariance_of_relative_driver hp d hF hMix.1 J L hgen' hshape hdiff
  refine fixed_pair_between_of_comparison_covariance hp hg hF hd' hreg hMix ?_ L hLm ?_ hread htrans
  · filter_upwards [hcomp] with ω hc
    exact ⟨hc 0 0, (hc 1 0).symm⟩
  · intro y hy hn hP
    rw [hshape y hy hn]
    exact properLine_deck hP _

end


/-! From `N29_2CalibratedOrdering`. -/

section

open IGBlueprint.Lib.N29_2
open Set Filter Topology MeasureTheory
open IGBlueprint N29_1

/-- The selected lifts of the actual two samples are ordered with the fixed
integer index, by transporting the real bank calibration through the dyadic cut. -/
theorem ae_indexed_ordering (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) (hq : p.q < 4) {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (hd : θ 1-θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, range (Passage.logLine ⊤ (γ x 1) p (θ 1) 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) 0).pos) ∩
      closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) 1).pos) := by
  obtain ⟨F,hF⟩ := exists_planeVersion_of_good h27 h28 hp hq
  have hMix := N24_5.Closed.n24_4 p hp
  obtain ⟨J,L,hJ,hshape,hLm,hprop,hread⟩ := exists_canonical_line_reader_with_index hp hF.1
  have hreg₀ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (N28_4Fin.Rk.ae_logProps hp hq)
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and ((N28_4Fin.Rk.ae_logProps hp hq).and (N28_4Fin.Rk.ae_continuous_tipLog hp hq))
  have hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ (F y).normalized :=
    ae_planeVersion_of_property hp hF (Q := fun e => e.generated ∧ e.normalized)
      ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => ⟨he.1,he.2.2⟩)
  obtain ⟨B,hB,hBe⟩ := exists_measurable_bankRead p
  have hlim := ae_canonicalBank_limit hp (hg.2.2.2.1 0) hF hreg₀ J hJ L hshape hread B hB hBe
  have heq := ae_dyadic_bank_equality hp hF hMix.1 hgen J B hBe hlim
  have hdiff := relative_driver_of_bank_equality hp J ((θ 1-θ 0)*p.σ) heq
  refine fixed_pair_between_of_relative_driver hp hq hg hd hF hreg hMix ?_ J L hLm hshape hread hdiff
  intro φ δ hδ h0 h1 h2
  filter_upwards [ae_ordering_of_sublinear h27 h28 hp hq hδ h0 h1 h2] with x hx
  exact ⟨fun i j => ⟨(hx.2.2.1 i j).1,(hx.2.2.1 i j).2.1⟩,hx.2.1,hx.2.2.2⟩

end

end IGBlueprint.Lib.N29_2Closed
