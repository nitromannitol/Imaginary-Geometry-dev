import IGBlueprint.Lib.N29_2CanonicalDrift
import IGBlueprint.Lib.N29_2MixingOrder

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- The relative deck removed by the canonical section is Borel. -/
theorem measurable_angleOffset {p : Seed} (hp : p.good) (d : ℝ) : Measurable (angleOffset p d) := by
  have hs : Measurable fun H : PlaneField => shift H d := N25_2.measurable_add_fld _
  have hm : Measurable fun h : WPField p.r => shift h.rep d :=
    hs.comp (N21_2.measurable_rep (N21_2.seed_r_pos hp))
  exact (((LQGMetric.measurable_distOn_apply (unitTest ⊤)).comp hm).div_const _).floor

/-- The canonical offset and the height-class law exclude deterministic order beyond the
next deck for a height shift less than the full period. -/
theorem no_order_above_next_deck_of_subperiod_height {p : Seed} (hp : p.good) (d : ℝ) (hd : d < p.r)
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ q : ℚ, Measurable fun h => L h q)
    (hprop : ∀ᵐ h ∂wpField p.r, ProperLine (L h)) :
    ¬ (∀ᵐ h ∂wpField p.r, Above (deck 1 ∘ L h) (deck (angleOffset p d h) ∘ L (h.raise d))) := by
  have hr := N21_2.seed_r_pos hp
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hwp.1
  let T := fun h : WPField p.r => h.raise d
  have hT : MeasurePreserving T (wpField p.r) (wpField p.r) :=
    ⟨measurable_modField_raise hr d, wpField_map_raise hp d⟩
  let u := fun h : WPField p.r => h.rep (unitTest ⊤) / p.r
  have hu : Measurable u := ((LQGMetric.measurable_distOn_apply (unitTest ⊤)).comp
    (N21_2.measurable_rep hr)).div_const _
  let k := angleOffset p d
  let G := fun h => deck (k h) ∘ L (T h)
  let K := fun h => deck 1 ∘ L h
  have hpropT : ∀ᵐ h ∂wpField p.r, ProperLine (L (T h)) :=
    ae_of_ae_map hT.measurable.aemeasurable (by rwa [hT.map_eq])
  have hG : ∀ᵐ h ∂wpField p.r, ProperLine (G h) := hpropT.mono fun h hh => properLine_deck hh (k h)
  have hK : ∀ᵐ h ∂wpField p.r, ProperLine (K h) := hprop.mono fun _ hh => properLine_deck hh 1
  refine no_order_above_next_deck_of_height_class_shift hT (c := fullTurn) (d := d/p.r)
    (by unfold fullTurn; positivity) ((div_lt_one hr).2 hd) L G K hLm u hu k
    (Eventually.of_forall (canonical_height_raise hp d)) hprop hG hK (Eventually.of_forall fun h => ?_)
    (Eventually.of_forall fun h => ?_)
  · change range (deck (k h) ∘ L (T h)) = _
    rw [range_comp]
    congr 1
    funext z
    simp only [deck, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  · change range (deck 1 ∘ L h) = _
    rw [range_comp]
    congr 1
    funext z
    simp [deck]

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

end IGBlueprint.Lib.N29_2
