import IGBlueprint.Lib.N29_1ChartOrientation
import IGBlueprint.Lib.N29_1Dir
import IGBlueprint.Lib.N29_1StationaryAe

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- In a positive projected chart the side of a global switch agrees with the
side of the crossing in the incident rule. -/
theorem projected_switch_of_oriented_side {a b : Passage} {z : ℂ} {s t : ℝ}
    (ha : ProperLine a.pos) (hb : Continuous b.pos) (hst : a.pos s = b.pos t)
    {F : Flattening} (hF : F.straight (a.project z) s) :
    (Switches b.pos (upSet a.pos) (downSet a.pos) t → F.switched .left (b.project z) t) ∧
    (Switches b.pos (downSet a.pos) (upSet a.pos) t → F.switched .right (b.project z) t) := by
  obtain ⟨W,hW,hside⟩ := oriented_projected_sides ha hF
  have hn : ∀ᶠ u in 𝓝 t, b.pos u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  have hU : ∀ᶠ u in 𝓝 t, 0 < (F.F ((b.project z).pos u)).im ↔ b.pos u ∈ upSet a.pos :=
    hn.mono fun _ h => (hside _ h).1
  have hD : ∀ᶠ u in 𝓝 t, (F.F ((b.project z).pos u)).im < 0 ↔ b.pos u ∈ downSet a.pos :=
    hn.mono fun _ h => (hside _ h).2
  simp only [Flattening.switched,Flattening.height,Side.opp,Side.sign,neg_neg,one_mul,neg_one_mul,neg_pos,Switches]
  exact ⟨fun h => ⟨(frequently_congr (hU.filter_mono nhdsWithin_le_nhds)).2 h.1,
      (frequently_congr (hD.filter_mono nhdsWithin_le_nhds)).2 h.2⟩,
    fun h => ⟨(frequently_congr (hD.filter_mono nhdsWithin_le_nhds)).2 h.1,
      (frequently_congr (hU.filter_mono nhdsWithin_le_nhds)).2 h.2⟩⟩

/-- A global side-switch has the exact signed window from the all-contact rule. -/
theorem switch_window_of_localRule {a b : Passage} {z : ℂ} {s t k : ℝ} {O : Window} {G : Fld O}
    {T : GatePair → Set HField} (ha : ProperLine a.pos) (hb : Continuous b.pos) (hst : a.pos s = b.pos t)
    (hR : LocalRule k T G (a.project z) (b.project z) s t)
    (hn : ¬ (a.project z).sameIn (b.project z) s t) {e : Side}
    (hsw : Switches b.pos (e.select (upSet a.pos) (downSet a.pos))
      (e.opp.select (upSet a.pos) (downSet a.pos)) t) :
    ∃ m : ℤ, e.sign * (b.offset-a.offset+m*period k) ∈ Ioo (-π*chi k) 0 := by
  obtain ⟨-,hr⟩ := hR.2.1 hn
  obtain ⟨e',d,hpaired,F,hF,-,-⟩ := hr.1
  have hs := projected_switch_of_oriented_side ha hb hst hF
  have hc : (a.project z).crossesAt (b.project z) s t e := by
    refine ⟨hpaired,F,hF,?_⟩
    cases e
    · exact hs.1 hsw
    · exact hs.2 hsw
  exact crossing_window (A := a.project z) (B := b.project z) hR hn hc

/-- For any sampled pair with fixed real offset difference, one of the two global
switch directions is uniformly absent almost surely, when all aligned contacts have
LocalRule and no shared incoming piece. -/
theorem ae_uniform_switch_direction {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → Passage} {D k : ℝ} {z : ℂ}
    (ha : ∀ᵐ x ∂P, ProperLine (a x).pos) (hb : ∀ᵐ x ∂P, Continuous (b x).pos)
    (hoff : ∀ᵐ x ∂P, (b x).offset - (a x).offset = D)
    (hR : ∀ᵐ x ∂P, ∀ s t, (a x).pos s = (b x).pos t →
      ∃ (O : Window) (G : Fld O), LocalRule k (fun _ => univ) G ((a x).project z) ((b x).project z) s t)
    (hn : ∀ᵐ x ∂P, ∀ s t, ¬ ((a x).project z).sameIn ((b x).project z) s t) :
    (∀ᵐ x ∂P, ∀ t, (b x).pos t ∈ range (a x).pos → ¬ Switches (b x).pos (downSet (a x).pos) (upSet (a x).pos) t) ∨
    (∀ᵐ x ∂P, ∀ t, (b x).pos t ∈ range (a x).pos → ¬ Switches (b x).pos (upSet (a x).pos) (downSet (a x).pos) t) := by
  by_cases H : ∃ m : ℤ, Side.left.sign*(D+m*period k) ∈ Ioo (-π*chi k) 0
  · left
    obtain ⟨m,hm⟩ := H
    filter_upwards [ha,hb,hoff,hR,hn] with x hax hbx hx hRx hnx
    rintro t ⟨s,hst⟩ hsw
    obtain ⟨O,G,hc⟩ := hRx s t hst
    obtain ⟨n,hw⟩ := switch_window_of_localRule hax hbx hst hc (hnx s t) (e := .right) hsw
    rw [hx] at hw
    exact Side.noConfusion (same_direction hm hw)
  · right
    filter_upwards [ha,hb,hoff,hR,hn] with x hax hbx hx hRx hnx
    rintro t ⟨s,hst⟩ hsw
    obtain ⟨O,G,hc⟩ := hRx s t hst
    obtain ⟨n,hw⟩ := switch_window_of_localRule hax hbx hst hc (hnx s t) (e := .left) hsw
    rw [hx] at hw
    exact H ⟨n,hw⟩

/-- The conull common-translation theorem applied with the exact oriented contact rule.
This isolates the stochastic covariance input in the ordering argument. -/
theorem ae_closed_side_of_stationary_rule {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {M : Ω → Ω} (hM : MeasurePreserving M P P) {a b : Ω → Passage} {D k : ℝ} {z : ℂ}
    (ha : ∀ᵐ x ∂P, ProperLine (a x).pos) (hb : ∀ᵐ x ∂P, Continuous (b x).pos)
    (hoff : ∀ᵐ x ∂P, (b x).offset - (a x).offset = D)
    (hR : ∀ᵐ x ∂P, ∀ s t, (a x).pos s = (b x).pos t →
      ∃ (O : Window) (G : Fld O), LocalRule k (fun _ => univ) G ((a x).project z) ((b x).project z) s t)
    (hn : ∀ᵐ x ∂P, ∀ s t, ¬ ((a x).project z).sameIn ((b x).project z) s t)
    (harc : ∀ᵐ x ∂P, ∀ u v, u < v → ¬ (b x).pos '' Icc u v ⊆ range (a x).pos)
    (ham : ∀ q : ℚ, Measurable fun x => (a x).pos q)
    (hbm : Measurable (Function.uncurry fun x => (b x).pos))
    {c : ℝ} (hc : c ≠ 0)
    (htrans : ∀ᵐ x ∂P, ∃ (w : ℂ) (d : ℝ), w.re = c ∧
      range (a (M x)).pos = (fun z => z+w) '' range (a x).pos ∧
      ∀ s, (b (M x)).pos s = (b x).pos (s+d)+w) :
    ∀ᵐ x ∂P, range (b x).pos ⊆ closure (upSet (a x).pos) ∨ range (b x).pos ⊆ closure (downSet (a x).pos) :=
  ae_oneSided_of_stationary_ae hM ha hb harc ham hbm (ae_uniform_switch_direction ha hb hoff hR hn) hc htrans

end IGBlueprint.Lib.N29_1
