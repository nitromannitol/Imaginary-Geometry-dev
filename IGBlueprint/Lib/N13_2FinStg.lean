import IGBlueprint.Lib.N13_2FinSeg
import IGBlueprint.S04Local

/-!
# Node 13.2: the law of the chart image of one piece of a pass

`stage_ac`: for a ready word `w` whose right weights keep the path off the right ray, the law of the
chord of `w` read through an inclusion `F` is absolutely continuous with respect to the chord of any
word `v` whose heights are those of `w` read through `F` (`Same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex

variable {F : SphereMap} {a b k : ℝ}

/-- **The chart image of one piece.** -/
theorem stage_ac (hk : ordinary k) (I : Incl F a b) {w v : Word} (hw : w.ready) (hv : v.ready)
    (hwr : ∀ r, 0 ≤ r → avoid k ≤ w.cum .right r) (hvr : ∀ r, 0 ≤ r → avoid k ≤ v.cum .right r)
    (hwv : Same k F a b w v) :
    (chordal k w).map (fun c => c.map F) ≪ chordal k v := by
  have hcw := ae_chd hk hw hwr
  have hcv := ae_chd hk hv hvr
  have hL : LaunchClause k := (IGBlueprint.n4_1 k hk.1).1
  have hC : CorrClause k := (IGBlueprint.n4_1 k hk.1).2
  refine Measure.AbsolutelyContinuous.mk fun E hE hν => ?_
  rw [Measure.map_apply_of_aemeasurable
    (N17_2Chart.aemeasurable_map cpt_half I.cont (hcw.mono fun c h => h.sub)) hE]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  have hbE : ∀ᵐ c ∂chordal k v, c ∉ E := measure_eq_zero_iff_ae_notMem.1 hν
  have ha0 := I.apos
  have ha₀ : 0 < a / 2 := by linarith
  have ha₁ : a / 2 < a := by linarith
  have hb₁ : b < b + 1 := by linarith
  have h₀ : a / 2 < b + 1 := by linarith [I.ab]
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  have hj₀ : j ∈ Ioo (a / 2) (b + 1) := ⟨ha₁.trans hj.1, hj.2.trans hb₁⟩
  have hall : ∀ᵐ c₀ ∂chordal k w, ∀ r : ℚ, (0 : ℝ) < r → (r : ℝ) < 1 →
      (∀ y ∈ c₀.trace, y ∈ lens (a / 2) (b + 1) r ''
        (closure half \ realPt '' Icc (a / 2) (lensQ (a / 2) (b + 1) r))) → c₀.map F ∉ E := by
    rw [ae_all_iff]
    intro r
    by_cases h0 : (0 : ℝ) < r
    swap
    · exact Eventually.of_forall fun c h => absurd h h0
    by_cases h1 : (r : ℝ) < 1
    swap
    · exact Eventually.of_forall fun c _ h => absurd h h1
    obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := couple_gen hL hC hk.1 I hw hv hwv ha₀ ha₁ hb₁ h0 h1
    have IL : Incl (lens (a / 2) (b + 1) r) (a / 2) (lensQ (a / 2) (b + 1) r) :=
      lens_incl ha₀ h₀ h0 h1
    have IG : Incl (F ∘ lens (a / 2) (b + 1) r) (a / 2) (lensQ (a / 2) (b + 1) r) :=
      I.comp IL fun x hx => by
        obtain ⟨y, hy, he⟩ := lens_real ha₀ h₀ h0 hx
        exact ⟨y, fun h => hy ⟨ha₁.le.trans h.1, h.2.trans hb₁.le⟩, he⟩
    have hgap := lens_gap h₀ h0 h1 ha₀ hj₀
    have e1 : J.map (fun x => x.1.1) = chordal k w := by
      rw [← N15_6.paired_fst hk.1 hw.1, ← hJ1, Measure.map_map measurable_fst measurable_fst]
      rfl
    have t1 : ∀ᵐ x ∂J, Chd x.1.1 := by
      rw [← e1] at hcw
      exact ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable hcw
    have t2 : ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k v, p c) → ∀ᵐ x ∂J, p x.2.1 := by
      intro p h
      rw [← N15_6.paired_fst hk.1 hv.1] at h
      exact ae_of_ae_map measurable_snd.aemeasurable
        (hJ2.ae_le (ae_of_ae_map measurable_fst.aemeasurable h))
    have key : ∀ᵐ x ∂J, (∀ y ∈ x.1.1.trace, y ∈ lens (a / 2) (b + 1) r ''
        (closure half \ realPt '' Icc (a / 2) (lensQ (a / 2) (b + 1) r))) → x.1.1.map F ∉ E := by
      filter_upwards [hJe, t1, t2 hcv, t2 hbE] with x hx h1 h2 h3 hE'
      have h4 : x.1.1.map F = x.2.1 := by
        rcases h1.last with h5 | h5
        · exact det_top IL IG I hgap hj0 h1 h2 hE' hx h5
        · exact det_fin IL IG h1 h2 hE' hx h5
      rw [h4]
      exact h3
    have := AeFactor.ae_map_of_ae (measurable_fst.comp measurable_fst)
      (p := fun c₀ : Curve => (∀ y ∈ c₀.trace, y ∈ lens (a / 2) (b + 1) r ''
        (closure half \ realPt '' Icc (a / 2) (lensQ (a / 2) (b + 1) r))) → c₀.map F ∉ E) key
    rw [show J.map (Prod.fst ∘ Prod.fst) = chordal k w from e1] at this
    exact this.mono fun c hc _ _ => hc
  filter_upwards [hall, hcw] with c h1 h2
  have hdis : Disjoint c.trace (realPt '' Icc (a / 2) (b + 1)) := by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, hx, rfl⟩
    exact off_real h2 (ha₀.trans_le hx.1) hy
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover ha₀ h₀ (N4_1.isCompact_trace c) h2.sub hdis
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have hr0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt hr1
  refine h1 r hr0 hr2 fun y hy => ?_
  obtain ⟨x, hx, hn, he⟩ := hcov r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩ hr0 y hy
  exact ⟨x, ⟨hx, hn⟩, he⟩

end IGBlueprint.Lib.N13_2Fin
