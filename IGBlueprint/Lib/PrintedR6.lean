import IGBlueprint.GateLines
import IGBlueprint.Boundary
import IGBlueprint.Meetings
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.PrintedR6Sides
import IGBlueprint.Lib.PrintedR6Chart
import InteractingSLE.Frozen.Spec.IsFlowLine_stays_right_of_lt
import InteractingSLE.Frozen.Spec.IsFlowLine_merges_of_contact
import InteractingSLE.Frozen.Spec.IsFlowLine_crosses_of_lt_of_contact
import InteractingSLE.Spec.Theorem15Inputs

/-!
# Two flow lines that both start on the real line

`two_boundary_lines_near`: two boundary lines whose angle gap, seen from the right start, is below
`π` cross at most once, at their first common point, and not at all if the left start has the higher
or the equal angle; at one angle, after a shared stretch one of the two follows the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.PrintedR6

open IGBlueprint InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N5_2 (Regular)

variable {A B : Passage} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}

private theorem flow_times (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂) {s t : ℝ}
    (h : A.pairedAt B s t) : ∃ a b : ℝ≥0, C₁.σ a = s ∧ C₂.σ b = t ∧ (a : ℝ≥0∞) < ζ₁ ∧
      (b : ℝ≥0∞) < ζ₂ ∧ 0 < a ∧ 0 < b ∧ η₁ a = η₂ b := by
  obtain ⟨hA, hB, hpos⟩ := h
  have h1 := (C₁.of_localArc hA).1
  have h2 := (C₂.of_localArc hB).1
  obtain ⟨a, ha⟩ := C₁.surj s h1.1.le h1.2
  obtain ⟨b, hb⟩ := C₂.surj t h2.1.le h2.2
  have haζ := (C₁.of_localArc hA).2 a ha
  have hbζ := (C₂.of_localArc hB).2 b hb
  have ha0 : 0 < a := by
    refine pos_iff_ne_zero.2 fun hc => ?_
    have h3 := h1.1
    rw [← ha, hc, C₁.zero] at h3
    exact lt_irrefl _ h3
  have hb0 : 0 < b := by
    refine pos_iff_ne_zero.2 fun hc => ?_
    have h3 := h2.1
    rw [← hb, hc, C₂.zero] at h3
    exact lt_irrefl _ h3
  refine ⟨a, b, ha, hb, haζ, hbζ, ha0, hb0, ?_⟩
  rw [← ha, ← hb, C₁.pos, C₂.pos, clip_of_le haζ.le, clip_of_le hbζ.le] at hpos
  exact hpos

/-! ### Ordered lines -/

theorem ordered_case (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂) (hr₁ : Regular η₁ ζ₁)
    (hr₂ : Regular η₂ ζ₂) (hi₁ : InjOn η₁ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₁})
    (hi₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂}) {x₁ x₂ : ℝ} (h0₁ : η₁ 0 = x₁) (h0₂ : η₂ 0 = x₂)
    (hx : x₂ ≤ x₁) (hord : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ₁ → (c : ℝ≥0∞) < ζ₂ →
      HasOrderedProperCompletions η₁ a η₂ c) :
    A.crossPairs B = ∅ ∧ B.crossPairs A = ∅ := by
  have key : ∀ s t : ℝ, A.pairedAt B s t →
      (∀ e, ¬ A.crossesAt B s t e) ∧ (∀ e, ¬ B.crossesAt A t s e) := by
    intro s t hp
    obtain ⟨a, b, ha, hb, haζ, hbζ, ha0, hb0, hm⟩ := flow_times C₁ C₂ hp
    obtain ⟨a', haa', haζ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 haζ
    obtain ⟨b', hbb', hbζ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbζ
    obtain ⟨γ₁, γ₂, h1, h2, hsub⟩ := hord a' b' haζ' hbζ'
    have haa : a < a' := ENNReal.coe_lt_coe.1 haa'
    have hbb : b < b' := ENNReal.coe_lt_coe.1 hbb'
    have e1 : γ₁ 0 = x₁ := by rw [h1.2.2.2.2 0 zero_le, h0₁]
    have e2 : γ₂ 0 = x₂ := by rw [h2.2.2.2.2 0 zero_le, h0₂]
    have heq₁ : ∀ᶠ u in 𝓝 a, id (η₁ u) = γ₁ (u - 0) := by
      filter_upwards [Iio_mem_nhds haa] with u hu
      rw [tsub_zero, h1.2.2.2.2 u (le_of_lt hu), id]
    have heq₂ : ∀ᶠ u in 𝓝 b, id (η₂ u) = γ₂ (u - 0) := by
      filter_upwards [Iio_mem_nhds hbb] with u hu
      rw [tsub_zero, h2.2.2.2.2 u (le_of_lt hu), id]
    have h := no_cross_of_lines C₁ C₂ hr₁ hr₂ hi₁ hi₂ (a := a) (b := b) id isOpen_univ
      continuousOn_id (injOn_id _) (mem_univ _) hm.symm (le_of_eq (Filter.map_id).symm)
      (isProperCurve_of_isProperCompletion h1) (isProperCurve_of_isProperCompletion h2)
      (by rw [e1]; simp) (by rw [e2]; simp) (by rw [e1, e2]; simpa using hx) hsub ha0 hb0
      heq₁ heq₂
    rwa [ha, hb] at h
  constructor <;> refine eq_empty_of_forall_notMem fun p hp => ?_
  · obtain ⟨e, he⟩ := hp
    exact (key _ _ he.1).1 e he
  · obtain ⟨e, he⟩ := hp
    exact (key _ _ ⟨he.1.2.1, he.1.1, he.1.2.2.symm⟩).2 e he

/-! ### Crossing lines -/

/-- After the first contact the two lines, seen in the chart, do not cross. -/
theorem no_cross_after_first (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂) (hr₁ : Regular η₁ ζ₁)
    (hr₂ : Regular η₂ ζ₂) (hi₁ : InjOn η₁ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₁})
    (hi₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂}) {s₀ t₀ a b : ℝ≥0}
    (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) (hcr : CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀)
    (ha : s₀ < a) (hb : t₀ < b) (haζ : (a : ℝ≥0∞) < ζ₁) (hbζ : (b : ℝ≥0∞) < ζ₂)
    (hmeet : η₁ a = η₂ b) :
    (∀ e, ¬ A.crossesAt B (C₁.σ a) (C₂.σ b) e) ∧ (∀ e, ¬ B.crossesAt A (C₂.σ b) (C₁.σ a) e) := by
  obtain ⟨φ, hφ, γ₁, γ₂, h1, h2, hord⟩ := hcr
  set Ω := activeDomain η₁ s₀ η₂ t₀ with hΩ
  set K : Set ℂ := η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀ with hKdef
  have hs₀ : (s₀ : ℝ≥0∞) < ζ₁ := (ENNReal.coe_lt_coe.2 ha).trans haζ
  have ht₀ : (t₀ : ℝ≥0∞) < ζ₂ := (ENNReal.coe_lt_coe.2 hb).trans hbζ
  have hK : IsCompact K := by
    refine (isCompact_Icc.image_of_continuousOn (hr₁.1.mono fun u hu => ?_)).union
      (isCompact_Icc.image_of_continuousOn (hr₂.1.mono fun u hu => ?_))
    · exact (ENNReal.coe_le_coe.2 hu.2).trans hs₀.le
    · exact (ENNReal.coe_le_coe.2 hu.2).trans ht₀.le
  have hzK : η₂ b ∉ K := by
    rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · have h3 := hi₁ (show (u : ℝ≥0∞) ≤ ζ₁ from (ENNReal.coe_le_coe.2 hu.2).trans hs₀.le) haζ.le
        (he.trans hmeet.symm)
      exact (lt_of_le_of_lt hu.2 ha).ne h3
    · have h3 := hi₂ (show (u : ℝ≥0∞) ≤ ζ₂ from (ENNReal.coe_le_coe.2 hu.2).trans ht₀.le) hbζ.le he
      exact (lt_of_le_of_lt hu.2 hb).ne h3
  have ha' : s₀ + (a - s₀) = a := add_tsub_cancel_of_le ha.le
  have hb' : t₀ + (b - t₀) = b := add_tsub_cancel_of_le hb.le
  have hzc := h1 (a - s₀) (by rwa [ha'])
  rw [ha', hmeet] at hzc
  have hΩH : closure Ω ⊆ {z : ℂ | 0 ≤ z.im} := by
    refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const Complex.continuous_im)
    exact le_of_lt (show 0 < w.im from hw.1.1)
  obtain ⟨O, h, hO, hzO, hhc, hhi, hopen, hval⟩ := chart_extension hK (Ω := Ω) rfl hφ
    (hΩH hzc.1) hzK hzc.1 hzc.2
  -- the two images start at the image of the first contact
  have hstart : ∀ (γ : ℝ≥0 → ℂ) (w : ℂ), w = η₁ s₀ → w ∈ closure Ω →
      Tendsto φ (𝓝[Ω] w) (𝓝 (γ 0)) → γ 0 = 0 := by
    intro γ w hw hcl ht
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    rw [hw] at this ht
    exact tendsto_nhds_unique ht hφ.2.2.1
  have g1 : γ₁ 0 = 0 := by
    have h3 := h1 0 (by rwa [add_zero])
    rw [add_zero] at h3
    exact hstart γ₁ _ rfl h3.1 h3.2
  have g2 : γ₂ 0 = 0 := by
    have h3 := h2 0 (by rwa [add_zero])
    rw [add_zero] at h3
    exact hstart γ₂ _ hfc.2.2.1.symm h3.1 h3.2
  obtain ⟨c₁, hc₁, hc₁'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 haζ
  obtain ⟨c₂, hc₂, hc₂'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbζ
  have hac : a < c₁ := ENNReal.coe_lt_coe.1 hc₁
  have hbc : b < c₂ := ENNReal.coe_lt_coe.1 hc₂
  have hu₁ : s₀ + (c₁ - s₀) = c₁ := add_tsub_cancel_of_le (ha.trans hac).le
  have hv₁ : t₀ + (c₂ - t₀) = c₂ := add_tsub_cancel_of_le (hb.trans hbc).le
  obtain ⟨δ₂, δ₁, p2, p1, hsub⟩ := hord (c₁ - s₀) (c₂ - t₀) (by rwa [hu₁]) (by rwa [hv₁])
  have e1 : δ₁ 0 = 0 := by rw [p1.2.2.2.2 0 zero_le, g1]
  have e2 : δ₂ 0 = 0 := by rw [p2.2.2.2.2 0 zero_le, g2]
  -- each line read in the chart is its completion near the contact
  have hread : ∀ (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (r₀ d c : ℝ≥0) (γ δ : ℝ≥0 → ℂ), r₀ < d → d < c →
      (c : ℝ≥0∞) < ζ → Regular η ζ → η d ∈ O →
      (∀ u : ℝ≥0, ((r₀ + u : ℝ≥0) : ℝ≥0∞) < ζ →
        η (r₀ + u) ∈ closure Ω ∧ Tendsto φ (𝓝[Ω] η (r₀ + u)) (𝓝 (γ u))) →
      (∀ t ≤ c - r₀, δ t = γ t) → ∀ᶠ u in 𝓝 d, h (η u) = δ (u - r₀) := by
    intro η ζ r₀ d c γ δ hrd hdc hcζ hr hdO hγ hδ
    have hdζ : (d : ℝ≥0∞) < ζ := (ENNReal.coe_lt_coe.2 hdc).trans hcζ
    have hηc : ContinuousAt η d :=
      hr.1.continuousAt (mem_of_superset
        ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hdζ)
        fun u (hu : (u : ℝ≥0∞) < ζ) => hu.le)
    filter_upwards [Ioo_mem_nhds hrd hdc, hηc.preimage_mem_nhds (hO.mem_nhds hdO)] with u hu huO
    have hru : r₀ + (u - r₀) = u := add_tsub_cancel_of_le hu.1.le
    have h3 := hγ (u - r₀) (by rw [hru]; exact (ENNReal.coe_lt_coe.2 hu.2).trans hcζ)
    rw [hru] at h3
    rw [hval _ huO (hΩH h3.1) _ h3.2, hδ _ (tsub_le_tsub_right hu.2.le _)]
  have hR := hread η₂ ζ₂ t₀ b c₂ γ₂ δ₂ hb hbc hc₂' hr₂ hzO h2 p2.2.2.2.2
  have hL := hread η₁ ζ₁ s₀ a c₁ γ₁ δ₁ ha hac hc₁' hr₁ (hmeet ▸ hzO) h1 p1.2.2.2.2
  have h := no_cross_of_lines C₂ C₁ hr₂ hr₁ hi₂ hi₁ (a := b) (b := a) h hO hhc hhi hzO hmeet hopen
    (isProperCurve_of_isProperCompletion p2) (isProperCurve_of_isProperCompletion p1)
    (by rw [e2]; simp) (by rw [e1]; simp) (by rw [e1, e2]) hsub hb ha hR hL
  exact ⟨h.2, h.1⟩

theorem crossing_case (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂) (hr₁ : Regular η₁ ζ₁)
    (hr₂ : Regular η₂ ζ₂) (hi₁ : InjOn η₁ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₁})
    (hi₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂})
    (hcross : ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ → (t : ℝ≥0∞) < ζ₂ → η₁ s = η₂ t →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀ ∧ CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀) :
    (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
      (∀ p ∈ A.crossPairs B, ∀ s t, A.pairedAt B s t → p.1 ≤ s ∧ p.2 ≤ t) ∧
      (∀ p ∈ B.crossPairs A, ∀ t s, B.pairedAt A t s → p.1 ≤ t ∧ p.2 ≤ s) := by
  set F : ℝ → ℝ → Prop := fun s t => ∃ s₀ t₀ : ℝ≥0, IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀ ∧
    C₁.σ s₀ = s ∧ C₂.σ t₀ = t with hF
  have huniq : ∀ s t s' t', F s t → F s' t' → s = s' ∧ t = t' := by
    rintro s t s' t' ⟨a, b, h, rfl, rfl⟩ ⟨a', b', h', rfl, rfl⟩
    have k := h.2.2.2 a' b' h'.1 h'.2.1 h'.2.2.1
    have k' := h'.2.2.2 a b h.1 h.2.1 h.2.2.1
    rw [le_antisymm k.1 k'.1, le_antisymm k.2 k'.2]
    exact ⟨rfl, rfl⟩
  have key : ∀ s t : ℝ, A.pairedAt B s t → ∃ s' t', F s' t' ∧ s' ≤ s ∧ t' ≤ t ∧
      (∀ e, A.crossesAt B s t e → F s t) ∧ (∀ e, B.crossesAt A t s e → F s t) := by
    intro s t hp
    obtain ⟨a, b, ha, hb, haζ, hbζ, -, -, hm⟩ := flow_times C₁ C₂ hp
    obtain ⟨s₀, t₀, hfc, hcr⟩ := hcross a b haζ hbζ hm
    have hle := hfc.2.2.2 a b haζ.le hbζ.le hm
    refine ⟨_, _, ⟨s₀, t₀, hfc, rfl, rfl⟩, ha ▸ C₁.mono hle.1, hb ▸ C₂.mono hle.2, ?_⟩
    rcases hle.1.lt_or_eq with hlt | heq
    · have hlt' : t₀ < b := by
        refine lt_of_le_of_ne hle.2 fun hc => ?_
        rw [← hc, ← hfc.2.2.1] at hm
        exact hlt.ne' (hi₁ haζ.le hfc.1 hm)
      have h := no_cross_after_first C₁ C₂ hr₁ hr₂ hi₁ hi₂ hfc hcr hlt hlt' haζ hbζ hm
      rw [ha, hb] at h
      exact ⟨fun e he => absurd he (h.1 e), fun e he => absurd he (h.2 e)⟩
    · have hbt : b = t₀ := by
        rw [← heq, hfc.2.2.1] at hm
        exact hi₂ hbζ.le hfc.2.1 hm.symm
      have : F s t := ⟨s₀, t₀, hfc, by rw [heq, ha], by rw [← hbt, hb]⟩
      exact ⟨fun _ _ => this, fun _ _ => this⟩
  have hAB : ∀ p ∈ A.crossPairs B, F p.1 p.2 := by
    rintro p ⟨e, he⟩
    obtain ⟨_, _, _, _, _, h, -⟩ := key _ _ he.1
    exact h e he
  have hBA : ∀ p ∈ B.crossPairs A, F p.2 p.1 := by
    rintro p ⟨e, he⟩
    obtain ⟨_, _, _, _, _, -, h⟩ := key _ _ ⟨he.1.2.1, he.1.1, he.1.2.2.symm⟩
    exact h e he
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine encard_le_one_iff.2 fun p q hp hq => ?_
    have h := huniq _ _ _ _ (hAB p hp) (hAB q hq)
    exact Prod.ext h.1 h.2
  · refine encard_le_one_iff.2 fun p q hp hq => ?_
    have h := huniq _ _ _ _ (hBA p hp) (hBA q hq)
    exact Prod.ext h.2 h.1
  · intro p hp s t hst
    obtain ⟨s', t', hf, h1, h2, -⟩ := key s t hst
    have h := huniq _ _ _ _ (hAB p hp) hf
    exact ⟨h.1 ▸ h1, h.2 ▸ h2⟩
  · intro p hp t s hts
    obtain ⟨s', t', hf, h1, h2, -⟩ := key s t ⟨hts.2.1, hts.1, hts.2.2.symm⟩
    have h := huniq _ _ _ _ (hBA p hp) hf
    exact ⟨h.2 ▸ h2, h.1 ▸ h1⟩

/-! ### One angle -/

/-- Lines which agree as curves after a contact do not cross there. -/
theorem not_crossesAt_of_agree (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂)
    (hi₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂}) {a b : ℝ≥0}
    (hag : AgreeAsCurvesAfter η₁ ζ₁ a η₂ ζ₂ b) (e : Side) :
    ¬ A.crossesAt B (C₁.σ a) (C₂.σ b) e := by
  rintro ⟨⟨hA, hB, -⟩, f, ⟨-, -, N, hN, -, hfim⟩, -, hsw⟩
  have haζ : (a : ℝ≥0∞) < ζ₁ := (C₁.of_localArc hA).2 a rfl
  have hbζ : (b : ℝ≥0∞) < ζ₂ := (C₂.of_localArc hB).2 b rfl
  obtain ⟨a', c, h1, h2, h3, h4, h5, g, hg⟩ := hag
  have hbot : g ⟨a, le_rfl, h1⟩ = ⟨b, le_rfl, h3⟩ := by
    refine le_antisymm ?_ (g _).2.1
    have h : (⟨a, le_rfl, h1⟩ : {s : ℝ≥0 // a ≤ s ∧ (s : ℝ≥0∞) ≤ a'}) ≤ g.symm ⟨b, le_rfl, h3⟩ :=
      (g.symm _).2.1
    simpa using g.monotone h
  -- the agreement has positive length
  obtain ⟨m, ham, hma⟩ : ∃ m : ℝ≥0, a < m ∧ (m : ℝ≥0∞) ≤ a' := by
    rcases h5 with h5 | h5
    · obtain ⟨m, hm, hm'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 haζ
      exact ⟨m, ENNReal.coe_lt_coe.1 hm, h5 ▸ hm'.le⟩
    · obtain ⟨d, hd, hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbζ
      have hbd : b < d := ENNReal.coe_lt_coe.1 hd
      have hdc : (d : ℝ≥0∞) ≤ c := h5 ▸ hd'.le
      set m := g.symm ⟨d, hbd.le, hdc⟩ with hm
      refine ⟨m.1, lt_of_le_of_ne m.2.1 fun hc => ?_, m.2.2⟩
      have : m = ⟨a, le_rfl, h1⟩ := Subtype.ext hc.symm
      have h6 := congrArg g this
      rw [hm, OrderIso.apply_symm_apply, hbot] at h6
      exact hbd.ne' (congrArg Subtype.val h6)
  have him : ∀ᶠ u in 𝓝 a, (f.F (η₁ u)).im = 0 := by
    filter_upwards [C₁.cont.continuousAt.preimage_mem_nhds hN,
      (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds haζ] with u hu huζ
    have := hfim _ hu
    rwa [C₁.pos, clip_of_le (le_of_lt huζ)] at this
  obtain ⟨u₀, hau, hu₀⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (nhdsWithin_le_nhds him)
  set a₃ := min u₀ m with ha₃
  have haa₃ : a < a₃ := lt_min hau ham
  have ha₃' : (a₃ : ℝ≥0∞) ≤ a' := (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans hma
  set b₃ := g ⟨a₃, haa₃.le, ha₃'⟩ with hb₃
  have hbb₃ : b < b₃.1 := by
    have h : (⟨a, le_rfl, h1⟩ : {s : ℝ≥0 // a ≤ s ∧ (s : ℝ≥0∞) ≤ a'}) < ⟨a₃, haa₃.le, ha₃'⟩ :=
      haa₃
    have := g.strictMono h
    rwa [hbot] at this
  have hb₃ζ : (b₃.1 : ℝ≥0∞) ≤ ζ₂ := b₃.2.2.trans h4
  have hσ : C₂.σ b < C₂.σ b₃.1 := by
    refine lt_of_le_of_ne (C₂.mono hbb₃.le) fun hc => ?_
    have h6 : η₂ (clip ζ₂ b₃.1) = η₂ b := by
      rw [← C₂.pos, ← hc, C₂.pos, clip_of_le hbζ.le]
    rw [clip_of_le hb₃ζ] at h6
    exact hbb₃.ne' (hi₂ hb₃ζ hbζ.le h6)
  have hline : ∀ᶠ r in 𝓝[>] (C₂.σ b), (f.F (B.pos r)).im = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hσ] with r hr
    obtain ⟨u, hu, hur⟩ := intermediate_value_Ioo hbb₃.le C₂.cont.continuousOn hr
    have huc : (u : ℝ≥0∞) ≤ c := (ENNReal.coe_le_coe.2 hu.2.le).trans b₃.2.2
    set n := g.symm ⟨u, hu.1.le, huc⟩ with hn
    have hna : n.1 ≤ a₃ := by
      have h : (⟨u, hu.1.le, huc⟩ : {t : ℝ≥0 // b ≤ t ∧ (t : ℝ≥0∞) ≤ c}) ≤ b₃ := hu.2.le
      have h' : n ≤ ⟨a₃, haa₃.le, ha₃'⟩ := (g.symm.monotone h).trans_eq (g.symm_apply_apply _)
      exact h'
    have h7 : η₂ u = η₁ n.1 := by
      have := hg n
      rwa [hn, OrderIso.apply_symm_apply] at this
    rw [← hur, C₂.pos, clip_of_le (huc.trans h4), h7]
    exact hu₀ ⟨n.2.1, hna.trans (min_le_left _ _)⟩
  obtain ⟨r, hr, hr'⟩ := (hsw.and_eventually hline).exists
  unfold Flattening.height at hr
  rw [hr', mul_zero] at hr
  exact lt_irrefl _ hr

/-- The part of one line up to a flow time, read as a piece of the passage. -/
theorem Clocked.piece_to (C : Clocked A η₁ ζ₁) (hr : Regular η₁ ζ₁) {a₀ a₁ w t : ℝ≥0}
    (h01 : a₀ ≤ a₁) (h1w : a₁ ≤ w) (ht : clip ζ₁ a₁ ≤ t) (htζ : (t : ℝ≥0∞) ≤ ζ₁)
    (htw : t ≤ clip ζ₁ w) (hw : C.σ w < 1) (h0 : 0 < C.σ a₁) :
    ∃ V, V ∈ Ioo (0 : ℝ) 1 ∧ C.σ a₁ ≤ V ∧ V ≤ C.σ w ∧
      A.piece (C.σ a₀) V = seg η₁ (clip ζ₁ a₀) t := by
  have hb : max a₁ t ≤ w := max_le h1w (htw.trans (clip_le _ _))
  have hV : C.σ (max a₁ t) ≤ C.σ w := C.mono hb
  have hc : clip ζ₁ (max a₁ t) = t := by
    rw [(monotone_clip ζ₁).map_max, clip_of_le htζ, max_eq_right ht]
  refine ⟨C.σ (max a₁ t), ⟨h0.trans_le (C.mono (le_max_left _ _)), hV.trans_lt hw⟩,
    C.mono (le_max_left _ _), hV, ?_⟩
  rw [C.piece_eq hr (h01.trans (le_max_left _ _)) (hV.trans_lt hw), hc]

/-- Equal pieces through an agreement of the two lines. -/
private theorem seg_eq_of_iso (hr₂ : Regular η₂ ζ₂) {α β a' c : ℝ≥0∞} {s₀ t₀ s₁ t₁ : ℝ≥0}
    (g : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ α} ≃o {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ β})
    (hg : ∀ s, η₂ (g s) = η₁ s) (h0 : (s₀ : ℝ≥0∞) ≤ α) (hβ : β ≤ ζ₂)
    (hbot : (g ⟨s₀, le_rfl, h0⟩).1 = t₀) (hs : s₀ ≤ s₁) (hsα : (s₁ : ℝ≥0∞) ≤ α)
    (htop : (g ⟨s₁, hs, hsα⟩).1 = t₁) : seg η₁ s₀ s₁ = seg η₂ t₀ t₁ := by
  have ht : t₀ ≤ t₁ := htop ▸ (g _).2.1
  have ht₁ : (t₁ : ℝ≥0∞) ≤ ζ₂ := htop ▸ (g _).2.2.trans hβ
  have hmem : ∀ u : {u : ℝ≥0 // s₀ ≤ u ∧ u ≤ s₁}, s₀ ≤ u.1 ∧ (u.1 : ℝ≥0∞) ≤ α :=
    fun u => ⟨u.2.1, (ENNReal.coe_le_coe.2 u.2.2).trans hsα⟩
  have h1 : OrdConnected {s : ℝ≥0 | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ α} :=
    ⟨fun x hx y hy z hz => ⟨hx.1.trans hz.1, (ENNReal.coe_le_coe.2 hz.2).trans hy.2⟩⟩
  have h2 : OrdConnected {s : ℝ≥0 | t₀ ≤ s ∧ (s : ℝ≥0∞) ≤ β} :=
    ⟨fun x hx y hy z hz => ⟨hx.1.trans hz.1, (ENNReal.coe_le_coe.2 hz.2).trans hy.2⟩⟩
  have o1 : OrderTopology {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ α} :=
    orderTopology_of_ordConnected (t := {s : ℝ≥0 | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ α})
  have o2 : OrderTopology {s : ℝ≥0 // t₀ ≤ s ∧ (s : ℝ≥0∞) ≤ β} :=
    orderTopology_of_ordConnected (t := {s : ℝ≥0 | t₀ ≤ s ∧ (s : ℝ≥0∞) ≤ β})
  refine seg_eq_of_mono hs ht (hr₂.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht₁)
    (fun u => (g ⟨u.1, hmem u⟩).1) (fun x y hxy => ?_) ?_ hbot htop fun u => (hg ⟨u.1, hmem u⟩).symm
  · exact g.monotone (show (⟨x.1, hmem x⟩ : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ α}) ≤
      ⟨y.1, hmem y⟩ from hxy)
  · exact continuous_subtype_val.comp
      (g.continuous.comp (continuous_subtype_val.subtype_mk _))

/-- At one angle: after a shared stretch one of the two lines follows the other. -/
theorem merge_case (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂) (hr₁ : Regular η₁ ζ₁)
    (hr₂ : Regular η₂ ζ₂) (hi₁ : InjOn η₁ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₁})
    (hi₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂})
    (hag : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t →
      AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t)
    {u₀ u₁ v₀ v₁ U V : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁) (hu₀ : u₀ ∈ A.I) (hv₀ : v₀ ∈ B.I)
    (hu₁ : u₁ ∈ A.I) (hv₁ : v₁ ∈ B.I) (heq : A.piece u₀ u₁ = B.piece v₀ v₁)
    (hU : U ∈ A.I) (huU : u₁ < U) (hV : V ∈ B.I) (hvV : v₁ < V) :
    (∃ V' ∈ B.I, v₁ ≤ V' ∧ A.piece u₀ U = B.piece v₀ V') ∨
      (∃ U' ∈ A.I, u₁ ≤ U' ∧ A.piece u₀ U' = B.piece v₀ V) := by
  rw [C₁.I_eq] at hu₀ hu₁ hU ⊢
  rw [C₂.I_eq] at hv₀ hv₁ hV ⊢
  obtain ⟨a₀, rfl⟩ := C₁.surj u₀ hu₀.1.le hu₀.2
  obtain ⟨a₁, rfl⟩ := C₁.surj u₁ hu₁.1.le hu₁.2
  obtain ⟨aU, rfl⟩ := C₁.surj U hU.1.le hU.2
  obtain ⟨b₀, rfl⟩ := C₂.surj v₀ hv₀.1.le hv₀.2
  obtain ⟨b₁, rfl⟩ := C₂.surj v₁ hv₁.1.le hv₁.2
  obtain ⟨bV, rfl⟩ := C₂.surj V hV.1.le hV.2
  have ha01 : a₀ ≤ a₁ := (C₁.mono.reflect_lt hu).le
  have ha1U : a₁ ≤ aU := (C₁.mono.reflect_lt huU).le
  have hb01 : b₀ ≤ b₁ := (C₂.mono.reflect_lt hv).le
  have hb1V : b₁ ≤ bV := (C₂.mono.reflect_lt hvV).le
  set α₀ := clip ζ₁ a₀ with hα₀
  set α₁ := clip ζ₁ a₁ with hα₁
  set αU := clip ζ₁ aU with hαU
  set β₀ := clip ζ₂ b₀ with hβ₀
  set β₁ := clip ζ₂ b₁ with hβ₁
  set βV := clip ζ₂ bV with hβV
  have hα01 : α₀ ≤ α₁ := monotone_clip _ ha01
  have hα1U : α₁ ≤ αU := monotone_clip _ ha1U
  have hβ01 : β₀ ≤ β₁ := monotone_clip _ hb01
  have hβ1V : β₁ ≤ βV := monotone_clip _ hb1V
  have c₁ : ∀ s t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₁ → ContinuousOn η₁ (Icc s t) := fun s t ht =>
    hr₁.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht
  have c₂ : ∀ s t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ → ContinuousOn η₂ (Icc s t) := fun s t ht =>
    hr₂.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht
  rw [C₁.piece_eq hr₁ ha01 hu₁.2, C₂.piece_eq hr₂ hb01 hv₁.2] at heq
  have hends := seg_ends hα01 hβ01 (c₁ _ _ (clip_le_life _ _)) (c₂ _ _ (clip_le_life _ _)) heq
  obtain ⟨a', c, h1, h2, h3, h4, h5, g, hg⟩ :=
    hag α₀ β₀ (clip_le_life _ _) (clip_le_life _ _) hends.1
  have hbot : g ⟨α₀, le_rfl, h1⟩ = ⟨β₀, le_rfl, h3⟩ := by
    refine le_antisymm ?_ (g _).2.1
    have h : (⟨α₀, le_rfl, h1⟩ : {s : ℝ≥0 // α₀ ≤ s ∧ (s : ℝ≥0∞) ≤ a'}) ≤
        g.symm ⟨β₀, le_rfl, h3⟩ := (g.symm _).2.1
    simpa using g.monotone h
  have hbot' : (g ⟨α₀, le_rfl, h1⟩).1 = β₀ := congrArg Subtype.val hbot
  -- the second common point lies inside the agreement
  have hα₁a : (α₁ : ℝ≥0∞) ≤ a' := by
    by_contra hcon
    push Not at hcon
    have h6 : c = ζ₂ := h5.resolve_left fun h => by
      rw [h] at hcon
      exact absurd (clip_le_life ζ₁ a₁) (not_le.2 hcon)
    have hβc : (β₁ : ℝ≥0∞) ≤ c := h6 ▸ clip_le_life _ _
    set m := g.symm ⟨β₁, hβ01, hβc⟩ with hm
    have h7 : η₁ m.1 = η₁ α₁ := by
      rw [← hg m, hm, OrderIso.apply_symm_apply, hends.2]
    have h8 := hi₁ (m.2.2.trans h2) (clip_le_life _ _) h7
    have h9 := m.2.2
    rw [h8] at h9
    exact absurd h9 (not_le.2 hcon)
  have hg₁ : (g ⟨α₁, hα01, hα₁a⟩).1 = β₁ := by
    refine hi₂ ((g _).2.2.trans h4) (clip_le_life _ _) ?_
    rw [hg, hends.2]
  by_cases hcase : ∃ h : (αU : ℝ≥0∞) ≤ a', (g ⟨αU, hα01.trans hα1U, h⟩).1 ≤ βV
  · obtain ⟨hαa, hle⟩ := hcase
    left
    set t := (g ⟨αU, hα01.trans hα1U, hαa⟩).1 with ht
    have ht1 : β₁ ≤ t := by
      rw [← hg₁]
      exact g.monotone (show (⟨α₁, hα01, hα₁a⟩ : {s : ℝ≥0 // α₀ ≤ s ∧ (s : ℝ≥0∞) ≤ a'}) ≤
        ⟨αU, hα01.trans hα1U, hαa⟩ from hα1U)
    have htζ : (t : ℝ≥0∞) ≤ ζ₂ := (g _).2.2.trans h4
    obtain ⟨V', hV', h9, -, h10⟩ :=
      C₂.piece_to hr₂ hb01 hb1V ht1 htζ hle hV.2 hv₁.1
    refine ⟨V', hV', h9, ?_⟩
    rw [h10, C₁.piece_eq hr₁ (ha01.trans ha1U) hU.2]
    exact seg_eq_of_iso hr₂ (a' := a') (c := c) g hg h1 h4 hbot' (hα01.trans hα1U) hαa ht.symm
  · right
    have hβc : (βV : ℝ≥0∞) ≤ c := by
      by_cases h : (αU : ℝ≥0∞) ≤ a'
      · have h' : βV < (g ⟨αU, hα01.trans hα1U, h⟩).1 := not_le.1 fun hh => hcase ⟨h, hh⟩
        exact (ENNReal.coe_le_coe.2 h'.le).trans (g _).2.2
      · have h6 : c = ζ₂ := h5.resolve_left fun hh => h (hh ▸ clip_le_life _ _)
        exact h6 ▸ clip_le_life _ _
    set m := g.symm ⟨βV, hβ01.trans hβ1V, hβc⟩ with hm
    have hgm : g m = ⟨βV, hβ01.trans hβ1V, hβc⟩ := by rw [hm, OrderIso.apply_symm_apply]
    have hmU : m.1 ≤ αU := by
      by_cases h : (αU : ℝ≥0∞) ≤ a'
      · have h' : βV < (g ⟨αU, hα01.trans hα1U, h⟩).1 := not_le.1 fun hh => hcase ⟨h, hh⟩
        have h11 : g m ≤ g ⟨αU, hα01.trans hα1U, h⟩ := by rw [hgm]; exact h'.le
        exact g.le_iff_le.1 h11
      · have h12 : (m.1 : ℝ≥0∞) < αU := m.2.2.trans_lt (not_le.1 h)
        exact (ENNReal.coe_lt_coe.1 h12).le
    have hm1 : α₁ ≤ m.1 := by
      have h11 : g ⟨α₁, hα01, hα₁a⟩ ≤ g m := by
        rw [hgm]
        show (g ⟨α₁, hα01, hα₁a⟩).1 ≤ βV
        rw [hg₁]; exact hβ1V
      exact g.le_iff_le.1 h11
    obtain ⟨U', hU', h9, -, h10⟩ :=
      C₁.piece_to hr₁ ha01 ha1U hm1 (m.2.2.trans h2) hmU hU.2 hu₁.1
    refine ⟨U', hU', h9, ?_⟩
    rw [h10, C₂.piece_eq hr₂ (hb01.trans hb1V) hV.2]
    exact seg_eq_of_iso hr₂ (a' := a') (c := c) g hg h1 h4 hbot' m.2.1 m.2.2
      (congrArg Subtype.val hgm)

end IGBlueprint.Lib.PrintedR6

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.PrintedR6
open IGBlueprint.Lib.N5_2 (Regular)

private theorem piece_of_const {A : Passage} (h : ∀ x y : ℝ, A.pos x = A.pos y) (s t t' : ℝ) :
    A.piece s t = A.piece s t' := by
  unfold Passage.piece
  congr 1
  funext u
  rw [h (s + (t - s) * u) (s + (t' - s) * u)]

/-- Two flow lines that both start on the real line, the angle of the right start exceeding the angle
of the left start by less than `π`. -/
theorem two_boundary_lines_near (k : ℝ) (hk : flowing k) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (hb : b.valid) (x y θ φ : ℝ)
    (hgap : (y < x → θ < φ + π) ∧ (x < y → φ < θ + π))
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P,
      let A := boundaryPassage k θ (X ω)
      let B := boundaryPassage k φ (Y ω)
      -- at most one crossing, seen from either line
      (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
      -- a crossing is at the first common point
      (∀ p ∈ A.crossPairs B, ∀ s t, A.pairedAt B s t → p.1 ≤ s ∧ p.2 ≤ t) ∧
      (∀ p ∈ B.crossPairs A, ∀ t s, B.pairedAt A t s → p.1 ≤ t ∧ p.2 ≤ s) ∧
      -- no crossing if the left start has the higher or the equal angle (same start: any angles)
      (y ≤ x → θ ≤ φ → A.crossPairs B = ∅ ∧ B.crossPairs A = ∅) ∧
      (x ≤ y → φ ≤ θ → A.crossPairs B = ∅ ∧ B.crossPairs A = ∅) ∧
      -- one angle: after a shared stretch one of the two follows the other
      (θ = φ → ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ A.I → u₁ ∈ A.I → v₀ ∈ B.I → v₁ ∈ B.I →
        A.piece u₀ u₁ = B.piece v₀ v₁ → ∀ U ∈ A.I, u₁ < U → ∀ V ∈ B.I, v₁ < V →
          (∃ V' ∈ B.I, v₁ ≤ V' ∧ A.piece u₀ U = B.piece v₀ V') ∨
          (∃ U' ∈ A.I, u₁ ≤ U' ∧ A.piece u₀ U' = B.piece v₀ V)) := by
  obtain ⟨-, η₁, ζ₁, hF₁, hX₁⟩ := hX
  obtain ⟨-, η₂, ζ₂, hF₂, hY₂⟩ := hY
  have hreg : ∀ (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ →
      ∀ᵐ ω ∂P, Regular (η ω) (ζ ω) ∧ InjOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} ∧ η ω 0 = x := by
    intro x θ η ζ hF
    have h0 : ∀ᵐ ω ∂P, η ω 0 = x := by
      obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := hF
      filter_upwards [hg] with ω hω
      exact sub_eq_zero.1 hω.1
    filter_upwards [IGBlueprint.Lib.N5_2.ae_continuousOn hF,
      IGBlueprint.Lib.N5_2.transient_all hk.1 b θ P h x η ζ hF,
      InteractingSLE.Theorem15.ae_injOn_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
        hk.1 hk.2 hF, h0] with ω a c d e using ⟨⟨a, c⟩, d, e⟩
  -- ordered starts, the right one with the smaller angle
  have hord : ∀ (x₁ θ₁ x₂ θ₂ : ℝ) (α β : Ω → ℝ≥0 → ℂ) (ζ ξ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x₁ θ₁ P h α ζ →
      InteractingSLE.IsFlowLine k b.value b.changes x₂ θ₂ P h β ξ →
      ∀ᵐ ω ∂P, x₂ ≤ x₁ → θ₁ < θ₂ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ ω → (c : ℝ≥0∞) < ξ ω →
        InteractingSLE.HasOrderedProperCompletions (α ω) a (β ω) c := by
    intro x₁ θ₁ x₂ θ₂ α β ζ ξ hα hβ
    by_cases hc : x₂ ≤ x₁ ∧ θ₁ < θ₂
    · filter_upwards [(InteractingSLE.IsFlowLine.stays_right_of_lt hk.1 hk.2 b.value b.changes hb
        hc.1 hc.2 hh hα hβ).1] with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hc
  -- ordered starts, the right one with the larger angle
  have hcro : ∀ (x₁ θ₁ x₂ θ₂ : ℝ) (α β : Ω → ℝ≥0 → ℂ) (ζ ξ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x₁ θ₁ P h α ζ →
      InteractingSLE.IsFlowLine k b.value b.changes x₂ θ₂ P h β ξ →
      ∀ᵐ ω ∂P, x₂ < x₁ → θ₂ < θ₁ → θ₁ < θ₂ + π → ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ ω →
        (t : ℝ≥0∞) < ξ ω → α ω s = β ω t →
        ∃ s₀ t₀ : ℝ≥0, InteractingSLE.IsFirstContact (α ω) (ζ ω) (β ω) (ξ ω) s₀ t₀ ∧
          InteractingSLE.CrossesFromRightAt (α ω) (ζ ω) s₀ (β ω) (ξ ω) t₀ := by
    intro x₁ θ₁ x₂ θ₂ α β ζ ξ hα hβ
    by_cases hc : x₂ < x₁ ∧ θ₂ < θ₁ ∧ θ₁ < θ₂ + π
    · filter_upwards [(InteractingSLE.IsFlowLine.crosses_of_lt_of_contact hk.1 hk.2 b.value
        b.changes hb hc.1 hc.2.1 hc.2.2 hh hα hβ).1] with ω hω _ _ _ s t hs ht he
      obtain ⟨s₀, t₀, h1, h2, -⟩ := hω s t hs ht he
      exact ⟨s₀, t₀, h1, h2⟩
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  -- one angle
  have hmer : ∀ᵐ ω ∂P, θ = φ → ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → (t : ℝ≥0∞) ≤ ζ₂ ω →
      η₁ ω s = η₂ ω t →
      InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t := by
    by_cases hθ : θ = φ
    swap
    · exact Eventually.of_forall fun ω h => absurd h hθ
    subst hθ
    rcases le_total y x with hxy | hxy
    · filter_upwards [InteractingSLE.IsFlowLine.merges_of_contact hk.1 hk.2 b.value b.changes hb
        hxy hh hF₁ hF₂] with ω hω _ using hω
    · filter_upwards [InteractingSLE.IsFlowLine.merges_of_contact hk.1 hk.2 b.value b.changes hb
        hxy hh hF₂ hF₁] with ω hω _ s t hs ht he
      exact IGBlueprint.Lib.N5_2.agree_symm (hω t s ht hs he.symm)
  filter_upwards [hX₁, hY₂, hreg x θ η₁ ζ₁ hF₁, hreg y φ η₂ ζ₂ hF₂,
    hord x θ y φ η₁ η₂ ζ₁ ζ₂ hF₁ hF₂, hord y φ x θ η₂ η₁ ζ₂ ζ₁ hF₂ hF₁,
    hcro x θ y φ η₁ η₂ ζ₁ ζ₂ hF₁ hF₂, hcro y φ x θ η₂ η₁ ζ₂ ζ₁ hF₂ hF₁, hmer]
    with ω eX eY ⟨r₁, i₁, z₁⟩ ⟨r₂, i₂, z₂⟩ o₁ o₂ k₁ k₂ mer
  intro A B
  have hA : (∀ x y : ℝ, A.pos x = A.pos y) ∨ Nonempty (Clocked A (η₁ ω) (ζ₁ ω)) := by
    simp only [A, eX]; exact clocked_or_const k θ r₁
  have hB : (∀ x y : ℝ, B.pos x = B.pos y) ∨ Nonempty (Clocked B (η₂ ω) (ζ₂ ω)) := by
    simp only [B, eY]; exact clocked_or_const k φ r₂
  have hAI : A.I = Ioo 0 1 := rfl
  have hBI : B.I = Ioo 0 1 := rfl
  clear_value A B
  -- a constant passage has no local arc
  have harc : ∀ (D : Passage), (∀ x y : ℝ, D.pos x = D.pos y) → ∀ s, ¬ D.localArc s := by
    rintro D hD s ⟨d, hd, -, -, hinj, -⟩
    have := hinj (show s - d ∈ Icc (s - d) (s + d) from ⟨le_rfl, by linarith⟩)
      (show s + d ∈ Icc (s - d) (s + d) from ⟨by linarith, le_rfl⟩) (hD _ _)
    linarith
  rcases hA with hA | ⟨⟨C₁⟩⟩
  · have e1 : A.crossPairs B = ∅ :=
      eq_empty_of_forall_notMem fun p ⟨_, he⟩ => harc A hA _ he.1.1
    have e2 : B.crossPairs A = ∅ :=
      eq_empty_of_forall_notMem fun p ⟨_, he⟩ => harc A hA _ he.1.2.1
    refine ⟨by simp [e1], by simp [e2], by simp [e1], by simp [e2], fun _ _ => ⟨e1, e2⟩,
      fun _ _ => ⟨e1, e2⟩, fun _ u₀ u₁ v₀ v₁ _ _ _ _ _ hv₁ heq U _ _ V _ _ => Or.inl ?_⟩
    exact ⟨v₁, hv₁, le_rfl, (piece_of_const hA u₀ U u₁).trans heq⟩
  rcases hB with hB | ⟨⟨C₂⟩⟩
  · have e1 : A.crossPairs B = ∅ :=
      eq_empty_of_forall_notMem fun p ⟨_, he⟩ => harc B hB _ he.1.2.1
    have e2 : B.crossPairs A = ∅ :=
      eq_empty_of_forall_notMem fun p ⟨_, he⟩ => harc B hB _ he.1.1
    refine ⟨by simp [e1], by simp [e2], by simp [e1], by simp [e2], fun _ _ => ⟨e1, e2⟩,
      fun _ _ => ⟨e1, e2⟩, fun _ u₀ u₁ v₀ v₁ _ _ _ hu₁ _ _ heq U _ _ V _ _ => Or.inr ?_⟩
    exact ⟨u₁, hu₁, le_rfl, heq.trans (piece_of_const hB v₀ v₁ V)⟩
  -- the four bounds follow from the absence of crossings
  have of_empty : A.crossPairs B = ∅ ∧ B.crossPairs A = ∅ →
      (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
      (∀ p ∈ A.crossPairs B, ∀ s t, A.pairedAt B s t → p.1 ≤ s ∧ p.2 ≤ t) ∧
      (∀ p ∈ B.crossPairs A, ∀ t s, B.pairedAt A t s → p.1 ≤ t ∧ p.2 ≤ s) := by
    rintro ⟨e1, e2⟩
    simp [e1, e2]
  have first : y ≤ x → θ < φ → A.crossPairs B = ∅ ∧ B.crossPairs A = ∅ := fun hxy hθ =>
    ordered_case C₁ C₂ r₁ r₂ i₁ i₂ z₁ z₂ hxy (o₁ hxy hθ)
  have second : x ≤ y → φ < θ → A.crossPairs B = ∅ ∧ B.crossPairs A = ∅ := fun hxy hθ =>
    (ordered_case C₂ C₁ r₂ r₁ i₂ i₁ z₂ z₁ hxy (o₂ hxy hθ)).symm
  have same : θ = φ → A.crossPairs B = ∅ ∧ B.crossPairs A = ∅ := by
    intro hθ
    have flows : ∀ s t, A.pairedAt B s t → ∃ a c : ℝ≥0, C₁.σ a = s ∧ C₂.σ c = t ∧
        InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) a (η₂ ω) (ζ₂ ω) c := by
      rintro s t ⟨hsA, htB, hpos⟩
      obtain ⟨a, ha⟩ := C₁.surj s (C₁.of_localArc hsA).1.1.le (C₁.of_localArc hsA).1.2
      obtain ⟨c, hc⟩ := C₂.surj t (C₂.of_localArc htB).1.1.le (C₂.of_localArc htB).1.2
      have haζ := (C₁.of_localArc hsA).2 a ha
      have hcζ := (C₂.of_localArc htB).2 c hc
      refine ⟨a, c, ha, hc, mer hθ a c haζ.le hcζ.le ?_⟩
      rwa [← ha, ← hc, C₁.pos, C₂.pos, clip_of_le haζ.le, clip_of_le hcζ.le] at hpos
    constructor <;> refine eq_empty_of_forall_notMem fun p hp => ?_
    · obtain ⟨e, he⟩ := hp
      obtain ⟨a, c, ha, hc, hag⟩ := flows _ _ he.1
      exact not_crossesAt_of_agree C₁ C₂ i₂ hag e (by rw [ha, hc]; exact he)
    · obtain ⟨e, he⟩ := hp
      obtain ⟨a, c, ha, hc, hag⟩ := flows _ _ ⟨he.1.2.1, he.1.1, he.1.2.2.symm⟩
      exact not_crossesAt_of_agree C₂ C₁ i₁ (IGBlueprint.Lib.N5_2.agree_symm hag) e
        (by rw [ha, hc]; exact he)
  have bounds : (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
      (∀ p ∈ A.crossPairs B, ∀ s t, A.pairedAt B s t → p.1 ≤ s ∧ p.2 ≤ t) ∧
      (∀ p ∈ B.crossPairs A, ∀ t s, B.pairedAt A t s → p.1 ≤ t ∧ p.2 ≤ s) := by
    rcases lt_trichotomy θ φ with hθ | hθ | hθ
    · rcases le_or_gt y x with hxy | hxy
      · exact of_empty (first hxy hθ)
      · obtain ⟨h1, h2, h3, h4⟩ :=
          crossing_case C₂ C₁ r₂ r₁ i₂ i₁ (k₂ hxy hθ (hgap.2 hxy))
        exact ⟨h2, h1, h4, h3⟩
    · exact of_empty (same hθ)
    · rcases le_or_gt x y with hxy | hxy
      · exact of_empty (second hxy hθ)
      · exact crossing_case C₁ C₂ r₁ r₂ i₁ i₂ (k₁ hxy hθ (hgap.1 hxy))
  refine ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2, fun hxy hθ => ?_, fun hxy hθ => ?_,
    fun hθ u₀ u₁ v₀ v₁ hu hv hu₀ hu₁ hv₀ hv₁ heq U hU huU V hV hvV => ?_⟩
  · rcases hθ.lt_or_eq with hθ | hθ
    · exact first hxy hθ
    · exact same hθ
  · rcases hθ.lt_or_eq with hθ | hθ
    · exact second hxy hθ
    · exact same hθ.symm
  · exact merge_case C₁ C₂ r₁ r₂ i₁ i₂ (mer hθ) hu hv hu₀ hv₀ hu₁ hv₁ heq hU huU hV hvV

end IGBlueprint.PrintedIV
