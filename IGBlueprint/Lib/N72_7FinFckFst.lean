import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Node 72.7, the foot, `TestStep`: the first time of a condition

`first_time`: `G ω` is an initial segment of the times, and on it the condition `Φ ω` says that a continuous clock has reached a level. Then the first time of
`G ω ∧ Φ ω` is attained, and it is a measurable function of `ω`: it is the infimum of the rational times of this kind, or the last time of `G ω`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Fck

/-- On the times of `G` the condition `Φ` says that a continuous clock has reached a level. -/
def Clocked (G Φ : ℝ≥0 → Prop) : Prop := ∀ t, G t → ∃ (c : ℝ≥0∞) (σ : ℝ≥0 → ℝ≥0), Continuous σ ∧ Monotone σ ∧ ∀ s ≤ t, G s ∧ (Φ s ↔ c ≤ (σ s : ℝ≥0∞))

theorem countable_nnrat : Countable ℚ≥0 := Function.Injective.countable (f := fun q : ℚ≥0 => (q : ℚ)) NNRat.coe_injective

theorem exists_rat {s t : ℝ≥0} (h : s < t) : ∃ q : ℚ≥0, s < (q : ℝ≥0) ∧ (q : ℝ≥0) < t := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hp0 : (0 : ℚ) ≤ p := by exact_mod_cast (NNReal.coe_nonneg s).trans hp1.le
  let q : ℚ≥0 := ⟨p, hp0⟩
  have e1 : ((q : ℝ≥0) : ℝ) = p := rfl
  exact ⟨q, NNReal.coe_lt_coe.1 (by rw [e1]; exact hp1), NNReal.coe_lt_coe.1 (by rw [e1]; exact hp2)⟩

/-- The infimum of the rational times. -/
def lowQ (E : ℝ≥0 → Prop) : ℝ≥0∞ := ⨅ q : ℚ≥0, if E q then ((q : ℝ≥0) : ℝ≥0∞) else ⊤

/-- The supremum of the rational times. -/
def topQ (G : ℝ≥0 → Prop) : ℝ≥0∞ := ⨆ q : ℚ≥0, if G q then ((q : ℝ≥0) : ℝ≥0∞) else 0

/-- The first time of `G` and `Φ`. -/
def frst (G Φ : ℝ≥0 → Prop) : ℝ≥0∞ :=
  if ∃ q : ℚ≥0, G q ∧ Φ q then lowQ fun s => G s ∧ Φ s
  else if topQ G ≠ ⊤ ∧ G (topQ G).toNNReal ∧ Φ (topQ G).toNNReal then topQ G else ⊤

theorem lowQ_lt {E : ℝ≥0 → Prop} {t : ℝ≥0∞} : lowQ E < t ↔ ∃ q : ℚ≥0, E q ∧ ((q : ℝ≥0) : ℝ≥0∞) < t := by
  unfold lowQ
  rw [iInf_lt_iff]
  refine exists_congr fun q => ?_
  by_cases h : E q
  · simp [h]
  · simp [h]

theorem frst_le {G Φ : ℝ≥0 → Prop} (h : Clocked G Φ) (t : ℝ≥0) : frst G Φ ≤ (t : ℝ≥0∞) ↔ ∃ s ≤ t, G s ∧ Φ s := by
  unfold frst
  by_cases hq : ∃ q : ℚ≥0, G q ∧ Φ q
  · rw [ite_eq_left hq]
    constructor
    · intro h1
      rcases h1.lt_or_eq with h2 | h2
      · obtain ⟨q, h3, h4⟩ := lowQ_lt.1 h2
        exact ⟨q, (ENNReal.coe_lt_coe.1 h4).le, h3⟩
      · -- the infimum is attained
        by_cases ht : ∃ q : ℚ≥0, (G q ∧ Φ q) ∧ (q : ℝ≥0) ≤ t
        · obtain ⟨q, h3, h4⟩ := ht
          exact ⟨q, h4, h3⟩
        push Not at ht
        obtain ⟨q₀, h3⟩ := hq
        have h4 := ht q₀ h3
        obtain ⟨c, σ, hc, hm, hs⟩ := h _ h3.1
        refine ⟨t, le_rfl, (hs t h4.le).1, (hs t h4.le).2.2 ?_⟩
        have hlim : Tendsto (fun s => ((σ s : ℝ≥0) : ℝ≥0∞)) (𝓝 t) (𝓝 (σ t : ℝ≥0∞)) := (ENNReal.continuous_coe.comp hc).tendsto t
        by_contra h5
        rw [not_le] at h5
        have h6 : ∀ᶠ s in 𝓝[>] t, ((σ s : ℝ≥0) : ℝ≥0∞) < c := nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds h5))
        obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h4).1 h6
        have h7 : lowQ (fun s => G s ∧ Φ s) < ((min u q₀ : ℝ≥0) : ℝ≥0∞) := by rw [h2]; exact ENNReal.coe_lt_coe.2 (lt_min hu h4)
        obtain ⟨q, h8, h9⟩ := lowQ_lt.1 h7
        have h10 := ENNReal.coe_lt_coe.1 h9
        have h11 : ((σ q : ℝ≥0) : ℝ≥0∞) < c := hu' ⟨ht q h8, h10.trans_le (min_le_left _ _)⟩
        exact absurd ((hs q (h10.trans_le (min_le_right _ _)).le).2.1 h8.2) (not_le.2 h11)
    · rintro ⟨s, hst, h1, h2⟩
      refine le_trans ?_ (ENNReal.coe_le_coe.2 hst)
      by_contra h3
      rw [not_le] at h3
      obtain ⟨q₀, h4⟩ := hq
      have h5 : s < q₀ := by
        by_contra h6
        rw [not_lt] at h6
        exact absurd ((iInf_le _ q₀).trans (by simp only [h4]; simpa using h6)) (not_le.2 h3)
      obtain ⟨x, hx1, hx2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h3
      obtain ⟨q, h6, h7⟩ := exists_rat (lt_min h5 (ENNReal.coe_lt_coe.1 hx1))
      obtain ⟨c, σ, hc, hm, hs⟩ := h _ h4.1
      have h8 := hs q (h7.trans_le (min_le_left _ _)).le
      have h9 : G q ∧ Φ q := ⟨h8.1, h8.2.2 (((hs s h5.le).2.1 h2).trans (ENNReal.coe_le_coe.2 (hm h6.le)))⟩
      have h10 : lowQ (fun s => G s ∧ Φ s) < x := lowQ_lt.2 ⟨q, h9, ENNReal.coe_lt_coe.2 (h7.trans_le (min_le_right _ _))⟩
      exact absurd h10 (not_lt.2 hx2.le)
  · rw [ite_eq_right hq]
    have hG : ∀ {s t : ℝ≥0}, s ≤ t → G t → G s := fun {s t} hst hG => by
      obtain ⟨c, σ, -, -, hs⟩ := h _ hG
      exact (hs s hst).1
    constructor
    · intro h1
      split_ifs at h1 with h2
      · refine ⟨_, ?_, h2.2⟩
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h2.1]; exact h1
      · exact absurd h1 (by simp)
    · rintro ⟨s, hst, h1, h2⟩
      have h3 : ∀ t, G t → t ≤ s := fun t ht => by
        by_contra h4
        rw [not_le] at h4
        obtain ⟨q, h6, h7⟩ := exists_rat h4
        obtain ⟨c, σ, hc, hm, hs⟩ := h _ ht
        have h8 := hs q h7.le
        exact hq ⟨q, h8.1, h8.2.2 (((hs s h4.le).2.1 h2).trans (ENNReal.coe_le_coe.2 (hm h6.le)))⟩
      have e : topQ G = s := by
        refine le_antisymm (iSup_le fun q => ?_) ?_
        · split_ifs with hq'
          · exact ENNReal.coe_le_coe.2 (h3 _ hq')
          · exact bot_le
        · by_contra h4
          rw [not_le] at h4
          obtain ⟨x, hx1, hx2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h4
          obtain ⟨q, h6, h7⟩ := exists_rat (ENNReal.coe_lt_coe.1 hx2)
          have h8 : ((q : ℝ≥0) : ℝ≥0∞) ≤ topQ G := by
            refine le_trans ?_ (le_iSup _ q)
            rw [ite_eq_left (hG h7.le h1)]
          exact absurd (h8.trans_lt hx1) (not_lt.2 (ENNReal.coe_le_coe.2 h6.le))
      rw [e, ENNReal.toNNReal_coe, ite_eq_left ⟨ENNReal.coe_ne_top, h1, h2⟩]
      exact ENNReal.coe_le_coe.2 hst

theorem measurable_frst {Ω : Type*} [MeasurableSpace Ω] {G Φ : Ω → ℝ≥0 → Prop} (hG : MeasurableSet {x : Ω × ℝ≥0 | G x.1 x.2})
    (hΦ : MeasurableSet {x : Ω × ℝ≥0 | Φ x.1 x.2}) : Measurable fun ω => frst (G ω) (Φ ω) := by
  have := countable_nnrat
  have at' : ∀ {H : Ω → ℝ≥0 → Prop}, MeasurableSet {x : Ω × ℝ≥0 | H x.1 x.2} → ∀ {f : Ω → ℝ≥0}, Measurable f → MeasurableSet {ω | H ω (f ω)} :=
    fun {H} h {f} hf => (measurable_id.prodMk hf) h
  have h1 : ∀ q : ℚ≥0, MeasurableSet {ω | G ω q ∧ Φ ω q} := fun q => (at' hG measurable_const).inter (at' hΦ measurable_const)
  have h2 : Measurable fun ω => lowQ fun s => G ω s ∧ Φ ω s :=
    Measurable.iInf fun q => Measurable.ite (h1 q) measurable_const measurable_const
  have h3 : Measurable fun ω => topQ (G ω) :=
    Measurable.iSup fun q => Measurable.ite (at' hG measurable_const) measurable_const measurable_const
  refine Measurable.ite ?_ h2 (Measurable.ite ?_ h3 measurable_const)
  · have e : {ω | ∃ q : ℚ≥0, G ω q ∧ Φ ω q} = ⋃ q : ℚ≥0, {ω | G ω q ∧ Φ ω q} := by ext ω; simp
    rw [e]; exact MeasurableSet.iUnion h1
  · exact (h3 (measurableSet_singleton ⊤)).compl.inter ((at' hG h3.ennreal_toNNReal).inter (at' hΦ h3.ennreal_toNNReal))

end IGBlueprint.Lib.N72_7Fin.Fot.Fck
