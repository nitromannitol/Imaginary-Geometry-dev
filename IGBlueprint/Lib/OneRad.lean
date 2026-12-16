import IGBlueprint.Lib.GapSol
import IGBlueprint.RadialMarkov

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Interval

/-! # One force: radial paths from gap paths

A gap path `G` with values in `[0, 2π]`, no collision time, and
`G t = x - √q b t - qμ t + a cotInt G t` (`a = (ρ+2)/2`) gives the radial path
`build w x G` (`W = V - G`, `V = w + x + cotInt G`, infinite lifetime), which solves the radial
equation for the one-force word (`solves_build`). Conversely every solution for the one-force word
has infinite lifetime and is `build` of its own gap (`eq_build_of_solves`), and its gap solves the
gap equation (`goodGap_of_solves`). -/

namespace IGBlueprint.Lib.OneRad

open IGBlueprint

/-- The deterministic gap conditions. -/
def GoodGap (q ρ μ x : ℝ) (b G : Angle) : Prop :=
  Continuous G ∧ (∀ t, G t ∈ Icc 0 (2 * π)) ∧ (∀ t, noCollisionTime G t) ∧
    ∀ t : ℝ≥0, G t = x - Real.sqrt q * b t - q * μ * t + (ρ + 2) / 2 * cotInt G t

/-- The radial path of a gap path. -/
def build (w x : ℝ) (G : Angle) : Radial :=
  ⟨fun t => w + x + cotInt G t - G t,
    fun i => if i = 0 then fun t => w + x + cotInt G t else fun _ => 0, ⊤⟩

theorem cotInt_zero (G : Angle) : cotInt G 0 = 0 := by simp [cotInt]

theorem continuous_cotInt {G : Angle} (hG : Continuous G) (h : ∀ t, noCollisionTime G t) :
    Continuous (cotInt G) := by
  have hii : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 t :=
    fun t => GapContraction.intervalIntegrable_cot hG (h t)
  have hall : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume a b := by
    intro a b
    have h1 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 c := by
      intro c
      rcases le_total 0 c with hc | hc
      · simpa [Real.coe_toNNReal _ hc] using hii c.toNNReal
      · -- on `[c, 0]` the integrand is constant
        have : EqOn (fun u : ℝ => Real.cot (G u.toNNReal / 2)) (fun _ => Real.cot (G 0 / 2))
            (Ι 0 c) := by
          intro u hu
          rw [uIoc_of_ge hc] at hu
          simp [Real.toNNReal_of_nonpos hu.2]
        exact (intervalIntegrable_const).congr this.symm
    exact (h1 a).symm.trans (h1 b)
  have hc := intervalIntegral.continuous_primitive hall 0
  exact hc.comp NNReal.continuous_coe

theorem goodGap_zero {q ρ μ x : ℝ} {b G : Angle} (h : GoodGap q ρ μ x b G) (hb0 : b 0 = 0) :
    G 0 = x := by
  have := h.2.2.2 0
  rw [cotInt_zero, hb0] at this
  simpa using this

theorem gapEq_of_goodGap {q ρ μ x : ℝ} {b G : Angle} (h : GoodGap q ρ μ x b G)
    (hb0 : b 0 = 0) : GapEq q ρ μ (fun t => -b t) G := by
  have h0 := goodGap_zero h hb0
  refine ⟨h.1, h.2.1 0, fun t => ⟨h.2.1 t, h.2.2.1 t, ?_⟩⟩
  rw [h0, h.2.2.2 t]; ring

/-! ### Unfolding the one-force word -/

section Word

variable (w v ρ : ℝ)

theorem one_length : (CircleWord.one w v ρ).data.length = 1 := rfl

theorem one_idx_val (i : (CircleWord.one w v ρ).Idx) : i.val = 0 := by
  have := i.2
  simp only [one_length] at this
  omega

theorem one_v (i : (CircleWord.one w v ρ).Idx) : (CircleWord.one w v ρ).v i = v := by
  have := one_idx_val w v ρ i
  obtain ⟨i, hi⟩ := i
  subst this; rfl

theorem one_ρ (i : (CircleWord.one w v ρ).Idx) : (CircleWord.one w v ρ).ρ i = ρ := by
  have := one_idx_val w v ρ i
  obtain ⟨i, hi⟩ := i
  subst this; rfl

theorem one_turns (i : (CircleWord.one w v ρ).Idx) : (CircleWord.one w v ρ).turns i = 0 := by
  have := one_idx_val w v ρ i
  obtain ⟨i, hi⟩ := i
  subst this; rfl

theorem one_offset (i : (CircleWord.one w v ρ).Idx) : (CircleWord.one w v ρ).offset i = 0 := by
  simp [CircleWord.offset, one_turns]

theorem radial_gap_one (r : Radial) (i : (CircleWord.one w v ρ).Idx) :
    r.gap (CircleWord.one w v ρ) i = fun t => r.V 0 t - r.W t := by
  funext t
  simp [Radial.gap, one_offset, one_idx_val w v ρ i]

theorem atCut_length (r : Radial) (t : ℝ≥0) :
    (r.atCut (CircleWord.one w v ρ) t).data.length = 1 := by
  simp only [Radial.atCut, List.length_ofFn]; rfl

theorem atCut_idx_val (r : Radial) (t : ℝ≥0) (i : (r.atCut (CircleWord.one w v ρ) t).Idx) :
    i.val = 0 := by
  have h1 : i.val < 1 := lt_of_lt_of_eq i.2 (atCut_length w v ρ r t)
  omega

theorem atCut_gap (r : Radial) (t : ℝ≥0) (i : (r.atCut (CircleWord.one w v ρ) t).Idx) :
    (r.atCut (CircleWord.one w v ρ) t).gap i = r.V 0 t - r.W t := by
  have hi := atCut_idx_val w v ρ r t i
  obtain ⟨i, hi'⟩ := i
  simp only at hi
  subst hi
  simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, Radial.atCut,
    CircleWord.one]

theorem atCut_ρ (r : Radial) (t : ℝ≥0) (i : (r.atCut (CircleWord.one w v ρ) t).Idx) :
    (r.atCut (CircleWord.one w v ρ) t).ρ i = ρ := by
  have hi := atCut_idx_val w v ρ r t i
  obtain ⟨i, hi'⟩ := i
  simp only at hi
  subst hi
  simp [CircleWord.ρ, Radial.atCut, CircleWord.one]

theorem atCut_ordered (r : Radial) (t : ℝ≥0) (h : r.V 0 t - r.W t ∈ Icc 0 (2 * π)) :
    (r.atCut (CircleWord.one w v ρ) t).ordered := by
  refine ⟨fun i j _ => ?_, fun i => by rw [atCut_gap]; exact h⟩
  rw [atCut_gap, atCut_gap]

theorem atCut_not_killed (hρ : -2 < ρ) (r : Radial) (t : ℝ≥0) :
    ¬ (r.atCut (CircleWord.one w v ρ) t).killed := by
  have hsum : ∀ y, (r.atCut (CircleWord.one w v ρ) t).atGap y = if r.V 0 t - r.W t = y then ρ else 0 := by
    intro y
    unfold CircleWord.atGap
    have : ∀ i : (r.atCut (CircleWord.one w v ρ) t).Idx,
        (if (r.atCut (CircleWord.one w v ρ) t).gap i = y then
          (r.atCut (CircleWord.one w v ρ) t).ρ i else 0) =
        if r.V 0 t - r.W t = y then ρ else 0 := fun i => by rw [atCut_gap, atCut_ρ]
    rw [Finset.sum_congr rfl fun i _ => this i]
    have hc : Fintype.card (r.atCut (CircleWord.one w v ρ) t).Idx = 1 := by
      simp only [CircleWord.Idx, Fintype.card_fin, atCut_length]
    rw [Finset.sum_const, Finset.card_univ, hc, one_smul]
  unfold CircleWord.killed
  rw [hsum, hsum]
  push_neg
  constructor <;> split_ifs <;> linarith

end Word

/-! ### Building solutions -/

theorem build_gap (w x : ℝ) (G : Angle) : (fun t => (build w x G).V 0 t - (build w x G).W t) = G := by
  funext t; simp [build]

/-- **`build` solves the one-force radial equation.** -/
theorem solves_build {q ρ μ w x : ℝ} {b G : Angle} (hρ : -2 < ρ) (h : GoodGap q ρ μ x b G) :
    (build w x G).solves q μ (CircleWord.one w (w + x) ρ) b := by
  have hcI := continuous_cotInt h.1 h.2.2.1
  have hgap : ∀ i, (build w x G).gap (CircleWord.one w (w + x) ρ) i = G := fun i => by
    rw [radial_gap_one, build_gap]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun t _ => ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · exact (continuous_const.add hcI).sub h.1
  · intro i
    simp only [build]
    split_ifs
    · exact continuous_const.add hcI
    · exact continuous_const
  · intro i hi
    have : i ≠ 0 := by rw [one_length] at hi; omega
    simp [build, this]
  · intro t ht
    exact absurd ht (by simp [build])
  · apply atCut_ordered
    have := congrFun (build_gap w x G) t
    rw [this]; exact h.2.1 t
  · simp only [build]
    constructor
    · intro hk; exact absurd hk (atCut_not_killed _ _ _ hρ _ _)
    · intro ht; simp at ht
  · rw [hgap]; exact h.2.2.1 t
  · rw [hgap, one_v, one_idx_val _ _ _ i]; simp [build]
  · have hs : (∑ i : (CircleWord.one w (w + x) ρ).Idx,
        (CircleWord.one w (w + x) ρ).ρ i * cotInt ((build w x G).gap (CircleWord.one w (w + x) ρ) i) t)
        = ρ * cotInt G t := by
      have : ∀ i : (CircleWord.one w (w + x) ρ).Idx,
          (CircleWord.one w (w + x) ρ).ρ i * cotInt ((build w x G).gap
            (CircleWord.one w (w + x) ρ) i) t = ρ * cotInt G t := fun i => by
        rw [one_ρ, hgap]
      rw [Finset.sum_congr rfl fun i _ => this i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_length, one_smul]
    rw [hs]
    have hw : (CircleWord.one w (w + x) ρ).w = w := rfl
    rw [hw]
    simp only [build]
    have := h.2.2.2 t
    linarith

/-! ### Every solution is built from its gap -/

theorem life_eq_top_of_solves {q ρ μ w v : ℝ} {b : Angle} (hρ : -2 < ρ) {r : Radial}
    (h : r.solves q μ (CircleWord.one w v ρ) b) : r.life = ⊤ := by
  by_contra hne
  have hle : ((r.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ r.life := ENNReal.coe_toNNReal_le_self
  have heq : ((r.life.toNNReal : ℝ≥0) : ℝ≥0∞) = r.life := ENNReal.coe_toNNReal hne
  have := ((h.2 _ hle).2.1).2 heq
  exact atCut_not_killed _ _ _ hρ _ _ this

theorem goodGap_of_solves {q ρ μ w x : ℝ} {b : Angle} (hρ : -2 < ρ) {r : Radial}
    (h : r.solves q μ (CircleWord.one w (w + x) ρ) b) :
    GoodGap q ρ μ x b (fun t => r.V 0 t - r.W t) := by
  have hlife := life_eq_top_of_solves hρ h
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => by rw [hlife]; exact le_top
  have i0 : (CircleWord.one w (w + x) ρ).Idx := ⟨0, by simp [one_length]⟩
  have hgap := radial_gap_one w (w + x) ρ r i0
  refine ⟨((h.1.2.1 0).sub h.1.1), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have := ((h.2 t (hall t)).1).2 ⟨0, by simp [atCut_length]⟩
    rwa [atCut_gap] at this
  · have := ((h.2 t (hall t)).2.2.1 i0).1
    rwa [hgap] at this
  · obtain ⟨-, -, hV, hW⟩ := h.2 t (hall t)
    have hV0 := (hV i0).2
    rw [hgap, one_v, one_idx_val _ _ _ i0] at hV0
    have hs : (∑ i : (CircleWord.one w (w + x) ρ).Idx,
        (CircleWord.one w (w + x) ρ).ρ i * cotInt (r.gap (CircleWord.one w (w + x) ρ) i) t)
        = ρ * cotInt (fun t => r.V 0 t - r.W t) t := by
      have : ∀ i : (CircleWord.one w (w + x) ρ).Idx,
          (CircleWord.one w (w + x) ρ).ρ i * cotInt (r.gap (CircleWord.one w (w + x) ρ) i) t
            = ρ * cotInt (fun t => r.V 0 t - r.W t) t := fun i => by
        rw [one_ρ, radial_gap_one]
      rw [Finset.sum_congr rfl fun i _ => this i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_length, one_smul]
    rw [hs] at hW
    have hw : (CircleWord.one w (w + x) ρ).w = w := rfl
    rw [hw] at hW
    simp only
    rw [hV0, hW]; ring

theorem eq_build_of_solves {q ρ μ w x : ℝ} {b : Angle} (hρ : -2 < ρ) {r : Radial}
    (h : r.solves q μ (CircleWord.one w (w + x) ρ) b) :
    r = build w x (fun t => r.V 0 t - r.W t) := by
  have hlife := life_eq_top_of_solves hρ h
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => by rw [hlife]; exact le_top
  have i0 : (CircleWord.one w (w + x) ρ).Idx := ⟨0, by simp [one_length]⟩
  have hV0 : ∀ t, r.V 0 t = w + x + cotInt (fun t => r.V 0 t - r.W t) t := fun t => by
    have := ((h.2 t (hall t)).2.2.1 i0).2
    rw [radial_gap_one, one_v, one_idx_val _ _ _ i0] at this
    exact this
  obtain ⟨W, V, life⟩ := r
  simp only [build, Radial.mk.injEq]
  simp only at hV0 hlife
  refine ⟨funext fun t => ?_, funext fun i => ?_, hlife⟩
  · rw [← hV0]; ring
  · by_cases hi : i = 0
    · subst hi; simp only [if_true]; exact funext hV0
    · simp only [hi, if_false]
      exact h.1.2.2.1 i (by rw [one_length]; omega)

end IGBlueprint.Lib.OneRad
