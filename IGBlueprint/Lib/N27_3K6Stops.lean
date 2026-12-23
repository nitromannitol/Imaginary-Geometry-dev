import IGBlueprint.Lib.N27_3K6Side

/-!
# K6, part B.6: rational stops before a contact

Let `β e = α u` be an interior contact which `β` reaches without meeting `α[0, T]` before, `u < T`. Then there are
rational stops `a > u` of `α` and `r < e` of `β` such that the two prefixes are a disjoint pair and `β` stays in
their joint unbounded domain up to the contact.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Restart Sec7

/-- Times close to an interior time of a good path. -/
theorem good_near {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} (hp : IsPathGood η ζ x) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < ζ) {V : Set ℂ} (hV : V ∈ 𝓝 (η s)) :
    ∃ s₁ s₂ : ℝ≥0, s₁ < s ∧ s < s₂ ∧ ∀ t ∈ Ioo s₁ s₂, (t : ℝ≥0∞) < ζ ∧ η t ∈ V := by
  have hN : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} ∈ 𝓝 s :=
    (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hs
  have hc : ContinuousAt η s :=
    hp.continuousOn.continuousAt (mem_of_superset hN fun t ht => show (t : ℝ≥0∞) ≤ ζ from le_of_lt ht)
  obtain ⟨s₁, s₂, h, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs0⟩ ⟨s + 1, lt_add_one s⟩).1
    (inter_mem hN (hc hV))
  exact ⟨s₁, s₂, h.1, h.2, fun t ht => hsub ht⟩

/-- **Rational stops before a contact.** -/
theorem exists_stops {α β : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {x₁ x₂ : ℝ} (hp₁ : IsPathGood α ζ₁ x₁)
    (hp₂ : IsPathGood β ζ₂ x₂) {u e T : ℝ≥0} (hu : (u : ℝ≥0∞) < ζ₁) (he : (e : ℝ≥0∞) < ζ₂) (hH : 0 < (α u).im)
    (heq : β e = α u) (hT : u < T) (hfree : ∀ s < e, ∀ t ≤ T, β s ≠ α t) :
    ∃ q₁ q₂ : ℚ, u < (q₁ : ℝ).toNNReal ∧ (q₂ : ℝ).toNNReal < e ∧
      Lemma76Exit.IsDisjointPair α ζ₁ (q₁ : ℝ).toNNReal β ζ₂ (q₂ : ℝ).toNNReal ∧
      ∀ t ∈ Ioo (q₂ : ℝ).toNNReal e, β t ∈ QuantumZipper.H \
        fillH (α '' Icc 0 (q₁ : ℝ).toNNReal ∪ β '' Icc 0 (q₂ : ℝ).toNNReal) := by
  have hHo : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hu0 : 0 < u := pos_of_ne_zero fun h => by
    rw [h] at hH; exact absurd hp₁.seed (ne_of_gt hH)
  have hH' : 0 < (β e).im := heq ▸ hH
  have he0 : 0 < e := pos_of_ne_zero fun h => by
    rw [h] at hH'; exact absurd hp₂.seed (ne_of_gt hH')
  obtain ⟨u₁, u₂, hu₁, hu₂, hα⟩ := good_near hp₁ hu0 hu (hHo.mem_nhds hH)
  obtain ⟨u', hu'₁, hu'⟩ := exists_between hu₁
  have hu'ζ : (u' : ℝ≥0∞) ≤ ζ₁ := (ENNReal.coe_le_coe.2 hu'.le).trans hu.le
  have hV₁ : IsOpen (QuantumZipper.H \ fillH (α '' Icc 0 u')) :=
    InteractingSLE.isOpen_H_diff_fillH (IsPathGood.isCompact_image hp₁ hu'ζ).isBounded
  have hm₁ : β e ∈ QuantumZipper.H \ fillH (α '' Icc 0 u') :=
    heq ▸ IsPathGood.mem_H_diff_fillH_of_lt hp₁ hu' hu.le hH
  obtain ⟨e₁, e₂, he₁, he₂, hβ⟩ := good_near hp₂ he0 he (hV₁.mem_nhds hm₁)
  obtain ⟨q₂, hq₂, hq₂e⟩ := exists_rat_toNNReal_btwn he₁
  set r := (q₂ : ℝ).toNNReal
  have hrζ : (r : ℝ≥0∞) < ζ₂ := (ENNReal.coe_lt_coe.2 hq₂e).trans he
  have hV₂ : IsOpen (QuantumZipper.H \ fillH (β '' Icc 0 r)) :=
    InteractingSLE.isOpen_H_diff_fillH (IsPathGood.isCompact_image hp₂ hrζ.le).isBounded
  have hm₂ : α u ∈ QuantumZipper.H \ fillH (β '' Icc 0 r) :=
    heq ▸ IsPathGood.mem_H_diff_fillH_of_lt hp₂ hq₂e he.le hH'
  obtain ⟨v₁, v₂, hv₁, hv₂, hα'⟩ := good_near hp₁ hu0 hu (hV₂.mem_nhds hm₂)
  obtain ⟨q₁, hq₁u, hq₁⟩ := exists_rat_toNNReal_btwn (lt_min hT (lt_min hu₂ hv₂))
  set a := (q₁ : ℝ).toNNReal
  have haT : a < T := hq₁.trans_le (min_le_left _ _)
  have hau₂ : a < u₂ := hq₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hav₂ : a < v₂ := hq₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have haζ : (a : ℝ≥0∞) < ζ₁ := (hα a ⟨hu₁.trans hq₁u, hau₂⟩).1
  have hKα := IsPathGood.isCompact_image hp₁ haζ.le
  have hKβ := IsPathGood.isCompact_image hp₂ hrζ.le
  have hdisj : Disjoint (α '' Icc 0 a) (β '' Icc 0 r) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    exact hfree s (hs.2.trans_lt hq₂e) t (ht.2.trans haT.le) hst
  have hjoin : ∀ z ∈ QuantumZipper.H \ fillH (α '' Icc 0 a), z ∈ QuantumZipper.H \ fillH (β '' Icc 0 r) →
      z ∈ QuantumZipper.H \ fillH (α '' Icc 0 a ∪ β '' Icc 0 r) := fun z h1 h2 =>
    H_diff_fillH_inter_subset_of_real hKα hKβ (fun y hy => (Set.disjoint_left.1 hdisj hy.1 hy.2).elim) h1 h2
  have hslit : α '' Icc u' a ⊆ QuantumZipper.H := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hα t ⟨hu'₁.trans_le ht.1, ht.2.trans_lt hau₂⟩).2
  have hpath : ∀ t ∈ Ioo r e, β t ∈ QuantumZipper.H \ fillH (α '' Icc 0 a ∪ β '' Icc 0 r) := by
    intro t ht
    have h1 := (hβ t ⟨hq₂.trans ht.1, ht.2.trans he₂⟩).2
    refine hjoin _ (IsPathGood.mem_H_diff_fillH_of_slit hp₁ (hu'.trans hq₁u) haζ.le hslit h1 ?_)
      (IsPathGood.mem_H_diff_fillH_of_lt hp₂ ht.1 ((ENNReal.coe_le_coe.2 ht.2.le).trans he.le) h1.1)
    rintro ⟨t', ht', h⟩
    exact hfree t ht.2 t' (ht'.2.trans haT.le) h.symm
  have hact : activeDomain α a β r = QuantumZipper.H \ fillH (α '' Icc 0 a ∪ β '' Icc 0 r) :=
    Lemma76Exit.unboundedPart_eq (hKα.union hKβ).isClosed
  refine ⟨q₁, q₂, hq₁u, hq₂e, ⟨haζ, hrζ, (hβ r ⟨hq₂, hq₂e.trans he₂⟩).2.1, hdisj, ?_, ?_⟩, hpath⟩
  · rw [hact]
    have hcw : ContinuousWithinAt β (Ioo r e) r :=
      (hp₂.continuousOn r hrζ.le).mono fun t ht => (ENNReal.coe_le_coe.2 ht.2.le).trans he.le
    have h1 : r ∈ closure (Ioo r e) := by rw [closure_Ioo hq₂e.ne]; exact ⟨le_rfl, hq₂e.le⟩
    refine closure_mono ?_ (hcw.mem_closure_image h1)
    rintro _ ⟨t, ht, rfl⟩
    exact hpath t ht
  · rw [hact]
    have h1 := (hα' a ⟨hv₁.trans hq₁u, hav₂⟩).2
    have h2 := Lemma76Exit.tip_mem_closure hp₁ haζ
    refine closure_mono ?_ (hV₂.closure_inter ⟨h2, h1⟩)
    rintro z ⟨h3, h4⟩
    exact hjoin z h3 h4

end IGBlueprint.Lib.N27_3K6
