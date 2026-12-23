import IGBlueprint.Lib.N47_2FinLawPrdAll
import IGBlueprint.Lib.N42_1FinMRoot
import IGBlueprint.Lib.N47_2FinLawInh
import IGBlueprint.Lib.N47_2FinLawWrd

/-!
# Node 47.2, step `LawStep`: the conditions on the word of a code form a Borel set

`meas_leg`, `meas_fil`: bounds on all cumulatives are read at rational points. `meas_wrd`: `WordOK` is read on rational intervals.
`wrdStep`: **the conditions on the word and on the pin are Borel**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

variable {Ω : Type} [MeasurableSpace Ω] {C : Ω → Cod} {V : Ω → Word} {K : ℝ}

/-- The cumulative is constant to the right of each point. -/
theorem cum_near (w : Word) (s : Side) (r : ℝ) : ∀ᶠ r' in 𝓝[>] r, w.cum s r' = w.cum s r := by
  have h : ∀ᶠ r' in 𝓝[>] r, ∀ i : Fin (w.atSide s).length, |((w.atSide s).get i).1| ≤ r' ↔ |((w.atSide s).get i).1| ≤ r := by
    refine eventually_all.2 fun i => ?_
    by_cases h1 : |((w.atSide s).get i).1| ≤ r
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact iff_of_true (h1.trans (le_of_lt hr')) h1
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h1)] with r' hr'
      exact iff_of_false (not_le.2 hr'.2) h1
  filter_upwards [h] with r' h1
  show (∑ i : Fin (w.atSide s).length, if |((w.atSide s).get i).1| ≤ r' then ((w.atSide s).get i).2 else 0) =
    ∑ i : Fin (w.atSide s).length, if |((w.atSide s).get i).1| ≤ r then ((w.atSide s).get i).2 else 0
  exact Finset.sum_congr rfl fun i _ => by simp only [h1 i]

theorem cum_rat {w : Word} {S : Set ℝ} : (∀ s r, 0 ≤ r → w.cum s r ∈ S) ↔ ∀ s, ∀ q : ℚ, 0 ≤ (q : ℝ) → w.cum s q ∈ S := by
  refine ⟨fun h s q hq => h s q hq, fun h s r hr => ?_⟩
  obtain ⟨b, hb, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (cum_near w s r)
  obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show r < b from hb)
  rw [← show w.cum s q = w.cum s r from h1 ⟨h2, h3⟩]
  exact h s q (hr.trans h2.le)

theorem meas_cum (hV : Measurable V) {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet {ω | ∀ s r, 0 ≤ r → (V ω).cum s r ∈ S} := by
  have h1 : ∀ s : Side, MeasurableSet {ω | ∀ q : ℚ, 0 ≤ (q : ℝ) → (V ω).cum s q ∈ S} := fun s => by
    have e : {ω | ∀ q : ℚ, 0 ≤ (q : ℝ) → (V ω).cum s q ∈ S} = ⋂ q : ℚ, {ω | 0 ≤ (q : ℝ) → (V ω).cum s q ∈ S} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 ≤ (q : ℝ)
    · simp only [hq, true_imp_iff]; exact (N42_1Fin.measurable_cum hV s measurable_const) hS
    · simp only [hq, false_imp_iff]; exact MeasurableSet.univ
  refine ((h1 .left).inter (h1 .right)).congr ?_
  ext ω
  show _ ↔ ∀ s r, 0 ≤ r → (V ω).cum s r ∈ S
  rw [cum_rat]
  exact ⟨fun h s => by cases s; exacts [h.1, h.2], fun h => ⟨h .left, h .right⟩⟩

theorem meas_leg (hV : Measurable V) : MeasurableSet {ω | (V ω).legal} :=
  (N42_1Fin.measurableSet_ordered hV).inter (meas_cum hV (S := Ioi (-2)) measurableSet_Ioi)

theorem meas_fil (hV : Measurable V) (K : ℝ) : MeasurableSet {ω | ∀ s r, 0 ≤ r → (V ω).cum s r ≤ crit K} :=
  meas_cum hV (S := Iic (crit K)) measurableSet_Iic

/-! ### The marks -/

/-- **A condition on all marks.** -/
theorem meas_marks (hV : Measurable V) {A : Set (Ω × ℝ)} (hA : MeasurableSet A) : MeasurableSet {ω | ∀ y ∈ (V ω).breaks, (ω, y) ∈ A} := by
  have e : {ω | ∀ y ∈ (V ω).breaks, (ω, y) ∈ A} = ⋂ j : ℕ, ({ω | N42_1Fin.bq V j ω}ᶜ ∪ {ω | (ω, N42_1Fin.bp V j ω) ∈ A}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h j
      by_cases hj : N42_1Fin.bq V j ω
      · exact Or.inr (h _ ((N42_1Fin.mem_breaks_iff ω _).2 ⟨j, hj, rfl⟩))
      · exact Or.inl hj
    · intro h y hy
      obtain ⟨j, hj, rfl⟩ := (N42_1Fin.mem_breaks_iff ω _).1 hy
      exact (h j).resolve_left (not_not_intro hj)
  rw [e]
  exact MeasurableSet.iInter fun j => (N42_1Fin.measurableSet_bq hV j).compl.union
    ((measurable_id.prodMk (N42_1Fin.measurable_bp hV j)) hA)

/-- The word has no marks on an interval. -/
theorem meas_free (hV : Measurable V) (K : ℝ) (I : Set ℝ) (hI : MeasurableSet I) :
    MeasurableSet {ω | Disjoint I (((V ω).outerSteps K).changes : Set ℝ)} := by
  have h1 := meas_marks hV (A := {q : Ω × ℝ | -q.2⁻¹ ∉ I}) (((measurable_snd.inv.neg) hI).compl)
  refine ((MeasurableSet.const (0 ∉ I)).inter h1).congr ?_
  ext ω
  have h2 : ∀ y, y ∈ (((V ω).outerSteps K).changes : Set ℝ) ↔ y = 0 ∨ ∃ x ∈ (V ω).breaks, -x⁻¹ = y := fun y => by
    show y ∈ insert 0 (((V ω).breaks).image fun x => -x⁻¹) ↔ _
    rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨h3, h4⟩
    refine disjoint_left.2 fun y hy h5 => ?_
    rcases (h2 y).1 h5 with rfl | ⟨x, hx, rfl⟩
    · exact h3 hy
    · exact h4 x hx hy
  · intro h
    exact ⟨fun h0 => disjoint_left.1 h h0 ((h2 0).2 (Or.inl rfl)), fun x hx h0 => disjoint_left.1 h h0 ((h2 _).2 (Or.inr ⟨x, hx, rfl⟩))⟩

/-! ### The map on an interval -/

theorem Cod.f_real (c : Cod) : Continuous fun x : ℝ => c.f x := by
  have hm : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => by
    rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp
  have h1 : Continuous fun x : ℝ => (⟨(x : ℂ), hm x⟩ : Ch) := Complex.continuous_ofReal.subtype_mk _
  exact (c.1.2.continuous.comp h1).congr fun x => (Cod.f_mk c (hm x)).symm

theorem rat_dense {φ : ℝ → ℝ} (hφ : Continuous φ) {p q : ℝ} (hpq : p < q) {S : Set ℝ} (hS : IsClosed S)
    (h : ∀ x : ℚ, (x : ℝ) ∈ Ioo p q → φ x ∈ S) : ∀ x ∈ Icc p q, φ x ∈ S := by
  have h1 : Ioo p q ∩ range ((↑) : ℚ → ℝ) ⊆ φ ⁻¹' S := by
    rintro _ ⟨hx, x, rfl⟩; exact h x hx
  have h2 := closure_minimal h1 (hS.preimage hφ)
  have h3 : Ioo p q ⊆ closure (Ioo p q ∩ range ((↑) : ℚ → ℝ)) := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo
  have h4 := (closure_mono h3).trans (closure_closure.subset.trans h2)
  rwa [closure_Ioo hpq.ne] at h4

/-- `φ` avoids `y` on the interval, in terms of rational points. -/
theorem avoid_iff {φ : ℝ → ℝ} (hφ : Continuous φ) {p q : ℝ} (hpq : p < q) (y : ℝ) :
    (∀ x ∈ Icc p q, φ x ≠ y) ↔ ∃ n : ℕ, ∀ x : ℚ, (x : ℝ) ∈ Ioo p q → 1 / ((n : ℝ) + 1) ≤ |φ x - y| := by
  constructor
  · intro h
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le) (f := fun x => |φ x - y|) (by fun_prop)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 (h x hx)))
    exact ⟨n, fun z hz => hn.le.trans (hmin (Ioo_subset_Icc_self hz))⟩
  · rintro ⟨n, h⟩ x hx e
    have h1 := rat_dense (φ := fun x => |φ x - y|) (by fun_prop) hpq (isClosed_Ici (a := 1 / ((n : ℝ) + 1))) h x hx
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h3 : 1 / ((n : ℝ) + 1) ≤ |φ x - y| := h1
    rw [e, sub_self, abs_zero] at h3
    exact absurd h3 (not_le.2 h2)

/-- **The first alternative of `WordOK`**, for continuous data. -/
theorem first_iff {b d : Steps} (hb : b.valid) (hd : d.valid) {φ : ℝ → ℂ} (hφ : Continuous φ) {p q : ℝ} (hpq : p < q)
    (hf : Disjoint (Icc p q) (d.changes : Set ℝ)) :
    (∀ x ∈ Icc p q, (φ x).im = 0 ∧ (φ x).re ∉ b.changes ∧ d.value x = b.value (φ x).re) ↔
      (∀ x : ℚ, (x : ℝ) ∈ Ioo p q → (φ x).im = 0) ∧
      (∀ y ∈ b.changes, ∃ n : ℕ, ∀ x : ℚ, (x : ℝ) ∈ Ioo p q → 1 / ((n : ℝ) + 1) ≤ |(φ x).re - y|) ∧ d.value p = b.value (φ p).re := by
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hφ
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hφ
  constructor
  · intro h
    exact ⟨fun x hx => (h x (Ioo_subset_Icc_self hx)).1,
      fun y hy => (avoid_iff hre hpq y).1 fun x hx e => (h x hx).2.1 (e ▸ hy), (h p ⟨le_rfl, hpq.le⟩).2.2⟩
  · rintro ⟨h1, h2, h3⟩ x hx
    have h4 : ∀ x ∈ Icc p q, (φ x).re ∉ b.changes := fun x hx hy => (avoid_iff hre hpq _).2 (h2 _ hy) x hx rfl
    refine ⟨rat_dense him hpq isClosed_singleton (S := {0}) h1 x hx, h4 x hx, ?_⟩
    have hp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
    rw [valid_const hd isPreconnected_Icc hf x hx p hp, h3]
    refine valid_const hb (S := (fun x => (φ x).re) '' Icc p q) (isPreconnected_Icc.image _ hre.continuousOn) ?_ _ ⟨p, hp, rfl⟩ _ ⟨x, hx, rfl⟩
    exact disjoint_left.2 fun _ ⟨z, hz, e⟩ h5 => h4 z hz (by rw [show (φ z).re = _ from e]; exact h5)

/-- **The second alternative of `WordOK`**, for continuous data. -/
theorem second_iff {d : Steps} (hd : d.valid) {φ : ℝ → ℂ} (hφ : Continuous φ) {p q a : ℝ} (hpq : p < q)
    (hf : Disjoint (Icc p q) (d.changes : Set ℝ)) :
    ((∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ∃ x ∈ Ioo p' q', 0 < (φ x).im) ∧ ∀ x ∈ Icc p q, d.value x = a) ↔
      (∀ p' q' : ℚ, p ≤ p' → (p' : ℝ) < q' → (q' : ℝ) ≤ q → ∃ x : ℚ, (x : ℝ) ∈ Ioo (p' : ℝ) q' ∧ 0 < (φ x).im) ∧ d.value p = a := by
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hφ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p' q' a1 a2 a3 => ?_, h2 p ⟨le_rfl, hpq.le⟩⟩
    obtain ⟨x, hx, h3⟩ := h1 p' q' a1 a2 a3
    obtain ⟨_, ⟨hz1, hz2⟩, z, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty _
      (isOpen_Ioo.inter (isOpen_Ioi.preimage him)) ⟨x, hx, h3⟩
    exact ⟨z, hz1, hz2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p' q' a1 a2 a3 => ?_, fun x hx => (valid_const hd isPreconnected_Icc hf x hx p ⟨le_rfl, hpq.le⟩).trans h2⟩
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn a2
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn hu2
    obtain ⟨x, hx, h3⟩ := h1 u v (a1.trans hu1.le) hv1 (hv2.le.trans a3)
    exact ⟨x, ⟨hu1.trans hx.1, hx.2.trans hv2⟩, h3⟩

end IGBlueprint.Lib.N47_2FinLaw
