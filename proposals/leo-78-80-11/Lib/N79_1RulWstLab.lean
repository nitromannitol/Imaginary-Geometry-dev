import IGBlueprint.Lib.N79_1RulWstDet
import IGBlueprint.Lib.N44_2FinCor

/-!
# Step 1b of 79.1, part B: the observed times in the capacity clock

`Pack`: the situation `Alive` with one null set `N` taken away, the capacity `V` of the stop and the driving function `Q`.
`Pack.lab`: the times `cap (τ i)`, and after `V` the times `V + r` with all information, are observed times in the sense of `N44_2Fin.Lab`. They are
dense everywhere. The path of `Lab` plays no role, it is a fixed line.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin N79_1RulWll
open IGBlueprint.Lib.N44_2Fin (Lab)
open IGBlueprint.Lib.N29_8Fin (cap_strict)

/-- A fixed path, which plays no role. -/
def line : HalfPath := ⟨fun t => ((t : ℝ) : ℂ) * Complex.I⟩

theorem line_cont : Continuous line.η := (Complex.continuous_ofReal.comp NNReal.continuous_coe).mul continuous_const

theorem line_valid : line.valid := by
  refine ⟨line_cont, by simp [line], fun t => by simp [line], ?_, ?_⟩
  · have h1 : Tendsto line.η atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun t : ℝ≥0 => ‖line.η t‖) = fun t : ℝ≥0 => (t : ℝ) := funext fun t => by simp [line]
      rw [this]; exact NNReal.tendsto_coe_atTop.2 tendsto_id
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at h1
    exact tendsto_comap_iff.1 h1
  · refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨t, h1, h2⟩ := exists_between hab
    refine ⟨t, ?_, h1, h2⟩
    show 0 < (line.η t).im
    have : (0 : ℝ) < t := NNReal.coe_pos.2 (lt_of_le_of_lt zero_le h1)
    simpa [line] using this

/-- Numbers which are dense and different. -/
theorem exists_rr : ∃ r : ℕ → ℝ≥0, Function.Injective r ∧ ∀ a b : ℝ≥0, a < b → ∃ k, a < r k ∧ r k < b := by
  have h1 : Infinite {x : ℚ // 0 < x} := (Set.Ioi_infinite (0 : ℚ)).to_subtype
  obtain ⟨e⟩ := nonempty_denumerable {x : ℚ // 0 < x}
  refine ⟨fun k => Real.toNNReal ((Denumerable.eqv {x : ℚ // 0 < x}).symm k : ℚ), fun i j h => ?_, fun a b hab => ?_⟩
  · have h2 : ∀ x : {x : ℚ // 0 < x}, (0 : ℝ) ≤ ((x : ℚ) : ℝ) := fun x => by exact_mod_cast x.2.le
    have h3 := (Real.toNNReal_eq_toNNReal_iff (h2 _) (h2 _)).1 h
    exact (Denumerable.eqv {x : ℚ // 0 < x}).symm.injective (Subtype.ext (by exact_mod_cast h3))
  · obtain ⟨x, hx, h2, h3⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
    have h4 : 0 < x := by
      have : (0 : ℝ≥0) < Real.toNNReal x := lt_of_le_of_lt zero_le h2
      exact_mod_cast Real.toNNReal_pos.1 this
    have e : (Denumerable.eqv {x : ℚ // 0 < x}).symm (Denumerable.eqv {x : ℚ // 0 < x} ⟨x, h4⟩) = ⟨x, h4⟩ := Equiv.symm_apply_apply _ _
    exact ⟨Denumerable.eqv {x : ℚ // 0 < x} ⟨x, h4⟩, by simp only [e]; exact h2, by simp only [e]; exact h3⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The situation off a null set. -/
structure Pack (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (c : Ω → ℝ≥0)
    (q : ℝ) (w : Word) (f : Ω → HField) (W : ℕ → Ω → ℝ) (N : Set Ω) (V : Ω → ℝ≥0) (Q : ℝ≥0 → Ω → ℝ) : Prop where
  past : Past P 𝒢 B τ X (fun ω => (c ω : ℝ≥0∞)) q w f W
  meas : MeasurableSet N
  zero : P N = 0
  val : ∀ ω, (X ω).valid
  mono : ∀ ω, StrictMono (X ω).cap
  cap : ∀ ω ∉ N, V ω = (X ω).cap (c ω)
  fv : ∀ ω ∉ N, Fv (X ω) (c ω) fun u => Q u ω
  pos : ∀ ω ∉ N, 0 < c ω
  early : ∀ ω ∉ N, ∀ i, ω ∈ B i → τ i ω < c ω
  inj : ∀ ω ∉ N, ∀ i j, ω ∈ B i → ω ∈ B j → τ i ω = τ j ω → i = j
  dense : ∀ ω ∉ N, ∀ s t : ℝ≥0, s < t → t ≤ c ω → ∃ i, ω ∈ B i ∧ s < τ i ω ∧ τ i ω < t
  drive : ∀ ω ∉ N, ∀ i, ω ∈ B i → W i ω = Q ((X ω).cap (τ i ω)) ω
  onN : ∀ ω ∈ N, V ω = 0
  cont : ∀ ω, Continuous fun u => Q u ω
  start : ∀ ω, Q 0 ω = 0
  stay : ∀ ω u, V ω ≤ u → Q u ω = Q (V ω) ω

/-- The information. -/
@[instance_reducible] def gg (𝒢 : ℕ → MeasurableSpace Ω) : ℕ ⊕ ℕ → MeasurableSpace Ω := Sum.elim 𝒢 fun _ => mΩ

omit mΩ in
/-- The events. -/
def bb (B : ℕ → Set Ω) (N : Set Ω) : ℕ ⊕ ℕ → Set Ω := Sum.elim (fun i => B i \ N) fun _ => univ

omit mΩ in
/-- The times. -/
def ss (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (N : Set Ω) (V : Ω → ℝ≥0) (r : ℕ → ℝ≥0) : ℕ ⊕ ℕ → Ω → ℝ≥0 :=
  Sum.elim (fun i => (B i \ N).indicator fun ω => (X ω).cap (τ i ω)) fun k ω => V ω + r k

/-- The indices. -/
def ee : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm

section
variable {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {c : Ω → ℝ≥0}
  {q : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {N : Set Ω} {V : Ω → ℝ≥0} {Q : ℝ≥0 → Ω → ℝ} {r : ℕ → ℝ≥0}

omit mΩ in
theorem ss_l {i : ℕ} {ω : Ω} (h : ω ∈ B i \ N) : ss B τ X N V r (.inl i) ω = (X ω).cap (τ i ω) := by
  unfold ss; exact indicator_of_mem h fun ω => (X ω).cap (τ i ω)

variable (h : Pack P 𝒢 B τ X c q w f W N V Q)
include h

theorem Pack.obs : Obs 𝒢 B (fun i => (B i).indicator (τ i)) X where
  here := h.past.here
  time := h.past.time
  path i t := by
    convert h.past.path i t using 1
    funext ω
    by_cases hω : ω ∈ B i
    · simp only [indicator_of_mem hω]
    · simp only [indicator_of_notMem hω]
  val := h.val

theorem Pack.nn (i : ℕ) : MeasurableSet[𝒢 i] N := h.past.null i N h.meas h.zero

theorem Pack.bl (i : ℕ) : MeasurableSet[𝒢 i] (B i \ N) := @MeasurableSet.diff _ (𝒢 i) _ _ (h.past.here i) (h.nn i)

theorem Pack.tl (i : ℕ) : Measurable[𝒢 i] ((B i \ N).indicator fun ω => (X ω).cap (τ i ω)) := by
  have h1 := h.obs.cap i
  have h2 := ((@measurable_real_toNNReal).comp h1).indicator (h.bl i)
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ B i \ N
  · rw [indicator_of_mem hω, indicator_of_mem hω]
    simp only [Function.comp_apply, indicator_of_mem hω.1, Real.toNNReal_coe]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

theorem Pack.lt {i : ℕ} {ω : Ω} (hω : ω ∈ B i \ N) : ss B τ X N V r (.inl i) ω < V ω := by
  rw [ss_l hω, h.cap ω hω.2]; exact h.mono ω (h.early ω hω.2 i hω.1)

/-- Before `V` the old times are dense. -/
theorem Pack.near {ω : Ω} {s t : ℝ≥0} (hst : s < t) (ht : t ≤ V ω) (r : ℕ → ℝ≥0) :
    ∃ i, ω ∈ B i \ N ∧ s < ss B τ X N V r (.inl i) ω ∧ ss B τ X N V r (.inl i) ω < t := by
  have hN : ω ∉ N := fun hN => by
    rw [h.onN ω hN] at ht
    exact absurd (hst.trans_le ht) (not_lt.2 zero_le)
  have hm := h.mono ω
  have ha := h.val ω
  rw [h.cap ω hN] at ht
  have hr : Icc 0 ((X ω).cap (c ω)) ⊆ (X ω).cap '' Icc 0 (c ω) := by
    have := intermediate_value_Icc (zero_le (a := c ω)) (cap_cont ha).continuousOn
    rwa [cap_zero ha] at this
  obtain ⟨s', -, rfl⟩ := hr ⟨zero_le, hst.le.trans ht⟩
  obtain ⟨t', ht', rfl⟩ := hr ⟨zero_le, ht⟩
  obtain ⟨i, h1, h2, h3⟩ := h.dense ω hN s' t' (hm.lt_iff_lt.1 hst) ht'.2
  exact ⟨i, ⟨h1, hN⟩, by rw [ss_l ⟨h1, hN⟩]; exact hm h2, by rw [ss_l ⟨h1, hN⟩]; exact hm h3⟩

theorem Pack.vm : Measurable V := by
  refine measurable_of_Ioi fun a => ?_
  have e : V ⁻¹' Ioi a = ⋃ i, (B i \ N) ∩ ((B i \ N).indicator fun ω => (X ω).cap (τ i ω)) ⁻¹' Ioi a := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff]
    constructor
    · intro h1
      obtain ⟨i, h2, h3, -⟩ := h.near h1 le_rfl (fun _ => 0)
      exact ⟨i, h2, h3⟩
    · rintro ⟨i, h2, h3⟩
      exact h3.trans (h.lt (r := fun _ => 0) h2)
  rw [e]
  exact .iUnion fun i => (h.past.le i _ (h.bl i)).inter (h.past.le i _ (h.tl i measurableSet_Ioi))

/-- **The observed times in the capacity clock.** -/
theorem Pack.lab (h1 : Function.Injective r) (h3 : ∀ a b : ℝ≥0, a < b → ∃ k, a < r k ∧ r k < b) :
    Lab P (fun n => gg 𝒢 (ee n)) (fun n => bb B N (ee n)) (fun n => ss B τ X N V r (ee n)) fun _ => line := by
  have le : ∀ i, gg 𝒢 i ≤ mΩ := by rintro (i | k); exacts [h.past.le i, le_rfl]
  have here : ∀ i, MeasurableSet[gg 𝒢 i] (bb B N i) := by rintro (i | k); exacts [h.bl i, @MeasurableSet.univ _ mΩ]
  have time : ∀ i, Measurable[gg 𝒢 i] (ss B τ X N V r i) := by rintro (i | k); exacts [h.tl i, h.vm.add_const _]
  have inj : ∀ ω i j, ω ∈ bb B N i → ω ∈ bb B N j → ss B τ X N V r i ω = ss B τ X N V r j ω → i = j := by
    rintro ω (i | k) (j | l) hi hj e
    · rw [ss_l hi, ss_l hj] at e
      rw [h.inj ω hi.2 i j hi.1 hj.1 ((h.mono ω).injective e)]
    · have := h.lt (r := r) hi
      rw [e] at this
      exact absurd this (not_lt.2 le_self_add)
    · have := h.lt (r := r) hj
      rw [← e] at this
      exact absurd this (not_lt.2 le_self_add)
    · have e' : V ω + r k = V ω + r l := e
      rw [h1 (add_left_cancel e')]
  have dns : ∀ ω (s t : ℝ≥0), s < t → ∃ i, ω ∈ bb B N i ∧ s < ss B τ X N V r i ω ∧ ss B τ X N V r i ω < t := fun ω s t hst => by
    rcases lt_or_ge s (V ω) with h4 | h4
    · obtain ⟨i, a1, a2, a3⟩ := h.near (lt_min hst h4) (min_le_right _ _) r
      exact ⟨.inl i, a1, a2, a3.trans_le (min_le_left _ _)⟩
    · obtain ⟨k, a1, a2⟩ := h3 (s - V ω) (t - V ω) (tsub_lt_tsub_right_of_le h4 hst)
      refine ⟨.inr k, mem_univ _, ?_, ?_⟩
      · exact (tsub_lt_iff_left h4).1 a1
      · exact lt_tsub_iff_left.1 a2
  have nest : ∀ i j A, MeasurableSet[gg 𝒢 i] A → MeasurableSet[gg 𝒢 j] (A ∩ bb B N i ∩ (bb B N j ∩ {ω | ss B τ X N V r i ω < ss B τ X N V r j ω})) := by
    intro i j A hA
    rcases j with j | l
    · rcases i with i | k
      · have e : A ∩ bb B N (.inl i) ∩ (bb B N (.inl j) ∩ {ω | ss B τ X N V r (.inl i) ω < ss B τ X N V r (.inl j) ω}) =
            (A ∩ B i ∩ (B j ∩ {ω | τ i ω < τ j ω})) \ N := by
          ext ω
          constructor
          · rintro ⟨⟨a1, a2⟩, a3, a4⟩
            have a4' : ss B τ X N V r (.inl i) ω < ss B τ X N V r (.inl j) ω := a4
            rw [ss_l a2, ss_l a3] at a4'
            exact ⟨⟨⟨a1, a2.1⟩, a3.1, (h.mono ω).lt_iff_lt.1 a4'⟩, a2.2⟩
          · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩
            refine ⟨⟨a1, a2, a5⟩, ⟨a3, a5⟩, ?_⟩
            show ss B τ X N V r (.inl i) ω < ss B τ X N V r (.inl j) ω
            rw [ss_l ⟨a2, a5⟩, ss_l ⟨a3, a5⟩]; exact h.mono ω a4
        rw [e]
        exact @MeasurableSet.diff _ (𝒢 j) _ _ (h.past.nest i j A hA) (h.nn j)
      · have e : A ∩ bb B N (.inr k) ∩ (bb B N (.inl j) ∩ {ω | ss B τ X N V r (.inr k) ω < ss B τ X N V r (.inl j) ω}) = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          rintro ω ⟨-, a3, a4⟩
          have a4' : V ω + r k < ss B τ X N V r (.inl j) ω := a4
          exact absurd (a4'.trans (h.lt a3)) (not_lt.2 le_self_add)
        rw [e]; exact @MeasurableSet.empty _ (𝒢 j)
    · exact ((le i _ hA).inter (le i _ (here i))).inter (MeasurableSet.univ.inter
        (measurableSet_lt ((time i).mono (le i) le_rfl) (h.vm.add_const _)))
  exact
    { le := fun n => le _
      null := fun n s hs h0 => by
        rcases ee n with i | k
        exacts [h.past.null i s hs h0, hs]
      here := fun n => here _
      time := fun n => time _
      path := fun n t => by
        have h5 : Measurable fun x : ℝ≥0 => line.η (min t x) := (line_cont.comp (continuous_const.min continuous_id)).measurable
        exact (h5.comp (time (ee n))).indicator (here _)
      nest := fun i j A hA => nest _ _ A hA
      inj := fun ω i j a1 a2 a3 => ee.injective (inj ω _ _ a1 a2 a3)
      dense := fun ω s t hst => by
        obtain ⟨i, a⟩ := dns ω s t hst
        exact ⟨ee.symm i, by simpa using a⟩
      val := fun _ => line_valid }

end
end IGBlueprint.Lib.N79_1RulWst
