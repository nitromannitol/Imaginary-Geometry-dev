import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N6_3FinNull

/-!
# Node 8.1, the events indexed by the terminal mark

`mk w`: the marks different from `0`. For a label (`none`, or a mark that is not split) `Ev` is the
event that the chord ends at the label and misses the small boxes about all other marks. The events
exhaust the chord law as the boxes shrink (`ev_exhaust`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint IGBlueprint.Lib.N6_3Fin

/-- The marks different from `0`. -/
def mk (w : Word) : Finset ℝ := (N5_3.marks_finite w).toFinset.erase 0

theorem mem_mk {w : Word} {x : ℝ} : x ∈ mk w ↔ x ≠ 0 ∧ ∃ s i, position w s i = x := by
  rw [mk, Finset.mem_erase, Set.Finite.mem_toFinset]
  refine and_congr_right fun hx => ⟨fun h => (marks_position h).resolve_left hx, ?_⟩
  rintro ⟨s, i, rfl⟩
  rw [position_get w s ⟨i, lt_of_position hx⟩]
  cases s
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)

theorem atSite_iff {w : Word} {x : ℝ} : atSite w (realPt x) ↔ x ∈ mk w := by
  rw [mem_mk]
  constructor
  · rintro ⟨q, h1, h2⟩
    have := realPt_inj h2
    exact ⟨this ▸ h1, q.1, q.2, this⟩
  · rintro ⟨h, s, i, rfl⟩
    exact ⟨(s, i), h, rfl⟩

theorem atSite_real {w : Word} {p : Sph} (h : atSite w p) : ∃ x ∈ mk w, realPt x = p := by
  obtain ⟨q, h1, rfl⟩ := h
  exact ⟨_, mem_mk.2 ⟨h1, _, _, rfl⟩, rfl⟩

/-- The labels: no mark, or a mark that is not split. -/
abbrev Lab (w : Word) (v : ℕ → Word) : Type := Option {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x}

instance (w : Word) (v : ℕ → Word) : Finite {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x} :=
  Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : mk w)) fun a b h => by
    have := congrArg Subtype.val h
    exact Subtype.ext this

variable {w : Word} {v : ℕ → Word}

/-- The marks other than the label. -/
def others (ℓ : Lab w v) : Finset ℝ := ℓ.elim (mk w) fun x => (mk w).erase x

/-- The dilation factor of a label. -/
def labFac (v' : Word) (ℓ : Lab w v) : ℝ := ℓ.elim 1 fun x => fac w v' (realPt x)

/-- The chord ends at the label and misses the boxes about the other marks. -/
def Ev (δ : ℝ) (ℓ : Lab w v) : Set Curve :=
  Miss (boxOf (others ℓ) δ).union ∩ {c | ∀ x, ℓ = some x → c.finish = realPt x}

theorem measurableSet_ev (δ : ℝ) (ℓ : Lab w v) : MeasurableSet (Ev δ ℓ) := by
  refine (measurableSet_miss (isClosed_box _ _)).inter ?_
  cases ℓ with
  | none => simp
  | some x =>
    have : {c : Curve | ∀ y, (some x : Lab w v) = some y → c.finish = realPt y} =
        Curve.finish ⁻¹' {realPt x} := by
      ext c
      simp
    rw [this]
    exact (isClosed_singleton.preimage N17_2Ends.continuous_finish).measurableSet

theorem box_mono (S : Finset ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    (boxOf S δ).union ⊆ (boxOf S δ').union := fun p hp => by
  rw [mem_boxOf] at hp ⊢
  obtain ⟨h1, h2, a, ha, h3⟩ := hp
  exact ⟨h1, h2, a, ha, h3.trans h⟩

theorem ev_mono (ℓ : Lab w v) {δ δ' : ℝ} (h : δ ≤ δ') : Ev δ' ℓ ⊆ Ev δ ℓ :=
  inter_subset_inter_left _ (miss_mono (box_mono _ h))

theorem finish_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, by simp, rfl⟩

/-- A chord whose trace misses finitely many points misses small boxes about them. -/
theorem miss_small (c : Curve) (S : Finset ℝ) (h : ∀ a ∈ S, realPt a ∉ c.trace) :
    ∀ᶠ m : ℕ in atTop, c ∈ Miss (boxOf S (1 / ((m : ℝ) + 1))).union := by
  have h1 : ∀ᶠ m : ℕ in atTop, ∀ a ∈ S, ∀ z : ℂ, ‖z - a‖ ≤ 1 / ((m : ℝ) + 1) → pt z ∉ c.trace := by
    rw [Filter.eventually_all_finset]
    intro a ha
    have ho : IsOpen (pt ⁻¹' c.trace)ᶜ :=
      ((N9_8.isClosed_trace c).preimage OnePoint.continuous_coe).isOpen_compl
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho (a : ℂ) (h a ha)
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with m hm z hz
    exact hb (by rw [Metric.mem_ball, dist_eq_norm]; exact hz.trans_lt hm)
  filter_upwards [h1] with m hm
  refine Set.disjoint_left.2 fun p hp hpU => ?_
  obtain ⟨-, h2, a, ha, h3⟩ := mem_boxOf.1 hpU
  cases p using OnePoint.rec with
  | infty => exact h2 rfl
  | coe z => exact hm a ha z h3 hp

theorem others_iff {ℓ : Lab w v} {y : ℝ} :
    y ∈ others ℓ ↔ y ∈ mk w ∧ ∀ x, ℓ = some x → y ≠ x := by
  cases ℓ with
  | none => simp [others]
  | some x => simp [others, Finset.mem_erase, and_comm]

/-- **The events cover almost every chord.** -/
theorem ae_ev {k : ℝ} (hk : ordinary k) (hw : w.ready) (hA : AllowedSplits k w v) :
    ∀ᵐ c ∂chordal k w, ∃ m : ℕ, ∃ ℓ : Lab w v, c ∈ Ev (1 / ((m : ℝ) + 1)) ℓ := by
  have h2 : ∀ᵐ c ∂chordal k w, ∀ x ∈ mk w, SplitAt w v x → realPt x ∉ c.trace := by
    refine (ae_ball_iff (mk w).countable_toSet).2 fun x _ => ?_
    by_cases h : SplitAt w v x
    · filter_upwards [hA x h] with c hc _ using hc
    · exact ae_of_all _ fun c hx => absurd hx h
  filter_upwards [only_finish hk hw, h2] with c hc h2
  have h1 : ∀ x ∈ mk w, realPt x ∈ c.trace → c.finish = realPt x := by
    intro x hx hm
    obtain ⟨h0, s, i, rfl⟩ := mem_mk.1 hx
    exact hc s _ (mem_sites_of h0) (position_ray hw.1 h0) hm
  by_cases hx : ∃ x ∈ mk w, realPt x ∈ c.trace
  · obtain ⟨x, hx, hm⟩ := hx
    have hf := h1 x hx hm
    have hns : ¬ SplitAt w v x := fun h => h2 x hx h hm
    obtain ⟨m, hm⟩ := (miss_small c (others (some ⟨x, hx, hns⟩ : Lab w v)) (fun a ha hma => by
      obtain ⟨ha1, ha2⟩ := others_iff.1 ha
      exact ha2 _ rfl (realPt_inj ((h1 a ha1 hma).symm.trans hf)))).exists
    refine ⟨m, some ⟨x, hx, hns⟩, hm, fun y hy => ?_⟩
    rw [hf, ← Option.some.inj hy]
  · push Not at hx
    obtain ⟨m, hm⟩ := (miss_small c (others (none : Lab w v)) hx).exists
    exact ⟨m, none, hm, fun y hy => by cases hy⟩

/-- **The events exhaust the chord law as the boxes shrink.** -/
theorem ev_exhaust {k : ℝ} (hk : ordinary k) (hw : w.ready) (hA : AllowedSplits k w v)
    {ε : ℝ≥0∞} (hε : 0 < ε) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ < δ₀ ∧ 1 ≤ chordal k w (⋃ ℓ : Lab w v, Ev δ ℓ) + ε := by
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set A : ℕ → Set Curve := fun m => ⋃ ℓ : Lab w v, Ev (1 / ((m : ℝ) + 1)) ℓ with hAdef
  have hmono : Monotone A := fun m n h => iUnion_mono fun ℓ => ev_mono ℓ
    (one_div_le_one_div_of_le (by positivity) (by
      have : (m : ℝ) ≤ n := by exact_mod_cast h
      linarith))
  have h1 : chordal k w (⋃ m, A m) = 1 := by
    rw [← prob_compl_eq_zero_iff₀ (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun ℓ =>
      measurableSet_ev _ _).nullMeasurableSet]
    refine measure_mono_null (fun c hc => ?_) (ae_ev hk hw hA)
    simpa [hAdef] using hc
  have ht := tendsto_measure_iUnion_atTop (μ := chordal k w) hmono
  rw [h1] at ht
  have h2 : ∀ᶠ m in atTop, 1 ≤ chordal k w (A m) + ε := by
    have h3 := ht.add_const ε
    have h4 : (1 : ℝ≥0∞) < 1 + ε := ENNReal.lt_add_right ENNReal.one_ne_top hε.ne'
    exact (h3.eventually (lt_mem_nhds h4)).mono fun m hm => hm.le
  have ht2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨m, hm1, hm2⟩ := (h2.and (ht2.eventually (gt_mem_nhds hδ₀))).exists
  exact ⟨_, by positivity, hm2, hm1⟩

/-- On its event a chord is dilated by the factor of the label. -/
theorem shiftC_of_ev {δ : ℝ} (hδ : 0 < δ) {ℓ : Lab w v} {c : Curve} (hc : c ∈ Ev δ ℓ) (v' : Word) :
    shiftC w v' c = c.map (dilation (labFac v' ℓ)) := by
  unfold shiftC
  cases ℓ with
  | some x => rw [hc.2 x rfl]; rfl
  | none =>
    rw [fac_of_not]
    · rfl
    · intro h
      obtain ⟨x, hx, he⟩ := atSite_real h
      refine Set.disjoint_left.1 hc.1 (finish_mem c) ?_
      rw [← he, realPt_mem_boxOf]
      exact ⟨x, others_iff.2 ⟨hx, fun y hy => by cases hy⟩, by simpa using hδ.le⟩

end IGBlueprint.Lib.N8_1Fin
