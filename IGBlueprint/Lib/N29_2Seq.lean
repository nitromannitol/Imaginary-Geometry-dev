import IGBlueprint.Lib.N24_5E
import IGBlueprint.Lib.N24_5H
import IGBlueprint.RayFamilies

/-!
# The stopped sequence of a plane ray is Borel on rays with continuous coordinates

On the measurable set `Good` of rays with continuous `U`, `X`, `η`:

* `measurableSet_hits`: "the path meets the closed set `K` during `[a, b]`" is measurable
  (a countable dense set of times and the compactness of `[a, b]`);
* `measurable_exitTime`: the exit time of every window is measurable;
* `measurable_exitRay`: the ray stopped at the exit time is measurable (the coordinates are
  continuous in time and measurable in the ray, hence jointly measurable);
* `measurable_sequence`: the stopped sequence is measurable;
* `aemeasurable_sequence`: under any law carried by `Good`, in particular the ray law of a good
  seed, the stopped sequence is almost surely measurable.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology

namespace IGBlueprint.Lib.N29_2Seq

open IGBlueprint IGBlueprint.Lib.N24_5

/-- The path meets `K` during `[a, b]`. -/
def hits (K : Set ℂ) (a b : ℝ) : Set PlaneRay := {e | ∃ s ∈ Icc a b, e.η s ∈ K}

/-- Times of `[a, b]` that are rational or an endpoint. -/
def times (a b : ℝ) : Set ℝ := Icc a b ∩ (range ((↑) : ℚ → ℝ) ∪ {a, b})

theorem countable_times (a b : ℝ) : (times a b).Countable :=
  ((countable_range _).union ((countable_singleton b).insert a)).mono inter_subset_right

theorem exists_times_near {a b s : ℝ} (hs : s ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ times a b, |q - s| < δ := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · exact ⟨s, ⟨hs, Or.inr (by rw [h]; exact Or.inl rfl)⟩, by simp [hδ]⟩
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · exact ⟨s, ⟨hs, Or.inr (by rw [h']; exact Or.inr rfl)⟩, by simp [hδ]⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max a (s - δ) < s from max_lt h (by linarith))
  refine ⟨q, ⟨⟨(le_max_left _ _).trans hq1.le, hq2.le.trans h'.le⟩, Or.inl ⟨q, rfl⟩⟩, ?_⟩
  rw [abs_lt]
  constructor <;> linarith [le_max_right a (s - δ)]

/-- **Meeting a closed set during `[a, b]`, read at countably many times.** -/
theorem hits_iff {K : Set ℂ} (hK : IsClosed K) (hKn : K.Nonempty) {e : PlaneRay}
    (hc : Continuous e.η) (a b : ℝ) :
    e ∈ hits K a b ↔ ∀ m : ℕ, ∃ q ∈ times a b, Metric.infDist (e.η q) K < 1 / (m + 1) := by
  have hcd : Continuous fun t => Metric.infDist (e.η t) K :=
    (Metric.continuous_infDist_pt K).comp hc
  constructor
  · rintro ⟨s, hs, hsK⟩ m
    have h0 : Metric.infDist (e.η s) K = 0 := Metric.infDist_zero_of_mem hsK
    have hpos : (0 : ℝ) < 1 / (m + 1) := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcd s _ hpos
    obtain ⟨q, hq, hqs⟩ := exists_times_near hs hδ
    refine ⟨q, hq, ?_⟩
    have := hball q (by rw [Real.dist_eq]; exact hqs)
    rw [Real.dist_eq, h0, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  · intro h
    choose q hq hqd using h
    have hcpt : IsCompact (Icc a b) := isCompact_Icc
    obtain ⟨s, hs, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun m => (hq m).1
    refine ⟨s, hs, ?_⟩
    have hl : Tendsto (fun m => Metric.infDist (e.η (q (φ m))) K) atTop
        (𝓝 (Metric.infDist (e.η s) K)) := (hcd.tendsto s).comp hlim
    have hz : Tendsto (fun m => Metric.infDist (e.η (q (φ m))) K) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun m => (hqd (φ m)).le) ?_
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ.tendsto_atTop
    have h0 := tendsto_nhds_unique hl hz
    exact (hK.mem_iff_infDist_zero hKn).2 h0

theorem measurableSet_good_hits {K : Set ℂ} (hK : IsClosed K) (a b : ℝ) :
    MeasurableSet (Good ∩ hits K a b) := by
  rcases K.eq_empty_or_nonempty with h0 | hKn
  · have : hits K a b = ∅ := by
      ext e; simp [hits, h0]
    rw [this, inter_empty]; exact MeasurableSet.empty
  have e : Good ∩ hits K a b = Good ∩ ⋂ m : ℕ, ⋃ q ∈ times a b,
      {e : PlaneRay | Metric.infDist (e.η q) K < 1 / (m + 1)} := by
    ext e
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨hg, hh⟩; exact ⟨hg, (hits_iff hK hKn hg.2.1 a b).1 hh⟩
    · rintro ⟨hg, hh⟩; exact ⟨hg, (hits_iff hK hKn hg.2.1 a b).2 hh⟩
  rw [e]
  refine measurableSet_good.inter (MeasurableSet.iInter fun m => ?_)
  exact MeasurableSet.biUnion (countable_times a b) fun q _ =>
    measurableSet_lt ((Metric.continuous_infDist_pt K).measurable.comp (measurable_rayη q))
      measurable_const

theorem measurableSet_val_hits {K : Set ℂ} (hK : IsClosed K) (a b : ℝ) :
    MeasurableSet ((Subtype.val : Good → PlaneRay) ⁻¹' hits K a b) := by
  have := (measurableSet_good_hits hK a b).preimage (measurable_subtype_coe (p := fun e => e ∈ Good))
  convert this using 1
  ext e
  simp only [mem_preimage, mem_inter_iff, e.2, true_and]

/-! ### The exit time -/

section Exit

variable {K : Set ℂ} {e : PlaneRay}

theorem nonempty_iff : {s | e.η s ∈ K}.Nonempty ↔ e ∈ ⋃ n : ℕ, hits K (-n) n := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |s|
    exact ⟨n, s, abs_le.1 (hn.trans' le_rfl) |> fun h => ⟨h.1, h.2⟩, hs⟩
  · rintro ⟨n, s, -, hs⟩
    exact ⟨s, hs⟩

theorem bddBelow_iff :
    BddBelow {s | e.η s ∈ K} ↔ e ∈ ⋃ c : ℕ, ⋂ n : ℕ, (hits K (-(c : ℝ) - n) (-c))ᶜ := by
  simp only [mem_iUnion, mem_iInter, mem_compl_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨c, hc⟩ := exists_nat_gt (-m)
    refine ⟨c, fun n ⟨s, hs, hsK⟩ => ?_⟩
    have := hm hsK
    linarith [hs.2]
  · rintro ⟨c, hc⟩
    refine ⟨-(c : ℝ), fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_ge (-(c : ℝ) - s)
    exact hc n ⟨s, ⟨by linarith, hlt.le⟩, hs⟩

theorem sInf_le_iff (hK : IsClosed K) (hc : Continuous e.η) (hne : {s | e.η s ∈ K}.Nonempty)
    (hb : BddBelow {s | e.η s ∈ K}) (x : ℝ) :
    sInf {s | e.η s ∈ K} ≤ x ↔ e ∈ ⋃ n : ℕ, hits K (x - n) x := by
  have hcl : IsClosed {s | e.η s ∈ K} := hK.preimage hc
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_ge (x - sInf {s | e.η s ∈ K})
    exact ⟨n, _, ⟨by linarith, hx⟩, hcl.csInf_mem hne hb⟩
  · rintro ⟨n, s, hs, hsK⟩
    exact (csInf_le hb hsK).trans hs.2

theorem sInf_eq_zero (h : ¬({s | e.η s ∈ K}.Nonempty ∧ BddBelow {s | e.η s ∈ K})) :
    sInf {s | e.η s ∈ K} = 0 := by
  rcases not_and_or.1 h with h1 | h1
  · rw [not_nonempty_iff_eq_empty.1 h1, Real.sInf_empty]
  · exact Real.sInf_of_not_bddBelow h1

end Exit

/-- **The exit time of a window is measurable on `Good`.** -/
theorem measurable_exitTime (W : Window) :
    Measurable fun e : Good => e.1.exitTime W := by
  set K : Set ℂ := (points W)ᶜ
  have hK : IsClosed K := W.isOpen.isClosed_compl
  have hS : ∀ e : PlaneRay, e.exitTime W = sInf {s | e.η s ∈ K} := fun _ => rfl
  set NB : Set PlaneRay := (⋃ n : ℕ, hits K (-n) n) ∩
    ⋃ c : ℕ, ⋂ n : ℕ, (hits K (-(c : ℝ) - n) (-c))ᶜ
  have hNB : MeasurableSet ((Subtype.val : Good → PlaneRay) ⁻¹' NB) := by
    simp only [NB, preimage_inter, preimage_iUnion, preimage_iInter, preimage_compl]
    exact (MeasurableSet.iUnion fun n => measurableSet_val_hits hK _ _).inter
      (MeasurableSet.iUnion fun c => MeasurableSet.iInter fun n =>
        (measurableSet_val_hits hK _ _).compl)
  refine measurable_of_Iic fun x => ?_
  have e : (fun e : Good => e.1.exitTime W) ⁻¹' Iic x =
      ((Subtype.val : Good → PlaneRay) ⁻¹' NB ∩
        (Subtype.val : Good → PlaneRay) ⁻¹' ⋃ n : ℕ, hits K (x - n) x) ∪
      ((Subtype.val : Good → PlaneRay) ⁻¹' NB)ᶜ ∩ {_e | 0 ≤ x} := by
    ext e
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
    rw [hS]
    have hNBe : e.1 ∈ NB ↔ ({s | e.1.η s ∈ K}.Nonempty ∧ BddBelow {s | e.1.η s ∈ K}) := by
      simp only [NB, mem_inter_iff]
      rw [nonempty_iff, bddBelow_iff]
    by_cases hb : {s | e.1.η s ∈ K}.Nonempty ∧ BddBelow {s | e.1.η s ∈ K}
    · rw [sInf_le_iff hK e.2.2.1 hb.1 hb.2]
      have : e.1 ∈ NB := hNBe.2 hb
      simp [this]
    · rw [sInf_eq_zero hb]
      have : e.1 ∉ NB := fun h => hb (hNBe.1 h)
      simp [this]
  rw [e]
  refine (hNB.inter ?_).union (hNB.compl.inter ?_)
  · simp only [preimage_iUnion]
    exact MeasurableSet.iUnion fun n => measurableSet_val_hits hK _ _
  · by_cases hx : 0 ≤ x
    · simp only [hx, setOf_true, MeasurableSet.univ]
    · rw [show {_e : Good | 0 ≤ x} = ∅ from eq_empty_of_forall_notMem fun _ h => hx h]
      exact MeasurableSet.empty

/-! ### The stopped ray -/

open scoped Classical in
/-- A map into plane rays is measurable when its coordinates and its two continuity flags
are. -/
theorem measurable_planeRay_of {α : Type} [MeasurableSpace α] {f : α → PlaneRay}
    (hU : ∀ t, Measurable fun a => (f a).U t) (hX : ∀ t, Measurable fun a => (f a).X t)
    (hη : ∀ t, Measurable fun a => (f a).η t)
    (h1 : Measurable fun a => decide (Continuous (f a).U ∧ Continuous (f a).η))
    (h2 : Measurable fun a => decide (Continuous (f a).X)) : Measurable f := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap (fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))) _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact Measurable.comap_le ((measurable_pi_iff.2 hU).prodMk ((measurable_pi_iff.2 hX).prodMk
    ((measurable_pi_iff.2 hη).prodMk (h1.prodMk h2))))

/-- A coordinate read at a measurable time, on `Good`. -/
theorem measurable_at_time {β : Type} [TopologicalSpace β] [MeasurableSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {u : PlaneRay → ℝ → β}
    (hc : ∀ e : Good, Continuous (u e.1)) (hm : ∀ t, Measurable fun e : PlaneRay => u e t)
    {τ : Good → ℝ} (hτ : Measurable τ) : Measurable fun e : Good => u e.1 (τ e) := by
  have hj : Measurable (Function.uncurry fun (t : ℝ) (e : Good) => u e.1 t) :=
    measurable_uncurry_of_continuous_of_measurable (fun e => hc e)
      (fun t => (hm t).comp measurable_subtype_coe)
  exact hj.comp (hτ.prodMk measurable_id)

open scoped Classical in
/-- **The ray stopped at the exit time of a window is measurable on `Good`.** -/
theorem measurable_exitRay (W : Window) : Measurable fun e : Good => e.1.exitRay W := by
  have hT := measurable_exitTime W
  have hτ : ∀ t, Measurable fun e : Good => min (e.1.exitTime W) t :=
    fun t => hT.min measurable_const
  refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU (hτ t)
  · exact measurable_at_time (u := fun e => e.X) (fun e => e.2.2.2) measurable_rayX (hτ t)
  · exact measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη (hτ t)
  · have : (fun e : Good => decide (Continuous (e.1.exitRay W).U ∧
        Continuous (e.1.exitRay W).η)) = fun _ => true := by
      funext e
      have hm : Continuous (min (e.1.exitTime W)) := continuous_const.min continuous_id
      exact decide_eq_true ⟨e.2.1.comp hm, e.2.2.1.comp hm⟩
    rw [this]; exact measurable_const
  · have : (fun e : Good => decide (Continuous (e.1.exitRay W).X)) = fun _ => true := by
      funext e
      have hm : Continuous (min (e.1.exitTime W)) := continuous_const.min continuous_id
      exact decide_eq_true (e.2.2.2.comp hm)
    rw [this]; exact measurable_const

/-- **The stopped sequence is measurable on `Good`.** -/
theorem measurable_sequence : Measurable fun e : Good => e.1.sequence :=
  measurable_pi_iff.2 fun i => measurable_exitRay (exhauster ⊤ i)

open scoped Classical in
/-- **Under any law carried by `Good` the stopped sequence is almost surely measurable.** -/
theorem aemeasurable_sequence {μ : Measure PlaneRay} (h : ∀ᵐ e ∂μ, e ∈ Good) :
    AEMeasurable (fun e : PlaneRay => e.sequence) μ := by
  set g : PlaneRay → Ray := fun e => if e ∈ Good then e.sequence else default
  have hg : Measurable g := by
    refine measurable_of_restrict_of_restrict_compl measurableSet_good ?_ ?_
    · have : Good.domRestrict g = fun e : Good => e.1.sequence := by
        funext e; simp only [domRestrict_apply, g, if_pos e.2]
      rw [this]; exact measurable_sequence
    · have : (Goodᶜ).domRestrict g = fun _ => default := by
        funext e; simp only [domRestrict_apply, g, if_neg e.2]
      rw [this]; exact measurable_const
  exact ⟨g, hg, h.mono fun e he => by simp only [g, if_pos he]⟩

theorem measurableSet_contUη :
    MeasurableSet {e : PlaneRay | Continuous e.U ∧ Continuous e.η} := by
  classical
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have e : {e : PlaneRay | Continuous e.U ∧ Continuous e.η} =
      (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} := by
    ext a; simp
  rw [e]
  exact h1 (measurableSet_singleton true)

/-- **Rays of the ray law of a good seed have continuous coordinates**: `U` and `η` from the
canonical rays of the entrance law (21.2), `X` from the hypothesis. -/
theorem ae_good (p : Seed) (hp : p.good) (hX : ∀ᵐ e ∂p.rayLaw, Continuous e.X) :
    ∀ᵐ e ∂p.rayLaw, e ∈ Good := by
  have hc : ∀ᵐ e ∂p.rayLaw, Continuous e.U ∧ Continuous e.η := by
    rw [← map_fst_entrance hp, ae_map_iff measurable_fst.aemeasurable measurableSet_contUη]
    filter_upwards [(isEntrance hp).2.2.1] with y hy
    have hg : y.1.generated := fun T => (hy.2 T).1
    exact ⟨continuous_U_of_generated hg, continuous_η_of_generated hg⟩
  filter_upwards [hc, hX] with e he hx
  exact ⟨he.1, he.2, hx⟩

end IGBlueprint.Lib.N29_2Seq
