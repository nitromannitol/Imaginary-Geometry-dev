import MoT.S03A2A

/-!
# A5, part G: vague limits and measures of small balls (deterministic)

`Vg` is the vague limit of `S03A2A`. An open set with compact closure in `U` has at most the lower limit of the masses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A5

open MoT.S03A2

variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set X} {m : ℕ → Measure X} {μ : Measure X}

/-- Portmanteau for open sets. -/
theorem vg_open (h : Vg U m μ) {G : Set X} (hG : IsOpen G) (hc : IsCompact (closure G)) (hGU : closure G ⊆ U) :
    μ G ≤ liminf (fun j => m j G) atTop := by
  have hfin : μ (closure G) < ⊤ := h.2.1 _ hc hGU
  have : IsFiniteMeasure (μ.restrict (closure G)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have e : ∀ B ⊆ G, μ.restrict (closure G) B = μ B := fun B hB =>
    Measure.restrict_eq_self _ (hB.trans subset_closure)
  rw [← e G subset_rfl, hG.measure_eq_iSup_isCompact]
  refine iSup₂_le fun L hL => iSup_le fun hLc => ?_
  rw [e L hL]
  obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hLc hG.isClosed_compl (disjoint_compl_right_iff_subset.2 hL)
  have hsupp : tsupport f ⊆ closure G := closure_mono fun x hx => by
    by_contra hn; exact hx (hf0 hn)
  have hlim := h.2.2 f f.continuous hfc (hsupp.trans hGU)
  have hi : Integrable f μ := integrable_cc f.continuous hfc hsupp hfin
  have h1 : μ L ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hf x).1), ← lintegral_indicator_one hLc.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx, hf1 hx]; simp
    · rw [indicator_of_notMem hx]; exact zero_le
  refine h1.trans ?_
  have hlim' := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  rw [← hlim'.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  show ENNReal.ofReal (∫ x, f x ∂(m j)) ≤ m j G
  rcases eq_or_ne (m j G) ⊤ with ht | ht
  · rw [ht]; exact le_top
  have h0 : ∀ x, x ∉ G → f x = 0 := fun x hx => hf0 hx
  have h2 : ∫ x, f x ∂(m j) = ∫ x in G, f x ∂(m j) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
  rw [h2]
  have hfin' : IsFiniteMeasure ((m j).restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
  refine ENNReal.ofReal_le_of_le_toReal ?_
  calc ∫ x in G, f x ∂(m j) ≤ ∫ _ in G, (1 : ℝ) ∂(m j) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => (hf x).1) (integrable_const _) (ae_of_all _ fun x => (hf x).2)
    _ = _ := by simp [Measure.real]

/-- The event "no atoms in the open set `A`", in a form which is measurable in the measure: small balls with centers in a dense sequence and
at distance `> 1/(n+1)` from the complement of `A` (and in a ball) have uniformly small mass. -/
def Thin (A : Set X) (c : ℕ → X) (m : Measure X) : Prop :=
  ∀ n k : ℕ, ∃ j : ℕ, ∀ i, c i ∈ inn A (c 0) n → m (Metric.closedBall (c i) (1 / ((j : ℝ) + 1))) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))
where
  /-- The points well inside `A`. -/
  inn (A : Set X) (o : X) (n : ℕ) : Set X := {x | dist x o < n ∧ Metric.closedBall x (1 / ((n : ℝ) + 1)) ⊆ A}

theorem inn_compact {A : Set X} (o : X) (n : ℕ) : IsCompact (closure (Thin.inn A o n)) ∧ closure (Thin.inn A o n) ⊆ A := by
  constructor
  · refine (isCompact_closedBall o n).of_isClosed_subset isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    exact fun x hx => Metric.mem_closedBall.2 (le_of_lt hx.1)
  · intro x hx
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (1 / ((n : ℝ) + 1)) (by positivity)
    exact hy.2 (Metric.mem_closedBall.2 hd.le)

/-- `Thin` excludes atoms in `A`. -/
theorem Thin.noAtom {A : Set X} (hA : IsOpen A) {c : ℕ → X} (hc : DenseRange c) {m : Measure X} (h : Thin A c m) {x : X} (hx : x ∈ A) :
    m {x} = 0 := by
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hA x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (max (dist x (c 0) + 1) (4 / r))
  have hn1 : dist x (c 0) + 1 < n := (le_max_left _ _).trans_lt hn
  have hn2 : 4 / r < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 4 / r).trans hn2
  have hnr : 1 / ((n : ℝ) + 1) < r / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hn2
    nlinarith
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  obtain ⟨j, hj⟩ := h n k
  have hδ : (0 : ℝ) < min (min (1 / ((j : ℝ) + 1)) (r / 4)) 1 := by positivity
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.1 hc x _ hδ
  have h1 : dist x (c i) ≤ 1 / ((j : ℝ) + 1) := hi.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : dist x (c i) < r / 4 := hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : dist x (c i) < 1 := hi.trans_le (min_le_right _ _)
  have hin : c i ∈ Thin.inn A (c 0) n := by
    refine ⟨?_, fun y hy => hrA ?_⟩
    · have := dist_triangle (c i) x (c 0)
      rw [dist_comm (c i) x] at this; linarith
    · have := dist_triangle y (c i) x
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]; rw [dist_comm (c i) x] at this; linarith
  refine (measure_mono (singleton_subset_iff.2 (Metric.mem_closedBall.2 h1))).trans ((hj i hin).trans ?_)
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hk.le

/-- `Thin` is a measurable event. -/
theorem measurable_thin (A : Set X) (c : ℕ → X) : MeasurableSet {m : Measure X | Thin A c m} := by
  unfold Thin
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun n => .iInter fun k => .iUnion fun j => .iInter fun i => .iInter fun _ => ?_
  exact measurableSet_le (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet) measurable_const

/-- `Thin` is kept by continuous factors on `A`. -/
theorem Thin.weyl {A : Set X} (hA : IsOpen A) {c : ℕ → X} {m : Measure X} (h : Thin A c m) {w : X → ℝ} (hw : ContinuousOn w A) :
    Thin A c (m.withDensity fun x => ENNReal.ofReal (w x)) := by
  intro n k
  obtain ⟨hc1, hc2⟩ := inn_compact (A := A) (c 0) n
  obtain ⟨δ, hδ, hδA⟩ := hc1.exists_cthickening_subset_open hA hc2
  have hc3 := hc1.cthickening (r := δ)
  obtain ⟨M, hM⟩ := hc3.exists_bound_of_continuousOn (hw.mono hδA)
  obtain ⟨k', hk'⟩ := exists_nat_gt ((|M| + 1) * ((k : ℝ) + 1))
  obtain ⟨j, hj⟩ := h n k'
  obtain ⟨j', hj'⟩ := exists_nat_one_div_lt hδ
  refine ⟨max j j', fun i hi => ?_⟩
  have hr1 : 1 / (((max j j' : ℕ) : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [le_max_left (j : ℝ) j'])
  have hr2 : 1 / (((max j j' : ℕ) : ℝ) + 1) ≤ 1 / ((j' : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [le_max_right (j : ℝ) j'])
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  calc _ ≤ ∫⁻ _ in Metric.closedBall (c i) (1 / (((max j j' : ℕ) : ℝ) + 1)), ENNReal.ofReal (|M| + 1) ∂m := by
        refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
        have : x ∈ Metric.cthickening δ (closure (Thin.inn A (c 0) n)) :=
          Metric.mem_cthickening_of_dist_le x (c i) δ _ (subset_closure hi) ((Metric.mem_closedBall.1 hx).trans (hr2.trans hj'.le))
        have := hM x this
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (w x), le_abs_self M]
    _ ≤ ENNReal.ofReal (|M| + 1) * ENNReal.ofReal (1 / ((k' : ℝ) + 1)) := by
        rw [setLIntegral_const]
        exact mul_le_mul' le_rfl ((measure_mono (Metric.closedBall_subset_closedBall hr1)).trans (hj i hi))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

end MoT.S03A5
