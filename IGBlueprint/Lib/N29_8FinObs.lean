import IGBlueprint.Lib.N29_8FinMom

/-!
# Node 29.8: observations of a traversal at the rational times of the ray

`Obs`: a random traversal observed along increasing information at rational times. `obsF`: the information
on the adapted clock, a right continuous filtration (`obs_rc`) to which the half path is adapted (`obs_adapted`).
`avoid_meas`: the event that the path has not met a closed set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A random traversal and the information at rational times. -/
structure Obs (P : Measure Ω) (J : ℚ → MeasurableSpace Ω) (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) : Prop where
  le : ∀ t, J t ≤ mΩ
  mono : Monotone J
  null : ∀ t s, MeasurableSet s → P s = 0 → MeasurableSet[J t] s
  run : ∀ ω, Run (I ω) (Z ω)
  mem : ∀ t : ℚ, MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω}
  pos : ∀ t : ℚ, Measurable[J t] ({ω | (t : ℝ) ∈ I ω}.indicator fun ω => Z ω t)

variable {P : Measure Ω} {J : ℚ → MeasurableSpace Ω} {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ}

/-- The traversal has started at `t` and its clock exceeds `T`. -/
def pastT (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (T : Ω → ℝ≥0) (t : ℚ) : Set Ω :=
  {ω | (t : ℝ) ∈ I ω ∧ (T ω : ℝ) < ck (I ω) (Z ω) t}

theorem ck_aux {Ω : Type} [MeasurableSpace Ω] {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} (t : ℚ)
    (hm : ∀ s : ℚ, s ≤ t → MeasurableSet {ω | (s : ℝ) ∈ I ω})
    (hp : ∀ s : ℚ, s ≤ t → Measurable ({ω | (s : ℝ) ∈ I ω}.indicator fun ω => Z ω s)) :
    Measurable fun ω => ck (I ω) (Z ω) t := by
  classical
  have h1 : ∀ s : ℚ, Measurable fun ω => loT (I ω) (t : ℝ) s := fun s => by
    by_cases hs : (s : ℝ) ≤ t
    · have : (fun ω => loT (I ω) (t : ℝ) s) = {ω | (s : ℝ) ∈ I ω}.piecewise (fun _ => Real.exp s) (fun _ => Real.exp t) := by
        funext ω
        by_cases hω : (s : ℝ) ∈ I ω <;> simp [loT, hω, hs, piecewise]
      rw [this]
      exact Measurable.piecewise (hm s (by exact_mod_cast hs)) measurable_const measurable_const
    · have : (fun ω => loT (I ω) (t : ℝ) s) = fun _ => Real.exp t := by funext ω; simp [loT, hs]
      rw [this]; exact measurable_const
  have h2 : ∀ s : ℚ, Measurable fun ω => hiT (I ω) (Z ω) (t : ℝ) s := fun s => by
    by_cases hs : (s : ℝ) ≤ t
    · have : (fun ω => hiT (I ω) (Z ω) (t : ℝ) s) = fun ω => ‖({ω | (s : ℝ) ∈ I ω}.indicator fun ω => Z ω s) ω‖ := by
        funext ω
        by_cases hω : (s : ℝ) ∈ I ω <;> simp [hiT, hω, hs]
      rw [this]
      exact (hp s (by exact_mod_cast hs)).norm
    · have : (fun ω => hiT (I ω) (Z ω) (t : ℝ) s) = fun _ => 0 := by funext ω; simp [hiT, hs]
      rw [this]; exact measurable_const
  unfold ck ckLo ckHi
  exact (measurable_const.sub (Measurable.iInf h1)).add (Measurable.iSup h2)

theorem ck_meas (h : Obs P J I Z) (t : ℚ) : Measurable[J t] fun ω => ck (I ω) (Z ω) t :=
  @ck_aux Ω (J t) I Z t (fun s hs => h.mono hs _ (h.mem s)) fun s hs => (h.pos s).mono (h.mono hs) le_rfl

theorem past_const (h : Obs P J I Z) (u : ℝ≥0) (t : ℚ) : MeasurableSet[J t] (pastT I Z (fun _ => u) t) :=
  @MeasurableSet.inter _ (J t) _ _ (h.mem t) (ck_meas h t measurableSet_Ioi)

/-- The events known at the clock time `u`. -/
@[instance_reducible] def obsS (h : Obs P J I Z) (u : ℝ≥0) : MeasurableSpace Ω where
  MeasurableSet' D := MeasurableSet D ∧ ∀ t, MeasurableSet[J t] (D ∩ pastT I Z (fun _ => u) t)
  measurableSet_empty := ⟨MeasurableSet.empty, fun t => by rw [empty_inter]; exact @MeasurableSet.empty _ (J t)⟩
  measurableSet_compl D hD := ⟨hD.1.compl, fun t => by
    have : Dᶜ ∩ pastT I Z (fun _ => u) t = pastT I Z (fun _ => u) t \ (D ∩ pastT I Z (fun _ => u) t) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]; exact @MeasurableSet.diff _ (J t) _ _ (past_const h u t) (hD.2 t)⟩
  measurableSet_iUnion D hD := ⟨MeasurableSet.iUnion fun i => (hD i).1, fun t => by
    rw [iUnion_inter]; exact @MeasurableSet.iUnion _ _ (J t) _ _ fun i => (hD i).2 t⟩

theorem mem_obsS (h : Obs P J I Z) {u : ℝ≥0} {D : Set Ω} : MeasurableSet[obsS h u] D ↔
    MeasurableSet D ∧ ∀ t, MeasurableSet[J t] (D ∩ pastT I Z (fun _ => u) t) := Iff.rfl

/-- The information on the adapted clock. -/
def obsF (h : Obs P J I Z) : Filtration ℝ≥0 mΩ where
  seq := obsS h
  mono' u v huv D hD := ⟨hD.1, fun t => by
    have : D ∩ pastT I Z (fun _ => v) t = (D ∩ pastT I Z (fun _ => u) t) ∩ pastT I Z (fun _ => v) t := by
      ext ω
      simp only [pastT, mem_inter_iff, mem_ofPred_eq]
      have : (u : ℝ) ≤ v := by exact_mod_cast huv
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, this.trans_lt h3⟩, h2, h3⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    rw [this]; exact @MeasurableSet.inter _ (J t) _ _ (hD.2 t) (past_const h v t)⟩
  le' _ _ hD := hD.1

theorem mem_obsF (h : Obs P J I Z) {u : ℝ≥0} {D : Set Ω} : MeasurableSet[obsF h u] D ↔
    MeasurableSet D ∧ ∀ t, MeasurableSet[J t] (D ∩ pastT I Z (fun _ => u) t) := Iff.rfl

theorem obs_null (h : Obs P J I Z) {D : Set Ω} (hD : MeasurableSet D) (h0 : P D = 0) (u : ℝ≥0) :
    MeasurableSet[obsF h u] D :=
  ⟨hD, fun t => h.null t _ (hD.inter (h.le t _ (past_const h u t))) (measure_mono_null inter_subset_left h0)⟩

/-- **The information is right continuous.** -/
theorem obs_rc (h : Obs P J I Z) : (obsF h).IsRightContinuous := by
  refine ⟨fun u D hD => ?_⟩
  rw [Filtration.rightCont_eq] at hD
  simp only [MeasurableSpace.measurableSet_iInf] at hD
  refine ⟨(hD (u + 1) (lt_add_one u)).1, fun t => ?_⟩
  have e : D ∩ pastT I Z (fun _ => u) t = ⋃ n : ℕ, D ∩ pastT I Z (fun _ => u + 1 / ((n : ℝ≥0) + 1)) t := by
    ext ω
    simp only [pastT, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3)
      refine ⟨n, h1, h2, ?_⟩
      push_cast; linarith
    · rintro ⟨n, h1, h2, h3⟩
      refine ⟨h1, h2, lt_of_le_of_lt ?_ h3⟩
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [e]
  exact @MeasurableSet.iUnion _ _ (J t) _ _ fun n => (hD _ (lt_add_of_pos_right u (by positivity))).2 t

/-! ### Rational times -/

variable {I₀ : Set ℝ} {Z₀ : ℝ → ℂ}

theorem open_pre {E : Type*} [TopologicalSpace E] (h : Run I₀ Z₀) {f : ℝ → E} (hf : ContinuousOn f I₀) {V : Set E}
    (hV : IsOpen V) : IsOpen (I₀ ∩ f ⁻¹' V) := hf.isOpen_inter_preimage h.op hV

/-- An open set of times contains a rational time at which the path is inside. -/
theorem ex_in (h : Run I₀ Z₀) {V : Set ℝ} (hV : IsOpen V) (hVI : V ⊆ I₀) (hne : V.Nonempty) :
    ∃ q : ℚ, (q : ℝ) ∈ V ∧ Z₀ q ∈ H := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hV r hr
  have h1 : Icc r (r + δ / 2) ⊆ V := fun x hx => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  obtain ⟨x, hx, hxH⟩ := h.dense r (r + δ / 2) (by linarith) (h1.trans hVI)
  have h2 : IsOpen (I₀ ∩ Z₀ ⁻¹' H) := open_pre h h.cont QuantumZipper.isOpen_H
  have h3 := (h2.inter hV).mem_nhds ⟨⟨hVI (h1 (Ioo_subset_Icc_self hx)), hxH⟩, h1 (Ioo_subset_Icc_self hx)⟩
  obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhds_iff.1 h3
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  have h4 := hb' (a := (q : ℝ)) (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact ⟨q, h4.2, h4.1.2⟩

/-- Eligible rational times just after a clock time. -/
theorem ex_elig (h : Run I₀ Z₀) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ I₀ ∧ (T : ℝ) < ck I₀ Z₀ q ∧ ck I₀ Z₀ q < T + ε ∧ Z₀ q ∈ H := by
  obtain ⟨r, hr, hr'⟩ := ck_surj h (u := T + ε / 2) (by positivity)
  obtain ⟨q, hq, hqH⟩ := ex_in h (open_pre h (ck_cont h) (isOpen_Ioo (a := (T : ℝ)) (b := T + ε))) inter_subset_left
    ⟨r, hr, by rw [mem_preimage, hr']; constructor <;> linarith⟩
  exact ⟨q, hq.1, hq.2.1, hq.2.2, hqH⟩

theorem past_cover (h : Obs P J I Z) (T : Ω → ℝ≥0) : ⋃ t, pastT I Z T t = univ := by
  refine eq_univ_of_forall fun ω => mem_iUnion.2 ?_
  obtain ⟨q, h1, h2, -⟩ := ex_elig (h.run ω) (T ω) one_pos
  exact ⟨q, h1, h2⟩

theorem mem_of_past (h : Obs P J I Z) {T : Ω → ℝ≥0} {D : Set Ω} (hD : ∀ t, MeasurableSet[J t] (D ∩ pastT I Z T t)) :
    MeasurableSet D := by
  have : D = ⋃ t, D ∩ pastT I Z T t := by rw [← inter_iUnion, past_cover h, inter_univ]
  rw [this]; exact MeasurableSet.iUnion fun t => h.le t _ (hD t)

/-- The path near a closed set, from rational times. -/
theorem hit_iff (h : Run I₀ Z₀) {u : ℝ≥0} (hu : 0 < u) {t : ℚ} (ht : (t : ℝ) ∈ I₀) (hut : (u : ℝ) < ck I₀ Z₀ t)
    {C : Set ℂ} (hC : IsClosed C) (hne : C.Nonempty) : Z₀ (kp I₀ Z₀ u) ∈ C ↔
      ∀ n : ℕ, ∃ q : ℚ, q ≤ t ∧ (q : ℝ) ∈ I₀ ∧ (u : ℝ) < ck I₀ Z₀ q ∧ ck I₀ Z₀ q < u + 1 / ((n : ℝ) + 1) ∧
        infDist (Z₀ q) C < 1 / ((n : ℝ) + 1) := by
  have hcomp : ContinuousAt (fun v => Z₀ (kp I₀ Z₀ v)) u :=
    (h.cont.comp (kp_cont h) fun v hv => kp_mem h hv).continuousAt (isOpen_Ioi.mem_nhds hu)
  constructor
  · intro hZ n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ v in 𝓝 u, infDist (Z₀ (kp I₀ Z₀ v)) C < 1 / ((n : ℝ) + 1) :=
      ((continuous_infDist_pt C).continuousAt.comp hcomp).eventually (gt_mem_nhds (by
        show infDist (Z₀ (kp I₀ Z₀ u)) C < _
        rw [infDist_zero_of_mem hZ]; exact hp))
    have h2 : ∀ᶠ v : ℝ≥0 in 𝓝 u, (v : ℝ) < min (u + 1 / ((n : ℝ) + 1)) (ck I₀ Z₀ t) :=
      (NNReal.continuous_coe.tendsto u).eventually (gt_mem_nhds (lt_min (by linarith) hut))
    obtain ⟨v, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi u ∈ 𝓝[>] u)).exists
    have hv0 : 0 < v := hu.trans h5
    have hop : IsOpen ((I₀ ∩ ck I₀ Z₀ ⁻¹' Ioo (u : ℝ) (min (u + 1 / ((n : ℝ) + 1)) (ck I₀ Z₀ t))) ∩
        (I₀ ∩ (fun r => infDist (Z₀ r) C) ⁻¹' Iio (1 / ((n : ℝ) + 1)))) :=
      (open_pre h (ck_cont h) isOpen_Ioo).inter
        (open_pre h ((continuous_infDist_pt C).comp_continuousOn h.cont) isOpen_Iio)
    obtain ⟨q, ⟨⟨hq1, hq2⟩, -, hq3⟩, -⟩ := ex_in h hop (inter_subset_left.trans inter_subset_left)
      ⟨kp I₀ Z₀ v, ⟨kp_mem h hv0, by rw [mem_preimage, ck_kp h hv0]; exact ⟨by exact_mod_cast h5, h4⟩⟩,
        kp_mem h hv0, h3⟩
    refine ⟨q, ?_, hq1, hq2.1, hq2.2.trans_le (min_le_left _ _), hq3⟩
    have := ((ck_mono h).lt_iff_lt hq1 ht).1 (hq2.2.trans_le (min_le_right _ _))
    exact_mod_cast this.le
  · intro hq
    choose q h1 h2 h3 h4 h5 using hq
    have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h6 : Tendsto (fun n => (ck I₀ Z₀ (q n)).toNNReal) atTop (𝓝 u) := by
      have : Tendsto (fun n => ck I₀ Z₀ (q n)) atTop (𝓝 (u : ℝ)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hz.const_add (u : ℝ))
          (fun n => (h3 n).le) fun n => (h4 n).le
      have h9 := (continuous_real_toNNReal.tendsto _).comp this
      rw [Real.toNNReal_coe] at h9
      exact h9
    have h7 : Tendsto (fun n => Z₀ (q n)) atTop (𝓝 (Z₀ (kp I₀ Z₀ u))) := by
      refine (hcomp.tendsto.comp h6).congr fun n => ?_
      simp only [Function.comp_apply]
      rw [kp_ck h (h2 n)]
    have h8 : infDist (Z₀ (kp I₀ Z₀ u)) C = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto' ((continuous_infDist_pt C).continuousAt.tendsto.comp h7) hz
        fun n => (h5 n).le) infDist_nonneg
    exact (hC.mem_iff_infDist_zero hne).2 h8

/-- **The half path is adapted.** -/
theorem obs_adapted (h : Obs P J I Z) (u : ℝ≥0) :
    Measurable[obsF h u] fun ω => (runPath (I ω) (Z ω)).η u := by
  rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu
  · rw [← hu]; simp only [run_zero]; exact measurable_const
  refine @measurable_of_isClosed _ _ _ _ _ (obsF h u) _ fun C hC => ?_
  rcases C.eq_empty_or_nonempty with hne | hne
  · rw [hne, preimage_empty]; exact @MeasurableSet.empty _ (obsF h u)
  have key : ∀ t, MeasurableSet[J t] ((fun ω => (runPath (I ω) (Z ω)).η u) ⁻¹' C ∩ pastT I Z (fun _ => u) t) := by
    intro t
    have e : (fun ω => (runPath (I ω) (Z ω)).η u) ⁻¹' C ∩ pastT I Z (fun _ => u) t =
        pastT I Z (fun _ => u) t ∩ ⋂ n : ℕ, ⋃ q : {q : ℚ // q ≤ t},
          pastT I Z (fun _ => u) q ∩ ({ω | ck (I ω) (Z ω) q < u + 1 / ((n : ℝ) + 1)} ∩
            {ω | infDist ({ω | ((q : ℚ) : ℝ) ∈ I ω}.indicator (fun ω => Z ω (q : ℚ)) ω) C < 1 / ((n : ℝ) + 1)}) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq, pastT, Subtype.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h2, h3⟩, fun n => ?_⟩
        rw [run_eq hu] at h1
        obtain ⟨q, h4, h5, h6, h7, h8⟩ := (hit_iff (h.run ω) hu h2 h3 hC hne).1 h1 n
        refine ⟨q, h4, ⟨h5, h6⟩, h7, ?_⟩
        rwa [indicator_of_mem (show ω ∈ {ω | (q : ℝ) ∈ I ω} from h5)]
      · rintro ⟨⟨h2, h3⟩, h4⟩
        refine ⟨?_, h2, h3⟩
        rw [run_eq hu, hit_iff (h.run ω) hu h2 h3 hC hne]
        intro n
        obtain ⟨q, h5, ⟨h6, h7⟩, h8, h9⟩ := h4 n
        rw [indicator_of_mem (show ω ∈ {ω | (q : ℝ) ∈ I ω} from h6)] at h9
        exact ⟨q, h5, h6, h7, h8, h9⟩
    rw [e]
    refine @MeasurableSet.inter _ (J t) _ _ (past_const h u t) (@MeasurableSet.iInter _ _ (J t) _ _ fun n =>
      @MeasurableSet.iUnion _ _ (J t) _ _ fun q => h.mono q.2 _ ?_)
    refine @MeasurableSet.inter _ (J q) _ _ (past_const h u q) (@MeasurableSet.inter _ (J q) _ _ ?_ ?_)
    · exact ck_meas h q measurableSet_Iio
    · exact ((continuous_infDist_pt C).measurable.comp (h.pos q)) measurableSet_Iio
  exact ⟨mem_of_past h key, key⟩

/-- **Avoiding a closed set is known.** -/
theorem avoid_meas (h : Obs P J I Z) {C : Set ℂ} (hC : IsClosed C) (h0 : (0 : ℂ) ∉ C) (t : ℚ) :
    MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω ∧ Disjoint ((runPath (I ω) (Z ω)).track (ck (I ω) (Z ω) t).toNNReal) C} := by
  rcases C.eq_empty_or_nonempty with hne | hne
  · simp only [hne, disjoint_empty, and_true]; exact h.mem t
  have e : {ω | (t : ℝ) ∈ I ω ∧ Disjoint ((runPath (I ω) (Z ω)).track (ck (I ω) (Z ω) t).toNNReal) C} =
      {ω | (t : ℝ) ∈ I ω} ∩ ⋃ n : ℕ, ⋂ q : {q : ℚ // q ≤ t}, {ω | ((q : ℚ) : ℝ) ∈ I ω}ᶜ ∪
        {ω | 1 / ((n : ℝ) + 1) ≤ infDist ({ω | ((q : ℚ) : ℝ) ∈ I ω}.indicator (fun ω => Z ω (q : ℚ)) ω) C} := by
    ext ω
    have hr := h.run ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, Subtype.forall]
    refine and_congr_right fun ht => ?_
    have hX := run_valid hr
    have htr : ∀ q : ℚ, q ≤ t → (hq : (q : ℝ) ∈ I ω) → Z ω q ∈ (runPath (I ω) (Z ω)).track (ck (I ω) (Z ω) t).toNNReal :=
      fun q hqt hq => ⟨(ck (I ω) (Z ω) q).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal
        ((ck_mono hr).monotoneOn hq ht (by exact_mod_cast hqt))⟩, run_ck hr hq⟩
    constructor
    · intro hd
      have hK : IsCompact ((runPath (I ω) (Z ω)).track (ck (I ω) (Z ω) t).toNNReal) := isCompact_Icc.image hX.1
      have hKne : ((runPath (I ω) (Z ω)).track (ck (I ω) (Z ω) t).toNNReal).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt C).continuousOn
      have hpos : 0 < infDist z C := (hC.notMem_iff_infDist_pos hne).1 (disjoint_left.1 hd hz)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, fun q hq => ?_⟩
      by_cases hqI : (q : ℝ) ∈ I ω
      · right
        rw [indicator_of_mem (show ω ∈ {ω | (q : ℝ) ∈ I ω} from hqI)]
        exact hn.le.trans (hmin (htr q hq hqI))
      · exact Or.inl hqI
    · rintro ⟨n, hn⟩
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hmem
      rcases eq_or_lt_of_le (zero_le (a := u)) with hu0 | hu0
      · rw [← hu0, run_zero] at hmem; exact h0 hmem
      rw [run_eq hu0] at hmem
      have hkt : kp (I ω) (Z ω) u ≤ t := by
        rw [kp_le hr hu0 ht, ← Real.coe_toNNReal _ (ck_pos hr ht).le]; exact_mod_cast hu.2
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      -- a rational time just before the hit
      have h1 : IsOpen (I ω ∩ (fun r => infDist (Z ω r) C) ⁻¹' Iio (1 / ((n : ℝ) + 1))) :=
        open_pre hr ((continuous_infDist_pt C).comp_continuousOn hr.cont) isOpen_Iio
      have h2 : kp (I ω) (Z ω) u ∈ I ω ∩ (fun r => infDist (Z ω r) C) ⁻¹' Iio (1 / ((n : ℝ) + 1)) :=
        ⟨kp_mem hr hu0, by simp only [mem_preimage, mem_Iio]; rw [infDist_zero_of_mem hmem]; exact hp⟩
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h1 _ h2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show kp (I ω) (Z ω) u - δ < kp (I ω) (Z ω) u by linarith)
      have h3 := hb (a := (q : ℝ)) (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      rcases hn q (by exact_mod_cast hq2.le.trans hkt) with h4 | h4
      · exact h4 h3.1
      · rw [indicator_of_mem (show ω ∈ {ω | (q : ℝ) ∈ I ω} from h3.1)] at h4
        exact absurd h3.2 (not_lt.2 h4)
  rw [e]
  refine @MeasurableSet.inter _ (J t) _ _ (h.mem t) (@MeasurableSet.iUnion _ _ (J t) _ _ fun n =>
    @MeasurableSet.iInter _ _ (J t) _ _ fun q => h.mono q.2 _ ?_)
  exact @MeasurableSet.union _ (J q) _ _ (@MeasurableSet.compl _ _ (J q) (h.mem q))
    (((continuous_infDist_pt C).measurable.comp (h.pos q)) measurableSet_Ici)

end IGBlueprint.Lib.N29_8Fin
