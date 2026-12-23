import IGBlueprint.Lib.RepDiskUniq

/-!
# The clauses of 21.1 determine the joint law at a live word

Two joint laws with the same characters on the events of the path up to `s`, on `s < life`, for all
`s` (`data_eq_at`) are equal (`data_unique`). The path is replaced by its stop at the last dyadic time
of level `n` before the lifetime; on each value of that time the two laws agree by subtraction, and as
`n` grows the stopped path tends to the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical Function

namespace IGBlueprint.Lib.RepDisk

open InteractingSLE.Sec2.Assembly (dyad flr enc)
open InteractingSLE.Exist.Param12 (dyadUp lt_dyadUp tendsto_dyadUp)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_1Parts

/-- The two laws give the same characters on the event `S` of the path. -/
def Agree (P P' : Measure DiskPair) (S : Set Radial) : Prop :=
  ∀ φ : DiskTest, ∫ x in Prod.fst ⁻¹' S, cis (x.2 φ) ∂P = ∫ x in Prod.fst ⁻¹' S, cis (x.2 φ) ∂P'

theorem integrable_cis (P : Measure DiskPair) [IsFiniteMeasure P] (φ : DiskTest) :
    Integrable (fun x : DiskPair => cis (x.2 φ)) P :=
  (integrable_const (1 : ℝ)).mono' ((measurable_cis_apply φ).comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_cis _).le)

variable {P P' : Measure DiskPair} [IsFiniteMeasure P] [IsFiniteMeasure P']

theorem Agree.diff {S T : Set Radial} (hS : Agree P P' S) (hT : Agree P P' T) (hTm : MeasurableSet T)
    (hTS : T ⊆ S) : Agree P P' (S \ T) := fun φ => by
  rw [preimage_sdiff, setIntegral_sdiff (measurable_fst hTm) (integrable_cis P φ).integrableOn
      (preimage_mono hTS),
    setIntegral_sdiff (measurable_fst hTm) (integrable_cis P' φ).integrableOn (preimage_mono hTS),
    hS φ, hT φ]

theorem Agree.biUnion {T : Finset ℕ} {S : ℕ → Set Radial} (hS : ∀ i ∈ T, Agree P P' (S i))
    (hm : ∀ i ∈ T, MeasurableSet (S i)) (hd : (T : Set ℕ).Pairwise (Disjoint on S)) :
    Agree P P' (⋃ i ∈ T, S i) := fun φ => by
  have hd' : (T : Set ℕ).Pairwise (Disjoint on fun i => (Prod.fst ⁻¹' S i : Set DiskPair)) :=
    fun i hi j hj hij => (hd hi hj hij).preimage _
  simp only [preimage_iUnion]
  rw [integral_biUnion_finset T (fun i hi => measurable_fst (hm i hi)) hd'
      fun i _ => (integrable_cis P φ).integrableOn,
    integral_biUnion_finset T (fun i hi => measurable_fst (hm i hi)) hd'
      fun i _ => (integrable_cis P' φ).integrableOn]
  exact Finset.sum_congr rfl fun i hi => hS i hi φ

/-! ### The stopped path -/

/-- The code of the path stopped at `s`, with `s` as its lifetime. -/
def cut (s : ℝ≥0) (r : Radial) : RadialCode :=
  (enc fun u => r.W (min s u), fun i => enc fun u => r.V i (min s u), (s : ℝ≥0∞))

/-- The same code, read from the past up to `s`. -/
def cutPast (s : ℝ≥0) (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) : RadialCode :=
  (enc p.1, fun i => enc (p.2.1 i), (s : ℝ≥0∞))

theorem measurable_cutPast (s : ℝ≥0) : Measurable (cutPast s) := by
  have he : Measurable (enc : (ℝ≥0 → ℝ) → _) := IGBlueprint.Lib.OneStrong.measurable_enc
  exact (he.comp measurable_fst).prodMk ((Measurable.of_eval fun i =>
    he.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_const)

theorem cutPast_past (s : ℝ≥0) (r : Radial) : cutPast s (r.past s) = cut s r := rfl

theorem measurable_cut (s : ℝ≥0) : Measurable (cut s) :=
  (measurable_cutPast s).comp (measurable_pastRead s)

/-- The past up to `s`, read from the past up to a later time. -/
def shorten (s : ℝ≥0) (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :
    (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ :=
  (fun u => p.1 (min s u), fun i u => p.2.1 i (min s u), if p.2.2 ≤ s then p.2.2 else ⊤)

theorem measurable_shorten (s : ℝ≥0) : Measurable (shorten s) :=
  (Measurable.of_eval fun u => (measurable_pi_apply _).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
      (Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) measurable_snd.snd
        measurable_const))

theorem shorten_past {s t : ℝ≥0} (h : s ≤ t) (r : Radial) : shorten s (r.past t) = r.past s := by
  have hm (u : ℝ≥0) : min t (min s u) = min s u := min_eq_right ((min_le_left _ _).trans h)
  refine Prod.ext (funext fun u => by simp only [shorten, Radial.past, hm]) (Prod.ext
    (funext fun i => funext fun u => by simp only [shorten, Radial.past, hm]) ?_)
  have h' : (s : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 h
  simp only [shorten, Radial.past]
  by_cases h1 : r.life ≤ (t : ℝ≥0∞)
  · simp only [h1, ite_true]
  · have h2 : ¬r.life ≤ (s : ℝ≥0∞) := fun h3 => h1 (h3.trans h')
    simp [h1, h2]

/-! ### The last grid time before the lifetime -/

/-- The number of the last dyadic time of level `n` before the lifetime, at most `4 ^ n`. -/
def idx (n : ℕ) (r : Radial) : ℕ :=
  Nat.findGreatest (fun k => (dyad n k : ℝ≥0∞) < r.life) (4^n)

theorem measurable_idx (n : ℕ) : Measurable (idx n) :=
  measurable_findGreatest fun _ _ => measurableSet_lt measurable_const measurable_life

theorem dyad_mono (n : ℕ) : Monotone (dyad n) := fun i j h => by
  unfold dyad; gcongr

theorem dyad_zero (n : ℕ) : dyad n 0 = 0 := by simp [dyad]

theorem idx_lt {n : ℕ} {r : Radial} (h : 0 < r.life) : (dyad n (idx n r) : ℝ≥0∞) < r.life := by
  have h0 : ((dyad n 0 : ℝ≥0) : ℝ≥0∞) < r.life := by rw [dyad_zero]; exact_mod_cast h
  exact Nat.findGreatest_spec (P := fun k => (dyad n k : ℝ≥0∞) < r.life) (Nat.zero_le _) h0

/-- The value `k` of the grid index, as a difference of two events `s < life`. -/
theorem idx_eq_iff {n k : ℕ} {r : Radial} (h : 0 < r.life) (hk : k ≤ 4^n) :
    idx n r = k ↔ (dyad n k : ℝ≥0∞) < r.life ∧ ¬(k < 4^n ∧ (dyad n (k+1) : ℝ≥0∞) < r.life) := by
  constructor
  · rintro rfl
    refine ⟨idx_lt h, fun h' => ?_⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (idx n r)) h'.1 h'.2
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ (Nat.le_findGreatest hk h1)
    by_contra hlt
    have hlt : k + 1 ≤ idx n r := not_le.1 hlt
    refine h2 ⟨hlt.trans (Nat.findGreatest_le _), lt_of_le_of_lt ?_ (idx_lt (n := n) h)⟩
    exact ENNReal.coe_le_coe.2 (dyad_mono n hlt)

/-- The path stopped at the last grid time. -/
def gridCut (n : ℕ) (r : Radial) : RadialCode := cut (dyad n (idx n r)) r

theorem measurable_gridCut (n : ℕ) : Measurable (gridCut n) := by
  intro A hA
  have e : gridCut n ⁻¹' A = ⋃ k : ℕ, idx n ⁻¹' {k} ∩ cut (dyad n k) ⁻¹' A := by
    ext r
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · exact fun h => ⟨_, rfl, h⟩
    · rintro ⟨k, rfl, h⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun k =>
    (measurable_idx n (measurableSet_singleton k)).inter (measurable_cut _ hA)

/-- **The two laws agree on the events of the path stopped at the last grid time.** -/
theorem agree_grid (h : ∀ (s : ℝ≥0) B, MeasurableSet B →
      Agree P P' {r | r.past s ∈ B ∧ (s : ℝ≥0∞) < r.life})
    (n : ℕ) {A : Set RadialCode} (hA : MeasurableSet A) :
    Agree P P' {r | 0 < r.life ∧ gridCut n r ∈ A} := by
  let S (k : ℕ) : Set Radial := {r | cut (dyad n k) r ∈ A ∧ (dyad n k : ℝ≥0∞) < r.life}
  let T (k : ℕ) : Set Radial :=
    {r | k < 4^n ∧ cut (dyad n k) r ∈ A ∧ (dyad n (k+1) : ℝ≥0∞) < r.life}
  have hl (s : ℝ≥0) : MeasurableSet {r : Radial | (s : ℝ≥0∞) < r.life} :=
    measurableSet_lt measurable_const measurable_life
  have hSm (k : ℕ) : MeasurableSet (S k) := (measurable_cut _ hA).inter (hl _)
  have hTm (k : ℕ) : MeasurableSet (T k) :=
    (MeasurableSet.const _).inter ((measurable_cut _ hA).inter (hl _))
  have hd (k : ℕ) : (dyad n k : ℝ≥0∞) ≤ dyad n (k+1) :=
    ENNReal.coe_le_coe.2 (dyad_mono n (Nat.le_succ k))
  have hTS (k : ℕ) : T k ⊆ S k := fun r hr => ⟨hr.2.1, (hd k).trans_lt hr.2.2⟩
  have hSa (k : ℕ) : Agree P P' (S k) := h (dyad n k) (cutPast (dyad n k) ⁻¹' A)
    (measurable_cutPast _ hA)
  have hTa (k : ℕ) : Agree P P' (T k) := by
    by_cases hk : k < 4^n
    · have e : T k = {r | r.past (dyad n (k+1)) ∈
          shorten (dyad n k) ⁻¹' (cutPast (dyad n k) ⁻¹' A) ∧ (dyad n (k+1) : ℝ≥0∞) < r.life} := by
        ext r
        simp only [T, mem_ofPred_eq, hk, true_and, mem_preimage,
          shorten_past (dyad_mono n (Nat.le_succ k)), cutPast_past]
      rw [e]
      exact h _ _ (measurable_shorten _ (measurable_cutPast _ hA))
    · have e : T k = ∅ := by ext r; simp [T, hk]
      rw [e]; intro φ; simp
  have hmem {k : ℕ} (hk : k ≤ 4^n) (r : Radial) :
      r ∈ S k \ T k ↔ 0 < r.life ∧ idx n r = k ∧ gridCut n r ∈ A := by
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : 0 < r.life := (zero_le (a := (dyad n k : ℝ≥0∞))).trans_lt h1.2
      have hi : idx n r = k := (idx_eq_iff h0 hk).2 ⟨h1.2, fun h3 => h2 ⟨h3.1, h1.1, h3.2⟩⟩
      refine ⟨h0, hi, ?_⟩
      unfold gridCut; rw [hi]; exact h1.1
    · rintro ⟨h0, hi, h1⟩
      unfold gridCut at h1; rw [hi] at h1
      have := (idx_eq_iff h0 hk).1 hi
      exact ⟨⟨h1, this.1⟩, fun h3 => this.2 ⟨h3.1, h3.2.2⟩⟩
  have e : {r : Radial | 0 < r.life ∧ gridCut n r ∈ A} =
      ⋃ k ∈ Finset.range (4^n+1), S k \ T k := by
    ext r
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq, Finset.mem_range]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨idx n r, Nat.lt_succ_of_le (Nat.findGreatest_le _),
        (hmem (Nat.findGreatest_le _) r).2 ⟨h0, rfl, h1⟩⟩
    · rintro ⟨k, hk, h1⟩
      have := (hmem (Nat.le_of_lt_succ hk) r).1 h1
      exact ⟨this.1, this.2.2⟩
  rw [e]
  refine Agree.biUnion (fun k _ => (hSa k).diff (hTa k) (hTm k) (hTS k))
    (fun k _ => (hSm k).diff (hTm k)) fun i hi j hj hij => disjoint_left.2 fun r h1 h2 => hij ?_
  have h1 := (hmem (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) r).1 h1
  have h2 := (hmem (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) r).1 h2
  exact h1.2.1.symm.trans h2.2.1

/-! ### The limit -/

theorem tendsto_grid {r : Radial} (h : 0 < r.life) :
    Tendsto (fun n => (dyad n (idx n r) : ℝ≥0∞)) atTop (𝓝 r.life) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (idx_lt h).trans hb⟩
  lift b to ℝ≥0 using hb.ne_top
  have h1 : ∀ᶠ n in atTop, ((dyadUp n b : ℝ≥0) : ℝ≥0∞) < r.life :=
    ((ENNReal.continuous_coe.tendsto b).comp (tendsto_dyadUp b)).eventually (gt_mem_nhds hb)
  obtain ⟨m, hm⟩ := exists_nat_ge (b+1)
  filter_upwards [h1, eventually_ge_atTop m] with n hn hmn
  refine (ENNReal.coe_lt_coe.2 (lt_dyadUp n b)).trans_le (ENNReal.coe_le_coe.2 (dyad_mono n ?_))
  refine Nat.le_findGreatest ?_ hn
  have h2 : (b+1 : ℝ≥0) ≤ 2^n := by
    refine (hm.trans (Nat.cast_le.2 hmn)).trans ?_
    exact_mod_cast Nat.lt_two_pow_self.le
  have h3 : ((flr n b + 1 : ℕ) : ℝ≥0) ≤ ((4^n : ℕ) : ℝ≥0) := by
    have hf : ((flr n b : ℕ) : ℝ≥0) ≤ b * 2^n := Nat.floor_le zero_le
    push_cast
    calc (flr n b : ℝ≥0) + 1 ≤ b * 2^n + 1 * 2^n := by
          gcongr; rw [one_mul]; exact one_le_pow₀ one_le_two
      _ = (b+1) * 2^n := by ring
      _ ≤ 2^n * 2^n := by gcongr
      _ = 4^n := by rw [← mul_pow]; norm_num
  exact_mod_cast h3

/-- A path frozen after its lifetime is the limit of its stops at the grid times. -/
theorem tendsto_stop {f : ℝ≥0 → ℝ} (hf : Continuous f) {l : ℝ≥0∞}
    (hl : ∀ t : ℝ≥0, l ≤ t → f t = f l.toNNReal) {σ : ℕ → ℝ≥0}
    (hσ : Tendsto (fun n => (σ n : ℝ≥0∞)) atTop (𝓝 l)) (u : ℝ≥0) :
    Tendsto (fun n => f (min (σ n) u)) atTop (𝓝 (f u)) := by
  rcases lt_or_ge (u : ℝ≥0∞) l with h | h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.eventually (lt_mem_nhds h)] with n hn
    rw [min_eq_right (ENNReal.coe_lt_coe.1 hn).le]
  · have hne : l ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have h1 : Tendsto σ atTop (𝓝 l.toNNReal) := by
      rw [← ENNReal.tendsto_coe, ENNReal.coe_toNNReal hne]; exact hσ
    have h2 : Tendsto (fun n => min (σ n) u) atTop (𝓝 (min l.toNNReal u)) := h1.min tendsto_const_nhds
    have h3 : min l.toNNReal u = l.toNNReal :=
      min_eq_left (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]; exact h)
    rw [hl u h]
    rw [h3] at h2
    exact (hf.tendsto _).comp h2

theorem tendsto_gridCut {r : Radial} {a : CircleWord} (hr : r.frozen a) (h : 0 < r.life) :
    Tendsto (fun n => gridCut n r) atTop (𝓝 (encodeRadial r)) := by
  have hσ := tendsto_grid h
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ hσ)
  · exact tendsto_pi_nhds.2 fun m => tendsto_pi_nhds.2 fun k =>
      tendsto_stop hr.1 (fun t ht => (hr.2.2.2 t ht).1) hσ _
  · exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun m => tendsto_pi_nhds.2 fun k =>
      tendsto_stop (hr.2.1 i) (fun t ht => (hr.2.2.2 t ht).2 i) hσ _

theorem ae_frozen_pos {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed) :
    ∀ᵐ r ∂radial q μ a, r.frozen a ∧ 0 < r.life := by
  obtain ⟨Q, hQ, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  let : IsProbabilityMeasure Q := hQ
  rw [← hL]
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hX.2.2.2.2] with ω hω
  exact ⟨hω.1, (radial_life_pos_iff_not_killed hω (codeNoise_zero ω)).2 hk⟩

/-- **At a live word the data of 21.1 determine the joint law.** -/
theorem data_unique {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed)
    {P P' : Measure DiskPair} (hP : Data q b C a P) (hP' : Data q b C a P') : P = P' := by
  have := isProbabilityMeasure_radial (q := q) (μ := b/Real.sqrt q) hq ha
  have hprob {Q : Measure DiskPair} (hQ : Data q b C a Q) : IsProbabilityMeasure Q := by
    refine (Measure.isProbabilityMeasure_map_iff (μ := Q) measurable_fst.aemeasurable).1 ?_
    rw [hQ.1]; infer_instance
  have := hprob hP
  have := hprob hP'
  have hae {Q : Measure DiskPair} (hQ : Data q b C a Q) : ∀ᵐ x ∂Q, x.1.frozen a ∧ 0 < x.1.life := by
    refine ae_of_ae_map (p := fun r : Radial => r.frozen a ∧ 0 < r.life)
      measurable_fst.aemeasurable ?_
    rw [hQ.1]; exact ae_frozen_pos hq ha hk
  have hag (s : ℝ≥0) (B) (hB : MeasurableSet B) :
      Agree P P' {r | r.past s ∈ B ∧ (s : ℝ≥0∞) < r.life} := fun φ => by
    obtain ⟨F, hF⟩ := data_eq_at (b := b) (C := C) hq ha hk φ s
    rw [hF P hP B hB, hF P' hP' B hB]
  -- the laws of the stopped path with the field
  let G (n : ℕ) (x : DiskPair) : RadialCode × DiskField := (gridCut n x.1, x.2)
  have hG (n : ℕ) : Measurable (G n) :=
    ((measurable_gridCut n).comp measurable_fst).prodMk measurable_snd
  have hmap (n : ℕ) : P.map (G n) = P'.map (G n) := by
    have : IsFiniteMeasure (P.map (G n)) := Measure.isFiniteMeasure_map P (G n)
    have : IsFiniteMeasure (P'.map (G n)) := Measure.isFiniteMeasure_map P' (G n)
    refine pair_ext fun A hA φ => ?_
    have hm : Measurable fun y : RadialCode × DiskField => cis (y.2 φ) :=
      (measurable_cis_apply φ).comp measurable_snd
    rw [setIntegral_map (measurable_fst hA) hm.aestronglyMeasurable (hG n).aemeasurable,
      setIntegral_map (measurable_fst hA) hm.aestronglyMeasurable (hG n).aemeasurable]
    have he {Q : Measure DiskPair} (hQ : Data q b C a Q) : (G n ⁻¹' (Prod.fst ⁻¹' A) : Set DiskPair)
        =ᵐ[Q] Prod.fst ⁻¹' {r : Radial | 0 < r.life ∧ gridCut n r ∈ A} := by
      filter_upwards [hae hQ] with x hx
      exact propext ⟨fun h => ⟨hx.2, h⟩, fun h => h.2⟩
    rw [setIntegral_congr_set (he hP), setIntegral_congr_set (he hP')]
    exact agree_grid hag n hA φ
  refine pair_ext fun A hA φ => ?_
  -- the law of the whole path with one value of the field
  let E (x : DiskPair) : RadialCode × ℝ := (encodeRadial x.1, x.2 φ)
  have hφ : Measurable fun x : DiskPair => x.2 φ :=
    (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
  have hE : Measurable E := (measurable_encodeRadial.comp measurable_fst).prodMk hφ
  have hEe : P.map E = P'.map E := by
    have : IsFiniteMeasure (P.map E) := Measure.isFiniteMeasure_map P E
    have : IsFiniteMeasure (P'.map E) := Measure.isFiniteMeasure_map P' E
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map hE.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hE.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    have hgm (n : ℕ) : Measurable fun x : DiskPair => g (gridCut n x.1, x.2 φ) :=
      g.continuous.measurable.comp (((measurable_gridCut n).comp measurable_fst).prodMk hφ)
    have hlim {Q : Measure DiskPair} [IsFiniteMeasure Q] (hQ : Data q b C a Q) :
        Tendsto (fun n => ∫ x, g (gridCut n x.1, x.2 φ) ∂Q) atTop (𝓝 (∫ x, g (E x) ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun n => (hgm n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun x => g.norm_coe_le_norm _) ?_
      filter_upwards [hae hQ] with x hx
      exact (g.continuous.tendsto _).comp
        ((tendsto_gridCut hx.1 hx.2).prodMk_nhds tendsto_const_nhds)
    have heq (n : ℕ) : ∫ x, g (gridCut n x.1, x.2 φ) ∂P = ∫ x, g (gridCut n x.1, x.2 φ) ∂P' := by
      have hh : Measurable fun y : RadialCode × DiskField => g (y.1, y.2 φ) :=
        g.continuous.measurable.comp (measurable_fst.prodMk
          ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd))
      have := congrArg (fun m => ∫ y, g (y.1, y.2 φ) ∂m) (hmap n)
      rwa [integral_map (hG n).aemeasurable hh.aestronglyMeasurable,
        integral_map (hG n).aemeasurable hh.aestronglyMeasurable] at this
    refine tendsto_nhds_unique (hlim hP) ?_
    simp only [heq]
    exact hlim hP'
  have hB : MeasurableSet (Prod.fst ⁻¹' (decodeRadial ⁻¹' A) : Set (RadialCode × ℝ)) :=
    measurable_fst (measurable_decodeRadial hA)
  have hc : Measurable fun y : RadialCode × ℝ => cis y.2 := measurable_cis.comp measurable_snd
  have hfin {Q : Measure DiskPair} (hQ : Data q b C a Q) : ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂Q =
      ∫ y in Prod.fst ⁻¹' (decodeRadial ⁻¹' A), cis y.2 ∂Q.map E := by
    rw [setIntegral_map hB hc.aestronglyMeasurable hE.aemeasurable]
    refine setIntegral_congr_set ?_
    filter_upwards [hae hQ] with x hx
    have hd : decodeRadial (encodeRadial x.1) = x.1 := decodeRadial_encode ⟨hx.1.1, hx.1.2.1⟩
    refine propext ?_
    change x.1 ∈ A ↔ decodeRadial (encodeRadial x.1) ∈ A
    rw [hd]
  rw [hfin hP, hfin hP', hEe]

end IGBlueprint.Lib.RepDisk
