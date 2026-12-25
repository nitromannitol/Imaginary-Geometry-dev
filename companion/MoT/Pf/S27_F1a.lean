import MoT.LevTreeDef

/-!
# 27.F1, first part: the jumps of a path with right continuity and left limits are measurable functions of the path

`Det s t ε x` speaks of countably many values of `x` and says, for a càdlàg path, that there is a jump larger than `ε` in
`(s,t]`. With it: the number of such jumps, their times in order, their sizes, and the point measure of the jumps, as
measurable functions on the product space of paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S27_F1

/-! ## Near a time -/

lemma tendsto_left {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (r : ℝ≥0) : Tendsto x (𝓝[<] r) (𝓝 (Function.leftLim x r)) := by
  obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT r
  rcases eq_or_ne (𝓝[<] r) ⊥ with h | h
  · simp [h]
  · have : (𝓝[<] r).NeBot := ⟨h⟩
    rwa [leftLim_eq_of_tendsto hl]

lemma near {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (r : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ≥0, |(q : ℝ) - r| < δ →
      (q < r → |x q - Function.leftLim x r| < η) ∧ (r ≤ q → |x q - x r| < η) := by
  have h1 := (Metric.tendsto_nhdsWithin_nhds.1 (tendsto_left hx r)) η hη
  have h2 : Tendsto x (𝓝[≥] r) (𝓝 (x r)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r)
  obtain ⟨δ1, hδ1, H1⟩ := h1
  obtain ⟨δ2, hδ2, H2⟩ := (Metric.tendsto_nhdsWithin_nhds.1 h2) η hη
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact H1 h (hq.trans_le (min_le_left _ _))
  · exact H2 h (hq.trans_le (min_le_right _ _))

lemma abs_leftLim_sub_le {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {a s : ℝ≥0} (has : a < s) {l η : ℝ}
    (h : ∀ q ∈ Ioo a s, |x q - l| < η) : |Function.leftLim x s - l| ≤ η := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, has⟩
  refine le_of_tendsto (((tendsto_left hx s).sub_const l).abs) ?_
  filter_upwards [Ioo_mem_nhdsLT has] with q hq
  exact (h q hq).le

/-- Finitely many jumps of size larger than `ε` in a bounded interval. -/
lemma finite_jumps {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    {r : ℝ≥0 | r ≤ T ∧ ε < |jump x r|}.Finite := by
  by_contra hinf
  set f := Set.Infinite.natEmbedding _ hinf with hf
  have hmem : ∀ n, (f n).1 ∈ Icc 0 T := fun n => ⟨zero_le, (f n).2.1⟩
  obtain ⟨r, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  obtain ⟨δ, hδ, H⟩ := near hx r (half_pos hε)
  have hne : ∀ᶠ n in atTop, (f (φ n)).1 ≠ r := by
    have hinj : Function.Injective fun n => (f (φ n)).1 := fun a b h =>
      hφ.injective (f.injective (Subtype.ext h))
    have h2 : {n | (f (φ n)).1 = r}.Subsingleton := fun a ha b hb => hinj (ha.trans hb.symm)
    exact Nat.cofinite_eq_atTop ▸ h2.finite.eventually_cofinite_notMem
  have hclose : ∀ᶠ n in atTop, dist (f (φ n)).1 r < δ := Metric.tendsto_nhds.1 hlim δ hδ
  obtain ⟨n, hn1, hn2⟩ := (hne.and hclose).exists
  set s := (f (φ n)).1 with hs
  have hjump : ε < |jump x s| := (f (φ n)).2.2
  rw [NNReal.dist_eq] at hn2
  have hbound : ∀ l : ℝ, ∀ a b : ℝ≥0, a < s → s < b → (∀ q ∈ Ioo a b, |x q - l| < ε / 2) → False := by
    intro l a b has hsb h
    have h1 := abs_leftLim_sub_le hx has (l := l) (η := ε / 2) fun q hq => h q ⟨hq.1, hq.2.trans hsb⟩
    have h2 := h s ⟨has, hsb⟩
    refine absurd hjump (not_lt.2 ?_)
    calc |jump x s| = |(x s - l) - (Function.leftLim x s - l)| := by rw [jump]; congr 1; ring
      _ ≤ |x s - l| + |Function.leftLim x s - l| := abs_sub _ _
      _ ≤ ε := by linarith
  have hδ' := abs_lt.1 hn2
  rcases lt_or_gt_of_ne hn1 with hlt | hgt
  · rcases eq_or_ne s 0 with h0 | h0
    · have : jump x s = 0 := by
        rw [h0, jump, leftLim_eq_of_eq_bot, sub_self]
        rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]
      rw [this, abs_zero] at hjump
      exact absurd hjump (not_lt.2 hε.le)
    set d := δ.toNNReal with hd
    have hcd : (d : ℝ) = δ := Real.coe_toNNReal _ hδ.le
    have has : r - d < s := by
      rcases le_or_gt d r with h | h
      · rw [← NNReal.coe_lt_coe, NNReal.coe_sub h, hcd]
        linarith [hδ'.1]
      · rw [tsub_eq_zero_of_le h.le]
        exact pos_iff_ne_zero.2 h0
    refine hbound (Function.leftLim x r) (r - d) r has hlt fun q hq => ?_
    refine (H q ?_).1 hq.2
    have h1 := NNReal.coe_lt_coe.2 (lt_add_of_tsub_lt_right hq.1)
    have h2 : (q : ℝ) < r := NNReal.coe_lt_coe.2 hq.2
    rw [NNReal.coe_add, hcd] at h1
    rw [abs_lt]
    constructor <;> linarith
  · have hsb : s < (r + δ.toNNReal) := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
      linarith [hδ'.2]
    refine hbound (x r) r (r + δ.toNNReal) hgt hsb fun q hq => ?_
    refine (H q ?_).2 hq.1.le
    have h1 : (r : ℝ) < q := NNReal.coe_lt_coe.2 hq.1
    have h2 : (q : ℝ) < r + δ := by
      have := NNReal.coe_lt_coe.2 hq.2
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
    rw [abs_lt]
    constructor <;> linarith

/-! ## The test on countably many values -/

/-- The dyadic times up to `t`, and `t`. -/
def D (t : ℝ≥0) : Set ℝ≥0 := insert t (range (fun p : ℕ × ℕ => (p.1 : ℝ≥0) / 2 ^ p.2) ∩ Iic t)

lemma countable_D (t : ℝ≥0) : (D t).Countable := ((countable_range _).mono inter_subset_left).insert t

lemma le_of_mem_D {t q : ℝ≥0} (h : q ∈ D t) : q ≤ t := by
  rcases h with rfl | h
  exacts [le_rfl, h.2]

/-- There is a jump larger than `ε` in `(s,t]`, said with countably many values. -/
def Det (s t : ℝ≥0) (ε : ℝ) (x : ℝ≥0 → ℝ) : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, ∃ q ∈ D t, ∃ q' ∈ D t, s < q ∧ q < q' ∧ (q' : ℝ) - q < 1 / (m + 1) ∧ ε + 1 / (k + 1) < x q' - x q

lemma exists_dyadic {a b : ℝ≥0} (h : a < b) : ∃ q ∈ range (fun p : ℕ × ℕ => (p.1 : ℝ≥0) / 2 ^ p.2), a < q ∧ q < b := by
  have hab : (0 : ℝ) < b - a := sub_pos.2 (NNReal.coe_lt_coe.2 h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hab (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div_pow] at hn
  set k := ⌊(a : ℝ) * 2 ^ n⌋₊ + 1 with hk
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨(k : ℝ≥0) / 2 ^ n, ⟨(k, n), rfl⟩, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    push_cast
    rw [lt_div_iff₀ h2]
    have := Nat.lt_floor_add_one ((a : ℝ) * 2 ^ n)
    simpa [hk] using this
  · rw [← NNReal.coe_lt_coe]
    push_cast
    rw [div_lt_iff₀ h2]
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ a * 2 ^ n by positivity)
    have h4 : 1 < ((b : ℝ) - a) * 2 ^ n := (div_lt_iff₀ h2).1 hn
    have : (k : ℝ) = (⌊(a : ℝ) * 2 ^ n⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
    nlinarith

theorem det_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {s t : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) :
    Det s t ε x ↔ ∃ r ∈ Ioc s t, ε < jump x r := by
  constructor
  · rintro ⟨k, h⟩
    choose q hq q' hq' h1 h2 h3 h4 using h
    have hmem : ∀ m, q m ∈ Icc s t := fun m => ⟨(h1 m).le, le_of_mem_D (hq m)⟩
    obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hη : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨δ, hδ, H⟩ := near hx r (show (0 : ℝ) < 1 / (k + 1) / 4 by positivity)
    have hlim' : Tendsto (fun n => (q (φ n) : ℝ)) atTop (𝓝 (r : ℝ)) := (NNReal.tendsto_coe.2 hlim)
    have hlimq' : Tendsto (fun n => (q' (φ n) : ℝ)) atTop (𝓝 (r : ℝ)) := by
      have h0 : Tendsto (fun n => (q' (φ n) : ℝ) - q (φ n)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => sub_nonneg.2 (NNReal.coe_le_coe.2 (h2 _).le)) (fun n => (h3 _).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa using h0.add hlim'
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hlim' δ hδ).and (Metric.tendsto_nhds.1 hlimq' δ hδ)).exists
    rw [Real.dist_eq] at hn1 hn2
    have hd := h4 (φ n)
    have hqq := h2 (φ n)
    have A := H (q (φ n)) hn1
    have B := H (q' (φ n)) hn2
    have hcase : q (φ n) < r ∧ r ≤ q' (φ n) := by
      rcases lt_or_ge (q (φ n)) r with hl | hl
      · refine ⟨hl, not_lt.1 fun hl' => ?_⟩
        have e1 := abs_lt.1 (A.1 hl)
        have e2 := abs_lt.1 (B.1 hl')
        linarith [e1.1, e2.2]
      · have e1 := abs_lt.1 (A.2 hl)
        have e2 := abs_lt.1 (B.2 (hl.trans hqq.le))
        linarith [e1.1, e2.2]
    have e1 := abs_lt.1 (A.1 hcase.1)
    have e2 := abs_lt.1 (B.2 hcase.2)
    refine ⟨r, ⟨(h1 (φ n)).trans hcase.1, hr.2⟩, ?_⟩
    rw [jump]
    linarith [e1.1, e1.2, e2.1, e2.2]
  · rintro ⟨r, ⟨hsr, hrt⟩, hj⟩
    rw [jump] at hj
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hj)
    refine ⟨k, fun m => ?_⟩
    set η := (x r - Function.leftLim x r - ε - 1 / (k + 1)) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨δ, hδ, H⟩ := near hx r hη0
    set d : ℝ := min (δ / 2) (1 / (2 * (m + 1))) with hd
    have hd0 : 0 < d := lt_min (half_pos hδ) (by positivity)
    set d' : ℝ≥0 := d.toNNReal with hd'
    have hd'0 : 0 < d' := Real.toNNReal_pos.2 hd0
    have hcd : (d' : ℝ) = d := Real.coe_toNNReal _ hd0.le
    have hr0 : 0 < r := lt_of_le_of_lt zero_le hsr
    obtain ⟨q, hqd, hq1, hq2⟩ := exists_dyadic (show max s (r - d') < r from max_lt hsr (tsub_lt_self hr0 hd'0))
    have hqs : s < q := (le_max_left _ _).trans_lt hq1
    have hqD : q ∈ D t := Or.inr ⟨hqd, hq2.le.trans hrt⟩
    have hqr : (r : ℝ) - d < q := by
      have h1 : r - d' < q := (le_max_right _ _).trans_lt hq1
      have h2 : r < q + d' := lt_add_of_tsub_lt_right h1
      have := NNReal.coe_lt_coe.2 h2
      push_cast at this
      linarith
    obtain ⟨q', hq'D, hrq', hq'r⟩ : ∃ q' ∈ D t, r ≤ q' ∧ (q' : ℝ) < r + d := by
      rcases eq_or_lt_of_le hrt with h | h
      · exact ⟨t, Or.inl rfl, h.le, by rw [h]; linarith⟩
      · obtain ⟨q', hq'd, h1, h2⟩ := exists_dyadic (show r < min t (r + d') from lt_min h (lt_add_of_pos_right r hd'0))
        refine ⟨q', Or.inr ⟨hq'd, (h2.trans_le (min_le_left _ _)).le⟩, h1.le, ?_⟩
        have := NNReal.coe_lt_coe.2 (h2.trans_le (min_le_right _ _))
        push_cast at this
        linarith
    have hqlt : (q : ℝ) < r := NNReal.coe_lt_coe.2 hq2
    have hrq'' : (r : ℝ) ≤ q' := NNReal.coe_le_coe.2 hrq'
    have hdδ : d ≤ δ / 2 := min_le_left _ _
    have hdm : d ≤ 1 / (2 * (m + 1)) := min_le_right _ _
    have e1 := abs_lt.1 ((H q (by rw [abs_lt]; constructor <;> linarith)).1 hq2)
    have e2 := abs_lt.1 ((H q' (by rw [abs_lt]; constructor <;> linarith)).2 hrq')
    refine ⟨q, hqD, q', hq'D, hqs, hq2.trans_le hrq', ?_, ?_⟩
    · have : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1)) = 1 / (m + 1) := by field_simp; ring
      linarith
    · have : 2 * η = x r - Function.leftLim x r - ε - 1 / (k + 1) := by rw [hη]; ring
      linarith [e1.2, e2.1]

lemma measurableSet_det {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ε : ℝ}
    (hY : ∀ q ≤ t, Measurable[m] (Y q)) : MeasurableSet[m] {ω | Det s t ε fun q => Y q ω} := by
  have e : {ω | Det s t ε fun q => Y q ω} = ⋃ k : ℕ, ⋂ n : ℕ, ⋃ q ∈ D t, ⋃ q' ∈ D t,
      {ω | s < q ∧ q < q' ∧ (q' : ℝ) - q < 1 / (n + 1) ∧ ε + 1 / (k + 1) < Y q' ω - Y q ω} := by
    ext ω
    simp only [Det, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => MeasurableSet.biUnion (countable_D t) fun q hq =>
    MeasurableSet.biUnion (countable_D t) fun q' hq' => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_))
  exact measurableSet_lt measurable_const ((hY q' (le_of_mem_D hq')).sub (hY q (le_of_mem_D hq)))

/-! ## The number of jumps -/

lemma measurable_iSup_enat {α ι : Type*} [Countable ι] {m : MeasurableSpace α} {F : ι → α → ℕ∞}
    (hF : ∀ i, Measurable (F i)) : Measurable fun x => ⨆ i, F i x := by
  refine ENat.measurable_iff.2 fun n => ?_
  have hle : ∀ k : ℕ∞, MeasurableSet {x | ⨆ i, F i x ≤ k} := fun k => by
    simp only [iSup_le_iff, setOf_forall]
    exact .iInter fun i => hF i (MeasurableSet.of_discrete (s := Iic k))
  cases n with
  | zero =>
    have e : (fun x => ⨆ i, F i x) ⁻¹' {((0 : ℕ) : ℕ∞)} = {x | ⨆ i, F i x ≤ 0} := by
      ext x; simp only [Nat.cast_zero, mem_preimage, mem_singleton_iff, mem_ofPred_eq, nonpos_iff_eq_zero]
    rw [e]
    exact hle 0
  | succ n =>
    have e : (fun x => ⨆ i, F i x) ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
        {x | ⨆ i, F i x ≤ (n + 1 : ℕ)} \ {x | ⨆ i, F i x ≤ (n : ℕ)} := by
      ext x
      have : ((n : ℕ) : ℕ∞) < ⨆ i, F i x ↔ ((n + 1 : ℕ) : ℕ∞) ≤ ⨆ i, F i x := by
        rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.coe_ne_top n)]
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, not_le, this]
      exact le_antisymm_iff
    rw [e]
    exact (hle _).diff (hle _)

open Classical in
/-- The number of cells of level `m` of `(0,t]` with a jump larger than `ε`. -/
def cells (ε : ℝ) (t : ℝ≥0) (m : ℕ) (x : ℝ≥0 → ℝ) : ℕ :=
  ((Finset.range (2 ^ m)).filter fun i : ℕ => Det (t * i / 2 ^ m) (t * (i + 1 : ℕ) / 2 ^ m) ε x).card

/-- The number of jumps larger than `ε` in `(0,t]`, said with countably many values. -/
def cnt (ε : ℝ) (t : ℝ≥0) (x : ℝ≥0 → ℝ) : ℕ∞ := ⨆ m, (cells ε t m x : ℕ∞)

/-- The times of the jumps larger than `ε` in `(0,t]`. -/
def big (ε : ℝ) (t : ℝ≥0) (x : ℝ≥0 → ℝ) : Set ℝ≥0 := {r | r ∈ Ioc 0 t ∧ ε < jump x r}

lemma finite_big {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) : (big ε t x).Finite :=
  (finite_jumps hx hε t).subset fun _ h => ⟨h.1.2, h.2.trans_le (le_abs_self _)⟩

lemma cell_le (t : ℝ≥0) {m i : ℕ} (hi : i < 2 ^ m) : t * (i + 1 : ℕ) / 2 ^ m ≤ t := by
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt hi) t

theorem cnt_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) : cnt ε t x = (big ε t x).encard := by
  classical
  have hfin := finite_big hx hε t
  set F := hfin.toFinset with hF
  have hFmem : ∀ r, r ∈ F ↔ r ∈ Ioc 0 t ∧ ε < jump x r := fun r => hfin.mem_toFinset
  rw [hfin.encard_eq_coe_toFinset_card]
  have hex : ∀ (m i : ℕ), Det (t * i / 2 ^ m) (t * (i + 1 : ℕ) / 2 ^ m) ε x ↔
      ∃ r ∈ Ioc (t * i / 2 ^ m) (t * (i + 1 : ℕ) / 2 ^ m), ε < jump x r := fun m i => det_iff hx hε.le
  have hle : ∀ m, cells ε t m x ≤ F.card := by
    intro m
    set I := (Finset.range (2 ^ m)).filter fun i : ℕ => Det (t * i / 2 ^ m) (t * (i + 1 : ℕ) / 2 ^ m) ε x with hI
    have h1 : ∀ i ∈ I, ∃ r ∈ Ioc (t * i / 2 ^ m) (t * (i + 1 : ℕ) / 2 ^ m), ε < jump x r := fun i hi =>
      (hex m i).1 (Finset.mem_filter.1 hi).2
    choose! g hg hgj using h1
    refine Finset.card_le_card_of_injOn g (fun i hi => ?_) fun i hi j hj hij => ?_
    · have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      exact (hFmem _).2 ⟨⟨lt_of_le_of_lt zero_le (hg i hi).1, (hg i hi).2.trans (cell_le t hi')⟩, hgj i hi⟩
    · have key : ∀ i ∈ I, ∀ j ∈ I, i < j → g i ≠ g j := by
        intro i hi j hj h e
        have h2 : t * (i + 1 : ℕ) / 2 ^ m ≤ t * j / 2 ^ m := by
          gcongr
          exact_mod_cast Nat.succ_le_of_lt h
        exact absurd ((hg i hi).2.trans h2) (not_le.2 (e ▸ (hg j hj).1))
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (key i hi j hj h)
      · exact h
      · exact absurd hij.symm (key j hj i hi h)
  have hge : ∃ m, F.card ≤ cells ε t m x := by
    have hsep : ∀ᶠ m : ℕ in atTop, ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' → (t : ℝ) / 2 ^ m < |(r : ℝ) - r'| := by
      refine (Finset.eventually_all F).2 fun r _ => (Finset.eventually_all F).2 fun r' _ => ?_
      rcases eq_or_ne r r' with h | h
      · exact Eventually.of_forall fun _ h' => absurd h h'
      have h1 : Tendsto (fun m : ℕ => (t : ℝ) / 2 ^ m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h2 : 0 < |(r : ℝ) - r'| := abs_pos.2 (sub_ne_zero.2 (NNReal.coe_injective.ne h))
      filter_upwards [h1.eventually (gt_mem_nhds h2)] with m hm _ using hm
    obtain ⟨m, hm⟩ := hsep.exists
    refine ⟨m, ?_⟩
    have hcell : ∀ r ∈ F, ∃ i : ℕ, i < 2 ^ m ∧ r ∈ Ioc (t * i / 2 ^ m) (t * (i + 1 : ℕ) / 2 ^ m) := by
      intro r hr
      obtain ⟨⟨hr0, hrt⟩, -⟩ := (hFmem r).1 hr
      have ht0 : 0 < t := hr0.trans_le hrt
      have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
      set c := ⌈r * 2 ^ m / t⌉₊ with hc
      have hc0 : 0 < c := Nat.ceil_pos.2 (div_pos (mul_pos hr0 h2) ht0)
      have hc1 : ((c - 1 : ℕ) : ℝ≥0) < r * 2 ^ m / t := Nat.lt_ceil.1 (Nat.sub_lt hc0 one_pos)
      have hc2 : r * 2 ^ m / t ≤ c := Nat.le_ceil _
      have hc3 : c ≤ 2 ^ m := by
        refine Nat.ceil_le.2 ((div_le_iff₀ ht0).2 ?_)
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ m : ℝ≥0)]
        exact mul_le_mul_left hrt _
      refine ⟨c - 1, lt_of_lt_of_le (Nat.sub_lt hc0 one_pos) hc3, ?_, ?_⟩
      · rw [div_lt_iff₀ h2, mul_comm]
        exact (lt_div_iff₀ ht0).1 hc1
      · have e : c - 1 + 1 = c := by lia
        rw [e, le_div_iff₀ h2, mul_comm t]
        exact (div_le_iff₀ ht0).1 hc2
    choose! g hg hgc using hcell
    refine Finset.card_le_card_of_injOn g (fun r hr => ?_) fun r hr r' hr' e => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (hg r hr), (hex m _).2 ⟨r, hgc r hr, ((hFmem r).1 hr).2⟩⟩
    · by_contra hne
      have h1 := hgc r hr
      have h2 := hgc r' hr'
      rw [← e] at h2
      refine absurd (hm r hr r' hr' hne) (not_lt.2 ?_)
      have hw : ((t * (g r + 1 : ℕ) / 2 ^ m : ℝ≥0) : ℝ) = ((t * (g r) / 2 ^ m : ℝ≥0) : ℝ) + (t : ℝ) / 2 ^ m := by
        push_cast
        ring
      have a1 := NNReal.coe_lt_coe.2 h1.1
      have a2 := NNReal.coe_le_coe.2 h1.2
      have a3 := NNReal.coe_lt_coe.2 h2.1
      have a4 := NNReal.coe_le_coe.2 h2.2
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨m, hm⟩ := hge
  refine le_antisymm (iSup_le fun m => by exact_mod_cast hle m) ?_
  exact le_trans (by exact_mod_cast hm) (le_iSup (fun m => (cells ε t m x : ℕ∞)) m)

lemma measurable_cnt {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ε : ℝ}
    (hY : ∀ q ≤ t, Measurable[m] (Y q)) : Measurable[m] fun ω => cnt ε t fun q => Y q ω := by
  classical
  refine measurable_iSup_enat fun n => ?_
  have h1 : Measurable[m] fun ω => cells ε t n fun q => Y q ω := by
    simp only [cells, Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun i hi => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_det fun q hq => hY q (hq.trans (cell_le t (Finset.mem_range.1 hi)))
  exact (measurable_from_nat (f := fun k : ℕ => (k : ℕ∞))).comp h1

/-! ## Times and sizes of the jumps, and their point measure -/

/-- The level `1/(j+1)`. -/
def lev (j : ℕ) : ℝ := 1 / (j + 1)

lemma lev_pos (j : ℕ) : 0 < lev j := Nat.one_div_pos_of_nat

/-- The sizes of band `j`: `(1,∞)` for `j = 0`, else `(1/(j+1), 1/j]`. -/
def band (j : ℕ) : Set ℝ := {z | lev j < z ∧ (j = 0 ∨ z ≤ 1 / j)}

lemma measurableSet_band (j : ℕ) : MeasurableSet (band j) :=
  measurableSet_Ioi.inter ((MeasurableSet.const _).union measurableSet_Iic)

lemma exists_band {z : ℝ} (hz : 0 < z) : ∃ j, z ∈ band j := by
  classical
  have h : ∃ j, lev j < z := exists_nat_one_div_lt hz
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  by_cases h0 : Nat.find h = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have h1 := Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
  rw [not_lt, lev, Nat.cast_pred (Nat.pos_of_ne_zero h0), sub_add_cancel] at h1
  exact h1

lemma band_unique {z : ℝ} {j k : ℕ} (hj : z ∈ band j) (hk : z ∈ band k) : j = k := by
  have key : ∀ j k : ℕ, j < k → z ∈ band j → z ∈ band k → False := by
    intro j k h hj hk
    have h1 : z ≤ 1 / k := hk.2.resolve_left (by lia)
    have h2 : (1 : ℝ) / k ≤ lev j :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_of_lt h)
    exact absurd hj.1 (not_lt.2 (h1.trans h2))
  rcases lt_trichotomy j k with h | h | h
  exacts [(key j k h hj hk).elim, h, (key k j h hk hj).elim]

/-- The time of the `n`-th (from `0`) jump larger than `ε`. -/
def tm (ε : ℝ) (n : ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 :=
  (⨅ q : ℚ≥0, if ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε (q : ℝ≥0) x then ((q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal

/-- The size of the jump at time `tm ε n`. -/
def sz (ε : ℝ) (n : ℕ) (x : ℝ≥0 → ℝ) : ℝ :=
  limUnder atTop fun m : ℕ =>
    x ((⌈tm ε n x * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) - x (((⌈tm ε n x * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m)

lemma measurable_eval (q : ℝ≥0) : Measurable fun x : ℝ≥0 → ℝ => x q := measurable_pi_apply q

lemma measurable_cnt' (ε : ℝ) (t : ℝ≥0) : Measurable (cnt ε t) :=
  measurable_cnt (Y := fun q (x : ℝ≥0 → ℝ) => x q) fun q _ => measurable_eval q

lemma measurable_tm (ε : ℝ) (n : ℕ) : Measurable (tm ε n) := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const)
  exact measurable_cnt' ε _ (MeasurableSet.of_discrete (s := Ici ((n + 1 : ℕ) : ℕ∞)))

lemma measurable_sz (ε : ℝ) (n : ℕ) : Measurable (sz ε n) := by
  refine (StronglyMeasurable.limUnder fun m : ℕ => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun p : ℕ × (ℝ≥0 → ℝ) => p.2 ((p.1 : ℝ≥0) / 2 ^ m) :=
    measurable_from_prod_countable_right fun k => measurable_eval ((k : ℝ≥0) / 2 ^ m)
  have hc : Measurable fun x : ℝ≥0 → ℝ => ⌈tm ε n x * 2 ^ m⌉₊ := ((measurable_tm ε n).mul_const _).nat_ceil
  have h1 : Measurable fun x : ℝ≥0 → ℝ => x ((⌈tm ε n x * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) := h.comp (hc.prodMk measurable_id)
  have h2 : Measurable fun x : ℝ≥0 → ℝ => x (((⌈tm ε n x * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m) :=
    h.comp (((measurable_from_nat (f := fun k : ℕ => k - 1)).comp hc).prodMk measurable_id)
  exact h1.sub h2

/-- The total number of jumps larger than `ε`. -/
def total (ε : ℝ) (x : ℝ≥0 → ℝ) : ℕ∞ := ⨆ k : ℕ, cnt ε k x

/-- The index `(j,n)` stands for a jump: there is an `n`-th jump above `lev j`, and it lies in band `j`. -/
def idx (x : ℝ≥0 → ℝ) : Set (ℕ × ℕ) := {p | ((p.2 + 1 : ℕ) : ℕ∞) ≤ total (lev p.1) x ∧ sz (lev p.1) p.2 x ∈ band p.1}

lemma measurableSet_idx (p : ℕ × ℕ) : MeasurableSet {x : ℝ≥0 → ℝ | p ∈ idx x} := by
  refine (measurable_iSup_enat (fun k : ℕ => measurable_cnt' _ _)
    (MeasurableSet.of_discrete (s := Ici ((p.2 + 1 : ℕ) : ℕ∞)))).inter ?_
  exact (measurable_sz _ _) (measurableSet_band _)

/-- The point measure of the jumps, as a measurable function of the path. -/
def Psi (x : ℝ≥0 → ℝ) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun p : ℕ × ℕ => {x | p ∈ idx x}.indicator (fun x => Measure.dirac (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x)) x

lemma Psi_apply (x : ℝ≥0 → ℝ) {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) :
    Psi x A = ∑' p : ℕ × ℕ, {x | p ∈ idx x}.indicator
      (fun x => A.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x)) x := by
  rw [Psi, Measure.sum_apply _ hA]
  refine tsum_congr fun p => ?_
  by_cases h : x ∈ {x | p ∈ idx x}
  · rw [indicator_of_mem h, indicator_of_mem h, Measure.dirac_apply' _ hA]
  · rw [indicator_of_notMem h, indicator_of_notMem h, Measure.coe_zero, Pi.zero_apply]

theorem measurable_Psi : Measurable Psi := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [Psi_apply _ hA]
  refine Measurable.tsum fun p => Measurable.indicator ?_ (measurableSet_idx p)
  exact (measurable_one.indicator hA).comp ((measurable_tm _ _).prodMk (measurable_sz _ _))

/-! ## On a path with left limits -/

section cadlag

variable {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
include hx

omit hx in
lemma jump_zero : jump x 0 = 0 := by
  rw [jump, leftLim_eq_of_eq_bot, sub_self]
  rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]

omit hx in
lemma pos_of_jump {r : ℝ≥0} (h : jump x r ≠ 0) : 0 < r :=
  pos_iff_ne_zero.2 fun h0 => h (h0 ▸ jump_zero)

/-- The `n`-th jump above `ε`, when there is one. -/
lemma exists_nth {ε : ℝ} (hε : 0 < ε) {n : ℕ} (h : ((n + 1 : ℕ) : ℕ∞) ≤ total ε x) :
    ∃ r, 0 < r ∧ ε < jump x r ∧ (big ε r x).encard = (n + 1 : ℕ) ∧ tm ε n x = r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε k x := by
    by_contra hne
    push Not at hne
    have h1 : total ε x ≤ (n : ℕ∞) := iSup_le fun k => by
      have := hne k
      rw [Nat.cast_add, Nat.cast_one] at this
      exact Order.le_of_lt_add_one this
    have h2 := h.trans h1
    rw [Nat.cast_le] at h2
    lia
  rw [cnt_eq hx hε] at hk
  have hfin := finite_big hx hε (k : ℝ≥0)
  set F := hfin.toFinset with hF
  have hcard : n + 1 ≤ F.card := by
    rw [hfin.encard_eq_coe_toFinset_card] at hk
    exact_mod_cast hk
  set e := F.orderEmbOfFin rfl with he
  set r := e ⟨n, hcard⟩ with hr
  have hrF : r ∈ F := F.orderEmbOfFin_mem rfl _
  have hr' := hfin.mem_toFinset.1 hrF
  have hbig : big ε r x = (Finset.univ.image fun i : Fin (n + 1) => e (Fin.castLE hcard i) : Set ℝ≥0) := by
    ext s
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
    constructor
    · intro hs
      have hsF : s ∈ F := hfin.mem_toFinset.2 ⟨⟨hs.1.1, hs.1.2.trans hr'.1.2⟩, hs.2⟩
      have : s ∈ range e := by rw [he, Finset.range_orderEmbOfFin]; exact hsF
      obtain ⟨i, rfl⟩ := this
      have hi : i ≤ ⟨n, hcard⟩ := e.le_iff_le.1 hs.1.2
      exact ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      have h1 := hfin.mem_toFinset.1 (F.orderEmbOfFin_mem rfl (Fin.castLE hcard i))
      exact ⟨⟨h1.1.1, e.le_iff_le.2 (Fin.le_def.2 (Nat.lt_succ_iff.1 i.2))⟩, h1.2⟩
  have henc : (big ε r x).encard = (n + 1 : ℕ) := by
    rw [hbig, encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    exact e.injective.comp (Fin.castLE_injective hcard)
  refine ⟨r, hr'.1.1, hr'.2, henc, ?_⟩
  -- the infimum over rational times
  have hiff : ∀ q : ℚ≥0, ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε (q : ℝ≥0) x ↔ r ≤ (q : ℝ≥0) := by
    intro q
    rw [cnt_eq hx hε]
    constructor
    · intro hq
      by_contra hlt
      rw [not_le] at hlt
      have hsub : big ε (q : ℝ≥0) x ⊂ big ε r x := by
        refine ⟨fun s hs => ⟨⟨hs.1.1, hs.1.2.trans hlt.le⟩, hs.2⟩, fun h => ?_⟩
        exact absurd (h ⟨⟨hr'.1.1, le_rfl⟩, hr'.2⟩ : r ∈ big ε (q : ℝ≥0) x).1.2 (not_le.2 hlt)
      have := (finite_big hx hε (q : ℝ≥0)).encard_lt_encard hsub
      rw [henc] at this
      exact absurd hq (not_le.2 this)
    · intro hq
      rw [← henc]
      exact encard_le_encard fun s hs => ⟨⟨hs.1.1, hs.1.2.trans hq⟩, hs.2⟩
  have hinf : (⨅ q : ℚ≥0, if ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε (q : ℝ≥0) x then ((q : ℝ≥0) : ℝ≥0∞) else ⊤) = r := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => ?_) (le_iInf fun q => ?_)
    · obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
      rw [ENNReal.coe_lt_coe] at hc1
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ≥0, r < (q : ℝ≥0) ∧ (q : ℝ≥0) < c := by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hc1)
        have hq0 : 0 ≤ q := by
          have : (0 : ℝ) ≤ q := r.coe_nonneg.trans hq1.le
          exact_mod_cast this
        have hcast : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := by
          have h := congrArg (fun z : ℚ => (z : ℝ)) (Rat.coe_toNNRat q hq0)
          simp only [Rat.cast_nnratCast] at h
          exact h
        refine ⟨q.toNNRat, ?_, ?_⟩
        · rw [← NNReal.coe_lt_coe, hcast]; exact hq1
        · rw [← NNReal.coe_lt_coe, hcast]; exact hq2
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ((hiff q).2 hq1.le)]
      exact (ENNReal.coe_le_coe.2 hq2.le).trans hc2.le
    · split_ifs with h
      · exact ENNReal.coe_le_coe.2 ((hiff q).1 h)
      · exact le_top
  rw [tm, hinf, ENNReal.toNNReal_coe]

lemma tendsto_cell {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun m : ℕ => x ((⌈r * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) - x (((⌈r * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m)) atTop
      (𝓝 (jump x r)) := by
  set a : ℕ → ℝ≥0 := fun m => (⌈r * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m with ha
  set b : ℕ → ℝ≥0 := fun m => ((⌈r * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m with hb
  have h2 : ∀ m : ℕ, (0 : ℝ≥0) < 2 ^ m := fun m => by positivity
  have hc : ∀ m : ℕ, 0 < ⌈r * 2 ^ m⌉₊ := fun m => Nat.ceil_pos.2 (mul_pos hr (h2 m))
  have har : ∀ m, r ≤ a m := fun m => (le_div_iff₀ (h2 m)).2 (Nat.le_ceil _)
  have hbr : ∀ m, b m < r := fun m => (div_lt_iff₀ (h2 m)).2 (Nat.lt_ceil.1 (Nat.sub_lt (hc m) one_pos))
  have hab : ∀ m, a m = b m + 1 / 2 ^ m := by
    intro m
    have h1 : (((⌈r * 2 ^ m⌉₊ - 1 : ℕ)) : ℝ≥0) + 1 = (⌈r * 2 ^ m⌉₊ : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (hc m)
    simp only [ha, hb]
    rw [← add_div, h1]
  have h0 : Tendsto (fun m : ℕ => (1 : ℝ≥0) / 2 ^ m) atTop (𝓝 0) := by
    have := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0) < 1 by
      rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two)
    simpa only [one_div_pow] using this
  have halim : Tendsto a atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun m => r + 1 / 2 ^ m) ?_ har fun m => ?_
    · simpa using h0.const_add r
    · rw [hab m]
      exact add_le_add_left (hbr m).le _
  have hblim : Tendsto b atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m => r - 1 / 2 ^ m) ?_ tendsto_const_nhds (fun m => ?_)
      fun m => (hbr m).le
    · simpa using (tendsto_const_nhds (x := r)).sub h0
    · refine tsub_le_iff_right.2 ?_
      rw [← hab m]
      exact har m
  have h3 : Tendsto (fun m => x (a m)) atTop (𝓝 (x r)) := by
    have h4 : Tendsto x (𝓝[≥] r) (𝓝 (x r)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r)
    exact h4.comp (tendsto_nhdsWithin_iff.2 ⟨halim, Eventually.of_forall har⟩)
  have h5 : Tendsto (fun m => x (b m)) atTop (𝓝 (Function.leftLim x r)) :=
    (tendsto_left hx r).comp (tendsto_nhdsWithin_iff.2 ⟨hblim, Eventually.of_forall hbr⟩)
  exact h3.sub h5

lemma sz_eq {ε : ℝ} {n : ℕ} {r : ℝ≥0} (hr : 0 < r) (h : tm ε n x = r) : sz ε n x = jump x r := by
  rw [sz, h]
  exact (tendsto_cell hx hr).limUnder_eq

/-- `Psi` is the point measure of the upward jumps. -/
theorem Psi_eq : Psi x = markMeasure (jumps x) (jump x) := by
  have key : ∀ p : ℕ × ℕ, p ∈ idx x → ∃ r, 0 < r ∧ tm (lev p.1) p.2 x = r ∧ sz (lev p.1) p.2 x = jump x r ∧
      jump x r ∈ band p.1 ∧ (big (lev p.1) r x).encard = (p.2 + 1 : ℕ) := by
    intro p hp
    obtain ⟨r, hr0, -, henc, htm⟩ := exists_nth hx (lev_pos p.1) hp.1
    have hsz := sz_eq hx hr0 htm
    exact ⟨r, hr0, htm, hsz, hsz ▸ hp.2, henc⟩
  have hjump : ∀ p : idx x, tm (lev p.1.1) p.1.2 x ∈ jumps x := by
    intro p
    obtain ⟨r, -, h1, -, h3, -⟩ := key p.1 p.2
    rw [h1]
    exact (lev_pos _).trans h3.1
  let f : idx x → jumps x := fun p => ⟨tm (lev p.1.1) p.1.2 x, hjump p⟩
  have hinj : Function.Injective f := by
    intro p p' h
    obtain ⟨r, -, h1, -, h3, h4⟩ := key p.1 p.2
    obtain ⟨r', -, h1', -, h3', h4'⟩ := key p'.1 p'.2
    have hrr : r = r' := by rw [← h1, ← h1']; exact congrArg Subtype.val h
    subst hrr
    have hj : p.1.1 = p'.1.1 := band_unique h3 h3'
    have hn : p.1.2 = p'.1.2 := by
      rw [hj, h4'] at h4
      exact_mod_cast (Nat.succ_injective (by exact_mod_cast h4 : p'.1.2 + 1 = p.1.2 + 1)).symm
    exact Subtype.ext (Prod.ext hj hn)
  have hsurj : Function.Surjective f := by
    rintro ⟨r, hr⟩
    have hrj : 0 < jump x r := hr
    have hr0 : 0 < r := pos_of_jump hrj.ne'
    obtain ⟨j, hj⟩ := exists_band hrj
    have hrbig : r ∈ big (lev j) r x := ⟨⟨hr0, le_rfl⟩, hj.1⟩
    have hfin := finite_big hx (lev_pos j) r
    have hne : hfin.toFinset.card ≠ 0 := Finset.card_ne_zero.2 ⟨r, hfin.mem_toFinset.2 hrbig⟩
    set n := hfin.toFinset.card - 1 with hn
    have henc : (big (lev j) r x).encard = (n + 1 : ℕ) := by
      rw [hfin.encard_eq_coe_toFinset_card, hn, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
    have htot : ((n + 1 : ℕ) : ℕ∞) ≤ total (lev j) x := by
      obtain ⟨k, hk⟩ := exists_nat_ge r
      refine le_trans ?_ (le_iSup (fun k : ℕ => cnt (lev j) k x) k)
      rw [cnt_eq hx (lev_pos j), ← henc]
      exact encard_le_encard fun s hs => ⟨⟨hs.1.1, hs.1.2.trans hk⟩, hs.2⟩
    obtain ⟨s, hs0, hsj, hsenc, htm⟩ := exists_nth hx (lev_pos j) htot
    have hsr : s = r := by
      by_contra hne'
      have aux : ∀ a b : ℝ≥0, a < b → 0 < b → lev j < jump x b → (big (lev j) a x).encard = (n + 1 : ℕ) →
          (big (lev j) b x).encard = (n + 1 : ℕ) → False := by
        intro a b hab hb0 hbj ha hb
        have hsub : big (lev j) a x ⊂ big (lev j) b x := by
          refine ⟨fun s hs => ⟨⟨hs.1.1, hs.1.2.trans hab.le⟩, hs.2⟩, fun h => ?_⟩
          exact absurd (h ⟨⟨hb0, le_rfl⟩, hbj⟩ : b ∈ big (lev j) a x).1.2 (not_le.2 hab)
        have := (finite_big hx (lev_pos j) a).encard_lt_encard hsub
        rw [ha, hb] at this
        exact lt_irrefl _ this
      rcases lt_or_gt_of_ne hne' with h | h
      · exact aux s r h hr0 hj.1 hsenc henc
      · exact aux r s h hs0 hsj henc hsenc
    rw [hsr] at htm
    have hsz := sz_eq hx hr0 htm
    refine ⟨⟨(j, n), htot, ?_⟩, Subtype.ext htm⟩
    change sz (lev j) n x ∈ band j
    rw [hsz]
    exact hj
  refine Measure.ext fun A hA => ?_
  rw [Psi_apply x hA, markMeasure, Measure.sum_apply _ hA]
  set g : ℕ × ℕ → ℝ≥0∞ := fun p => A.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x) with hg
  have h1 : ∀ p : ℕ × ℕ, {x | p ∈ idx x}.indicator
      (fun x => A.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x)) x = (idx x).indicator g p := by
    intro p
    by_cases h : p ∈ idx x
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ {x | p ∈ idx x} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ {x | p ∈ idx x} from h)]
  rw [tsum_congr h1, ← tsum_subtype (idx x) g, ← (Equiv.ofBijective f ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun p => ?_
  obtain ⟨r, hr0, htm, hsz, -, -⟩ := key p.1 p.2
  change A.indicator 1 (tm (lev p.1.1) p.1.2 x, sz (lev p.1.1) p.1.2 x) =
    Measure.dirac (tm (lev p.1.1) p.1.2 x, jump x (tm (lev p.1.1) p.1.2 x)) A
  rw [Measure.dirac_apply' _ hA, hsz, htm]

end cadlag

/-! ## No downward jump -/

/-- No jump downwards, said with countably many values. -/
def NoDown (x : ℝ≥0 → ℝ) : Prop := ∀ k : ℕ, ¬ Det 0 k 0 (-x)

lemma measurableSet_noDown : MeasurableSet {x : ℝ≥0 → ℝ | NoDown x} := by
  rw [show {x : ℝ≥0 → ℝ | NoDown x} = ⋂ k : ℕ, {x : ℝ≥0 → ℝ | Det 0 k 0 fun q => -x q}ᶜ by
    ext x; simp only [NoDown, mem_ofPred_eq, mem_iInter, mem_compl_iff, Pi.neg_def]]
  exact .iInter fun k => (measurableSet_det fun q _ => (measurable_eval q).neg).compl

lemma noDown_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) : NoDown x ↔ ∀ t, 0 ≤ jump x t := by
  have hn : IsCadlag (-x) := by
    refine ⟨fun t => (hx.isRightContinuous t).neg, fun t => ?_⟩
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
    exact ⟨-l, hl.neg⟩
  have hj : ∀ t, jump (-x) t = -jump x t := by
    intro t
    have h : Function.leftLim (-x) t = -Function.leftLim x t := by
      rcases eq_or_ne (𝓝[<] t) ⊥ with h | h
      · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, Pi.neg_apply]
      · have : (𝓝[<] t).NeBot := ⟨h⟩
        exact leftLim_eq_of_tendsto (tendsto_left hx t).neg
    rw [jump, jump, h, Pi.neg_apply]
    ring
  constructor
  · intro h t
    by_contra hlt
    rw [not_le] at hlt
    have ht0 : 0 < t := pos_of_jump hlt.ne
    obtain ⟨k, hk⟩ := exists_nat_ge t
    refine h k ((det_iff hn le_rfl).2 ⟨t, ⟨ht0, hk⟩, ?_⟩)
    rw [hj]
    exact neg_pos.2 hlt
  · intro h k hk
    obtain ⟨r, -, hr⟩ := (det_iff hn le_rfl).1 hk
    rw [hj, neg_pos] at hr
    exact absurd hr (not_lt.2 (h r))

end MoT.Pf.S27_F1
