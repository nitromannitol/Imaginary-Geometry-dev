import MoT.Pf.S02_B3a
import MoT.Pf.S02_Lap

/-!
# 2.B7, part c: the expected number of large jumps of a stable subordinator

For a stable subordinator `T` of index `β < 1` the expected number of jumps larger than `t` with time in `(0,1]` is
`t^{-β} / Γ(1-β)`. It is read from the increments over the dyadic cells, so it depends only on the law of `T`, and for the
subordinator made of a Poisson process it is Campbell's formula.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev MoT.Pf.S02_B3
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S02_B7

/-! ## The test functions -/

/-- `0` up to `t`, continuous, at most `1`, increasing with `j` to the indicator of `(t, ∞)`. -/
def bump (t : ℝ≥0) (j : ℕ) (z : ℝ≥0) : ℝ≥0∞ := min 1 ((j : ℝ≥0∞) * ((z - t : ℝ≥0) : ℝ≥0∞))

lemma bump_le_one (t : ℝ≥0) (j : ℕ) (z : ℝ≥0) : bump t j z ≤ 1 := min_le_left _ _

lemma bump_of_le {t z : ℝ≥0} (h : z ≤ t) (j : ℕ) : bump t j z = 0 := by
  rw [bump, tsub_eq_zero_of_le h]
  simp

lemma continuous_bump (t : ℝ≥0) (j : ℕ) : Continuous (bump t j) :=
  continuous_const.min ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top j)).comp
    (ENNReal.continuous_coe.comp (continuous_id.sub continuous_const)))

lemma measurable_bump (t : ℝ≥0) (j : ℕ) : Measurable (bump t j) := (continuous_bump t j).measurable

lemma monotone_bump (t z : ℝ≥0) : Monotone fun j => bump t j z := fun i j hij =>
  min_le_min le_rfl (mul_le_mul' (by exact_mod_cast hij) le_rfl)

lemma iSup_bump (t z : ℝ≥0) : ⨆ j, bump t j z = (Ioi t).indicator 1 z := by
  by_cases h : t < z
  · rw [indicator_of_mem (show z ∈ Ioi t from h)]
    have hd : ((z - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.coe_eq_zero, tsub_eq_zero_iff_le]
      exact not_le.2 h
    obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 hd)
    refine le_antisymm (iSup_le fun j => bump_le_one t j z) (le_iSup_of_le j ?_)
    refine le_min le_rfl ?_
    calc (1 : ℝ≥0∞) = ((z - t : ℝ≥0) : ℝ≥0∞)⁻¹ * ((z - t : ℝ≥0) : ℝ≥0∞) :=
          (ENNReal.inv_mul_cancel hd ENNReal.coe_ne_top).symm
      _ ≤ _ := mul_le_mul' hj.le le_rfl
  · rw [indicator_of_notMem (show z ∉ Ioi t from h)]
    exact ENNReal.iSup_eq_zero.2 fun j => bump_of_le (not_lt.1 h) j

/-! ## The sum over the dyadic cells of a monotone right continuous function -/

def jumpAt (f : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : ℝ≥0 := f v - Function.leftLim f v

def pt (m k : ℕ) : ℝ≥0 := k / 2 ^ m

def dsum (φ : ℝ≥0 → ℝ≥0∞) (f : ℝ≥0 → ℝ≥0) (m : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (2 ^ m), φ (f (pt m (k + 1)) - f (pt m k))

def bigSet (f : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : Set ℝ≥0 := {v | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t / 2 < jumpAt f v}

section Det

variable {f : ℝ≥0 → ℝ≥0} (hm : Monotone f) (hr : ∀ v, ContinuousWithinAt f (Ici v) v) {t : ℝ≥0} (ht : 0 < t)

include hm

lemma sum_jump_le (s : Finset ℝ≥0) {b : ℝ≥0} (hs : ∀ v ∈ s, v ≤ b) : ∑ v ∈ s, jumpAt f v ≤ f b := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha]
    have h1 : ∑ v ∈ s, jumpAt f v ≤ Function.leftLim f a := by
      rcases s.eq_empty_or_nonempty with he | he
      · simp [he]
      exact (ih (b := s.max' he) fun v hv => s.le_max' v hv).trans (hm.le_leftLim (hlt _ (s.max'_mem he)))
    have h2 : Function.leftLim f a ≤ f a := hm.leftLim_le le_rfl
    calc jumpAt f a + ∑ v ∈ s, jumpAt f v ≤ (f a - Function.leftLim f a) + Function.leftLim f a :=
          add_le_add le_rfl h1
      _ = f a := tsub_add_cancel_of_le h2
      _ ≤ f b := hm (hs a (Finset.mem_insert_self _ _))

include ht in
lemma finite_bigSet : (bigSet f t).Finite := by
  by_contra h
  have ht2 : (0 : ℝ≥0) < t / 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / (t / 2))
  obtain ⟨s, hs, hc⟩ := (Set.Infinite.exists_subset_card_eq h n)
  have h1 : (s.card : ℝ≥0) * (t / 2) ≤ f 1 := by
    have : ∑ _v ∈ s, t / 2 ≤ ∑ v ∈ s, jumpAt f v := Finset.sum_le_sum fun v hv => (hs hv).2.le
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this.trans (sum_jump_le hm s fun v hv => (hs hv).1.2)
  rw [hc] at h1
  rw [div_lt_iff₀ ht2] at hn
  exact absurd h1 (not_le.2 hn)

include hr ht in
/-- Near every point the only cells with an increment above `t` are those which contain the point, when its jump is
large. -/
lemma local_small (x : ℝ≥0) : ∃ δ > (0 : ℝ), ∀ a b : ℝ≥0, a ≤ b → dist a x < δ → dist b x < δ →
    (x ∉ Ioc a b ∨ jumpAt f x ≤ t / 2) → f b ≤ f a + t := by
  have ht4 : (0 : ℝ≥0) < t / 4 := by positivity
  have h44 : t / 4 + t / 4 = t / 2 := by
    rw [← NNReal.coe_inj]; push_cast; ring
  have h22 : t / 2 + t / 2 = t := add_halves t
  have h4t : t / 4 ≤ t := div_le_self zero_le (by norm_num)
  -- to the right
  obtain ⟨δ₁, h1, H1⟩ : ∃ δ > (0 : ℝ), ∀ b, x ≤ b → dist b x < δ → f b ≤ f x + t / 4 := by
    have h := (hr x).eventually (eventually_le_nhds (show f x < f x + t / 4 from lt_add_of_pos_right _ ht4))
    obtain ⟨δ, hδ, H⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨δ, hδ, fun b hb hd => H ⟨hd, hb⟩⟩
  -- to the left
  obtain ⟨δ₂, h2, H2⟩ : ∃ δ > (0 : ℝ), ∀ a, a < x → dist a x < δ → Function.leftLim f x ≤ f a + t / 4 := by
    rcases eq_or_ne x 0 with hx | hx
    · exact ⟨1, one_pos, fun a ha => absurd ha (by rw [hx]; exact not_lt_zero)⟩
    have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hx⟩
    rcases le_or_gt (Function.leftLim f x) (t / 4) with hl | hl
    · exact ⟨1, one_pos, fun a _ _ => hl.trans le_add_self⟩
    have h := (hm.tendsto_leftLim x).eventually (eventually_gt_nhds (show Function.leftLim f x - t / 4 <
      Function.leftLim f x from tsub_lt_self (ht4.trans hl) ht4))
    obtain ⟨δ, hδ, H⟩ := Metric.mem_nhdsWithin_iff.1 h
    refine ⟨δ, hδ, fun a ha hd => ?_⟩
    have := H ⟨hd, ha⟩
    exact (tsub_lt_iff_right hl.le).1 this |>.le
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun a b hab hda hdb hx => ?_⟩
  have hda1 := hda.trans_le (min_le_left _ _)
  have hda2 := hda.trans_le (min_le_right _ _)
  have hdb1 := hdb.trans_le (min_le_left _ _)
  have hdb2 := hdb.trans_le (min_le_right _ _)
  -- a cell to the left of `x`
  have left : b < x → f b ≤ f a + t := fun hb => by
    calc f b ≤ Function.leftLim f x := hm.le_leftLim hb
      _ ≤ f a + t / 4 := H2 a (hab.trans_lt hb) hda2
      _ ≤ f a + t := add_le_add le_rfl h4t
  have right : x ≤ a → f b ≤ f a + t := fun ha => by
    calc f b ≤ f x + t / 4 := H1 b (ha.trans hab) hdb1
      _ ≤ f a + t := add_le_add (hm ha) h4t
  rcases lt_or_ge b x with hb | hb
  · exact left hb
  rcases le_or_gt x a with ha | ha
  · exact right ha
  have hj : jumpAt f x ≤ t / 2 := hx.resolve_left (not_not_intro ⟨ha, hb⟩)
  calc f b ≤ f x + t / 4 := H1 b hb hdb1
    _ ≤ (t / 2 + Function.leftLim f x) + t / 4 := add_le_add (tsub_le_iff_right.1 hj) le_rfl
    _ ≤ (t / 2 + (f a + t / 4)) + t / 4 := add_le_add (add_le_add le_rfl (H2 a ha hda2)) le_rfl
    _ = f a + (t / 2 + (t / 4 + t / 4)) := by ring
    _ = f a + t := by rw [h44, h22]

include hr ht in
/-- On fine grids a cell with increment above `t` contains a large jump. -/
lemma eventually_cells : ∀ᶠ m in atTop, ∀ k ∈ Finset.range (2 ^ m), t < f (pt m (k + 1)) - f (pt m k) →
    ∃ v ∈ bigSet f t, v ∈ Ioc (pt m k) (pt m (k + 1)) := by
  choose δ hδ H using local_small hm hr ht
  obtain ⟨lam, hlam, hL⟩ := lebesgue_number_lemma_of_metric (ι := ℝ≥0) (s := Icc (0 : ℝ≥0) 1)
    (c := fun x => Metric.ball x (δ x)) isCompact_Icc (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ x)⟩)
  have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [h0.eventually (eventually_lt_nhds hlam)] with m hm' k hk hinc
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  have hab : pt m k ≤ pt m (k + 1) := by
    unfold pt
    gcongr
    exact k.le_succ
  have hk1 : pt m (k + 1) ≤ 1 := by
    unfold pt
    rw [div_le_one h2]
    exact_mod_cast Finset.mem_range.1 hk
  have ha : pt m k ∈ Icc (0 : ℝ≥0) 1 := ⟨zero_le, hab.trans hk1⟩
  obtain ⟨x, hx⟩ := hL _ ha
  have hda : dist (pt m k) x < δ x := hx (Metric.mem_ball_self hlam)
  have hdb : dist (pt m (k + 1)) x < δ x := by
    refine hx (Metric.mem_ball.2 (lt_of_eq_of_lt ?_ hm'))
    have e : ((pt m (k + 1) : ℝ≥0) : ℝ) - (pt m k : ℝ) = (1 / 2) ^ m := by
      unfold pt
      rw [div_pow, one_pow]
      push_cast
      ring
    rw [NNReal.dist_eq, e, abs_of_nonneg (by positivity)]
  by_contra hc
  have : x ∉ Ioc (pt m k) (pt m (k + 1)) ∨ jumpAt f x ≤ t / 2 := by
    by_cases hxc : x ∈ Ioc (pt m k) (pt m (k + 1))
    · refine Or.inr (not_lt.1 fun hj => hc ⟨x, ⟨⟨?_, hxc.2.trans hk1⟩, hj⟩, hxc⟩)
      exact zero_le.trans_lt hxc.1
    · exact Or.inl hxc
  exact absurd hinc (not_lt.2 (tsub_le_iff_left.2 (H x _ _ hab hda hdb this)))

include hr ht in
lemma tendsto_dsum (φ : ℝ≥0 → ℝ≥0∞) (hφ : Continuous φ) (h0 : ∀ z ≤ t, φ z = 0) :
    Tendsto (dsum φ f) atTop (𝓝 (∑ v ∈ (finite_bigSet hm ht).toFinset, φ (jumpAt f v))) := by
  set J := (finite_bigSet hm ht).toFinset with hJ
  have hmem : ∀ v, v ∈ J ↔ v ∈ bigSet f t := fun v => Finite.mem_toFinset _
  set c : ℕ → ℝ≥0 → ℕ := fun m v => ⌈v * 2 ^ m⌉₊ - 1 with hc
  have h2 : ∀ m : ℕ, (0 : ℝ≥0) < 2 ^ m := fun m => by positivity
  have hcell : ∀ m, ∀ v : ℝ≥0, 0 < v → ∀ k : ℕ, v ∈ Ioc (pt m k) (pt m (k + 1)) ↔ c m v = k := by
    intro m v hv k
    have h1 : 0 < ⌈v * 2 ^ m⌉₊ := Nat.ceil_pos.2 (mul_pos hv (h2 m))
    have h3 : ⌈v * 2 ^ m⌉₊ = k + 1 ↔ (k : ℝ≥0) < v * 2 ^ m ∧ v * 2 ^ m ≤ ((k + 1 : ℕ) : ℝ≥0) := by
      rw [Nat.ceil_eq_iff (by omega)]
      simp
    unfold pt
    rw [mem_Ioc, div_lt_iff₀ (h2 m), le_div_iff₀ (h2 m), ← h3]
    simp only [hc]
    omega
  have hin : ∀ m, ∀ v : ℝ≥0, 0 < v → v ∈ Ioc (pt m (c m v)) (pt m (c m v + 1)) := fun m v hv =>
    (hcell m v hv _).2 rfl
  have hrange : ∀ m, ∀ v ∈ J, c m v ∈ Finset.range (2 ^ m) := by
    intro m v hv
    have hv' := (hmem v).1 hv
    have h1 : ⌈v * 2 ^ m⌉₊ ≤ 2 ^ m := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_of_le_one_left zero_le hv'.1.2
    have h3 : 0 < ⌈v * 2 ^ m⌉₊ := Nat.ceil_pos.2 (mul_pos hv'.1.1 (h2 m))
    simp only [Finset.mem_range, hc]
    omega
  have hpos : ∀ v ∈ J, 0 < v := fun v hv => ((hmem v).1 hv).1.1
  -- the two ends of the cell of `v` tend to `v`
  have hlim : ∀ v : ℝ≥0, 0 < v → Tendsto (fun m => φ (f (pt m (c m v + 1)) - f (pt m (c m v)))) atTop
      (𝓝 (φ (jumpAt f v))) := by
    intro v hv
    have h0' : Tendsto (fun m : ℕ => (1 / 2 : ℝ≥0) ^ m) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
    have hw : ∀ m, pt m (c m v + 1) = pt m (c m v) + (1 / 2) ^ m := by
      intro m
      unfold pt
      rw [div_pow, one_pow, ← add_div]
      push_cast
      rfl
    have hb : Tendsto (fun m => pt m (c m v + 1)) atTop (𝓝[Ici v] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => (hin m v hv).2⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => v) (h := fun m => v + (1 / 2) ^ m)
        tendsto_const_nhds (by simpa using tendsto_const_nhds.add h0') (fun m => (hin m v hv).2) fun m => ?_
      exact (hw m).le.trans (add_le_add (hin m v hv).1.le le_rfl)
    have ha : Tendsto (fun m => pt m (c m v)) atTop (𝓝[<] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => (hin m v hv).1⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m => v - (1 / 2) ^ m) (h := fun _ => v)
        (by simpa using (tendsto_const_nhds (x := v)).sub h0') tendsto_const_nhds (fun m => ?_)
        fun m => (hin m v hv).1.le
      exact tsub_le_iff_right.2 ((hin m v hv).2.trans (hw m).le)
    exact (hφ.tendsto _).comp (((hr v).tendsto.comp hb).sub ((hm.tendsto_leftLim v).comp ha))
  have hsum : Tendsto (fun m => ∑ v ∈ J, φ (f (pt m (c m v + 1)) - f (pt m (c m v)))) atTop
      (𝓝 (∑ v ∈ J, φ (jumpAt f v))) := tendsto_finsetSum _ fun v hv => hlim v (hpos v hv)
  refine hsum.congr' ?_
  -- distinct large jumps are in distinct cells
  have hsep : ∀ᶠ m in atTop, ∀ v ∈ J, ∀ w ∈ J, c m v = c m w → v = w := by
    refine (Finset.eventually_all _).2 fun v hv => (Finset.eventually_all _).2 fun w hw => ?_
    rcases eq_or_ne v w with h | h
    · exact .of_forall fun _ _ => h
    have h0' : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [h0'.eventually (eventually_lt_nhds (dist_pos.2 h))] with m hm' hcv
    exfalso
    have h1 := hin m v (hpos v hv)
    have h3 := hin m w (hpos w hw)
    rw [← hcv] at h3
    have e : ((pt m (c m v + 1) : ℝ≥0) : ℝ) = (pt m (c m v) : ℝ) + (1 / 2) ^ m := by
      unfold pt
      rw [div_pow, one_pow]
      push_cast
      ring
    have a1 : (pt m (c m v) : ℝ) < v := h1.1
    have a2 : (v : ℝ) ≤ pt m (c m v + 1) := h1.2
    have a3 : (pt m (c m v) : ℝ) < w := h3.1
    have a4 : (w : ℝ) ≤ pt m (c m v + 1) := h3.2
    have : dist v w < (1 / 2) ^ m := by
      rw [NNReal.dist_eq, abs_lt]
      constructor <;> linarith
    linarith
  filter_upwards [hsep, eventually_cells hm hr ht] with m hs hcm
  rw [dsum, ← Finset.sum_image (f := fun k => φ (f (pt m (k + 1)) - f (pt m k))) (s := J) (g := c m)
    fun v hv w hw h => hs v hv w hw h]
  refine Finset.sum_subset (Finset.image_subset_iff.2 fun v hv => hrange m v hv) fun k hk hni => ?_
  refine h0 _ (not_lt.1 fun hlt => hni ?_)
  obtain ⟨v, hv, hvc⟩ := hcm k hk hlt
  exact Finset.mem_image.2 ⟨v, (hmem v).2 hv, (hcell m v hv.1.1 k).1 hvc⟩

include ht in
lemma tsum_eq_sum (φ : ℝ≥0 → ℝ≥0∞) (h0 : ∀ z ≤ t, φ z = 0) :
    ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => φ (jumpAt f v)) v =
      ∑ v ∈ (finite_bigSet hm ht).toFinset, φ (jumpAt f v) := by
  refine (tsum_eq_sum' (s := (finite_bigSet hm ht).toFinset) fun v hv => ?_).trans
    (Finset.sum_congr rfl fun v hv => indicator_of_mem (((Finite.mem_toFinset _).1 hv).1) _)
  rw [Function.mem_support] at hv
  have h1 : v ∈ Ioc (0 : ℝ≥0) 1 := mem_of_indicator_ne_zero hv
  rw [indicator_of_mem h1] at hv
  rw [Finite.coe_toFinset]
  exact ⟨h1, (half_lt_self ht).trans (not_le.1 fun h => hv (h0 _ h))⟩

end Det

/-! ## The subordinator made of a Poisson process -/

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ≥0 × ℝ≥0)}
  {β : ℝ}

/-- The size at the label `x`, as a measurable function of `(x, m)`. -/
def atomF (x : ℝ≥0) (m : Measure (ℝ≥0 × ℝ≥0)) : ℝ≥0∞ := ⨅ k : ℕ, lab m (cell k ⌊x * 2 ^ k⌋₊)

lemma atomF_eq {m : Measure (ℝ≥0 × ℝ≥0)} (hfin : ∀ v, lab m (Iic v) ≠ ⊤) (x : ℝ≥0) : atomF x m = lab m {x} := by
  have h1 : lab m (cell 0 ⌊x * 2 ^ 0⌋₊) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hfin (x + 1)) (measure_mono fun v hv => ?_)
    have h : ⌊v⌋₊ = ⌊x⌋₊ := by simpa [cell] using hv
    refine (Nat.lt_floor_add_one v).le.trans ?_
    rw [h]
    gcongr
    exact Nat.floor_le zero_le
  rw [atomF, ← iInter_cell x]
  exact ((cell_anti x).measure_iInter (fun k => (measurableSet_cell _ _).nullMeasurableSet) ⟨0, h1⟩).symm

lemma measurable_lab_cell (k j : ℕ) : Measurable fun m : Measure (ℝ≥0 × ℝ≥0) => lab m (cell k j) := by
  have hs : MeasurableSet (cell k j ×ˢ (univ : Set ℝ≥0)) := (measurableSet_cell k j).prod .univ
  have e : (fun m : Measure (ℝ≥0 × ℝ≥0) => lab m (cell k j)) =
      fun m => ∫⁻ p, (cell k j ×ˢ univ).indicator (fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ≥0∞)) p ∂m := by
    funext m
    exact (lab_apply m (measurableSet_cell k j)).trans (lintegral_indicator hs _).symm
  rw [e]
  exact Measure.measurable_lintegral (measurable_size.indicator hs)

lemma measurable_atomF : Measurable fun q : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) => atomF q.1 q.2 := by
  have h : ∀ k : ℕ, Measurable fun q : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) => lab q.2 (cell k ⌊q.1 * 2 ^ k⌋₊) := by
    intro k
    have h3 : Measurable fun q : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) => ⌊q.1 * 2 ^ k⌋₊ :=
      Nat.measurable_floor.comp (measurable_fst.mul_const ((2 : ℝ≥0) ^ k))
    have e : (fun q : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) => lab q.2 (cell k ⌊q.1 * 2 ^ k⌋₊)) = fun q => ∑' j : ℕ,
        {q : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) | ⌊q.1 * 2 ^ k⌋₊ = j}.indicator (fun q => lab q.2 (cell k j)) q := by
      funext q
      rw [tsum_eq_single ⌊q.1 * 2 ^ k⌋₊]
      · exact (indicator_of_mem (show q ∈ {q' : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) | ⌊q'.1 * 2 ^ k⌋₊ = ⌊q.1 * 2 ^ k⌋₊}
          from rfl) (fun q' => lab q'.2 (cell k ⌊q.1 * 2 ^ k⌋₊))).symm
      · intro j hj
        exact indicator_of_notMem (show q ∉ {q' : ℝ≥0 × Measure (ℝ≥0 × ℝ≥0) | ⌊q'.1 * 2 ^ k⌋₊ = j} from
          fun h => hj (Eq.symm h)) (fun q' => lab q'.2 (cell k j))
    rw [e]
    exact Measurable.tsum fun j => ((measurable_lab_cell k j).comp measurable_snd).indicator
      (h3 (measurableSet_singleton j))
  exact Measurable.iInf h

attribute [local irreducible] atomF

lemma lab_add_dirac (m : Measure (ℝ≥0 × ℝ≥0)) (x : ℝ≥0 × ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    lab (m + Measure.dirac x) B = lab m B + B.indicator (fun _ => (x.2 : ℝ≥0∞)) x.1 := by
  rw [lab_apply _ hB, lab_apply _ hB, Measure.restrict_add, lintegral_add_measure]
  congr 1
  rw [← lintegral_indicator (hB.prod .univ), lintegral_dirac' x (measurable_size.indicator (hB.prod .univ))]
  by_cases h : x.1 ∈ B
  · rw [indicator_of_mem (show x ∈ B ×ˢ univ from ⟨h, mem_univ _⟩), indicator_of_mem h]
  · rw [indicator_of_notMem (show x ∉ B ×ˢ univ from fun hx => h hx.1), indicator_of_notMem h]

lemma ae_lab_singleton (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) (v : ℝ≥0) :
    ∀ᵐ ω ∂P, lab (N ω) {v} = 0 := by
  have hf : Measurable (({v} ×ˢ univ : Set (ℝ≥0 × ℝ≥0)).indicator fun p => (p.2 : ℝ≥0∞)) :=
    measurable_size.indicator ((measurableSet_singleton v).prod .univ)
  have hv : leb {v} = 0 := by
    rw [leb, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton v),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton v))]
    refine measure_mono_null (fun r hr => ?_) (Real.volume_singleton (a := (v : ℝ)))
    have h1 : r.toNNReal = v := hr.1
    have h2 : (0 : ℝ) ≤ r := hr.2
    rw [mem_singleton_iff, ← h1, Real.coe_toNNReal r h2]
  have h0 : ∫⁻ ω, lab (N ω) {v} ∂P = 0 := by
    simp_rw [lab_apply _ (measurableSet_singleton v), ← lintegral_indicator ((measurableSet_singleton v).prod .univ)]
    rw [MoT.POIA.campbell hN hf, lintegral_indicator ((measurableSet_singleton v).prod .univ), stableInt,
      ← Measure.prod_restrict, Measure.restrict_eq_zero.2 hv]
    simp
  have ha : AEMeasurable (fun ω => lab (N ω) {v}) P := by
    simp_rw [lab_apply _ (measurableSet_singleton v), ← lintegral_indicator ((measurableSet_singleton v).prod .univ)]
    exact (Measure.measurable_lintegral hf).comp_aemeasurable (MoT.POIA.aem hN)
  exact (lintegral_eq_zero_iff' ha).1 h0

/-- Almost every atom is the only one at its label. -/
lemma ae_distinct (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, lab (N ω) {p.1} = (p.2 : ℝ≥0∞) := by
  set F : ℝ≥0 × ℝ≥0 → Measure (ℝ≥0 × ℝ≥0) → ℝ≥0∞ := fun x m =>
    {q : (ℝ≥0 × ℝ≥0) × Measure (ℝ≥0 × ℝ≥0) | atomF q.1.1 q.2 ≠ (q.1.2 : ℝ≥0∞)}.indicator 1 (x, m) with hF
  have hS : MeasurableSet {q : (ℝ≥0 × ℝ≥0) × Measure (ℝ≥0 × ℝ≥0) | atomF q.1.1 q.2 ≠ (q.1.2 : ℝ≥0∞)} :=
    (measurableSet_eq_fun (measurable_atomF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_fst))).compl
  have hFm : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have haem : AEMeasurable N P := MoT.POIA.aem hN
  have h := MoT.POIA.mecke hN haem hFm
  have hfin := ae_fin hβ hN
  have hzero : ∫⁻ x, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P ∂stableInt β = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hfin, ae_lab_singleton hβ hN x.1] with ω h1 h2
    refine indicator_of_notMem (not_not.2 ?_) _
    have e : atomF x.1 (N ω + Measure.dirac x) = atomF x.1 (N ω) + x.2 := by
      unfold atomF
      rw [ENNReal.iInf_add]
      refine iInf_congr fun k => ?_
      rw [lab_add_dirac _ _ (measurableSet_cell _ _), indicator_of_mem (mem_cell k x.1)]
    change atomF x.1 (N ω + Measure.dirac x) = (x.2 : ℝ≥0∞)
    rw [e, atomF_eq h1, h2, zero_add]
  rw [hzero] at h
  have ha : AEMeasurable (fun ω => ∫⁻ x, F x (N ω) ∂N ω) P := by
    have h1 : ∀ j, AEMeasurable (fun ω => ∫⁻ x in MoT.POIA.bl (stableInt β) j, F x (N ω) ∂N ω) P := by
      intro j
      refine ((MoT.POIA.measurable_nrm (MoT.POIA.measurableSet_bl (M := stableInt β) j) hFm).comp_aemeasurable
        haem).congr ?_
      filter_upwards [MoT.POIA.natCast_aux hN (MoT.POIA.measurableSet_bl (M := stableInt β) j)
        (MoT.POIA.bl_ne_top j)] with ω ⟨k, hk⟩
      exact MoT.POIA.lintegral_nrm _ (by rw [hk]; exact ENNReal.natCast_ne_top k) _
    refine (AEMeasurable.ennreal_tsum h1).congr (.of_forall fun ω => ?_)
    exact (MoT.POIA.lintegral_bl (M := stableInt β) (N ω) _).symm
  have h' := (lintegral_eq_zero_iff' ha).1 h
  filter_upwards [h', hfin] with ω hω h1
  have hm : Measurable fun x => F x (N ω) := hFm.comp (measurable_id.prodMk measurable_const)
  filter_upwards [(lintegral_eq_zero_iff hm).1 hω] with p hp
  by_contra hc
  have : (p, N ω) ∈ {q : (ℝ≥0 × ℝ≥0) × Measure (ℝ≥0 × ℝ≥0) | atomF q.1.1 q.2 ≠ (q.1.2 : ℝ≥0∞)} := by
    change atomF p.1 (N ω) ≠ _
    rwa [atomF_eq h1]
  rw [hF] at hp
  simp only [indicator_of_mem this, Pi.one_apply, Pi.zero_apply] at hp
  exact one_ne_zero hp

lemma lintegral_bigJumps_poisson (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) {t : ℝ≥0}
    (ht : 0 < t) {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ) (h0 : ∀ z ≤ t, φ z = 0) :
    ∫⁻ ω, ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => φ (jumpAt (subT (N ω)) v)) v ∂P =
      ∫⁻ x, φ x ∂stableJumps β := by
  set f : ℝ≥0 × ℝ≥0 → ℝ≥0∞ := fun p => (Ioc (0 : ℝ≥0) 1).indicator 1 p.1 * φ p.2 with hf
  have hfm : Measurable f :=
    ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul (hφ.comp measurable_snd)
  have hvol : leb (Ioc (0 : ℝ≥0) 1) = 1 := by
    have e : Ioc (0 : ℝ≥0) 1 = Iic 1 \ Iic 0 := by
      ext v
      simp [and_comm]
    rw [e, measure_sdiff (Iic_subset_Iic.2 zero_le) measurableSet_Iic.nullMeasurableSet (by rw [leb_Iic]; simp),
      leb_Iic, leb_Iic]
    simp
  have hR : ∫⁻ p, f p ∂stableInt β = ∫⁻ x, φ x ∂stableJumps β := by
    rw [stableInt, hf, lintegral_prod_mul (measurable_one.indicator measurableSet_Ioc).aemeasurable hφ.aemeasurable,
      lintegral_indicator_one measurableSet_Ioc, hvol, one_mul]
  rw [← hR, ← MoT.POIA.campbell hN hfm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_good hβ hN, ae_distinct hβ hN] with ω hg hd
  set m := N ω with hm
  set g : ℝ≥0 → ℝ≥0∞ := fun v => lab m {v} with hgdef
  have hgm : Measurable g := by
    have e : g = fun v => atomF v m := funext fun v => (atomF_eq hg.fin v).symm
    rw [e]
    exact measurable_atomF.comp (measurable_prodMk_right (y := m))
  set μ := m.map Prod.fst with hμ
  have hlab : μ.withDensity g = lab m := by
    ext B hB
    rw [withDensity_apply _ hB, hμ, setLIntegral_map hB hgm measurable_fst, lab_apply m hB, prod_univ]
    exact lintegral_congr_ae (ae_restrict_of_ae hd)
  set ψ : ℝ≥0 → ℝ≥0∞ := (Ioc (0 : ℝ≥0) 1).indicator fun v => φ (g v).toNNReal with hψ
  have hψm : Measurable ψ := (hφ.comp hgm.ennreal_toNNReal).indicator measurableSet_Ioc
  have h1 : ∫⁻ p, f p ∂m = ∫⁻ v, ψ v ∂μ := by
    rw [hμ, lintegral_map hψm measurable_fst]
    refine lintegral_congr_ae (hd.mono fun p hp => ?_)
    have e : (g p.1).toNNReal = p.2 := by
      change (lab m {p.1}).toNNReal = p.2
      rw [hp, ENNReal.toNNReal_coe]
    by_cases h : p.1 ∈ Ioc (0 : ℝ≥0) 1
    · simp only [hf, hψ, indicator_of_mem h, Pi.one_apply, one_mul, e]
    · simp only [hf, hψ, indicator_of_notMem h, zero_mul]
  have hsupp : ∀ v, ψ v ≠ 0 → v ∈ Ioc (0 : ℝ≥0) 1 ∧ (t : ℝ≥0∞) < g v := by
    intro v hv
    have h : v ∈ Ioc (0 : ℝ≥0) 1 := mem_of_indicator_ne_zero hv
    refine ⟨h, ?_⟩
    rw [hψ, indicator_of_mem h] at hv
    have h2 : t < (g v).toNNReal := not_le.1 fun hle => hv (h0 _ hle)
    exact (ENNReal.coe_lt_coe.2 h2).trans_le ENNReal.coe_toNNReal_le_self
  set S : Set ℝ≥0 := Function.support ψ with hS
  have hSc : S.Countable := by
    have : SigmaFinite (lab m) := by
      refine ⟨⟨⟨fun n => Iic (n : ℝ≥0), fun _ => trivial, fun n => (hg.fin _).lt_top, ?_⟩⟩⟩
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hn⟩
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := lab m) (As := fun u : ℝ≥0 => ({u} : Set ℝ≥0))
      (fun u => measurableSet_singleton u) fun a b hab => disjoint_singleton.2 hab).mono fun v hv => ?_
    exact zero_le.trans_lt (hsupp v hv).2
  have hμ1 : ∀ v ∈ S, μ {v} = 1 := by
    intro v hv
    have h2 := (hsupp v hv).2
    have hne : g v ≠ 0 := (zero_le.trans_lt h2).ne'
    have htop : g v ≠ ⊤ := ne_top_of_le_ne_top (hg.fin v) (measure_mono (singleton_subset_iff.2 self_mem_Iic))
    have h3 : g v * μ {v} = g v := by
      have := congrArg (fun ν : Measure ℝ≥0 => ν {v}) hlab
      simp only [withDensity_apply _ (measurableSet_singleton v), lintegral_singleton] at this
      exact this
    exact (ENNReal.mul_right_inj hne htop).1 (h3.trans (mul_one _).symm)
  have h2 : ∫⁻ v, ψ v ∂μ = ∑' v : ℝ≥0, ψ v := by
    rw [← setLIntegral_eq_of_support_subset (s := S) subset_rfl, lintegral_countable _ hSc,
      tsum_congr fun v : S => show ψ v * μ {(v : ℝ≥0)} = ψ v by rw [hμ1 v v.2, mul_one]]
    exact tsum_subtype_support ψ
  change _ = ∫⁻ p, f p ∂m
  rw [h1, h2]
  refine tsum_congr fun v => ?_
  by_cases h : v ∈ Ioc (0 : ℝ≥0) 1
  · rw [hψ, indicator_of_mem h, indicator_of_mem h]
    congr 1
    have hj : jumpAt (subT m) v = (lab m {v}).toNNReal := by
      rw [jumpAt, subT_jump hg h.1, add_tsub_cancel_left]
    exact hj
  · rw [hψ, indicator_of_notMem h, indicator_of_notMem h]

end Poisson

/-! ## Every stable subordinator -/

section Stable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0 → Ω → ℝ≥0} {β : ℝ}

lemma toNNReal_coe_sub (a b : ℝ≥0) : Real.toNNReal ((a : ℝ) - b) = a - b := by
  rcases le_total b a with h | h
  · rw [← NNReal.coe_sub h, Real.toNNReal_coe]
  · rw [tsub_eq_zero_of_le h, Real.toNNReal_eq_zero.2 (sub_nonpos.2 (by exact_mod_cast h))]

lemma map_incr (hT : IsStableSub β 1 (fun v ω => (T v ω : ℝ)) P)
    (hm : ∀ᵐ ω ∂P, Monotone (path T ω)) (m : ℕ) :
    (∀ k, AEMeasurable (fun ω => T (pt m (k + 1)) ω - T (pt m k) ω) P) ∧
      P.map (fun ω (k : Fin (2 ^ m)) => T (pt m (k + 1)) ω - T (pt m k) ω) =
        Measure.pi fun _ : Fin (2 ^ m) => P.map (T (pt m 1)) := by
  have hTm : ∀ v, AEMeasurable (T v) P := fun v => by
    have := (hT.meas v).real_toNNReal
    simpa using this
  have hI : ∀ k, AEMeasurable (fun ω => T (pt m (k + 1)) ω - T (pt m k) ω) P := fun k => (hTm _).sub (hTm _)
  refine ⟨hI, ?_⟩
  set t : Fin (2 ^ m + 1) → ℝ≥0 := fun i => pt m i with ht
  have htm : Monotone t := fun i j hij => by
    simp only [ht, pt]
    gcongr
    exact_mod_cast hij
  have hind := hT.indep (2 ^ m) t htm
  have hind' : iIndepFun (fun (k : Fin (2 ^ m)) ω => T (pt m (k + 1)) ω - T (pt m k) ω) P := by
    have h := hind.comp (fun _ => Real.toNNReal) (fun _ => measurable_real_toNNReal)
    refine (iIndepFun_congr fun k => .of_forall fun ω => ?_).1 h
    simp only [Function.comp_apply, ht, Fin.val_succ, Fin.val_castSucc]
    rw [toNNReal_coe_sub]
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k : Fin (2 ^ m) => hI k)).1 hind']
  congr 1
  funext k
  have h1 : pt m k ≤ pt m (k + 1) := by
    unfold pt
    gcongr
    exact (k : ℕ).le_succ
  have h2 : pt m (k + 1) - pt m k = pt m 1 := by
    refine tsub_eq_of_eq_add ?_
    unfold pt
    rw [← add_div]
    push_cast
    ring
  have hs := (hT.stat _ _ h1).comp measurable_real_toNNReal
  rw [h2] at hs
  have e1 : (fun ω => T (pt m (k + 1)) ω - T (pt m k) ω) =
      Real.toNNReal ∘ fun ω => (T (pt m (k + 1)) ω : ℝ) - (T (pt m k) ω : ℝ) := by
    funext ω
    simp only [Function.comp_apply]
    rw [toNNReal_coe_sub]
  have e2 : T (pt m 1) = Real.toNNReal ∘ fun ω => (T (pt m 1) ω : ℝ) := by
    funext ω
    simp
  rw [e1, hs.map_eq, ← e2]

omit [IsProbabilityMeasure P] in
lemma lintegral_eq_iSup_min (Q : Measure Ω) {H : Ω → ℝ≥0∞} (hH : AEMeasurable H Q) :
    ∫⁻ ω, H ω ∂Q = ⨆ M : ℕ, ∫⁻ ω, min (H ω) M ∂Q := by
  rw [← lintegral_iSup' (f := fun (M : ℕ) ω => min (H ω) M) (fun M => hH.min aemeasurable_const)
    (.of_forall fun ω i k hik => min_le_min le_rfl (by exact_mod_cast hik))]
  refine lintegral_congr fun ω => ?_
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

omit [IsProbabilityMeasure P] in
/-- The limit in the grid. -/
lemma tendsto_min_dsum (Q : Measure Ω) [IsProbabilityMeasure Q] (U : ℝ≥0 → Ω → ℝ≥0)
    (hU : ∀ᵐ ω ∂Q, Monotone (path U ω) ∧ ∀ v, ContinuousWithinAt (path U ω) (Ici v) v) {t : ℝ≥0} (ht : 0 < t) (j : ℕ)
    (hmeas : ∀ m, AEMeasurable (fun ω => dsum (bump t j) (path U ω) m) Q) :
    AEMeasurable (fun ω => ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => bump t j (jumpAt (path U ω) v)) v) Q ∧
      ∀ M : ℕ, Tendsto (fun m => ∫⁻ ω, min (dsum (bump t j) (path U ω) m) M ∂Q) atTop
        (𝓝 (∫⁻ ω, min (∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => bump t j (jumpAt (path U ω) v)) v) M ∂Q)) := by
  have hpt : ∀ᵐ ω ∂Q, Tendsto (fun m => dsum (bump t j) (path U ω) m) atTop
      (𝓝 (∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => bump t j (jumpAt (path U ω) v)) v)) := by
    filter_upwards [hU] with ω hω
    rw [tsum_eq_sum hω.1 ht (bump t j) fun z hz => bump_of_le hz j]
    exact tendsto_dsum hω.1 hω.2 ht (bump t j) (continuous_bump t j) fun z hz => bump_of_le hz j
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hmeas hpt, fun M => ?_⟩
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (M : ℝ≥0∞))
    (fun m => (hmeas m).min aemeasurable_const) (fun m => .of_forall fun ω => min_le_right _ _)
    (by simp) (hpt.mono fun ω h => h.min tendsto_const_nhds)

/-- The expected number of jumps of size above `t` with time in `(0,1]`. -/
theorem lintegral_bigJumps (hβ : β ∈ Ioo (0 : ℝ) 1) (hT : IsStableSub β 1 (fun v ω => (T v ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, Monotone (path T ω) ∧ ∀ v, ContinuousWithinAt (path T ω) (Ici v) v) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ ω, ∑' v : ℝ≥0, {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t < jumpAt (path T ω) v}.indicator 1 v ∂P =
      ENNReal.ofReal ((t : ℝ) ^ (-β) / Real.Gamma (1 - β)) := by
  obtain ⟨Ω', _, P', N, hP', _, hN⟩ := exists_subordinator β
  set T' : ℝ≥0 → Ω' → ℝ≥0 := fun v ω => subT (N ω) v with hT'
  have hS : IsStableSub β 1 (fun v ω => (T' v ω : ℝ)) P' := sub_stable hβ hN
  have hrc' : ∀ᵐ ω ∂P', Monotone (path T' ω) ∧ ∀ v, ContinuousWithinAt (path T' ω) (Ici v) v := by
    filter_upwards [ae_good hβ hN] with ω hg
    exact ⟨(strictMono_subT hg).monotone, fun v => continuousWithinAt_Ioi_iff_Ici.1 (continuousWithinAt_subT hg v)⟩
  have hlaw : ∀ h : ℝ≥0, P.map (T h) = P'.map (T' h) := by
    intro h
    have hA : AEMeasurable (T h) P := by simpa using (hT.meas h).real_toNNReal
    have hA' : AEMeasurable (T' h) P' := by simpa using (hS.meas h).real_toNNReal
    refine MoT.Pf.S02_Lap.ext_of_laplace fun s hs => ?_
    have hc : Continuous fun x : ℝ≥0 => Real.exp (-(s * x)) := by fun_prop
    rw [integral_map hA hc.aestronglyMeasurable, integral_map hA' hc.aestronglyMeasurable]
    have h1 := hT.laplace h s hs.le
    have h2 := hS.laplace h s hs.le
    simp only [neg_mul] at h1 h2
    rw [h1, h2]
  -- the sums over the cells have the same law
  have key : ∀ (j m : ℕ) (M : ℕ), AEMeasurable (fun ω => dsum (bump t j) (path T ω) m) P ∧
      AEMeasurable (fun ω => dsum (bump t j) (path T' ω) m) P' ∧
      ∫⁻ ω, min (dsum (bump t j) (path T ω) m) M ∂P = ∫⁻ ω, min (dsum (bump t j) (path T' ω) m) M ∂P' := by
    intro j m M
    obtain ⟨h1, h2⟩ := map_incr hT (hrc.mono fun _ h => h.1) m
    obtain ⟨h1', h2'⟩ := map_incr hS (hrc'.mono fun _ h => h.1) m
    set Φ : (Fin (2 ^ m) → ℝ≥0) → ℝ≥0∞ := fun x => min (∑ k, bump t j (x k)) M with hΦ
    have hΦm : Measurable Φ :=
      (Finset.measurable_sum _ fun k _ => (measurable_bump t j).comp (measurable_pi_apply k)).min measurable_const
    have e : ∀ f : ℝ≥0 → ℝ≥0, dsum (bump t j) f m = ∑ k : Fin (2 ^ m), bump t j (f (pt m (k + 1)) - f (pt m k)) :=
      fun f => (Fin.sum_univ_eq_sum_range (fun k => bump t j (f (pt m (k + 1)) - f (pt m k))) _).symm
    have hv : AEMeasurable (fun ω (k : Fin (2 ^ m)) => T (pt m (k + 1)) ω - T (pt m k) ω) P :=
      AEMeasurable.of_eval fun k => h1 k
    have hv' : AEMeasurable (fun ω (k : Fin (2 ^ m)) => T' (pt m (k + 1)) ω - T' (pt m k) ω) P' :=
      AEMeasurable.of_eval fun k => h1' k
    refine ⟨?_, ?_, ?_⟩
    · simp only [e, path]
      exact Finset.aemeasurable_fun_sum _ fun k _ => (measurable_bump t j).comp_aemeasurable (h1 k)
    · simp only [e, path]
      exact Finset.aemeasurable_fun_sum _ fun k _ => (measurable_bump t j).comp_aemeasurable (h1' k)
    · have a := lintegral_map' (hΦm.aemeasurable (μ := P.map fun ω (k : Fin (2 ^ m)) =>
        T (pt m (k + 1)) ω - T (pt m k) ω)) hv
      have b := lintegral_map' (hΦm.aemeasurable (μ := P'.map fun ω (k : Fin (2 ^ m)) =>
        T' (pt m (k + 1)) ω - T' (pt m k) ω)) hv'
      simp only [e, path]
      rw [show (fun _ : Fin (2 ^ m) => P'.map (T' (pt m 1))) = fun _ => P.map (T (pt m 1)) from
        funext fun _ => (hlaw _).symm, ← h2] at h2'
      rw [h2'] at b
      exact a.symm.trans b
  have hbump : ∀ j : ℕ, ∫⁻ ω, ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => bump t j (jumpAt (path T ω) v)) v ∂P =
      ∫⁻ x, bump t j x ∂stableJumps β := by
    intro j
    obtain ⟨a1, a2⟩ := tendsto_min_dsum P T hrc ht j fun m => (key j m 0).1
    obtain ⟨b1, b2⟩ := tendsto_min_dsum P' T' hrc' ht j fun m => (key j m 0).2.1
    rw [← lintegral_bigJumps_poisson hβ hN ht (measurable_bump t j) fun z hz => bump_of_le hz j]
    rw [lintegral_eq_iSup_min P a1]
    change _ = ∫⁻ ω, ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => bump t j (jumpAt (path T' ω) v)) v ∂P'
    rw [lintegral_eq_iSup_min P' b1]
    refine iSup_congr fun M => tendsto_nhds_unique (a2 M) ((b2 M).congr fun m => ((key j m M).2.2).symm)
  -- the limit in the test function
  set H : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator (fun v => bump t j (jumpAt (path T ω) v)) v with hH
  have hHm : ∀ j, AEMeasurable (H j) P := fun j => (tendsto_min_dsum P T hrc ht j fun m => (key j m 0).1).1
  have hHmono : ∀ ω, Monotone fun j => H j ω := fun ω j k hjk =>
    ENNReal.tsum_le_tsum fun v => indicator_le_indicator (monotone_bump t _ hjk)
  have h0 : ∀ z ≤ t, (Ioi t).indicator (1 : ℝ≥0 → ℝ≥0∞) z = 0 := fun z hz => indicator_of_notMem (not_lt.2 hz) _
  have hae : ∀ᵐ ω ∂P, ∑' v : ℝ≥0, {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t < jumpAt (path T ω) v}.indicator
      (1 : ℝ≥0 → ℝ≥0∞) v = ⨆ j, H j ω := by
    filter_upwards [hrc] with ω hω
    have e : ∑' v : ℝ≥0, {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t < jumpAt (path T ω) v}.indicator (1 : ℝ≥0 → ℝ≥0∞) v =
        ∑' v : ℝ≥0, (Ioc (0 : ℝ≥0) 1).indicator
          (fun v => (Ioi t).indicator (1 : ℝ≥0 → ℝ≥0∞) (jumpAt (path T ω) v)) v := by
      refine tsum_congr fun v => ?_
      by_cases h1 : v ∈ Ioc (0 : ℝ≥0) 1
      · rw [indicator_of_mem h1]
        by_cases h2 : t < jumpAt (path T ω) v
        · rw [indicator_of_mem (show v ∈ {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t < jumpAt (path T ω) v} from ⟨h1, h2⟩),
            indicator_of_mem (show jumpAt (path T ω) v ∈ Ioi t from h2)]
          rfl
        · rw [indicator_of_notMem (show v ∉ {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t < jumpAt (path T ω) v} from
              fun h => h2 h.2), indicator_of_notMem (show jumpAt (path T ω) v ∉ Ioi t from h2)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (show v ∉ {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧
          t < jumpAt (path T ω) v} from fun h => h1 h.1)]
    have e2 : ∀ j, H j ω = ∑ v ∈ (finite_bigSet hω.1 ht).toFinset, bump t j (jumpAt (path T ω) v) := fun j =>
      tsum_eq_sum hω.1 ht (bump t j) fun z hz => bump_of_le hz j
    rw [e, tsum_eq_sum hω.1 ht _ h0]
    simp_rw [e2]
    rw [← ENNReal.finsetSum_iSup_of_monotone fun v => monotone_bump t (jumpAt (path T ω) v)]
    exact Finset.sum_congr rfl fun v _ => (iSup_bump t _).symm
  rw [lintegral_congr_ae hae, lintegral_iSup' hHm (.of_forall hHmono)]
  have e3 : ∀ j, ∫⁻ ω, H j ω ∂P = ∫⁻ x, bump t j x ∂stableJumps β := hbump
  simp_rw [e3]
  rw [← lintegral_iSup (fun j => measurable_bump t j) fun j k hjk x => monotone_bump t x hjk]
  simp_rw [iSup_bump]
  rw [lintegral_stableJumps β (measurable_one.indicator measurableSet_Ioi), ← lintegral_tail hβ (NNReal.coe_pos.2 ht)]
  have e4 : ∀ x : ℝ, ENNReal.ofReal (β / Real.Gamma (1 - β) * x ^ (-1 - β)) *
      (Ioi t).indicator (1 : ℝ≥0 → ℝ≥0∞) x.toNNReal =
      (Ioi (t : ℝ)).indicator (fun x => ENNReal.ofReal (β / Real.Gamma (1 - β) * x ^ (-1 - β))) x := by
    intro x
    by_cases h : (t : ℝ) < x
    · rw [indicator_of_mem (show x.toNNReal ∈ Ioi t from Real.lt_toNNReal_iff_coe_lt.2 h),
        indicator_of_mem (show x ∈ Ioi (t : ℝ) from h), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (show x.toNNReal ∉ Ioi t from fun h' => h (Real.lt_toNNReal_iff_coe_lt.1 h')),
        indicator_of_notMem (show x ∉ Ioi (t : ℝ) from h), mul_zero]
  simp_rw [e4]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi (NNReal.coe_nonneg t))]

end Stable

end MoT.Pf.S02_B7
