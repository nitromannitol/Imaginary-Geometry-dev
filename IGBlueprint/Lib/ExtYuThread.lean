import IGBlueprint.Lib.ExtYuLine

/-!
# The clock of a path between two times (deterministic part)

`g` is a path on `[e, l)` that starts at `0`, is injective and leaves every bounded set before `l`. The
clock `clk g e l t` is the running maximum of `‖g‖` plus the time since `e`; it vanishes up to `e`, increases
strictly on `[e, l)` and is infinite from `l` on, and up to time `t` it depends only on what has happened up
to `t`. In this clock `g` is a segment curve on `[0, ∞)`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open QuantumZipper (H Hbar)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71C

/-- A path on `[e, l)` from `0` to `∞` in the closed half-plane. -/
structure Thread (g : ℝ≥0 → ℂ) (e : ℝ≥0) (l : ℝ≥0∞) : Prop where
  lt : (e : ℝ≥0∞) < l
  cont : ContinuousOn g {t : ℝ≥0 | e ≤ t ∧ (t : ℝ≥0∞) < l}
  zero : g e = 0
  mem : ∀ t : ℝ≥0, e ≤ t → (t : ℝ≥0∞) < l → g t ∈ Hbar
  inj : InjOn g {t : ℝ≥0 | e ≤ t ∧ (t : ℝ≥0∞) < l}
  blow : ∀ M : ℝ, ∃ t₀ : ℝ≥0, e ≤ t₀ ∧ (t₀ : ℝ≥0∞) < l ∧
    ∀ t : ℝ≥0, t₀ ≤ t → (t : ℝ≥0∞) < l → M < ‖g t‖
  gen : ∀ a b : ℝ≥0, e ≤ a → a < b → (b : ℝ≥0∞) < l → ∃ t ∈ Ioo a b, g t ∈ H

/-- The norm of the path: `0` up to time `e` and `∞` from time `l` on. -/
def nrm (g : ℝ≥0 → ℂ) (e : ℝ≥0) (l : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  if t ≤ e then 0 else if (t : ℝ≥0∞) < l then ENNReal.ofReal ‖g t‖ else ⊤

/-- The clock. -/
def clk (g : ℝ≥0 → ℂ) (e : ℝ≥0) (l : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  sSup ((fun u : ℝ≥0 => nrm g e l (t * u)) '' Icc 0 1) + ((t - e : ℝ≥0) : ℝ≥0∞)

/-- The time at which the clock shows `u`. -/
def clkInv (g : ℝ≥0 → ℂ) (e : ℝ≥0) (l : ℝ≥0∞) (u : ℝ) : ℝ≥0 :=
  if h : ∃ t : ℝ≥0, e ≤ t ∧ (t : ℝ≥0∞) < l ∧ clk g e l t = ENNReal.ofReal u then h.choose else 0

/-- The path in its clock. -/
def threadPath (g : ℝ≥0 → ℂ) (e : ℝ≥0) (l : ℝ≥0∞) (u : ℝ) : ℂ := g (clkInv g e l u)

section Lemmas

variable {g g' : ℝ≥0 → ℂ} {e e' : ℝ≥0} {l l' : ℝ≥0∞}

theorem nrm_le_clk {s t : ℝ≥0} (h : s ≤ t) : nrm g e l s ≤ clk g e l t := by
  refine le_trans (le_sSup ?_) le_self_add
  rcases eq_or_ne t 0 with h0 | h0
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only; congr 1; rw [mul_one]; exact (le_antisymm h (h0 ▸ zero_le)).symm⟩
  · refine ⟨s / t, ⟨zero_le, div_le_one_of_le₀ h zero_le⟩, ?_⟩
    simp only; congr 1; field_simp

theorem clk_le {t : ℝ≥0} {B : ℝ≥0∞} (h : ∀ s ≤ t, nrm g e l s ≤ B) :
    clk g e l t ≤ B + ((t - e : ℝ≥0) : ℝ≥0∞) := by
  refine add_le_add_left (sSup_le ?_) _
  rintro _ ⟨u, hu, rfl⟩
  exact h _ (mul_le_of_le_one_right zero_le hu.2)

theorem clk_mono : Monotone (clk g e l) := fun s t h => by
  unfold clk
  refine add_le_add (sSup_le ?_) (ENNReal.coe_le_coe.2 (tsub_le_tsub_right h _))
  rintro _ ⟨u, hu, rfl⟩
  rcases eq_or_ne t 0 with h0 | h0
  · refine le_sSup ⟨u, hu, ?_⟩
    simp only; rw [h0] at h ⊢; rw [le_antisymm h zero_le]
  · refine le_sSup ⟨s * u / t, ⟨zero_le, div_le_one_of_le₀
      ((mul_le_of_le_one_right zero_le hu.2).trans h) zero_le⟩, ?_⟩
    simp only; congr 1; field_simp

theorem clk_zero {t : ℝ≥0} (h : t ≤ e) : clk g e l t = 0 := by
  have h1 : clk g e l t ≤ 0 + ((t - e : ℝ≥0) : ℝ≥0∞) := clk_le fun s hs => by
    rw [nrm, ite_eq_left (hs.trans h)]
  rw [tsub_eq_zero_of_le h, ENNReal.coe_zero, add_zero] at h1
  exact le_antisymm h1 zero_le

/-- The clock up to time `t` is decided by the path up to time `t`. -/
theorem clk_congr {t : ℝ≥0} (h1 : ∀ s ≤ t, (s ≤ e ↔ s ≤ e')) (h2 : ∀ s ≤ t, ((s : ℝ≥0∞) < l ↔ (s : ℝ≥0∞) < l'))
    (h3 : ∀ s ≤ t, e ≤ s → (s : ℝ≥0∞) < l → g s = g' s) : clk g e l t = clk g' e' l' t := by
  unfold clk
  congr 1
  · congr 1
    refine image_congr fun u hu => ?_
    have hs : t * u ≤ t := mul_le_of_le_one_right zero_le hu.2
    unfold nrm
    by_cases h4 : t * u ≤ e
    · rw [ite_eq_left h4, ite_eq_left ((h1 _ hs).1 h4)]
    · rw [ite_eq_right h4, ite_eq_right (fun h => h4 ((h1 _ hs).2 h))]
      by_cases h5 : ((t * u : ℝ≥0) : ℝ≥0∞) < l
      · rw [ite_eq_left h5, ite_eq_left ((h2 _ hs).1 h5), h3 _ hs (not_le.1 h4).le h5]
      · rw [ite_eq_right h5, ite_eq_right (fun h => h5 ((h2 _ hs).2 h))]
  · congr 1
    rcases le_total t e with h4 | h4
    · rw [tsub_eq_zero_of_le h4, tsub_eq_zero_of_le ((h1 t le_rfl).1 h4)]
    · rcases h4.eq_or_lt with h5 | h5
      · rw [tsub_eq_zero_of_le h5.ge, tsub_eq_zero_of_le ((h1 t le_rfl).1 h5.ge)]
      · have h6 : e ≤ e' := (h1 e h4).1 le_rfl
        have h7 : e' < t := not_le.1 fun h => not_le.2 h5 ((h1 t le_rfl).2 h)
        rw [le_antisymm h6 ((h1 e' h7.le).2 le_rfl)]

namespace Thread

variable (T : Thread g e l)
include T

theorem nrm_continuous : Continuous (nrm g e l) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t e with h | h | h
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ≥0∞)) continuousAt_const ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [nrm, ite_eq_left (le_of_lt hs)]
  · -- at the start
    subst h
    have h0 : nrm g t l t = 0 := by rw [nrm, ite_eq_left le_rfl]
    rw [ContinuousAt, h0, ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hc : ContinuousWithinAt g {s : ℝ≥0 | t ≤ s ∧ (s : ℝ≥0∞) < l} t := T.cont t ⟨le_rfl, T.lt⟩
    have h1 : Tendsto (fun s => ENNReal.ofReal ‖g s‖) (𝓝[{s : ℝ≥0 | t ≤ s ∧ (s : ℝ≥0∞) < l}] t) (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hc.norm
      simpa only [T.zero, norm_zero, ENNReal.ofReal_zero] using this
    have h2 := (ENNReal.tendsto_nhds_zero.1 h1) ε hε
    rw [eventually_nhdsWithin_iff] at h2
    have h3 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < l :=
      (ENNReal.continuous_coe.tendsto t).eventually (Iio_mem_nhds T.lt)
    filter_upwards [h2, h3] with s hs hs'
    rw [nrm]
    split_ifs with h4
    · exact zero_le
    · exact hs ⟨(not_le.1 h4).le, hs'⟩
  · have hsplit : ∀ᶠ s in 𝓝 t, ¬ s ≤ e := Filter.mem_of_superset (Ioi_mem_nhds h) fun s hs => not_le.2 hs
    rcases lt_trichotomy (t : ℝ≥0∞) l with h' | h' | h'
    · have hO : {s : ℝ≥0 | e ≤ s ∧ (s : ℝ≥0∞) < l} ∈ 𝓝 t :=
        inter_mem (Ici_mem_nhds h) ((ENNReal.continuous_coe.tendsto t).eventually (Iio_mem_nhds h'))
      have hc : ContinuousAt g t := (T.cont t ⟨h.le, h'⟩).continuousAt hO
      refine ((ENNReal.continuous_ofReal.continuousAt.comp hc.norm)).congr ?_
      filter_upwards [hsplit, hO] with s h1 h2
      rw [nrm, ite_eq_right h1, ite_eq_left h2.2]; rfl
    · -- at the end
      have h0 : nrm g e l t = ⊤ := by rw [nrm, ite_eq_right (not_le.2 h), ite_eq_right (h' ▸ lt_irrefl _)]
      rw [ContinuousAt, h0, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      obtain ⟨t₀, -, h1, h2⟩ := T.blow M
      have h3 : t₀ < t := ENNReal.coe_lt_coe.1 (h' ▸ h1)
      filter_upwards [hsplit, Ioi_mem_nhds h3] with s h4 h5
      rw [nrm, ite_eq_right h4]
      split_ifs with h6
      · rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg M.2).2 (h2 s (le_of_lt h5) h6)
      · exact ENNReal.coe_lt_top
    · refine ContinuousAt.congr (f := fun _ => (⊤ : ℝ≥0∞)) continuousAt_const ?_
      filter_upwards [hsplit, (ENNReal.continuous_coe.tendsto t).eventually (Ioi_mem_nhds h')] with s h1 h2
      rw [nrm, ite_eq_right h1, ite_eq_right (not_lt.2 (le_of_lt h2))]

theorem clk_continuous : Continuous (clk g e l) := by
  refine Continuous.add ?_ (ENNReal.continuous_coe.comp (continuous_id.sub continuous_const))
  refine IsCompact.continuous_sSup isCompact_Icc ?_
  exact T.nrm_continuous.comp (continuous_fst.mul continuous_snd)

theorem clk_top {t : ℝ≥0} (h : l ≤ t) : clk g e l t = ⊤ := by
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (nrm_le_clk (le_refl t)))
  have h1 : ¬ t ≤ e := fun h2 => absurd (T.lt.trans_le h) (not_lt.2 (ENNReal.coe_le_coe.2 h2))
  rw [nrm, ite_eq_right h1, ite_eq_right (not_lt.2 h)]

theorem clk_ne_top {t : ℝ≥0} (h : (t : ℝ≥0∞) < l) : clk g e l t ≠ ⊤ := by
  have h1 : ∃ s ∈ Icc (0 : ℝ≥0) t, ∀ r ∈ Icc (0 : ℝ≥0) t, nrm g e l r ≤ nrm g e l s :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le⟩ T.nrm_continuous.continuousOn
  obtain ⟨s, hs, hmax⟩ := h1
  refine ne_top_of_le_ne_top ?_ (clk_le fun r hr => hmax r ⟨zero_le, hr⟩)
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.coe_ne_top⟩
  rw [nrm]
  split_ifs with h2 h3
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top
  · exact absurd ((ENNReal.coe_le_coe.2 hs.2).trans_lt h) h3

theorem clk_lt {s t : ℝ≥0} (hs : e ≤ s) (hst : s < t) (ht : (t : ℝ≥0∞) < l) :
    clk g e l s < clk g e l t := by
  have h1 : sSup ((fun u : ℝ≥0 => nrm g e l (s * u)) '' Icc 0 1) + ((t - e : ℝ≥0) : ℝ≥0∞) ≤ clk g e l t := by
    refine add_le_add_left (sSup_le ?_) _
    rintro _ ⟨u, hu, rfl⟩
    have ht0 : t ≠ 0 := (zero_le.trans_lt hst).ne'
    refine le_sSup ⟨s * u / t, ⟨zero_le, div_le_one_of_le₀
      ((mul_le_of_le_one_right zero_le hu.2).trans hst.le) zero_le⟩, ?_⟩
    simp only; congr 1; field_simp
  refine lt_of_lt_of_le ?_ h1
  have h2 := T.clk_ne_top ((ENNReal.coe_lt_coe.2 hst).trans ht)
  refine ENNReal.add_lt_add_left (ENNReal.add_ne_top.1 h2).1 (ENNReal.coe_lt_coe.2 ?_)
  exact (tsub_lt_tsub_iff_right hs).2 hst

theorem clk_lt_iff {s t : ℝ≥0} (hs : e ≤ s) (hsl : (s : ℝ≥0∞) < l) :
    clk g e l s < clk g e l t ↔ s < t := by
  refine ⟨fun h => not_le.1 fun h' => absurd h (not_lt.2 (clk_mono h')), fun h => ?_⟩
  rcases lt_or_ge (t : ℝ≥0∞) l with h1 | h1
  · exact T.clk_lt hs h h1
  · rw [T.clk_top h1]; exact (T.clk_ne_top hsl).lt_top

omit T in
theorem clk_tendsto : Tendsto (clk g e l) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  filter_upwards [eventually_gt_atTop (M + e)] with t ht
  refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (lt_tsub_iff_right.2 ht)) le_add_self

/-! ### The inverse clock -/

theorem clkInv_spec {u : ℝ} : e ≤ clkInv g e l u ∧ (clkInv g e l u : ℝ≥0∞) < l ∧
    clk g e l (clkInv g e l u) = ENNReal.ofReal u := by
  have h : ∃ t : ℝ≥0, e ≤ t ∧ (t : ℝ≥0∞) < l ∧ clk g e l t = ENNReal.ofReal u := by
    have h1 : ∃ t, clk g e l t = ENNReal.ofReal u := by
      refine mem_range_of_exists_le_of_exists_ge T.clk_continuous ⟨0, by rw [clk_zero zero_le]; exact zero_le⟩ ?_
      exact ((clk_tendsto (g := g) (e := e) (l := l).eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)).exists).imp fun _ h => le_of_lt h
    obtain ⟨t, ht⟩ := h1
    have htl : (t : ℝ≥0∞) < l := not_le.1 fun h2 => ENNReal.ofReal_ne_top (ht ▸ T.clk_top h2)
    rcases le_total e t with h2 | h2
    · exact ⟨t, h2, htl, ht⟩
    · refine ⟨e, le_rfl, T.lt, ?_⟩
      rw [clk_zero le_rfl, ← ht, clk_zero h2]
  rw [clkInv, dite_eq_left h]
  exact h.choose_spec

theorem clkInv_eq {u : ℝ} {t : ℝ≥0} (h1 : e ≤ t) (h2 : (t : ℝ≥0∞) < l) (h : clk g e l t = ENNReal.ofReal u) :
    clkInv g e l u = t := by
  obtain ⟨h3, h4, h5⟩ := T.clkInv_spec (u := u)
  rcases lt_trichotomy (clkInv g e l u) t with h6 | h6 | h6
  · exact absurd (h5.trans h.symm) (T.clk_lt h3 h6 h2).ne
  · exact h6
  · exact absurd (h.trans h5.symm) (T.clk_lt h1 h6 h4).ne

theorem clkInv_clk {t : ℝ≥0} (h1 : e ≤ t) (h2 : (t : ℝ≥0∞) < l) : clkInv g e l (clk g e l t).toReal = t :=
  T.clkInv_eq h1 h2 (ENNReal.ofReal_toReal (T.clk_ne_top h2)).symm

theorem lt_clkInv {u : ℝ} {t : ℝ≥0} (h1 : e ≤ t) (h2 : (t : ℝ≥0∞) < l) :
    t < clkInv g e l u ↔ clk g e l t < ENNReal.ofReal u := by
  obtain ⟨h3, h4, h5⟩ := T.clkInv_spec (u := u)
  rw [← h5, T.clk_lt_iff h1 h2]

theorem clkInv_lt {u : ℝ} {t : ℝ≥0} :
    clkInv g e l u < t ↔ ENNReal.ofReal u < clk g e l t := by
  obtain ⟨h3, h4, h5⟩ := T.clkInv_spec (u := u)
  rw [← h5, T.clk_lt_iff h3 h4]

theorem clkInv_continuous : Continuous (clkInv g e l) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨h3, h4, h5⟩ := T.clkInv_spec (u := u)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a e with h | h
    · exact Eventually.of_forall fun v => h.trans_le T.clkInv_spec.1
    · have h6 : (a : ℝ≥0∞) < l := (ENNReal.coe_lt_coe.2 ha).trans h4
      filter_upwards [(ENNReal.continuous_ofReal.tendsto u).eventually (Ioi_mem_nhds ((T.lt_clkInv h h6).1 ha))]
        with v hv
      exact (T.lt_clkInv h h6).2 hv
  · filter_upwards [(ENNReal.continuous_ofReal.tendsto u).eventually (Iio_mem_nhds (T.clkInv_lt.1 hb))]
      with v hv
    exact T.clkInv_lt.2 hv

/-! ### The path in its clock -/

theorem path_eq {t : ℝ≥0} (h1 : e ≤ t) (h2 : (t : ℝ≥0∞) < l) : threadPath g e l (clk g e l t).toReal = g t := by
  rw [threadPath, T.clkInv_clk h1 h2]

theorem clkInv_injOn : InjOn (clkInv g e l) (Ici 0) := fun u hu v hv h => by
  have h1 := (T.clkInv_spec (u := u)).2.2
  rw [h, (T.clkInv_spec (u := v)).2.2] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff hv hu).1 h1).symm

/-- **The path in its clock is a segment curve.** -/
theorem isSegCurve : IsSegCurve (threadPath g e l) := by
  refine ⟨?_, ?_, fun u _ => T.mem _ T.clkInv_spec.1 T.clkInv_spec.2.1, ?_, ?_, ?_⟩
  · refine (T.cont.comp_continuous T.clkInv_continuous fun u => ?_).continuousOn
    exact ⟨T.clkInv_spec.1, T.clkInv_spec.2.1⟩
  · intro u hu v hv h
    exact T.clkInv_injOn hu hv
      (T.inj ⟨T.clkInv_spec.1, T.clkInv_spec.2.1⟩ ⟨T.clkInv_spec.1, T.clkInv_spec.2.1⟩ h)
  · rw [threadPath, T.clkInv_eq le_rfl T.lt (by rw [clk_zero le_rfl, ENNReal.ofReal_zero]), T.zero]
  · refine tendsto_atTop.2 fun M => ?_
    obtain ⟨t₀, h0, h1, h2⟩ := T.blow M
    filter_upwards [eventually_gt_atTop (clk g e l t₀).toReal] with u hu
    refine (h2 _ (le_of_lt ((T.lt_clkInv h0 h1).2 ?_)) T.clkInv_spec.2.1).le
    rw [← ENNReal.ofReal_toReal (T.clk_ne_top h1)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hu
  · rw [eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
    have h0 : (0 : ℝ) ≤ u := (interior_subset hu).1
    have hab : clkInv g e l u < clkInv g e l (u + ε / 2) := by
      refine (T.lt_clkInv T.clkInv_spec.1 T.clkInv_spec.2.1).2 ?_
      rw [T.clkInv_spec.2.2]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 (by linarith)
    obtain ⟨t, ht, htH⟩ := T.gen _ _ T.clkInv_spec.1 hab T.clkInv_spec.2.1
    have h1 : e ≤ t := T.clkInv_spec.1.trans ht.1.le
    have h2 : (t : ℝ≥0∞) < l := (ENNReal.coe_lt_coe.2 ht.2).trans T.clkInv_spec.2.1
    have h3 := T.clk_lt T.clkInv_spec.1 ht.1 h2
    have h4 := T.clk_lt h1 ht.2 T.clkInv_spec.2.1
    rw [T.clkInv_spec.2.2] at h3 h4
    have h5 : u < (clk g e l t).toReal := (ENNReal.ofReal_lt_iff_lt_toReal h0 (T.clk_ne_top h2)).1 h3
    have h6 : (clk g e l t).toReal < u + ε / 2 := by
      rw [← ENNReal.ofReal_toReal (T.clk_ne_top h2)] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 h4
    have h7 := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    have h8 : (threadPath g e l (clk g e l t).toReal).im = 0 := h7.2.2
    rw [T.path_eq h1 h2] at h8
    exact (show (0:ℝ) < (g t).im from htH).ne' h8

theorem image_eq {t : ℝ≥0} (h1 : e ≤ t) (h2 : (t : ℝ≥0∞) < l) :
    threadPath g e l '' Icc 0 (clk g e l t).toReal = g '' Icc e t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨clkInv g e l u, ⟨T.clkInv_spec.1, not_lt.1 fun h => ?_⟩, rfl⟩
    have h3 := (T.lt_clkInv h1 h2).1 h
    rw [← ENNReal.ofReal_toReal (T.clk_ne_top h2)] at h3
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 h3) (not_lt.2 hu.2)
  · rintro ⟨s, hs, rfl⟩
    have h3 : (s : ℝ≥0∞) < l := (ENNReal.coe_le_coe.2 hs.2).trans_lt h2
    exact ⟨_, ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (T.clk_ne_top h2) (clk_mono hs.2)⟩,
      T.path_eq hs.1 h3⟩

/-- **The path in its clock, up to the clock value at `t`, is decided by the path up to time `t`.** -/
theorem agree (T' : Thread g' e' l') {t : ℝ≥0} (h1 : ∀ s ≤ t, (s ≤ e ↔ s ≤ e'))
    (h2 : ∀ s ≤ t, ((s : ℝ≥0∞) < l ↔ (s : ℝ≥0∞) < l'))
    (h3 : ∀ s ≤ t, e ≤ s → (s : ℝ≥0∞) < l → g s = g' s) :
    clk g e l t = clk g' e' l' t ∧ AgreeTo (threadPath g e l) (threadPath g' e' l') (clk g e l t) := by
  refine ⟨clk_congr h1 h2 h3, fun v hv hvt => ?_⟩
  rcases hv.eq_or_lt with h0 | h0
  · subst h0; rw [T.isSegCurve.2.2.2.1, T'.isSegCurve.2.2.2.1]
  obtain ⟨h4, h5, h6⟩ := T.clkInv_spec (u := v)
  set s := clkInv g e l v with hs
  have hst : s ≤ t := by
    by_contra h
    push Not at h
    have h7 : clk g e l t < clk g e l s := by
      rcases le_total e t with h8 | h8
      · exact T.clk_lt h8 h h5
      · rw [clk_zero h8, h6]; exact ENNReal.ofReal_pos.2 h0
    exact absurd (h6 ▸ h7) (not_lt.2 hvt)
  have hes : e < s := lt_of_le_of_ne h4 fun h => by
    rw [← h, clk_zero le_rfl] at h6; exact (ENNReal.ofReal_pos.2 h0).ne h6
  have h7 : e' ≤ s := le_of_lt (not_le.1 fun h => not_le.2 hes ((h1 s hst).2 h))
  have h8 : clk g' e' l' s = ENNReal.ofReal v := by
    rw [← clk_congr (fun r hr => h1 r (hr.trans hst)) (fun r hr => h2 r (hr.trans hst))
      (fun r hr => h3 r (hr.trans hst)), h6]
  rw [threadPath, threadPath, ← hs, T'.clkInv_eq h7 ((h2 s hst).1 h5) h8]
  exact h3 s hst h4 h5

end Thread

end Lemmas

end IGBlueprint.Lib.ExtYu
