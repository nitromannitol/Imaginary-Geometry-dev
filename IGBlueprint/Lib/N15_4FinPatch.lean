import IGBlueprint.Lib.N15_4FinDom
import IGBlueprint.Lib.N6_3FinCover
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N23_1Polarity

/-!
# Node 15.4: a legal chord avoids a compact real set away from the root with positive probability

* `patch b b' m M`: the data `b` with the values of `b'` over `m ≤ |x| ≤ M`, and its cumulatives;
* `real_strips`: the real points `m ≤ |x| ≤ M` lie in every strip over them;
* **`avoid_pos`**: for `0 < k < 4` and a legal word, with positive probability the chord ends at the
  pole and has no real point with `β₁ ≤ |x| ≤ β₂`. The data over that set are replaced by those of
  the unforced chord, which does not touch the real line; then `dom_change`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Fin

/-- The data `b` with the values of `b'` over `m ≤ |x| ≤ M`. -/
def patch (b b' : Steps) (m M : ℝ) : Steps where
  value x := if m ≤ |x| ∧ |x| ≤ M then b'.value x else b.value x
  changes := {m, -m, M, -M} ∪ (b.changes ∪ b'.changes)

theorem eventually_band {m M x : ℝ} (h1 : |x| ≠ m) (h2 : |x| ≠ M) :
    ∀ᶠ z in 𝓝 x, (m ≤ |z| ∧ |z| ≤ M ↔ m ≤ |x| ∧ |x| ≤ M) := by
  have hc : Tendsto (fun z : ℝ => |z|) (𝓝 x) (𝓝 |x|) := (continuous_abs.tendsto x)
  have e1 := hc.eventually (eventually_lt_iff h1)
  have e2 := hc.eventually (eventually_lt_iff h2)
  filter_upwards [e1, e2, hc.eventually_ne h2] with z e1 e2 e3
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨not_lt.1 fun h => absurd (e1.2 h) (not_lt.2 a1), (e2.1 (lt_of_le_of_ne a2 e3)).le⟩
  · rintro ⟨a1, a2⟩
    exact ⟨not_lt.1 fun h => absurd (e1.1 h) (not_lt.2 a1), (e2.2 (lt_of_le_of_ne a2 h2)).le⟩

theorem patch_valid {b b' : Steps} (hb : b.valid) (hb' : b'.valid) (m M : ℝ) :
    (patch b b' m M).valid := by
  intro x hx
  have hx' : ¬(x ∈ ({m, -m, M, -M} : Finset ℝ) ∨ x ∈ b.changes ∨ x ∈ b'.changes) := by
    rwa [← Finset.mem_union, ← Finset.mem_union]
  push Not at hx'
  obtain ⟨h1, h2, h3⟩ := hx'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
  obtain ⟨n1, n2, n3, n4⟩ := h1
  have a1 : |x| ≠ m := fun h => by
    rcases abs_choice x with h' | h' <;> rw [h'] at h
    · exact n1 h
    · exact n2 (by linarith)
  have a2 : |x| ≠ M := fun h => by
    rcases abs_choice x with h' | h' <;> rw [h'] at h
    · exact n3 h
    · exact n4 (by linarith)
  filter_upwards [hb x h2, hb' x h3, eventually_band a1 a2] with z e1 e2 e3
  show (if m ≤ |z| ∧ |z| ≤ M then b'.value z else b.value z) =
    if m ≤ |x| ∧ |x| ≤ M then b'.value x else b.value x
  simp only [e3, e1, e2]

theorem abs_side (s : Side) {r : ℝ} (hr : 0 ≤ r) : |s.sign * r + 0| = r := by
  cases s <;> simp [Side.sign, abs_of_nonneg hr]

theorem patch_cum_out {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {m M r : ℝ} (hr : 0 ≤ r) (s : Side) (h : r < m ∨ M < r) :
    ((patch b b' m M).word k 0 0).cum s r = (b.word k 0 0).cum s r := by
  refine cum_congr hk (patch_valid hb hb' m M) hb hr ?_
  have hc : Tendsto (fun z : ℝ => |z|) (𝓝 (s.sign * r + 0)) (𝓝 r) := by
    have := continuous_abs.tendsto (s.sign * r + 0)
    rwa [abs_side s hr] at this
  rcases h with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
    exact ite_eq_right fun h' => absurd h'.1 (not_le.2 hz)
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
    exact ite_eq_right fun h' => absurd h'.2 (not_le.2 hz)

theorem patch_cum_in {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {m M r : ℝ} (hr : 0 ≤ r) (s : Side) (h : m < r) (h' : r < M) :
    ((patch b b' m M).word k 0 0).cum s r = (b'.word k 0 0).cum s r := by
  refine cum_congr hk (patch_valid hb hb' m M) hb' hr ?_
  have hc : Tendsto (fun z : ℝ => |z|) (𝓝 (s.sign * r + 0)) (𝓝 r) := by
    have := continuous_abs.tendsto (s.sign * r + 0)
    rwa [abs_side s hr] at this
  filter_upwards [hc.eventually (lt_mem_nhds h), hc.eventually (gt_mem_nhds h')] with z h1 h2
  exact ite_eq_left ⟨h1.le, h2.le⟩

theorem patch_legal {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {m M : ℝ} (h1 : ∀ s r, 0 ≤ r → (r < m ∨ M < r) → -2 < (b.word k 0 0).cum s r)
    (h2 : ∀ s r, 0 ≤ r → m < r → r < M → -2 < (b'.word k 0 0).cum s r) :
    ((patch b b' m M).word k 0 0).legal := by
  refine ⟨word_ordered _ _ _ _, fun s r hr => ?_⟩
  have h3 : (({m, M} : Set ℝ) \ {r})ᶜ ∈ 𝓝 r :=
    ((toFinite ({m, M} : Set ℝ)).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨r', ⟨he, hr'⟩, hn⟩ := (((N5_2Fin.eventually_cum ((patch b b' m M).word k 0 0) s r).and
    self_mem_nhdsWithin).and (nhdsWithin_le_nhds h3)).exists
  have hr'' : r < r' := hr'
  have hr0 : 0 ≤ r' := hr.trans hr''.le
  have n1 : r' ≠ m := fun h => hn ⟨Or.inl h, hr''.ne'⟩
  have n2 : r' ≠ M := fun h => hn ⟨Or.inr h, hr''.ne'⟩
  rw [← he]
  rcases lt_or_gt_of_ne n1 with h4 | h4
  · rw [patch_cum_out hk hb hb' hr0 s (Or.inl h4)]; exact h1 s r' hr0 (Or.inl h4)
  · rcases lt_or_gt_of_ne n2 with h5 | h5
    · rw [patch_cum_in hk hb hb' hr0 s h4 h5]; exact h2 s r' hr0 h4 h5
    · rw [patch_cum_out hk hb hb' hr0 s (Or.inr h5)]; exact h1 s r' hr0 (Or.inr h5)

/-- The real points `m ≤ |x| ≤ M`. -/
def band (m M : ℝ) : Set ℝ := {x | m ≤ |x| ∧ |x| ≤ M}

theorem isCompact_band (m M : ℝ) : IsCompact (band m M) := by
  refine isCompact_Icc.of_isClosed_subset (s := Icc (-M) M) ?_ fun x hx => abs_le.1 hx.2
  exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)

theorem isClosed_realPt_band (m M : ℝ) : IsClosed (realPt '' band m M) :=
  ((isCompact_band m M).image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem real_strips {m M η : ℝ} (hη : 0 ≤ η) : realPt '' band m M ⊆ strips m M η := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h1, h2⟩ := hx
  rcases lt_or_ge x 0 with h | h
  · rw [abs_of_neg h] at h1 h2
    exact Or.inl ⟨(x : ℂ), ⟨by simp, by simpa using hη, by simp; linarith, by simp; linarith⟩, rfl⟩
  · rw [abs_of_nonneg h] at h1 h2
    exact Or.inr ⟨(x : ℂ), ⟨by simp, by simpa using hη, by simp; linarith, by simp; linarith⟩, rfl⟩

/-- Thin strips over a band off a closed set. -/
theorem strips_small {K : Set Sph} (hK : IsClosed K) {m M : ℝ}
    (h : Disjoint K (realPt '' band m M)) (hm : 0 < m) :
    ∃ η₀ > 0, ∀ η ≤ η₀, Disjoint K (strips m M η) := by
  have h' : ∀ x ∈ band m M, realPt x ∉ K := fun x hx hxK =>
    disjoint_left.1 h hxK (mem_image_of_mem _ hx)
  obtain ⟨η₁, h1, h1'⟩ := strip_small hK (a := -M) (b := -m) fun x hx => h' x (by
    show m ≤ |x| ∧ |x| ≤ M
    rw [abs_of_neg (by linarith [hx.2])]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  obtain ⟨η₂, h2, h2'⟩ := strip_small hK (a := m) (b := M) fun x hx => h' x (by
    show m ≤ |x| ∧ |x| ≤ M
    rw [abs_of_pos (by linarith [hx.1])]
    exact hx)
  exact ⟨min η₁ η₂, lt_min h1 h2, fun η hη => (h1' η (hη.trans (min_le_left _ _))).union_right
    (h2' η (hη.trans (min_le_right _ _)))⟩

/-- **Positive events that miss a band pass between data that agree off the band.** The event need
not be measurable. -/
theorem pos_of_change {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (heq : ∀ x, x ∉ band m M → b.value x = b'.value x)
    (hr : ∀ s, -2 < (b.word k 0 0).cum s 0) {S : Set Curve}
    (hS : ∀ c ∈ S, Disjoint c.trace (realPt '' band m M))
    (hpos : 0 < chordal k (b'.word k 0 0) S) : 0 < chordal k (b.word k 0 0) S := by
  by_contra h0
  have h0' : chordal k (b.word k 0 0) S = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
  set N := toMeasurable (chordal k (b.word k 0 0)) S with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : chordal k (b.word k 0 0) N = 0 := (measure_toMeasurable _).trans h0'
  have h1 : ∀ n : ℕ, chordal k (b'.word k 0 0)
      (N ∩ Miss (strips m M (min (m / 2) (1 / ((n : ℝ) + 1))))) = 0 := fun n =>
    dom_change hk hb hb' hmM (lt_min (by linarith) (by positivity))
      ((min_le_left _ _).trans_lt (by linarith)) heq hr N hNm
      (measure_mono_null inter_subset_left hN0)
  refine hpos.ne' (measure_mono_null (fun c hc => ?_) (measure_iUnion_null h1))
  obtain ⟨η₀, hη₀, h2⟩ := strips_small (N9_8.isClosed_trace c) (hS c hc) hm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη₀
  exact mem_iUnion.2 ⟨n, subset_toMeasurable _ _ hc, h2 _ ((min_le_right _ _).trans hn.le)⟩

theorem bare_cum {k : ℝ} (hk : 0 < k) (s : Side) (r : ℝ) :
    ((N7_1H.stepsOf k Word.bare).word k 0 0).cum s r = 0 := by
  have h0 : Word.bare.ordered :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have h := (N7_1N.norm_word hk h0).2.1 s r
  refine h.trans ?_
  cases s <;> rfl

/-- The unforced data over a band make the chord avoid the closed band. -/
theorem ae_avoid_band {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) {m M : ℝ} (hm : 0 < m)
    (hmM : m < M) (hc : ∀ s r, m < r → r < M → w.cum s r = 0) :
    ∀ᵐ c ∂chordal k w, N4_5I.Good c ∧ Disjoint c.trace (realPt '' band m M) := by
  have hr := N5_2Fin.ready_of_cum hw.1 fun s => hw.2 s 0 le_rfl
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have h1 := N5_1Full.n5_1_full k w .right (Ioo m M) 0 ⟨hk.1, hk.2.le⟩ hr
    ⟨isOpen_Ioo, isConnected_Ioo hmM, fun x hx => by
      show 0 < (1 : ℝ) * x
      linarith [hx.1], fun x hx => by
      rw [abs_of_pos (hm.trans hx.1)]; exact hc _ _ hx.1 hx.2⟩ hav
  have h2 := N5_1Full.n5_1_full k w .left (Ioo (-M) (-m)) 0 ⟨hk.1, hk.2.le⟩ hr
    ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => by
      show 0 < (-1 : ℝ) * x
      linarith [hx.2], fun x hx => by
      rw [abs_of_neg (by linarith [hx.2])]
      exact hc _ _ (by linarith [hx.2]) (by linarith [hx.1])⟩ hav
  have hM : 0 < M := hm.trans hmM
  filter_upwards [N4_5I.C3a k w ⟨hk.1, hk.2.le⟩ hr hw, h1, h2,
    N23_1.ae_chordal_real_point_polar hk hw hm.ne',
    N23_1.ae_chordal_real_point_polar hk hw hM.ne',
    N23_1.ae_chordal_real_point_polar hk hw (neg_ne_zero.2 hm.ne'),
    N23_1.ae_chordal_real_point_polar hk hw (neg_ne_zero.2 hM.ne')] with c a0 a1 a2 a3 a4 a5 a6
  refine ⟨a0, disjoint_left.2 ?_⟩
  rintro _ hq ⟨x, ⟨x1, x2⟩, rfl⟩
  have hxr : x ∈ c.realTrace := hq
  rcases lt_or_ge x 0 with h | h
  · rw [abs_of_neg h] at x1 x2
    rcases x1.eq_or_lt with e | e
    · exact a5 (by rw [e, neg_neg]; exact hxr)
    rcases x2.eq_or_lt with e' | e'
    · exact a6 (by rw [← e', neg_neg]; exact hxr)
    exact disjoint_left.1 a2 hxr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg h] at x1 x2
    rcases x1.eq_or_lt with e | e
    · exact a3 (by rw [e]; exact hxr)
    rcases x2.eq_or_lt with e' | e'
    · exact a4 (by rw [← e']; exact hxr)
    exact disjoint_left.1 a1 hxr ⟨e, e'⟩

/-- **A legal chord avoids a band with positive probability.** -/
theorem avoid_pos {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) {β₁ β₂ : ℝ} (h1 : 0 < β₁)
    (h2 : β₁ ≤ β₂) :
    0 < chordal k w {c | N4_5I.Good c ∧ Disjoint c.trace (realPt '' band β₁ β₂)} := by
  have hk0 := hk.1
  have hv := N7_1H.stepsOf_valid k w
  have hv' := N7_1H.stepsOf_valid k Word.bare
  have hn := N7_1N.norm_word hk0 hw.1
  have hfw : N7_1N.fw k w = (N7_1H.stepsOf k w).word k 0 0 := rfl
  rw [hfw] at hn
  rw [← hn.2.2]
  have hcum : ∀ s r, 0 ≤ r → -2 < ((N7_1H.stepsOf k w).word k 0 0).cum s r := fun s r hr => by
    rw [hn.2.1]; exact hw.2 s r hr
  have hl := patch_legal (m := β₁) (M := β₂ + 1) hk0 hv hv' (fun s r hr _ => hcum s r hr)
    fun s r _ _ _ => by rw [bare_cum hk0]; norm_num
  have hae := ae_avoid_band (m := β₁) (M := β₂ + 1) hk hl h1 (by linarith) fun s r hr hr' => by
    exact (patch_cum_in hk0 hv hv' (h1.le.trans hr.le) s hr hr').trans (bare_cum hk0 s r)
  have := StageLaw.isProbabilityMeasure_chordal hk0 hl.1
  have hpos : 0 < chordal k ((patch (N7_1H.stepsOf k w) (N7_1H.stepsOf k Word.bare) β₁
      (β₂ + 1)).word k 0 0) {c | N4_5I.Good c ∧ Disjoint c.trace (realPt '' band β₁ (β₂ + 1))} := by
    rw [measure_congr (eventuallyEqSet_univ.2 hae), measure_univ]
    exact one_pos
  have h := pos_of_change (b := N7_1H.stepsOf k w) hk0 hv (patch_valid hv hv' β₁ (β₂ + 1)) h1
    (by linarith) (fun x hx => (ite_eq_right hx).symm) (fun s => hcum s 0 le_rfl)
    (S := {c | N4_5I.Good c ∧ Disjoint c.trace (realPt '' band β₁ (β₂ + 1))})
    (fun c hc => hc.2) hpos
  refine h.trans_le (measure_mono fun c hc => ⟨hc.1, hc.2.mono_right (image_mono ?_)⟩)
  exact fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩

end IGBlueprint.Lib.N15_4Fin
