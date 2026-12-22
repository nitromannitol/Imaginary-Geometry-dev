import IGBlueprint.Lib.N10_6Data
import IGBlueprint.Lib.N2_9
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.N6_3Box
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N25_2Osc
import IGBlueprint.Lib.Koebe

/-!
# Node 10.6: the price of moving the sites to the two extremes

The word at a good record and the word with one mark on each side agree outside two small boxes
around the extremes. Node 6.1 compares the curves stopped at the boxes, and the one-sided cap
estimate, used on both sides, says that the curve of the grouped word seldom meets a box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint

/-! ### Cumulative weights -/

theorem cum_total {w : Word} {s : Side} {t : ℝ} (h : ∀ p ∈ w.atSide s, |p.1| ≤ t) :
    w.cum s t = w.total s := by
  rw [N14_1.cum_list', N8_2Totals.total_eq']
  exact congrArg List.sum (List.map_congr_left fun p hp => if_pos (h p hp))

theorem cum_none {w : Word} {s : Side} {t : ℝ} (h : ∀ p ∈ w.atSide s, t < |p.1|) :
    w.cum s t = 0 := by
  rw [N14_1.cum_list']
  refine List.sum_eq_zero fun u hu => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
  exact if_neg (not_le.2 (h p hp))

theorem total_left {w : Word} {l r : List ℝ} (h : w.hasWeights l r) : w.total .left = l.sum := by
  rw [N8_2Totals.total_eq']
  exact congrArg List.sum h.1

theorem total_right {w : Word} {l r : List ℝ} (h : w.hasWeights l r) :
    w.total .right = r.sum := by
  rw [N8_2Totals.total_eq']
  exact congrArg List.sum h.2

theorem two_left (m n x y : ℝ) : (Word.two m n x y).atSide .left = [(-x, m)] := rfl

theorem two_right (m n x y : ℝ) : (Word.two m n x y).atSide .right = [(y, n)] := rfl

theorem cum_two_left (m n x y t : ℝ) (hx : 0 < x) :
    (Word.two m n x y).cum .left t = if x ≤ t then m else 0 := by
  rw [N14_1.cum_list', two_left]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_neg,
    abs_of_pos hx]

theorem cum_two_right (m n x y t : ℝ) (hy : 0 < y) :
    (Word.two m n x y).cum .right t = if y ≤ t then n else 0 := by
  rw [N14_1.cum_list', two_right]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_of_pos hy]

theorem ordered_grouped {m n x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Word.two m n x y).ordered := by
  have hL : ∀ i, (Word.two m n x y).xL i = -x := fun i => by
    obtain ⟨j, hj⟩ := i
    have : j = 0 := by simpa [Word.two] using hj
    subst this; rfl
  have hR : ∀ i, (Word.two m n x y).xR i = y := fun i => by
    obtain ⟨j, hj⟩ := i
    have : j = 0 := by simpa [Word.two] using hj
    subst this; rfl
  exact ⟨fun i j _ => by rw [hL, hL], fun i => by rw [hL]; linarith,
    fun i j _ => by rw [hR, hR], fun i => by rw [hR]; exact hy.le⟩

theorem ready_grouped {m n x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (Word.two m n x y).ready := by
  refine (N4_6.ready_of_away (ordered_grouped hx hy) fun s p hp => ?_).1
  cases s
  · rw [two_left, List.mem_singleton] at hp
    subst hp
    exact neg_ne_zero.2 hx.ne'
  · rw [two_right, List.mem_singleton] at hp
    subst hp
    exact hy.ne'

/-- A mark of a word is zero or a site of one of its sides. -/
theorem marks_cases {w : Word} {t : ℝ} (h : t ∈ w.marks) :
    t = 0 ∨ t ∈ w.sites .left ∨ t ∈ w.sites .right := by
  rcases h with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨(w.left.get i).2, List.get_mem w.left i⟩)
  · exact Or.inr (Or.inr ⟨(w.right.get i).2, List.get_mem w.right i⟩)

theorem mark_of_mem {w : Word} {s : Side} {p : ℝ × ℝ} (hp : p ∈ w.atSide s) : p.1 ∈ w.marks := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
  cases s
  · exact Or.inr (Or.inl ⟨i, congrArg Prod.fst hi⟩)
  · exact Or.inr (Or.inr ⟨i, congrArg Prod.fst hi⟩)

/-- Finitely many numbers have a common positive bound. -/
theorem exists_bound (L : List ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ u ∈ L, |u| ≤ B := by
  induction L with
  | nil => exact ⟨1, one_pos, fun u hu => absurd hu List.not_mem_nil⟩
  | cons a L ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨max B |a|, lt_max_of_lt_left hB, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with e | hu
    · rw [e]; exact le_max_right _ _
    · exact (h u hu).trans (le_max_left _ _)

/-! ### The two boxes -/

/-- Two boxes of one radius around the extremes `-x` and `y`. -/
def twoBoxes (x y ρ : ℝ) : Boxes := ⟨2, ![-x, y], fun _ => ρ⟩

theorem forall_two {x y ρ : ℝ} {p : ℝ → Prop} (h0 : p (-x)) (h1 : p y) :
    ∀ i, p ((twoBoxes x y ρ).x i) := by
  have h : ∀ i : Fin 2, p ((![-x, y] : Fin 2 → ℝ) i) := Fin.forall_fin_two.2 ⟨h0, h1⟩
  exact h

theorem exists_two {x y ρ : ℝ} {p : ℝ → Prop} (h : ∃ i, p ((twoBoxes x y ρ).x i)) :
    p (-x) ∨ p y := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨i, hi⟩ := h
  exact forall_two (ρ := ρ) (p := fun t => ¬ p t) hn.1 hn.2 i hi

theorem twoBoxes_valid {x y ρ : ℝ} (hρ : 0 < ρ) (hx : ρ < x) (hy : ρ < y) :
    (twoBoxes x y ρ).valid := by
  have hx0 : 0 < x := hρ.trans hx
  have hy0 : 0 < y := hρ.trans hy
  refine ⟨forall_two (p := fun t => 0 < ρ ∧ ρ < |t|) ⟨hρ, by rwa [abs_neg, abs_of_pos hx0]⟩
    ⟨hρ, by rwa [abs_of_pos hy0]⟩, ?_⟩
  have h01 : ρ + ρ < |(-x) - y| := by
    rw [show (-x) - y = -(x + y) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h10 : ρ + ρ < |y - (-x)| := by
    rw [abs_of_pos (by linarith)]; linarith
  have h : ∀ i j : Fin 2, i ≠ j →
      ρ + ρ < |(![-x, y] : Fin 2 → ℝ) i - (![-x, y] : Fin 2 → ℝ) j| :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => h01⟩,
      Fin.forall_fin_two.2 ⟨fun _ => h10, fun h => absurd rfl h⟩⟩
  exact h

theorem confined_of_near {x y ρ b δ : ℝ} (h2b : 2 * b = δ * ρ) (hlt : 2 * b + ρ < x + y)
    (hx : ρ < x) (hy : ρ < y)
    {u : Word} (hl : ∀ t ∈ u.sites .left, |t + x| ≤ 2 * b)
    (hr : ∀ t ∈ u.sites .right, |t - y| ≤ 2 * b) : (twoBoxes x y ρ).confined u δ := by
  intro t ht
  refine forall_two (p := fun c => |t - c| ≤ ρ → |t - c| ≤ δ * ρ) (fun h => ?_) fun h => ?_
  · rcases marks_cases ht with rfl | ht | ht
    · exfalso
      have h2 := abs_le.1 h
      linarith [h2.2]
    · rw [sub_neg_eq_add, ← h2b]; exact hl t ht
    · exfalso
      have h1 := abs_le.1 (hr t ht)
      have h2 := abs_le.1 h
      linarith [h1.1, h2.2]
  · rcases marks_cases ht with rfl | ht | ht
    · exfalso
      have h2 := abs_le.1 h
      linarith [h2.1]
    · exfalso
      have h1 := abs_le.1 (hl t ht)
      have h2 := abs_le.1 h
      linarith [h1.2, h2.1]
    · rw [← h2b]; exact hr t ht

theorem off_boxes {x y ρ t : ℝ} (h : realPt t ∉ (twoBoxes x y ρ).union) :
    ρ < |t + x| ∧ ρ < |t - y| := by
  have hno : ∀ i : Fin 2, ¬ ‖(t : ℂ) - (((![-x, y] : Fin 2 → ℝ) i : ℝ) : ℂ)‖ ≤ ρ := fun i hi =>
    h ⟨N2_9.realPt_mem_closure_half t, OnePoint.coe_ne_infty (t : ℂ), i, hi⟩
  have e : ∀ c : ℝ, ‖(t : ℂ) - (c : ℂ)‖ = |t - c| := fun c => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · have h0 : ¬ ‖(t : ℂ) - ((-x : ℝ) : ℂ)‖ ≤ ρ := hno 0
    rw [e, sub_neg_eq_add] at h0
    exact not_le.1 h0
  · have h1 : ¬ ‖(t : ℂ) - ((y : ℝ) : ℂ)‖ ≤ ρ := hno 1
    rw [e] at h1
    exact not_le.1 h1

/-! ### The cap estimate on both sides -/

/-- The curve comes within `ρ` of the real point `x`. -/
def nearPoint (x ρ : ℝ) : Set Curve := {c | ∃ q ∈ c.finiteTrace, ‖q - (x : ℂ)‖ ≤ ρ}

theorem nearPoint_subset {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    nearPoint x ρ ⊆ N9_2.approaches x (2 * ρ / x) := by
  rintro c ⟨q, hq, h⟩
  refine ⟨q, hq, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hx, div_mul_cancel₀ _ hx.ne']
  linarith

theorem near_right {k B m a C : ℝ} (hk : 0 < k) (hc : N9_2.CapPower k B m m a C) {w : Word}
    (hw : w.ready) (hl : ∀ z, 0 ≤ z → w.cum .left z ≤ B) (hr : ∀ z, 0 ≤ z → m ≤ w.cum .right z)
    {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (h : 2 * ρ / x < 1/8) :
    (chordal k w).real (nearPoint x ρ) ≤ C * (2 * ρ / x) ^ a := by
  haveI : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk hw.1
  exact (measureReal_mono (nearPoint_subset hx hρ)).trans
    (hc w hw hl x hx (fun z hz => hr z hz.1) (fun z hz => hr z (by linarith)) _
      ⟨by positivity, h⟩)

theorem near_left {k B m a C : ℝ} (hk : 0 < k) (hc : N9_2.CapPower k B m m a C) {w : Word}
    (hw : w.ready) (hr : ∀ z, 0 ≤ z → w.cum .right z ≤ B) (hl : ∀ z, 0 ≤ z → m ≤ w.cum .left z)
    {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (h : 2 * ρ / x < 1/8) :
    (chordal k w).real (nearPoint (-x) ρ) ≤ C * (2 * ρ / x) ^ a := by
  haveI : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk hw.1
  have hsub : nearPoint (-x) ρ ⊆
      N1_1.cmap N1_1.iso_mirror ⁻¹' N9_2.approaches x (2 * ρ / x) := by
    rintro c ⟨q, ⟨t, ht, htq⟩, hq⟩
    refine nearPoint_subset hx hρ ⟨-(star q), ⟨t, ht, ?_⟩, ?_⟩
    · rw [N1_3.run_cmap N1_1.iso_mirror c t, htq]
      rfl
    · have e : -(star q) - (x : ℂ) = -(star (q - ((-x : ℝ) : ℂ))) := by
        rw [star_sub, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]
        ring
      rw [e, norm_neg, norm_star]
      exact hq
  have hsw := hc w.swap (N5_4.swap_ready w hw)
    (fun z hz => by rw [N5_4.cum_swap]; exact hr z hz) x hx
    (fun z hz => by rw [N5_4.cum_swap]; exact hl z hz.1)
    (fun z hz => by rw [N5_4.cum_swap]; exact hl z (by linarith)) (2 * ρ / x)
    ⟨by positivity, h⟩
  rw [N15_3.chordal_swap hk hw.1, map_measureReal_apply (N1_1.measurable_cmap N1_1.iso_mirror)
    (N10_1.measurableSet_approaches x (2 * ρ / x))] at hsw
  exact (measureReal_mono hsub).trans hsw

/-! ### From stopped curves to whole curves -/

/-- If the stopped curves are close and one of the two curves seldom meets the boxes, then the
whole curves are close. -/
theorem tv_le_of_miss {k : ℝ} (hk : 0 < k) {v u : Word} (hv : v.ordered) (hu : u.ordered)
    (L : Boxes) {η e : ℝ} (h : tv (L.stopped k v) (L.stopped k u) ≤ η)
    (he : (chordal k u).real (N6_3Box.Miss L)ᶜ ≤ e) :
    tv (chordal k v) (chordal k u) ≤ 2 * η + e := by
  haveI : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk hv
  haveI : IsProbabilityMeasure (chordal k u) := StageLaw.isProbabilityMeasure_chordal hk hu
  haveI : IsFiniteMeasure (L.stopped k v) := by unfold Boxes.stopped; infer_instance
  haveI : IsFiniteMeasure (L.stopped k u) := by unfold Boxes.stopped; infer_instance
  have hM := N6_3Box.measurableSet_miss L
  set M := N6_3Box.Miss L with hMdef
  have key : ∀ A, MeasurableSet A →
      |(chordal k v).real (A ∩ M) - (chordal k u).real (A ∩ M)| ≤ η := by
    intro A hA
    have e1 : ∀ w : Word, (L.stopped k w) (A ∩ M) = chordal k w (A ∩ M) := fun w => by
      have h1 := congrArg (fun μ : Measure Curve => μ A) (N6_3Box.stopped_restrict L k w)
      simpa only [Measure.restrict_apply hA] using h1
    have h2 := (N25_2.le_tv (μ := L.stopped k v) (ν := L.stopped k u) (hA.inter hM)).trans h
    rw [e1, e1] at h2
    exact h2
  have hη : 0 ≤ η := (abs_nonneg _).trans (key univ .univ)
  have hc : (chordal k v).real Mᶜ ≤ η + e := by
    have h1 := (abs_le.1 (key univ .univ)).1
    rw [univ_inter] at h1
    have h2 := probReal_compl_eq_one_sub (μ := chordal k v) hM
    have h3 := probReal_compl_eq_one_sub (μ := chordal k u) hM
    linarith
  refine N25_2.tv_le fun A hA => ?_
  have s1 := measureReal_inter_add_sdiff (μ := chordal k v) (s := A) hM
  have s2 := measureReal_inter_add_sdiff (μ := chordal k u) (s := A) hM
  have d1 : (chordal k v).real (A \ M) ≤ (chordal k v).real Mᶜ :=
    measureReal_mono fun c hc => hc.2
  have d2 : (chordal k u).real (A \ M) ≤ (chordal k u).real Mᶜ :=
    measureReal_mono fun c hc => hc.2
  have n1 : 0 ≤ (chordal k v).real (A \ M) := measureReal_nonneg
  have n2 : 0 ≤ (chordal k u).real (A \ M) := measureReal_nonneg
  have h1 := abs_le.1 (key A hA)
  change |(chordal k v).real A - (chordal k u).real A| ≤ _
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-! ### The comparison at a good record -/

/-- A record whose sites are close to the extremes agrees with the grouped word off the boxes. -/
theorem comparison_grouped {v : Word} {l r : List ℝ} {x y b s : ℝ} (hv : v.hasWeights l r)
    (hr : v.ready) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hs8 : s ≤ 1/8)
    (hb : s ^ 2 * (x + y) = b) (hxρ : 16 * (s * (x + y)) < x) (hyρ : 16 * (s * (x + y)) < y)
    (hsl : ∀ t ∈ v.sites .left, |t + x| ≤ 2 * b) (hsr : ∀ t ∈ v.sites .right, |t - y| ≤ 2 * b) :
    (twoBoxes x y (s * (x + y))).comparison v (.two l.sum r.sum x y) (2 * s) := by
  have hG : 0 < x + y := by linarith
  set ρ := s * (x + y) with hρdef
  have hρ : 0 < ρ := mul_pos hs hG
  have h2b : 2 * b = 2 * s * ρ := by rw [← hb, hρdef]; ring
  have hb0 : 0 < b := by rw [← hb]; positivity
  have hbρ : 2 * b ≤ ρ := by
    rw [h2b]
    calc 2 * s * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      _ = ρ := one_mul ρ
  -- the marks of the record, by their distance from zero
  have mL : ∀ p ∈ v.atSide .left, x - 2 * b ≤ |p.1| ∧ |p.1| ≤ x + 2 * b := fun p hp => by
    have h := abs_le.1 (hsl p.1 ⟨p.2, hp⟩)
    rw [abs_of_neg (by linarith [h.2])]
    constructor <;> linarith [h.1, h.2]
  have mR : ∀ p ∈ v.atSide .right, y - 2 * b ≤ |p.1| ∧ |p.1| ≤ y + 2 * b := fun p hp => by
    have h := abs_le.1 (hsr p.1 ⟨p.2, hp⟩)
    rw [abs_of_pos (by linarith [h.1])]
    constructor <;> linarith [h.1, h.2]
  have offL : ∀ t, ρ < |t - x| → v.cum .left t = (Word.two l.sum r.sum x y).cum .left t := by
    intro t ht
    rw [cum_two_left _ _ _ _ _ hx]
    rcases lt_abs.1 ht with h | h
    · rw [if_pos (by linarith), cum_total fun p hp => (mL p hp).2.trans (by linarith),
        total_left hv]
    · rw [if_neg (by linarith), cum_none fun p hp => lt_of_lt_of_le (by linarith) (mL p hp).1]
  have offR : ∀ t, ρ < |t - y| → v.cum .right t = (Word.two l.sum r.sum x y).cum .right t := by
    intro t ht
    rw [cum_two_right _ _ _ _ _ hy]
    rcases lt_abs.1 ht with h | h
    · rw [if_pos (by linarith), cum_total fun p hp => (mR p hp).2.trans (by linarith),
        total_right hv]
    · rw [if_neg (by linarith), cum_none fun p hp => lt_of_lt_of_le (by linarith) (mR p hp).1]
  refine ⟨twoBoxes_valid hρ (by linarith) (by linarith), by linarith, by linarith, hr,
    ready_grouped hx hy, confined_of_near h2b (by linarith) (by linarith) (by linarith) hsl hsr,
    confined_of_near h2b (by linarith) (by linarith) (by linarith)
      (fun t ht => ?_) (fun t ht => ?_), fun e => ?_,
    fun e t ht hu => ?_⟩
  · obtain ⟨m, hm⟩ := ht
    rw [two_left, List.mem_singleton] at hm
    rw [(Prod.mk.inj hm).1, neg_add_cancel, abs_zero]
    linarith
  · obtain ⟨m, hm⟩ := ht
    rw [two_right, List.mem_singleton] at hm
    rw [(Prod.mk.inj hm).1, sub_self, abs_zero]
    linarith
  · cases e
    · exact offL 0 (by rw [zero_sub, abs_neg, abs_of_pos hx]; linarith)
    · exact offR 0 (by rw [zero_sub, abs_neg, abs_of_pos hy]; linarith)
  · obtain ⟨h1, h2⟩ := off_boxes hu
    cases e
    · have ht0 : t < 0 := by
        have : 0 < -1 * t := ht
        linarith
      refine offL _ ?_
      rw [abs_of_neg ht0, show -t - x = -(t + x) by ring, abs_neg]
      exact h1
    · have ht0 : 0 < t := by
        have : 0 < 1 * t := ht
        linarith
      refine offR _ ?_
      rw [abs_of_pos ht0]
      exact h2

theorem compl_miss_subset (x y ρ : ℝ) :
    (N6_3Box.Miss (twoBoxes x y ρ))ᶜ ⊆ nearPoint (-x) ρ ∪ nearPoint y ρ := by
  intro c hc
  obtain ⟨p, hp, -, hpne, hi⟩ := Set.not_disjoint_iff.1 (show ¬ Disjoint c.trace _ from hc)
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hpne
  | coe q =>
    rcases exists_two (ρ := ρ) (p := fun t => ‖q - (t : ℂ)‖ ≤ ρ) hi with h | h
    · exact Or.inl ⟨q, hp, h⟩
    · exact Or.inr ⟨q, hp, h⟩

/-- **The price of moving the sites to the two extremes.** -/
theorem boxes106 (k : ℝ) (hk : ordinary k) (l r : List ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Price106 k l r ε C c := by
  by_cases hsum : -2 < l.sum ∧ -2 < r.sum
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun w hw b R hb z v _ => absurd ?_ hsum⟩
    obtain ⟨hwt, -, hp, hrt⟩ := hw
    rw [total_right hwt] at hrt
    refine ⟨?_, hrt⟩
    have h1 := hp b hb.1.le
    rw [cum_total fun p hq => hb.2.1 p.1 (mark_of_mem hq), total_left hwt] at h1
    have h2 : k/2 - 2 ≤ l.sum := h1
    linarith [hk.1]
  obtain ⟨hl, hr⟩ := hsum
  obtain ⟨a₁, C₁, ha₁, hC₁, hcap₁⟩ := N10_1.cap_estimate k (max 0 l.sum) (min 0 r.sum)
    (min 0 r.sum) hk (le_max_left _ _) (lt_min (by norm_num) hr)
  obtain ⟨a₂, C₂, ha₂, hC₂, hcap₂⟩ := N10_1.cap_estimate k (max 0 r.sum) (min 0 l.sum)
    (min 0 l.sum) hk (le_max_left _ _) (lt_min (by norm_num) hl)
  obtain ⟨B, hB, hBd⟩ := exists_bound (l ++ r ++ [l.sum, r.sum])
  obtain ⟨K, -, hK⟩ := Koebe.norm_ratio_sub_one_le
  obtain ⟨C₃, hC₃, h61⟩ :=
    (N6_1.n6_1_of_distortion k hk.1 hK).2 (l.length + r.length + 2) B hB
  obtain ⟨a, ha, hle₁, hle₂, hle₃⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ 1 :=
    ⟨min (min a₁ a₂) 1, lt_min (lt_min ha₁ ha₂) one_pos,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨s₀, hs₀, hsε, hs16⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ ε/16 ∧ s₀ ≤ 1/16 :=
    ⟨min (ε/16) (1/16), lt_min (by positivity) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hD₁ : 0 < C₁ * (2/ε)^a₁ := by positivity
  have hD₂ : 0 < C₂ * (2/ε)^a₂ := by positivity
  have hD₃ : 0 < (s₀⁻¹)^a := by positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 4*C₃ + C₁*(2/ε)^a₁ + C₂*(2/ε)^a₂ + (s₀⁻¹)^a := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, a/8, hC, by positivity, ?_⟩
  intro w hw b R hb z v hn
  obtain ⟨hvw, hvr, ⟨hx, hy, hex, hey⟩, hG, hsl, hsr⟩ := hn
  unfold freshChord
  rw [total_left hw.1, total_right hw.1]
  obtain ⟨hb0, -, hR⟩ := hb
  generalize z.2.1 = x at *
  generalize z.2.2 = y at *
  have hR0 : 0 < R := by linarith
  have hG0 : 0 < x + y := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = √(b/(x+y)) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 (div_pos hb0 hG0)
  have hs2 : s^2*(x+y) = b := by
    rw [hsdef, Real.sq_sqrt (div_pos hb0 hG0).le, div_mul_cancel₀ _ hG0.ne']
  have hsR : s ≤ R^(-(1:ℝ)/8) := by
    rw [hsdef]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : (R^(-(1:ℝ)/8))^2 = (R^((1:ℝ)/4))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_neg hR0.le]
      norm_num
    have hP : 0 < R^((1:ℝ)/4) := by positivity
    rw [e1, div_le_iff₀ hG0, le_inv_mul_iff₀ hP, mul_comm]
    exact hG
  have hsa : s^a ≤ R^(-(a/8)) := by
    refine (Real.rpow_le_rpow hs.le hsR ha.le).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsa hC.le)
  have hsa0 : 0 < s^a := by positivity
  have hord := ordered_grouped (m := l.sum) (n := r.sum) hx hy
  haveI : IsProbabilityMeasure (chordal k v) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hvr.1
  haveI : IsProbabilityMeasure (chordal k (.two l.sum r.sum x y)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hord
  by_cases hsmall : s < s₀
  swap
  · have h1 : 1 ≤ (s₀⁻¹)^a * s^a := by
      rw [← Real.mul_rpow (inv_nonneg.2 hs₀.le) hs.le]
      refine Real.one_le_rpow ?_ ha.le
      rw [inv_mul_eq_div, le_div_iff₀ hs₀, one_mul]
      exact not_lt.1 hsmall
    refine N25_2.tv_le_one.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hsa0.le))
    rw [hCdef]
    linarith
  have hsε' : s < ε/16 := hsmall.trans_le hsε
  have hs16' : s < 1/16 := hsmall.trans_le hs16
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = s*(x+y) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have h16 : 16*ρ < ε*(x+y) := by
    have := mul_lt_mul_of_pos_right hsε' hG0
    rw [hρdef]
    linarith
  have hxρ : 16*ρ < x := h16.trans_le hex
  have hyρ : 16*ρ < y := h16.trans_le hey
  have hcomp := comparison_grouped hvw hvr hx hy hs (by linarith) hs2
    (by rw [← hρdef]; exact hxρ) (by rw [← hρdef]; exact hyρ) hsl hsr
  rw [← hρdef] at hcomp
  have hlim : ∀ m ∈ l ++ r ++ [l.sum, r.sum], |m| ≤ B := hBd
  have hvlim : v.limited (l.length + r.length + 2) B := by
    refine ⟨?_, fun e m hm => ?_⟩
    · rw [← hvw.1, ← hvw.2, List.length_map, List.length_map]
      omega
    · refine hlim _ ?_
      cases e
      · have : m.2 ∈ l := by rw [← hvw.1]; exact List.mem_map_of_mem (f := Prod.snd) hm
        simp only [List.mem_append]
        exact Or.inl (Or.inl this)
      · have : m.2 ∈ r := by rw [← hvw.2]; exact List.mem_map_of_mem (f := Prod.snd) hm
        simp only [List.mem_append]
        exact Or.inl (Or.inr this)
  have hulim : (Word.two l.sum r.sum x y).limited (l.length + r.length + 2) B := by
    refine ⟨?_, fun e m hm => ?_⟩
    · show 1 + 1 ≤ _
      omega
    · refine hlim _ ?_
      cases e
      · rw [two_left, List.mem_singleton] at hm
        subst hm
        simp
      · rw [two_right, List.mem_singleton] at hm
        subst hm
        simp
  have htv := h61 _ _ _ _ hcomp hvlim hulim
  -- the grouped curve seldom meets a box
  have hu : (Word.two l.sum r.sum x y).ready := ready_grouped hx hy
  have cL0 : ∀ t, (Word.two l.sum r.sum x y).cum .left t ≤ max 0 l.sum := fun t => by
    rw [cum_two_left _ _ _ _ _ hx]
    split_ifs
    exacts [le_max_right _ _, le_max_left _ _]
  have cL1 : ∀ t, min 0 l.sum ≤ (Word.two l.sum r.sum x y).cum .left t := fun t => by
    rw [cum_two_left _ _ _ _ _ hx]
    split_ifs
    exacts [min_le_right _ _, min_le_left _ _]
  have cR0 : ∀ t, (Word.two l.sum r.sum x y).cum .right t ≤ max 0 r.sum := fun t => by
    rw [cum_two_right _ _ _ _ _ hy]
    split_ifs
    exacts [le_max_right _ _, le_max_left _ _]
  have cR1 : ∀ t, min 0 r.sum ≤ (Word.two l.sum r.sum x y).cum .right t := fun t => by
    rw [cum_two_right _ _ _ _ _ hy]
    split_ifs
    exacts [min_le_right _ _, min_le_left _ _]
  have q1 := near_right hk.1 hcap₁ hu (fun t _ => cL0 t) (fun t _ => cR1 t) hy hρ
    (by rw [div_lt_iff₀ hy]; linarith)
  have q2 := near_left hk.1 hcap₂ hu (fun t _ => cR0 t) (fun t _ => cL1 t) hx hρ
    (by rw [div_lt_iff₀ hx]; linarith)
  have power : ∀ {g a' : ℝ}, 0 < g → ε*(x+y) ≤ g → a ≤ a' → 0 < a' →
      (2*ρ/g)^a' ≤ (2/ε)^a' * s^a := by
    intro g a' hg heg hle ha'
    have h1 : 2*ρ/g ≤ 2/ε*s := by
      rw [div_le_iff₀ hg]
      calc 2*ρ = 2/ε*s*(ε*(x+y)) := by rw [hρdef]; field_simp
        _ ≤ 2/ε*s*g := mul_le_mul_of_nonneg_left heg (by positivity)
    calc (2*ρ/g)^a' ≤ (2/ε*s)^a' := Real.rpow_le_rpow (by positivity) h1 ha'.le
      _ = (2/ε)^a' * s^a' := Real.mul_rpow (by positivity) hs.le
      _ ≤ (2/ε)^a' * s^a := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hs (by linarith) hle) (by positivity)
  have hmiss : (chordal k (.two l.sum r.sum x y)).real (N6_3Box.Miss (twoBoxes x y ρ))ᶜ ≤
      C₂*(2/ε)^a₂*s^a + C₁*(2/ε)^a₁*s^a := by
    refine (measureReal_mono (compl_miss_subset x y ρ)).trans
      ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [mul_assoc]
      exact q2.trans (mul_le_mul_of_nonneg_left (power hx hex hle₂ ha₂) hC₂.le)
    · rw [mul_assoc]
      exact q1.trans (mul_le_mul_of_nonneg_left (power hy hey hle₁ ha₁) hC₁.le)
  have hs1 : s ≤ s^a := by
    have := Real.rpow_le_rpow_of_exponent_ge hs (by linarith) hle₃
    rwa [Real.rpow_one] at this
  refine (tv_le_of_miss hk.1 hvr.1 hord _ htv hmiss).trans ?_
  have h4 : 2*(C₃*(2*s)) ≤ 4*C₃*s^a := by
    calc 2*(C₃*(2*s)) = 4*C₃*s := by ring
      _ ≤ 4*C₃*s^a := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have h5 : 0 ≤ (s₀⁻¹)^a*s^a := by positivity
  rw [hCdef]
  linarith [h4, h5, add_mul (4*C₃ + C₁*(2/ε)^a₁ + C₂*(2/ε)^a₂) ((s₀⁻¹)^a) (s^a),
    add_mul (4*C₃ + C₁*(2/ε)^a₁) (C₂*(2/ε)^a₂) (s^a), add_mul (4*C₃) (C₁*(2/ε)^a₁) (s^a)]

end IGBlueprint.Lib.N10_6
