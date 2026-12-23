import IGBlueprint.Lib.N79_1CovLaw
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N5_1Full

/-!
# Real contacts of a line where the data have no jump

`contact_const`: almost surely, at each real contact `z` of the line strictly between its ends at which the data have no jump, the data are near `z` a constant
between the critical heights. `rat_miss`: rational points of a ray where the word is above the critical value are missed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N62_6Fin.Qk IGBlueprint.Lib.N62_6Fin

local notation "I" => unitInterval

variable {k : ℝ} {b : Steps} {x θ : ℝ}

theorem measurableSet_off (q₁ q₂ : ℝ) {F : Set Sph} (hF : IsClosed F) : MeasurableSet {c : Curve | ∀ t : I, q₁ ≤ t → (t:ℝ) ≤ q₂ → c.rep t ∉ F} := by
  have e : {c : Curve | ∀ t : I, q₁ ≤ t → (t:ℝ) ≤ q₂ → c.rep t ∉ F} = Curve.rep ⁻¹'
      (Prod.fst '' {z : RawCurve × I | (q₁ ≤ z.2 ∧ (z.2:ℝ) ≤ q₂) ∧ z.1 z.2 ∈ F})ᶜ := by
    ext c
    constructor
    · rintro h ⟨⟨a, r⟩, ⟨⟨h5, h6⟩, h7⟩, he⟩
      have he' : a = c.rep := he
      subst he'
      exact h r h5 h6 h7
    · exact fun h t h1 h2 h3 => h ⟨(c.rep, t), ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  rw [e]
  refine CurveRepMeasurable.measurable_rep (isClosedMap_fst_of_compactSpace _ ?_).measurableSet.compl
  exact ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).inter (hF.preimage (continuous_fst.eval continuous_snd))

/-- A passive mark can be put at each point of a ray. -/
theorem exists_mark (hk : 0 < k) {w : Word} (hw : w.ordered) (s : Side) {q : ℝ} (hq : q ∈ s.ray) :
    ∃ v : Word, v.ordered ∧ q ∈ v.marks ∧ (∀ s r, v.cum s r = w.cum s r) ∧ chordal k v = chordal k w := by
  cases s with
  | right =>
    have hq0 : 0 < q := by simpa [Side.ray, Side.sign] using hq
    have hS : ∃ n : ℕ, ∀ h : n < w.right.length, q ≤ w.xR ⟨n, h⟩ := ⟨w.right.length, fun h => absurd h (lt_irrefl _)⟩
    classical
    have hn : Nat.find hS ≤ w.right.length := Nat.find_min' hS fun h => absurd h (lt_irrefl _)
    have hlo : ∀ i : Fin w.right.length, (i:ℕ) < Nat.find hS → w.xR i ≤ q := fun i hi => by
      have h := Nat.find_min hS hi
      push Not at h
      exact h.2.le
    have hhi : ∀ i : Fin w.right.length, Nat.find hS ≤ (i:ℕ) → q ≤ w.xR i := fun i hi =>
      (Nat.find_spec hS (hi.trans_lt i.2)).trans (hw.2.2.1 (Fin.mk_le_mk.2 hi))
    refine ⟨N15_3.insR w (Nat.find hS) q, N15_3.ordered_insR hw hn hq0.le hlo hhi, ?_, N15_3.cum_insR w hn q, N15_3.chordal_insR hk hw hn hq0.le hlo hhi⟩
    exact Or.inr (Or.inr ⟨_, congrArg Prod.fst (N15_3.get_insR_self hn q)⟩)
  | left =>
    have hq0 : q < 0 := by simpa [Side.ray, Side.sign] using hq
    have hS : ∃ n : ℕ, ∀ h : n < w.left.length, w.xL ⟨n, h⟩ ≤ q := ⟨w.left.length, fun h => absurd h (lt_irrefl _)⟩
    classical
    have hn : Nat.find hS ≤ w.left.length := Nat.find_min' hS fun h => absurd h (lt_irrefl _)
    have hlo : ∀ i : Fin w.left.length, (i:ℕ) < Nat.find hS → q ≤ w.xL i := fun i hi => by
      have h := Nat.find_min hS hi
      push Not at h
      exact h.2.le
    have hhi : ∀ i : Fin w.left.length, Nat.find hS ≤ (i:ℕ) → w.xL i ≤ q := fun i hi =>
      (hw.1 (Fin.mk_le_mk.2 hi)).trans (Nat.find_spec hS (hi.trans_lt i.2))
    refine ⟨N15_3.insL w (Nat.find hS) q, N15_3.ordered_insL hw hn hq0.le hlo hhi, ?_, N15_3.cum_insL w hn q, N15_3.chordal_insL hk hw hn hq0.le hlo hhi⟩
    exact Or.inr (Or.inl ⟨_, congrArg Prod.fst (N15_3.get_insL_self hn q)⟩)

theorem ready_cum {w v : Word} (hw : w.ready) (hv : v.ordered) (h : ∀ s r, v.cum s r = w.cum s r) : v.ready := by
  refine ready_of_cum hv fun s => ?_
  rw [h]
  have h1 := hw.2
  by_contra hn
  rw [not_lt] at hn
  refine h1 ?_
  cases s
  · left; rw [Finset.sum_filter]; refine le_trans (le_of_eq ?_) hn
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact propext ⟨fun h => abs_nonpos_iff.2 h, fun h => abs_nonpos_iff.1 h⟩
  · right; rw [Finset.sum_filter]; refine le_trans (le_of_eq ?_) hn
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact propext ⟨fun h => abs_nonpos_iff.2 h, fun h => abs_nonpos_iff.1 h⟩

/-- **Rational points are missed.** -/
theorem rat_miss (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ c ∂chordal k w, ∀ s : Side, ∀ q : ℚ, (q:ℝ) ∈ s.ray → crit k < w.cum s |(q:ℝ)| →
    realPt q ∉ c.trace := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun q => ?_
  by_cases hq : (q:ℝ) ∈ s.ray
  swap
  · exact Eventually.of_forall fun c h => absurd h hq
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_mark hk.1 hw.1 s hq
  rw [← h4]
  filter_upwards [IGBlueprint.Lib.N7_4.ae_avoid_side_marks_chord hk (ready_cum hw h1 h3) s] with c hc _ h5
  exact hc q h2 hq (by rwa [h3])

/-- **The word at contacts.** -/
theorem cum_contact (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ c ∂chordal k w, ∀ s : Side, ∀ α β q₁ q₂ : ℚ, α < β → 0 < q₁ → q₂ < 1 →
    ∀ r : ℝ, (∀ z ∈ Icc (α:ℝ) β, z ∈ s.ray ∧ w.cum s |z| = r) → ∀ t : I, (q₁:ℝ) ≤ t → (t:ℝ) ≤ q₂ → ∀ z ∈ Ioo (α:ℝ) β, c.rep t = realPt z → -2 < r ∧ r < avoid k := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun α => ae_all_iff.2 fun β => ae_all_iff.2 fun q₁ => ae_all_iff.2 fun q₂ => ?_
  by_cases hab : α < β
  swap
  · exact Eventually.of_forall fun c h => absurd h hab
  by_cases hq1 : 0 < q₁
  swap
  · exact Eventually.of_forall fun c _ h => absurd h hq1
  by_cases hq2 : q₂ < 1
  swap
  · exact Eventually.of_forall fun c _ _ h => absurd h hq2
  by_cases hr : ∃ r, ∀ z ∈ Icc (α:ℝ) β, z ∈ s.ray ∧ w.cum s |z| = r
  swap
  · exact Eventually.of_forall fun c _ _ _ r h => absurd ⟨r, h⟩ hr
  obtain ⟨r, hr⟩ := hr
  have hab' : (α:ℝ) < β := by exact_mod_cast hab
  have huniq : ∀ r', (∀ z ∈ Icc (α:ℝ) β, z ∈ s.ray ∧ w.cum s |z| = r') → r' = r := fun r' h =>
    ((h α ⟨le_rfl, hab'.le⟩).2).symm.trans (hr α ⟨le_rfl, hab'.le⟩).2
  have hF : IsClosed (realPt '' Icc (α:ℝ) β) := (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have h1 : -2 < r ∨ ∀ᵐ c ∂chordal k w, ∀ t : I, (q₁:ℝ) ≤ t → (t:ℝ) ≤ q₂ → c.rep t ∉ realPt '' Icc (α:ℝ) β := by
    by_cases h : -2 < r
    · exact Or.inl h
    right
    have h2 := IGBlueprint.Lib.N7_4.ae_trace_ne_bad_and_marks hk hw s
    rw [← N4_5ZT.paired_fst hk.1 hw.1]
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (N4_5K.aem_pair hk.1 hw.1),
      ae_map_iff (measurable_fst.comp_aemeasurable (N4_5K.aem_pair hk.1 hw.1)) (measurableSet_off _ _ hF)]
    filter_upwards [h2] with a ha t ht1 ht2
    rintro ⟨z, hz, he⟩
    have h0 : (0:ℝ) < q₁ := by exact_mod_cast hq1
    have h1 : (q₂:ℝ) < 1 := by exact_mod_cast hq2
    have h3 := (ha t ⟨h0.trans_le ht1, ht2.trans_lt h1⟩ z (hr z hz).1 (by rw [N17_2Chart.run_coe]; exact he.symm)).1
    rw [(hr z hz).2] at h3
    exact h h3
  have h2 : r < avoid k ∨ ∀ᵐ c ∂chordal k w, Disjoint c.realTrace (Ioo (α:ℝ) β) := by
    by_cases h : r < avoid k
    · exact Or.inl h
    right
    exact N5_1Full.n5_1_full k w s _ r hk hw ⟨isOpen_Ioo, isConnected_Ioo hab', fun z hz => (hr z (Ioo_subset_Icc_self hz)).1,
      fun z hz => (hr z (Ioo_subset_Icc_self hz)).2⟩ (not_lt.1 h)
  have h3 : ∀ᵐ c ∂chordal k w, ∀ t : I, (q₁:ℝ) ≤ t → (t:ℝ) ≤ q₂ → ∀ z ∈ Ioo (α:ℝ) β, c.rep t = realPt z → -2 < r := by
    rcases h1 with h | h
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ => h
    · filter_upwards [h] with c hc t a1 a2 z hz he using absurd ⟨z, Ioo_subset_Icc_self hz, he.symm⟩ (hc t a1 a2)
  have h4 : ∀ᵐ c ∂chordal k w, ∀ t : I, (q₁:ℝ) ≤ t → (t:ℝ) ≤ q₂ → ∀ z ∈ Ioo (α:ℝ) β, c.rep t = realPt z → r < avoid k := by
    rcases h2 with h | h
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ => h
    · filter_upwards [h] with c hc t a1 a2 z hz he
      refine absurd hz (disjoint_left.1 hc ?_)
      show realPt z ∈ c.trace
      rw [← he, ← N17_2Chart.run_coe]; exact mem_image_of_mem _ t.2
  filter_upwards [h3, h4] with c h5 h6 _ _ _ r' hr' t a1 a2 z hz he
  rw [huniq r' hr']
  exact ⟨h5 t a1 a2 z hz he, h6 t a1 a2 z hz he⟩

/-- **Contacts where the data have no jump.** -/
theorem contact_const (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) : ∀ᵐ h ∂b.law, ∀ s : Side, ∀ z ∈ s.ray, ∀ t ∈ Ioo (0:ℝ) 1,
    (chd b k x θ h).run t = realPt z → limL b.value (z + x) = limR b.value (z + x) → ∃ C₁, |C₁ + θ * chi k| < lam k ∧ (∀ᶠ y in 𝓝[≠] (z + x), b.value y = C₁) ∧
      ∀ δ > 0, ∃ q ∈ s.ray, |q| < |z| ∧ |q - z| < δ ∧ realPt q ∉ (chd b k x θ h).trace := by
  have hk0 := hk.1
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hl0 : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk0)
  obtain ⟨hl1, hl2⟩ := law_line hk hb x θ
  have h1 := (rat_miss hko hw).and (cum_contact hko hw)
  rw [← N4_5ZT.paired_fst hk0 hw.1, ← hl2] at h1
  have hA := ae_of_ae_map hl1 (ae_of_ae_map measurable_fst.aemeasurable h1)
  filter_upwards [hA] with h ⟨h1, h2⟩ s z hz t ht htz hLR
  set C₁ := limL b.value (z + x) with hC₁
  have hev : ∀ᶠ y in 𝓝[≠] (z + x), b.value y = C₁ := by
    rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup]
    exact ⟨(eventually_limL hb (z + x)).mono fun y h => h.2, (eventually_limR hb (z + x)).mono fun y h => h.2.trans hLR.symm⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨δ₂, hδ₂, hray⟩ := Metric.isOpen_iff.1 (ray_open s) z hz
  have hss : s.sign * s.sign = 1 := N5_2Fin.sign_sq' s
  set r := s.sign * (C₁ + θ * chi k) / lam k - 1 with hr
  have hcum : ∀ w ∈ ball z (min δ₁ δ₂), w ∈ s.ray ∧ (b.word k x θ).cum s |w| = r := by
    intro w hw'
    have hwr := hray (ball_subset_ball (min_le_right _ _) hw')
    refine ⟨hwr, ?_⟩
    have h3 := cum_out hk0 hb x θ s (abs_nonneg w)
    have h4 : s.sign * |w| = w := by
      cases s
      · have : w < 0 := by simpa [Side.ray, Side.sign] using hwr
        rw [abs_of_neg this]; simp [Side.sign]
      · have : 0 < w := by simpa [Side.ray, Side.sign] using hwr
        rw [abs_of_pos this]; simp [Side.sign]
    have h5 : limL b.value (w + x) = C₁ ∧ limR b.value (w + x) = C₁ := by
      rcases eq_or_ne w z with rfl | hne
      · exact ⟨rfl, hLR.symm⟩
      · refine lims_of_eventually ?_
        have h6 : w + x ∈ ball (z + x) δ₁ := by
          have := ball_subset_ball (min_le_left _ _) hw'
          rw [mem_ball, Real.dist_eq] at this ⊢; simpa using this
        have h7 : w + x ≠ z + x := fun h => hne (add_right_cancel h)
        filter_upwards [isOpen_ball.mem_nhds h6, isOpen_ne.mem_nhds h7] with y h8 h9 using hball h8 h9
    have h6 : outL b.value s (w + x) = C₁ := by cases s <;> simp [outL, Side.select, h5.1, h5.2]
    rw [h4, h6] at h3
    have e : s.sign * (C₁ + θ * chi k) = lam k * (1 + (b.word k x θ).cum s |w|) := by
      rw [← h3]; linear_combination lam k * (1 + (b.word k x θ).cum s |w|) * hss
    rw [hr, e, mul_div_cancel_left₀ _ hl0.ne', add_sub_cancel_left]
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn (show z - min δ₁ δ₂ < z by have := lt_min hδ₁ hδ₂; linarith)
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show z < z + min δ₁ δ₂ by have := lt_min hδ₁ hδ₂; linarith)
  obtain ⟨q₁, hq1, hq2⟩ := exists_rat_btwn ht.1
  obtain ⟨q₂, hq3, hq4⟩ := exists_rat_btwn ht.2
  have hrr := h2 s α β q₁ q₂ (by exact_mod_cast hα2.trans hβ1) (by exact_mod_cast hq1) (by exact_mod_cast hq4) r
    (fun w hw' => hcum w (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw'.1, hw'.2])) ⟨t, Ioo_subset_Icc_self ht⟩ hq2.le hq3.le z ⟨hα2, hβ1⟩
    (by rw [← N17_2Chart.run_coe]; exact htz)
  have hav : avoid k < 0 := by unfold avoid; linarith [hk.2]
  refine ⟨C₁, ?_, hev, fun δ hδ => ?_⟩
  · have h3 : |s.sign * (C₁ + θ * chi k) / lam k| < 1 := abs_lt.2 ⟨by linarith [hrr.1], by linarith [hrr.2]⟩
    rw [abs_div, abs_of_pos hl0, div_lt_one hl0, abs_mul] at h3
    have h4 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rwa [h4, one_mul] at h3
  · have hcr : crit k ≤ -2 := by unfold crit; linarith [hk.2]
    have hm := lt_min (lt_min hδ₁ hδ₂) hδ
    have key : ∀ q : ℚ, |(q:ℝ) - z| < min (min δ₁ δ₂) δ → |(q:ℝ)| < |z| → ∃ q ∈ s.ray, |q| < |z| ∧ |q - z| < δ ∧ realPt q ∉ (chd b k x θ h).trace := by
      intro q hq hqz
      obtain ⟨h3, h4⟩ := hcum q (by rw [mem_ball, Real.dist_eq]; exact hq.trans_le (min_le_left _ _))
      exact ⟨q, h3, hqz, hq.trans_le (min_le_right _ _), h1 s q h3 (by rw [h4]; linarith [hrr.1])⟩
    cases s with
    | left =>
      have hz0 : z < 0 := by simpa [Side.ray, Side.sign] using hz
      obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show z < min 0 (z + min (min δ₁ δ₂) δ) from lt_min hz0 (by linarith))
      have h5 := h4.trans_le (min_le_left _ _)
      have h6 := h4.trans_le (min_le_right _ _)
      exact key q (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_neg h5, abs_of_neg hz0]; linarith)
    | right =>
      have hz0 : 0 < z := by simpa [Side.ray, Side.sign] using hz
      obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show max 0 (z - min (min δ₁ δ₂) δ) < z from max_lt hz0 (by linarith))
      have h5 := (le_max_left _ _).trans_lt h3
      have h6 := (le_max_right _ _).trans_lt h3
      exact key q (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_pos h5, abs_of_pos hz0]; linarith)

end IGBlueprint.Lib.N79_1Cov
