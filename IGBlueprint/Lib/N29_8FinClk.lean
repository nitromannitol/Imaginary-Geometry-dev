import IGBlueprint.Lib.N29_8FinPos

/-!
# Node 29.8: the adapted clock of a traversal

`Run I Z`: a path `Z` on an open interval `I` of times which starts at the origin and ends at infinity.
`ck`: a clock read from the rational times before `t`; `kp`: its inverse; `runPath`: the half path.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib

/-- A path on an open interval of times from the origin to infinity in the closed half plane. -/
structure Run (I : Set ℝ) (Z : ℝ → ℂ) : Prop where
  op : IsOpen I
  ne : I.Nonempty
  conn : I.OrdConnected
  cont : ContinuousOn Z I
  inj : InjOn Z I
  start : ∀ ε : ℝ, 0 < ε → ∃ s ∈ I, ∀ t ∈ I, t ≤ s → ‖Z t‖ < ε
  far : ∀ R : ℝ, ∃ s ∈ I, ∀ t ∈ I, s ≤ t → R < ‖Z t‖
  mem : ∀ t ∈ I, Z t ∈ closure H \ {0}
  dense : ∀ s t : ℝ, s < t → Icc s t ⊆ I → ∃ r ∈ Ioo s t, Z r ∈ H

open Classical in
/-- The exponential of the first time, read before `t`. -/
def loT (I : Set ℝ) (t : ℝ) (s : ℚ) : ℝ := if (s : ℝ) ∈ I ∧ (s : ℝ) ≤ t then Real.exp s else Real.exp t

@[inherit_doc loT]
def ckLo (I : Set ℝ) (t : ℝ) : ℝ := ⨅ s : ℚ, loT I t s

open Classical in
/-- The largest modulus before `t`. -/
def hiT (I : Set ℝ) (Z : ℝ → ℂ) (t : ℝ) (s : ℚ) : ℝ := if (s : ℝ) ∈ I ∧ (s : ℝ) ≤ t then ‖Z s‖ else 0

@[inherit_doc hiT]
def ckHi (I : Set ℝ) (Z : ℝ → ℂ) (t : ℝ) : ℝ := ⨆ s : ℚ, hiT I Z t s

/-- The adapted clock. -/
def ck (I : Set ℝ) (Z : ℝ → ℂ) (t : ℝ) : ℝ := Real.exp t - ckLo I t + ckHi I Z t

/-- The inverse of the clock. -/
def kp (I : Set ℝ) (Z : ℝ → ℂ) (u : ℝ≥0) : ℝ := Function.invFunOn (ck I Z) I u

open Classical in
/-- The half path on the adapted clock. -/
def runPath (I : Set ℝ) (Z : ℝ → ℂ) : HalfPath := ⟨fun u => if u = 0 then 0 else Z (kp I Z u)⟩

variable {I : Set ℝ} {Z : ℝ → ℂ}

theorem ckLo_bdd (t : ℝ) : BddBelow (range (loT I t)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, rfl⟩
  unfold loT
  split_ifs <;> positivity

theorem ckLo_le {s t : ℝ} {q : ℚ} (hq : (q : ℝ) ∈ I) (hs : (q : ℝ) ≤ s) (hqt : (q : ℝ) ≤ t) :
    ckLo I t ≤ Real.exp s := by
  refine (ciInf_le (ckLo_bdd t) q).trans ?_
  unfold loT
  rw [ite_eq_left ⟨hq, hqt⟩]
  exact Real.exp_le_exp.2 hs

theorem ex_rat (h : Run I Z) {t : ℝ} (ht : t ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ I ∧ (q : ℝ) < t ∧ t - ε < q := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h.op t ht
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t - min δ ε < t by have := lt_min hδ hε; linarith)
  refine ⟨q, hb ?_, h2, by linarith [min_le_right δ ε]⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left δ ε]

theorem ckLo_lt (h : Run I Z) {t : ℝ} (ht : t ∈ I) : ckLo I t < Real.exp t := by
  obtain ⟨q, hq, hqt, -⟩ := ex_rat h ht one_pos
  exact (ckLo_le hq le_rfl hqt.le).trans_lt (Real.exp_lt_exp.2 hqt)

/-- The first time is read already before `t`. -/
theorem ckLo_eq (h : Run I Z) {s t : ℝ} (hs : s ∈ I) (hst : s ≤ t) : ckLo I t = ckLo I s := by
  refine le_antisymm (le_ciInf fun q => ?_) (le_ciInf fun q => ?_)
  · unfold loT
    split_ifs with hq
    · exact ckLo_le hq.1 le_rfl (hq.2.trans hst)
    · obtain ⟨q', h1, h2, -⟩ := ex_rat h hs one_pos
      exact ckLo_le h1 h2.le (h2.le.trans hst)
  · unfold loT
    split_ifs with hq
    · by_cases hqs : (q : ℝ) ≤ s
      · exact ckLo_le hq.1 le_rfl hqs
      · exact (ckLo_lt h hs).le.trans (Real.exp_le_exp.2 (not_le.1 hqs).le)
    · exact (ckLo_lt h hs).le.trans (Real.exp_le_exp.2 hst)

theorem norm_bdd (h : Run I Z) {t : ℝ} (ht : t ∈ I) : ∃ C, 0 ≤ C ∧ ∀ s ∈ I, s ≤ t → ‖Z s‖ ≤ C := by
  obtain ⟨s₀, hs₀, h1⟩ := h.start 1 one_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    ((h.cont.mono (h.conn.out hs₀ ht)).norm)).isBounded.bddAbove
  refine ⟨max C 1, zero_le_one.trans (le_max_right _ _), fun s hs hst => ?_⟩
  rcases le_total s s₀ with h2 | h2
  · exact (h1 s hs h2).le.trans (le_max_right _ _)
  · exact (hC ⟨s, ⟨h2, hst⟩, rfl⟩).trans (le_max_left _ _)

theorem ckHi_bdd (h : Run I Z) {t : ℝ} (ht : t ∈ I) : BddAbove (range (hiT I Z t)) := by
  obtain ⟨C, hC0, hC⟩ := norm_bdd h ht
  refine ⟨C, ?_⟩
  rintro _ ⟨s, rfl⟩
  unfold hiT
  split_ifs with hs
  · exact hC _ hs.1 hs.2
  · exact hC0

theorem ckHi_le {t C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s ∈ I, s ≤ t → ‖Z s‖ ≤ C) : ckHi I Z t ≤ C := by
  refine ciSup_le fun q => ?_
  unfold hiT
  split_ifs with hq
  · exact hC _ hq.1 hq.2
  · exact hC0

theorem le_ckHi (h : Run I Z) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : ‖Z s‖ ≤ ckHi I Z t := by
  by_contra hn
  push Not at hn
  have h1 : ∀ᶠ r in 𝓝[I] s, ckHi I Z t < ‖Z r‖ := (h.cont s hs).norm.eventually (lt_mem_nhds hn)
  rw [h.op.nhdsWithin_eq hs] at h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨q, hq, hqs, hqe⟩ := ex_rat h hs hε
  have h2 := hb (y := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine absurd (le_ciSup (ckHi_bdd h ht) q) (not_le.2 ?_)
  unfold hiT
  rw [ite_eq_left ⟨hq, hqs.le.trans hst⟩]
  exact h2

theorem ckHi_mono (h : Run I Z) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : ckHi I Z s ≤ ckHi I Z t :=
  ckHi_le ((norm_nonneg _).trans (le_ckHi h hs ht hst)) fun r hr hrs => le_ckHi h hr ht (hrs.trans hst)

theorem ck_mono (h : Run I Z) : StrictMonoOn (ck I Z) I := fun s hs t ht hst => by
  have h1 := ckLo_eq h hs hst.le
  have h2 := ckHi_mono h hs ht hst.le
  have h3 := Real.exp_lt_exp.2 hst
  unfold ck
  linarith

theorem norm_le_ck (h : Run I Z) {t : ℝ} (ht : t ∈ I) : ‖Z t‖ ≤ ck I Z t := by
  have h1 := le_ckHi h ht ht le_rfl
  have h2 := ckLo_lt h ht
  unfold ck; linarith

theorem ck_pos (h : Run I Z) {t : ℝ} (ht : t ∈ I) : 0 < ck I Z t :=
  (norm_pos_iff.2 fun h0 => (h.mem t ht).2 h0).trans_le (norm_le_ck h ht)

theorem ckHi_cont (h : Run I Z) : ContinuousOn (ckHi I Z) I := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, h.op.nhdsWithin_eq ht₀, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ r in 𝓝[I] t₀, ‖Z r‖ ∈ Ioo (‖Z t₀‖ - ε / 4) (‖Z t₀‖ + ε / 4) :=
    (h.cont t₀ ht₀).norm.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [h.op.nhdsWithin_eq ht₀] at h1
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and (h.op.mem_nhds ht₀))
  have hkey : ∀ s t, dist s t₀ < δ → dist t t₀ < δ → s ≤ t → ckHi I Z s ≤ ckHi I Z t ∧ ckHi I Z t ≤ ckHi I Z s + ε / 2 := by
    intro s t hs ht hst
    have hs' := hb hs
    have ht' := hb ht
    refine ⟨ckHi_mono h hs'.2 ht'.2 hst, ckHi_le ?_ fun r hr hrt => ?_⟩
    · linarith [(norm_nonneg _).trans (le_ckHi h hs'.2 hs'.2 le_rfl)]
    · rcases le_total r s with h2 | h2
      · linarith [le_ckHi h hr hs'.2 h2]
      · have h3 : dist r t₀ < δ := by
          rw [Real.dist_eq, abs_lt] at hs ht ⊢
          constructor <;> linarith
        have h4 := (hb h3).1.2
        have h5 := le_ckHi h hs'.2 hs'.2 le_rfl
        linarith [hs'.1.1]
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => ?_⟩
  have h0 : dist t₀ t₀ < δ := by rw [dist_self]; exact hδ
  rw [Real.dist_eq, abs_lt]
  rcases le_total t t₀ with h2 | h2
  · have := hkey t t₀ ht h0 h2; constructor <;> linarith
  · have := hkey t₀ t h0 ht h2; constructor <;> linarith

theorem ck_cont (h : Run I Z) : ContinuousOn (ck I Z) I := by
  obtain ⟨s₀, hs₀⟩ := h.ne
  have h1 : ContinuousOn (fun t => Real.exp t - ckLo I s₀ + ckHi I Z t) I :=
    (Real.continuous_exp.continuousOn.sub continuousOn_const).add (ckHi_cont h)
  refine h1.congr fun t ht => ?_
  unfold ck
  rcases le_total s₀ t with h2 | h2
  · rw [ckLo_eq h hs₀ h2]
  · rw [ckLo_eq h ht h2]

/-- The clock starts at zero. -/
theorem ck_start (h : Run I Z) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ I, ck I Z s < ε := by
  obtain ⟨s₀, hs₀, h1⟩ := h.start (ε / 2) (by linarith)
  -- a rational time at which the infimum is almost attained
  obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt (show ckLo I s₀ < ckLo I s₀ + ε / 4 by linarith)
  have h2 : ∃ s ∈ I, s ≤ s₀ ∧ Real.exp s < ckLo I s₀ + ε / 4 := by
    unfold loT at hq
    split_ifs at hq with h3
    · exact ⟨q, h3.1, h3.2, hq⟩
    · exact ⟨s₀, hs₀, le_rfl, hq⟩
  obtain ⟨s, hs, hss, h3⟩ := h2
  refine ⟨s, hs, ?_⟩
  have h4 := ckLo_eq h hs hss
  have h5 : ckHi I Z s ≤ ε / 2 := ckHi_le (by linarith) fun r hr hrs => (h1 r hr (hrs.trans hss)).le
  unfold ck; linarith

theorem ck_surj (h : Run I Z) {u : ℝ} (hu : 0 < u) : ∃ t ∈ I, ck I Z t = u := by
  obtain ⟨s, hs, h1⟩ := ck_start h hu
  obtain ⟨t, ht, h2⟩ := h.far u
  have h3 := (h2 t ht le_rfl).trans_le (norm_le_ck h ht)
  obtain ⟨r, hr, h4⟩ := h.conn.isPreconnected.intermediate_value hs ht (ck_cont h) ⟨h1.le, h3.le⟩
  exact ⟨r, hr, h4⟩

theorem kp_mem (h : Run I Z) {u : ℝ≥0} (hu : 0 < u) : kp I Z u ∈ I :=
  Function.invFunOn_mem (ck_surj h hu)

theorem ck_kp (h : Run I Z) {u : ℝ≥0} (hu : 0 < u) : ck I Z (kp I Z u) = u :=
  Function.invFunOn_eq (ck_surj h hu)

theorem kp_ck (h : Run I Z) {t : ℝ} (ht : t ∈ I) : kp I Z (ck I Z t).toNNReal = t := by
  have h1 : 0 < (ck I Z t).toNNReal := Real.toNNReal_pos.2 (ck_pos h ht)
  refine (ck_mono h).injOn (kp_mem h h1) ht ?_
  rw [ck_kp h h1, Real.coe_toNNReal _ (ck_pos h ht).le]

/-- Comparison of the two clocks. -/
theorem kp_lt (h : Run I Z) {u : ℝ≥0} (hu : 0 < u) {t : ℝ} (ht : t ∈ I) : kp I Z u < t ↔ (u : ℝ) < ck I Z t := by
  rw [← (ck_mono h).lt_iff_lt (kp_mem h hu) ht, ck_kp h hu]

theorem kp_le (h : Run I Z) {u : ℝ≥0} (hu : 0 < u) {t : ℝ} (ht : t ∈ I) : kp I Z u ≤ t ↔ (u : ℝ) ≤ ck I Z t := by
  rw [← (ck_mono h).le_iff_le (kp_mem h hu) ht, ck_kp h hu]

theorem kp_mono (h : Run I Z) : StrictMonoOn (kp I Z) (Ioi 0) := fun u hu v hv huv => by
  rw [kp_lt h hu (kp_mem h hv), ck_kp h hv]; exact_mod_cast huv

theorem kp_cont (h : Run I Z) : ContinuousOn (kp I Z) (Ioi 0) := by
  have := h.conn
  intro u hu
  have hu' : (0 : ℝ≥0) < u := hu
  rw [ContinuousWithinAt, isOpen_Ioi.nhdsWithin_eq hu, tendsto_order]
  have hk := kp_mem h hu'
  constructor
  · intro a ha
    obtain ⟨q, hq, hqk, hqa⟩ := ex_rat h hk (sub_pos.2 ha)
    have h1 := (kp_lt h hu' hq).not.1 (not_lt.2 hqk.le)
    have h2 : ck I Z q < u := by rw [← ck_kp h hu']; exact ck_mono h hq hk hqk
    filter_upwards [(NNReal.continuous_coe.tendsto u).eventually (lt_mem_nhds h2), isOpen_Ioi.mem_nhds hu] with v hv hv0
    have h3 := (kp_le h hv0 hq).not.2 (not_le.2 hv)
    linarith [not_le.1 h3]
  · intro a ha
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h.op _ hk
    set b := kp I Z u + min (δ / 2) ((a - kp I Z u) / 2) with hbdef
    have hpos : 0 < min (δ / 2) ((a - kp I Z u) / 2) := lt_min (by linarith) (by linarith)
    have hbI : b ∈ I := hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (δ / 2) ((a - kp I Z u) / 2)])
    have h2 : (u : ℝ) < ck I Z b := by rw [← ck_kp h hu']; exact ck_mono h hk hbI (by linarith)
    filter_upwards [(NNReal.continuous_coe.tendsto u).eventually (gt_mem_nhds h2), isOpen_Ioi.mem_nhds hu] with v hv hv0
    have h3 := (kp_lt h hv0 hbI).2 hv
    linarith [min_le_right (δ / 2) ((a - kp I Z u) / 2)]

theorem run_zero : (runPath I Z).η 0 = 0 := ite_eq_left rfl

theorem run_eq {u : ℝ≥0} (hu : 0 < u) : (runPath I Z).η u = Z (kp I Z u) := ite_eq_right hu.ne'

theorem run_ck (h : Run I Z) {t : ℝ} (ht : t ∈ I) : (runPath I Z).η (ck I Z t).toNNReal = Z t := by
  rw [run_eq (Real.toNNReal_pos.2 (ck_pos h ht)), kp_ck h ht]

theorem run_inj (h : Run I Z) : Function.Injective (runPath I Z).η := by
  have h0 : ∀ u : ℝ≥0, 0 < u → (runPath I Z).η u ≠ 0 := fun u hu => by
    rw [run_eq hu]; exact (h.mem _ (kp_mem h hu)).2
  intro u v huv
  rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu <;> rcases eq_or_lt_of_le (zero_le (a := v)) with hv | hv
  · rw [← hu, ← hv]
  · rw [← hu, run_zero] at huv; exact absurd huv.symm (h0 v hv)
  · rw [← hv, run_zero] at huv; exact absurd huv (h0 u hu)
  · rw [run_eq hu, run_eq hv] at huv
    have := congrArg (ck I Z) (h.inj (kp_mem h hu) (kp_mem h hv) huv)
    rw [ck_kp h hu, ck_kp h hv] at this
    exact_mod_cast this

theorem run_norm (h : Run I Z) (u : ℝ≥0) : ‖(runPath I Z).η u‖ ≤ u := by
  rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu
  · rw [← hu, run_zero]; simp
  · rw [run_eq hu, ← ck_kp h hu]; exact norm_le_ck h (kp_mem h hu)

theorem run_valid (h : Run I Z) : (runPath I Z).valid := by
  refine ⟨continuous_iff_continuousAt.2 fun u => ?_, run_zero, fun u => ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu
    · rw [← hu, ContinuousAt, run_zero]
      refine squeeze_zero_norm (run_norm h) ?_
      have := NNReal.continuous_coe.tendsto (0 : ℝ≥0)
      simpa using this
    · have h1 : ContinuousAt (fun u => Z (kp I Z u)) u :=
        ((h.cont.comp (kp_cont h) fun v hv => kp_mem h hv).continuousAt (isOpen_Ioi.mem_nhds hu))
      refine h1.congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv using (run_eq hv).symm
  · rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu
    · rw [← hu, run_zero]; simp
    · rw [run_eq hu]
      have h1 := (h.mem _ (kp_mem h hu)).1
      have h2 : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
        closure_minimal (fun z hz => le_of_lt (show 0 < z.im from hz)) (isClosed_le continuous_const Complex.continuous_im)
      exact h2 h1
  · have h1 : Tendsto (fun u => ‖(runPath I Z).η u‖) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro R
      obtain ⟨s, hs, h2⟩ := h.far R
      filter_upwards [eventually_ge_atTop (max (ck I Z s).toNNReal 1)] with u hu
      have hu0 : 0 < u := zero_lt_one.trans_le ((le_max_right _ _).trans hu)
      rw [run_eq hu0]
      refine (h2 _ (kp_mem h hu0) ?_).le
      by_contra hn
      have h3 := (kp_lt h hu0 hs).1 (not_le.1 hn)
      have h4 : (ck I Z s).toNNReal ≤ u := (le_max_left _ _).trans hu
      rw [Real.toNNReal_le_iff_le_coe] at h4
      linarith
    have h3 : Tendsto (runPath I Z).η atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact h1
    exact OnePoint.tendsto_coe_infty.comp h3
  · rw [dense_iff_inter_open]
    rintro V hV ⟨u, hu⟩
    have h1 : ∃ v ∈ V, 0 < v := by
      rcases eq_or_lt_of_le (zero_le (a := u)) with h0 | h0
      · have h2 : ∀ᶠ v in 𝓝[>] u, v ∈ V := mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hu)
        obtain ⟨v, hv, hv'⟩ := (h2.and self_mem_nhdsWithin).exists
        exact ⟨v, hv, h0 ▸ hv'⟩
      · exact ⟨u, hu, h0⟩
    obtain ⟨v, hv, hv0⟩ := h1
    obtain ⟨w, hw, hw'⟩ : ∃ w, v < w ∧ Icc v w ⊆ V := by
      obtain ⟨w, hw, hw'⟩ := exists_Ico_subset_of_mem_nhds (hV.mem_nhds hv) ⟨v + 1, lt_add_one v⟩
      obtain ⟨w', h2, h3⟩ := exists_between hw
      exact ⟨w', h2, fun x hx => hw' ⟨hx.1, hx.2.trans_lt h3⟩⟩
    have hw0 := hv0.trans hw
    obtain ⟨r, hr, hrH⟩ := h.dense _ _ (kp_mono h hv0 hw0 hw) (h.conn.out (kp_mem h hv0) (kp_mem h hw0))
    have hrI := h.conn.out (kp_mem h hv0) (kp_mem h hw0) (Ioo_subset_Icc_self hr)
    refine ⟨(ck I Z r).toNNReal, hw' ⟨?_, ?_⟩, ?_⟩
    · have := (kp_lt h hv0 hrI).1 hr.1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (ck_pos h hrI).le]; exact this.le
    · have := (kp_le h hw0 hrI).not.1 (not_le.2 hr.2)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (ck_pos h hrI).le]; exact (not_le.1 this).le
    · show (runPath I Z).η _ ∈ H
      rw [run_ck h hrI]; exact hrH

end IGBlueprint.Lib.N29_8Fin
