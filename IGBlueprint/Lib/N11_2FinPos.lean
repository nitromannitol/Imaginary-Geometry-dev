import IGBlueprint.Lib.N11_2FinRest
import IGBlueprint.Lib.N13_1FinRst
import IGBlueprint.Lib.N14_1GraphAgreement

/-!
# Node 11.2: the chord of two far marks completes through a tube

`pos_of`: from `Start` and the restart `rest_of` at a circle. The division of the trail is moved such that only its last piece reaches the pole; the last patch
contains the outside of a disk of radius `R₀`, and the chord follows the trail up to the circle of radius `4 R₀` and does not come back to
the disk of radius `R₀` afterwards.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_2FinPos

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs
open IGBlueprint.Lib.N13_1Fin (Stub part_stub)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The division can be moved such that only the last piece reaches the end. -/
theorem early {T : Tube} {c : Curve} (hT : T.valid) (h : T.follows c) :
    ∃ v ∈ Ioo (0 : ℝ) 1, ∃ b : ℕ → ℝ, b 0 = 0 ∧ (∀ i < T.n, b i ≤ v) ∧ (∀ i < T.n, 0 ≤ b i) ∧ b T.n = 1 ∧
      (∀ i < T.n, b i ≤ b (i + 1)) ∧ ∀ i < T.n, c.run '' Icc (b i) (b (i + 1)) ⊆ T.patch i := by
  obtain ⟨a, ⟨a0, a1, am⟩, h⟩ := h
  have hmono : ∀ j ≤ T.n, ∀ i ≤ j, a i ≤ a j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.le_succ_iff.1 hi with h1 | rfl
      · exact (ih (by omega) i h1).trans (am j (by omega))
      · exact le_rfl
  have hI : ∀ i ≤ T.n, a i ∈ unitInterval := fun i hi =>
    ⟨by rw [← a0]; exact hmono i hi 0 (Nat.zero_le _), by rw [← a1]; exact hmono _ le_rfl i hi⟩
  have hp : ∀ i < T.n, c.run '' Icc (a i) (a (i + 1)) ⊆ T.patch i := fun i hi => by
    rw [← N15_1.trace_part c (hI i hi.le).1 (am i hi) (hI (i + 1) hi).2]; exact h i hi
  have hn : T.n - 1 + 1 = T.n := Nat.sub_add_cancel hT.1
  have hlast : c.run 1 ∈ T.patch (T.n - 1) := hp (T.n - 1) (by have := hT.1; omega)
    ⟨1, by rw [hn, a1]; exact ⟨(hI _ (by omega)).2, le_rfl⟩, rfl⟩
  have hcont := N5_2Fin.continuousOn_run c
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hnear : ∀ O : Set Sph, IsOpen O → c.run 1 ∈ O → ∃ δ > 0, ∀ x ∈ unitInterval, 1 - δ < x → c.run x ∈ O := by
    intro O hO h1
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 ((hcont 1 h1I).preimage_mem_nhdsWithin (hO.mem_nhds h1))
    exact ⟨δ, hδ, fun x hx h3 => h2 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2], hx⟩⟩
  -- a common bound
  have hd : ∀ i, ∃ δ > 0, i < T.n → (a i < 1 → a i ≤ 1 - δ) ∧ (a i = 1 → ∀ x ∈ unitInterval, 1 - δ < x → c.run x ∈ T.patch i) := by
    intro i
    by_cases hi : i < T.n
    · rcases (hI i hi.le).2.lt_or_eq with h1 | h1
      · exact ⟨1 - a i, by linarith, fun _ => ⟨fun _ => by linarith, fun h2 => absurd h2 h1.ne⟩⟩
      · obtain ⟨δ, hδ, h2⟩ := hnear _ (hT.2 i hi) (by
          have := hp i hi ⟨a i, ⟨le_rfl, am i hi⟩, rfl⟩
          rwa [h1] at this)
        exact ⟨δ, hδ, fun _ => ⟨fun h3 => absurd h1 h3.ne, fun _ => h2⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose δ hδ hδ' using hd
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hnear _ (hT.2 (T.n - 1) (by have := hT.1; omega)) hlast
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e < δ₁ ∧ ∀ i < T.n, e < δ i := by
    have hne : (Finset.range T.n).Nonempty := ⟨0, Finset.mem_range.2 hT.1⟩
    set m := (Finset.range T.n).inf' hne δ with hm
    have hm0 : 0 < m := (Finset.lt_inf'_iff hne).2 fun i _ => hδ i
    refine ⟨min (min m δ₁) 1 / 2, by positivity, ?_, ?_, fun i hi => ?_⟩
    · linarith [min_le_right (min m δ₁) 1]
    · have : min (min m δ₁) 1 ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · have h1 : min (min m δ₁) 1 ≤ m := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : m ≤ δ i := Finset.inf'_le _ (Finset.mem_range.2 hi)
      linarith
  set v := 1 - e with hv
  have hvI : v ∈ unitInterval := ⟨by linarith, by linarith⟩
  have hav : ∀ i < T.n, a i ≤ v ∨ a i = 1 ∧ c.run v ∈ T.patch i := fun i hi => by
    rcases (hI i hi.le).2.lt_or_eq with h1 | h1
    · exact Or.inl (by linarith [(hδ' i hi).1 h1, he3 i hi])
    · exact Or.inr ⟨h1, (hδ' i hi).2 h1 v hvI (by linarith [he3 i hi])⟩
  refine ⟨v, ⟨by linarith, by linarith⟩, fun i => if i < T.n then min (a i) v else 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce; rw [ite_eq_left hT.1, a0]; exact min_eq_left hvI.1
  · intro i hi; beta_reduce; rw [ite_eq_left hi]; exact min_le_right _ _
  · intro i hi; beta_reduce; rw [ite_eq_left hi]; exact le_min (hI i hi.le).1 hvI.1
  · exact ite_eq_right (lt_irrefl _)
  · intro i hi
    beta_reduce
    rw [ite_eq_left hi]
    split_ifs with h1
    · exact min_le_min_right _ (am i hi)
    · exact (min_le_right _ _).trans hvI.2
  · intro i hi
    beta_reduce
    rw [ite_eq_left hi]
    rintro _ ⟨x, hx, rfl⟩
    split_ifs at hx with h1
    · rcases hav i hi with h2 | ⟨-, h2⟩
      · rw [min_eq_left h2] at hx
        exact hp i hi ⟨x, ⟨hx.1, hx.2.trans (min_le_left _ _)⟩, rfl⟩
      · rcases le_or_gt (a i) v with h3 | h3
        · rw [min_eq_left h3] at hx
          exact hp i hi ⟨x, ⟨hx.1, hx.2.trans (min_le_left _ _)⟩, rfl⟩
        · rw [min_eq_right h3.le] at hx
          have : x = v := le_antisymm (hx.2.trans (min_le_right _ _)) hx.1
          rw [this]; exact h2
    · have h2 : i = T.n - 1 := by omega
      have h3 : i + 1 = T.n := by omega
      rcases le_or_gt (a i) v with h4 | h4
      · rw [min_eq_left h4] at hx
        exact hp i hi ⟨x, ⟨hx.1, by rw [h3, a1]; exact hx.2⟩, rfl⟩
      · rw [min_eq_right h4.le] at hx
        rw [h2]
        exact hδ₁' x ⟨hvI.1.trans hx.1, hx.2⟩ (by linarith [hx.1])

theorem run_ne_pole {c : Curve} (hc : Middle c) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : c.run x ≠ pole := fun h => by
  have h2 : c.run 1 = pole := hc.1.2.1
  exact h1.ne (hc.2.1 ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h2.symm))

theorem pt_val {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- **The chord of two far marks completes through a tube with an interior trail.** -/
theorem pos_of (HS : Start) (HG : Geo) (HU : Up) (HO : Off) : Pos := by
  intro k r T c hk hr hT hc hfol
  obtain ⟨v, hv, b, b0, bv, bp, b1, bm, hb⟩ := early hT hfol
  have hn : T.n - 1 + 1 = T.n := Nat.sub_add_cancel hT.1
  have hn1 : T.n - 1 < T.n := by have := hT.1; omega
  set P := T.patch (T.n - 1) with hP
  have hPo : IsOpen P := hT.2 _ hn1
  have hcont := N5_2Fin.continuousOn_run c
  have hfin : c.run 1 = pole := hc.1.2.1
  have hpP : pole ∈ P := by
    rw [← hfin]
    exact hb _ hn1 ⟨1, by rw [hn, b1]; exact ⟨(bv _ hn1).trans hv.2.le, le_rfl⟩, rfl⟩
  -- the last patch contains the outside of a disk
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ z : ℂ, R₁ ≤ ‖z‖ → pt z ∈ P := by
    obtain ⟨-, h2⟩ := OnePoint.isOpen_iff_of_mem hpP |>.1 hPo
    obtain ⟨M, hM⟩ := h2.isBounded.exists_norm_le
    refine ⟨M + 1, fun z hz => ?_⟩
    by_contra h3
    have := hM z h3
    linarith
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, ∀ x ∈ Icc (0 : ℝ) v, ‖value (c.run x)‖ ≤ R₂ := by
    have h1 : ContinuousOn (fun x => value (c.run x)) (Icc 0 v) := by
      intro x hx
      have h2 := run_ne_pole hc hx.1 (hx.2.trans_lt hv.2)
      have h3 : ContinuousAt value (c.run x) := by
        rw [← pt_val h2]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact h3.comp_continuousWithinAt ((hcont.mono (Icc_subset_Icc_right hv.2.le)) x hx)
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn h1).isBounded.exists_norm_le
    exact ⟨M, fun x hx => hM _ ⟨x, hx, rfl⟩⟩
  set R₀ := max (max R₁ R₂) 1 with hR₀
  have hR0 : 1 ≤ R₀ := le_max_right _ _
  set L := 4 * R₀ with hL
  have hL0 : 0 < L := by linarith
  -- a time after `v` at which the trail is outside the circle
  obtain ⟨u, hu, huL⟩ : ∃ u ∈ Ioo v 1, L < ‖value (c.run u)‖ := by
    have hO : IsOpen (pt '' Metric.closedBall (0 : ℂ) L)ᶜ :=
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed).isOpen_compl
    have hp : c.run 1 ∈ (pt '' Metric.closedBall (0 : ℂ) L)ᶜ := by
      rw [hfin]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont 1 ⟨zero_le_one, le_rfl⟩).preimage_mem_nhdsWithin (hO.mem_nhds hp))
    set u := max ((v + 1) / 2) (1 - δ / 2) with hu
    have h3 : v < u := lt_of_lt_of_le (by linarith [hv.2]) (le_max_left _ _)
    have h4 : u < 1 := max_lt (by linarith [hv.2]) (by linarith)
    refine ⟨u, ⟨h3, h4⟩, ?_⟩
    have h5 : c.run u ∉ pt '' Metric.closedBall (0 : ℂ) L := h2 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right ((v + 1) / 2) (1 - δ / 2)],
      ⟨(hv.1.trans h3).le, h4.le⟩⟩
    by_contra h6
    exact h5 ⟨value (c.run u), mem_closedBall_zero_iff.2 (not_lt.1 h6), pt_val (run_ne_pole hc (hv.1.trans h3).le h4)⟩
  have hu0 : 0 < u := hv.1.trans hu.1
  have huI : u ∈ unitInterval := ⟨hu0.le, hu.2.le⟩
  set T' : Tube := ⟨T.n, fun i => if i + 1 < T.n then T.patch i ∩ pt '' Metric.ball (0 : ℂ) L else T.patch i⟩ with hT'
  have hT'v : T'.valid := ⟨hT.1, fun i hi => by
    show IsOpen (if i + 1 < T.n then _ else _)
    split_ifs
    · exact (hT.2 i hi).inter (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    · exact hT.2 i hi⟩
  have hball : ∀ i, i + 1 < T'.n → T'.patch i ⊆ pt '' Metric.ball (0 : ℂ) L := fun i hi => by
    show (if i + 1 < T.n then T.patch i ∩ pt '' Metric.ball (0 : ℂ) L else T.patch i) ⊆ _
    rw [ite_eq_left (show i + 1 < T.n from hi)]; exact inter_subset_right
  have hstub : Stub (c.part 0 u) := part_stub hc hu0 hu.2
  have hbu : ∀ i < T.n, b i / u ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨div_nonneg (bp i hi) hu0.le, (div_le_one hu0).2 ((bv i hi).trans hu.1.le)⟩
  have hfola : T'.follows (c.part 0 u) := by
    refine ⟨fun i => if i < T.n then b i / u else 1, ⟨?_, ite_eq_right (lt_irrefl _), fun i hi => ?_⟩, fun i hi => ?_⟩
    · show (if 0 < T.n then _ else _) = _
      rw [ite_eq_left hT.1, b0, zero_div]
    · have hi' : i < T.n := hi
      show (if i < T.n then _ else _) ≤ if i + 1 < T.n then _ else _
      rw [ite_eq_left hi']
      split_ifs
      · exact div_le_div_of_nonneg_right (bm i hi') hu0.le
      · exact (hbu i hi').2
    · have hi' : i < T.n := hi
      show ((c.part 0 u).part (if i < T.n then _ else _) (if i + 1 < T.n then _ else _)).trace ⊆
        if i + 1 < T.n then _ else _
      rw [ite_eq_left hi']
      by_cases h1 : i + 1 < T.n
      · rw [ite_eq_left h1, ite_eq_left h1, N15_1.trace_part _ (hbu i hi').1 (div_le_div_of_nonneg_right (bm i hi') hu0.le)
          (hbu _ h1).2]
        rintro _ ⟨x, hx, rfl⟩
        have hxI : x ∈ unitInterval := ⟨(hbu i hi').1.trans hx.1, hx.2.trans (hbu _ h1).2⟩
        rw [N14_1.run_prefix huI hxI]
        have h2 : u * x ∈ Icc (b i) (b (i + 1)) := by
          have h3 := (div_le_iff₀ hu0).1 hx.1
          have h4 := (le_div_iff₀ hu0).1 hx.2
          constructor <;> linarith
        refine ⟨hb i hi' ⟨_, h2, rfl⟩, ?_⟩
        have h5 : u * x ∈ Icc (0 : ℝ) v := ⟨(bp i hi').trans h2.1, h2.2.trans (bv _ h1)⟩
        refine ⟨value (c.run (u * x)), ?_, pt_val (run_ne_pole hc h5.1 (h5.2.trans_lt hv.2))⟩
        rw [mem_ball_zero_iff]
        have h6 : R₂ ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
        linarith [hR₂ _ h5]
      · rw [ite_eq_right h1, ite_eq_right h1, N15_1.trace_part _ (hbu i hi').1 (hbu i hi').2 le_rfl]
        rintro _ ⟨x, hx, rfl⟩
        have hxI : x ∈ unitInterval := ⟨(hbu i hi').1.trans hx.1, hx.2⟩
        rw [N14_1.run_prefix huI hxI]
        have h3 := (div_le_iff₀ hu0).1 hx.1
        have h4 : i + 1 = T.n := by omega
        exact hb i hi' ⟨_, ⟨by linarith, by rw [h4, b1]; nlinarith [hx.2, hu.2]⟩, rfl⟩
  refine ⟨5 * L + 1, fun t ht => ?_⟩
  have h1 := HS k L t r T' (c.part 0 u) hk hr hL0 ht hT'v hball hstub hfola (by rw [N31_6.finish_part]; exact huL)
  have h2 := N11_2FinRest.rest_of HG HU HO hk hr hL0 (by linarith) (N11_2FinRest.isOpen_follows hT'v).measurableSet h1
  refine h2.trans_le (measure_mono ?_)
  rintro X ⟨hX1, ⟨e, ⟨e0, e1, em⟩, he⟩, hX2⟩
  refine ⟨hX1, ?_⟩
  set τ := X.firstTime (circ L) with hτ
  have hτI : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem X _
  have hemono : ∀ j ≤ T.n, ∀ i ≤ j, e i ≤ e j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.le_succ_iff.1 hi with h1 | rfl
      · exact (ih (by omega) i h1).trans (em j (by show j < T.n; omega))
      · exact le_rfl
  have heI : ∀ i ≤ T.n, e i ∈ unitInterval := fun i hi =>
    ⟨by rw [← e0]; exact hemono i hi 0 (Nat.zero_le _), by rw [← e1]; exact hemono _ le_rfl i hi⟩
  have hpiece : ∀ i < T.n, ∀ x ∈ Icc (τ * e i) (τ * e (i + 1)), X.run x ∈ T'.patch i := by
    intro i hi x hx
    refine he i hi ?_
    change X.run x ∈ ((X.part 0 τ).part (e i) (e (i + 1))).trace
    rw [N15_1.trace_part _ (heI i hi.le).1 (em i hi) (heI _ hi).2]
    rcases hτI.1.eq_or_lt with h0 | h0
    · refine ⟨e i, ⟨le_rfl, em i hi⟩, ?_⟩
      rw [N14_1.run_prefix hτI (heI i hi.le)]
      congr 1
      rw [← h0, zero_mul, zero_mul] at hx
      rw [← h0, zero_mul]
      exact le_antisymm hx.1 hx.2
    · have hx1 := (div_le_iff₀ h0).2 (by linarith [hx.2] : x ≤ e (i + 1) * τ)
      have hx0 := (le_div_iff₀ h0).2 (by linarith [hx.1] : e i * τ ≤ x)
      refine ⟨x / τ, ⟨hx0, hx1⟩, ?_⟩
      rw [N14_1.run_prefix hτI ⟨(heI i hi.le).1.trans hx0, hx1.trans (heI _ hi).2⟩]
      congr 1
      field_simp
  refine ⟨fun i => if i < T.n then τ * e i else 1, ⟨?_, ite_eq_right (lt_irrefl _), fun i hi => ?_⟩, fun i hi => ?_⟩
  · beta_reduce; rw [ite_eq_left hT.1, e0, mul_zero]
  · beta_reduce
    rw [ite_eq_left hi]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (em i hi) hτI.1
    · exact (mul_le_of_le_one_right hτI.1 (heI i hi.le).2).trans hτI.2
  · beta_reduce
    rw [ite_eq_left hi]
    have h3 : 0 ≤ τ * e i := mul_nonneg hτI.1 (heI i hi.le).1
    by_cases h4 : i + 1 < T.n
    · rw [ite_eq_left h4, N15_1.trace_part _ h3 (mul_le_mul_of_nonneg_left (em i hi) hτI.1)
        ((mul_le_of_le_one_right hτI.1 (heI _ h4.le).2).trans hτI.2)]
      rintro _ ⟨x, hx, rfl⟩
      have h5 := hpiece i hi x hx
      change X.run x ∈ (if i + 1 < T.n then _ else _) at h5
      rw [ite_eq_left h4] at h5
      exact h5.1
    · rw [ite_eq_right h4, N15_1.trace_part _ h3 ((mul_le_of_le_one_right hτI.1 (heI i hi.le).2).trans hτI.2) le_rfl]
      rintro _ ⟨x, hx, rfl⟩
      have h6 : i + 1 = T.n := by omega
      rcases le_total x τ with h7 | h7
      · have h5 := hpiece i hi x ⟨hx.1, by rw [h6]; exact h7.trans_eq (by rw [show e T.n = 1 from e1, mul_one])⟩
        change X.run x ∈ (if i + 1 < T.n then _ else _) at h5
        rwa [ite_eq_right h4] at h5
      · have h5 := hX2 x ⟨h7, hx.2⟩
        have h8 : i = T.n - 1 := by omega
        rw [h8]
        by_cases h9 : X.run x = pole
        · rw [h9]; exact hpP
        · rw [← pt_val h9]
          refine hR₁ _ ?_
          by_contra h10
          refine h5 ⟨value (X.run x), ?_, pt_val h9⟩
          rw [mem_closedBall_zero_iff]
          have h11 : R₁ ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
          linarith [not_le.1 h10]

end IGBlueprint.Lib.N11_2FinPos
