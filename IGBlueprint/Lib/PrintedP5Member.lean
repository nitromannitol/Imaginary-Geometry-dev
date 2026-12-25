import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.PrintedP5First
import IGBlueprint.Lib.N46_1SampleMeas
import IGBlueprint.Lib.N29_12FinCont
import IGBlueprint.Lib.N43_2FinEx

/-!
# IG IV, Theorem 1.7, last part: the exit of a travel disk is a stopping time of the line

A line of the conic field from a regular point of a travel disk leaves the disk, and the size of the
line at that time is a stopping time for the record of the line. That the line leaves the disk is
taken from the statement about the first exit (`printed_offStart_law`).

The event `{τ ≤ s}` is read from the samples of size at most `s`: either one of these sizes is never
reached, or the closure of the points of the samples is not inside the open disk. This covers every
real `s`, so no statement about the law of `τ` at a given number is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP5Member

open IGBlueprint IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N46_1

local notation "I" => unitInterval

/-! ### The size of a continuous line -/

section Size

variable {a : OffRay} (ha : Continuous a.u)
include ha

theorem size_zero : a.size 0 = 0 := by
  have h := size_scale a ha one_pos (0 : I)
  rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, clock_zero] at h
  exact h

theorem size_on {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    a.size t = Curve.clock (armRaw a ha T) (projIcc 0 1 zero_le_one (t / T)) := by
  have h1 : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rw [← size_scale a ha hT, projIcc_of_mem zero_le_one h1]
  show a.size t = a.size (T * (t / T))
  rw [mul_div_cancel₀ t hT.ne']

theorem size_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : a.size s ≤ a.size t := by
  have hT : (0 : ℝ) < t + 1 := by linarith
  rw [size_on ha hT ⟨hs, by linarith⟩, size_on ha hT ⟨hs.trans hst, by linarith⟩]
  exact clock_mono _ (monotone_projIcc zero_le_one (div_le_div_of_nonneg_right hst hT.le))

theorem size_cont : ContinuousOn a.size (Ici 0) := by
  intro t ht
  have hT : (0 : ℝ) < t + 1 := by
    have : (0 : ℝ) ≤ t := ht
    linarith
  have h : ContinuousOn a.size (Icc 0 (t + 1)) := by
    refine ContinuousOn.congr (f := fun s => Curve.clock (armRaw a ha (t + 1))
      (projIcc 0 1 zero_le_one (s / (t + 1)))) ?_ fun s hs => size_on ha hT hs
    exact ((continuous_clock _).comp
      (continuous_projIcc.comp (continuous_id.div_const (t + 1)))).continuousOn
  refine (h t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < t + 1 by linarith))] with x h0 h1
  exact ⟨h0, h1.le⟩

theorem size_hit {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (h : q ≤ a.size r) :
    ∃ t ∈ Icc 0 r, a.size t = q :=
  intermediate_value_Icc hr ((size_cont ha).mono Icc_subset_Ici_self)
    ⟨by rwa [size_zero ha], h⟩

/-- While the size stands, the line stands. -/
theorem eq_of_size {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : a.size s = a.size t) :
    a.u s = a.u t := by
  rcases (hs.trans hst).lt_or_eq with ht | ht
  swap
  · rw [show s = t by linarith]
  have h1 : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs ht.le, (div_le_one ht).2 hst⟩
  have hc : Curve.clock (armRaw a ha t) (projIcc 0 1 zero_le_one (s / t)) =
      Curve.clock (armRaw a ha t) 1 := by
    rw [← size_on ha ht ⟨hs, hst⟩, h, size_eq a ha]
  have h2 := eq_of_clock_eq (armRaw a ha t)
    (show projIcc 0 1 zero_le_one (s / t) ≤ (1 : unitInterval) from
      (projIcc (0 : ℝ) 1 zero_le_one (s / t)).2.2) hc
  rw [projIcc_of_mem zero_le_one h1] at h2
  change pt (a.u (t * (s / t))) = pt (a.u (t * 1)) at h2
  rw [mul_div_cancel₀ s ht.ne', mul_one] at h2
  exact OnePoint.coe_injective h2

/-- The sample of a size which is reached is the line stopped at the first time of that size. -/
theorem sample_reached {q : ℚ} (hq : (0 : ℝ) ≤ q) {r : ℝ} (hr : 0 ≤ r) (h : (q : ℝ) ≤ a.size r) :
    ∃ t : ℝ, 0 ≤ t ∧ a.size t = q ∧ (∀ t', 0 ≤ t' → a.size t' = q → t ≤ t') ∧
      a.sample q = some (a.liftedPart t) := by
  obtain ⟨t₀, ht₀, h₀⟩ := size_hit ha hq hr h
  have hex : ∃ t : ℝ, 0 ≤ t ∧ a.size t = q := ⟨t₀, ht₀.1, h₀⟩
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ a.size t = q} := ⟨0, fun t ht => ht.1⟩
  have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ a.size t = q} :=
    (size_cont ha).preimage_isClosed_of_isClosed isClosed_Ici (isClosed_singleton (x := (q : ℝ)))
  have hmem := hcl.csInf_mem hex hbdd
  refine ⟨_, hmem.1, hmem.2, fun t' h0 h1 => csInf_le hbdd ⟨h0, h1⟩, ?_⟩
  unfold OffRay.sample
  rw [ite_eq_left hex]

theorem offSet_liftedPart {t : ℝ} (ht : 0 ≤ t) : offSet (a.liftedPart t) = a.pos '' Icc 0 t := by
  unfold offSet Curve.finiteTrace
  rw [trace_liftedPart a ha ht]
  rw [show pt ⁻¹' (pt '' (a.u '' Icc 0 t)) = a.u '' Icc 0 t from
    preimage_image_eq _ OnePoint.coe_injective, image_image]
  rfl

theorem continuous_pos : Continuous a.pos := Complex.continuous_exp.comp ha

/-- The first time outside an open disk which holds the start. -/
theorem first_out {z : ℂ} {r : ℝ} (h0 : a.pos 0 ∈ ball z r) (hex : ∃ t ≥ 0, a.pos t ∉ ball z r)
    {T : ℝ} (hT : T = sInf {t : ℝ | 0 ≤ t ∧ a.pos t ∉ ball z r}) :
    0 < T ∧ a.pos T ∉ ball z r ∧ ∀ t ∈ Ico 0 T, a.pos t ∈ ball z r := by
  set S := {t : ℝ | 0 ≤ t ∧ a.pos t ∉ ball z r} with hS
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hcl : IsClosed S :=
    isClosed_Ici.inter (isOpen_ball.isClosed_compl.preimage (continuous_pos ha))
  have hmem : T ∈ S := hT ▸ hcl.csInf_mem (by obtain ⟨t, h1, h2⟩ := hex; exact ⟨t, h1, h2⟩) hbdd
  refine ⟨hmem.1.lt_of_ne fun h => hmem.2 (h ▸ h0), hmem.2, fun t ht => ?_⟩
  by_contra hc
  exact absurd (hT ▸ csInf_le hbdd ⟨ht.1, hc⟩) (not_le.2 ht.2)

/-- **The event `{size at the exit ≤ s}` read from the samples of size at most `s`.** -/
theorem size_le_iff {z : ℂ} {r T : ℝ} (hT : 0 < T) (hTo : a.pos T ∉ ball z r)
    (hin : ∀ t ∈ Ico 0 T, a.pos t ∈ ball z r) {s : ℝ} (hs : 0 < s) :
    a.size T ≤ s ↔
      (∃ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s) ∧ offPast a s q = none) ∨
      ¬ closure (⋃ q : ℚ, ⋃ _ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s, ⋃ c ∈ offPast a s q, offSet c)
        ⊆ ball z r := by
  have hpast : ∀ q : ℚ, (q : ℝ) ≤ s → offPast a s q = a.sample q := fun q hq => ite_eq_left hq
  constructor
  · intro h
    by_cases h1 : ∃ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s) ∧ offPast a s q = none
    · exact Or.inl h1
    refine Or.inr fun hsub => hTo (hsub ?_)
    set A := ⋃ q : ℚ, ⋃ _ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s, ⋃ c ∈ offPast a s q, offSet c with hA
    have key : ∀ t, 0 ≤ t → a.size t < s → a.pos t ∈ A := by
      intro t ht hts
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hts
      have hq0 : (0 : ℝ) ≤ q := by
        have := size_mono ha le_rfl ht
        rw [size_zero ha] at this
        linarith
      have hsome : ∃ t' : ℝ, 0 ≤ t' ∧ a.size t' = q := by
        by_contra hc
        refine h1 ⟨q, ⟨hq0, hq2.le⟩, ?_⟩
        rw [hpast q hq2.le]
        unfold OffRay.sample
        rw [ite_eq_right hc]
      obtain ⟨t', ht', he⟩ := hsome
      obtain ⟨tq, htq0, htq, -, hsm⟩ := sample_reached ha hq0 ht' he.ge
      have hle : t ≤ tq := by
        by_contra hc
        have := size_mono ha htq0 (not_le.1 hc).le
        linarith
      refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨hq0, hq2.le⟩, mem_iUnion₂.2 ⟨a.liftedPart tq, ?_, ?_⟩⟩⟩
      · rw [hpast q hq2.le]; exact hsm
      · rw [offSet_liftedPart ha htq0]
        exact mem_image_of_mem _ ⟨ht, hle⟩
    rcases h.lt_or_eq with h2 | h2
    · exact subset_closure (key T hT.le h2)
    have hIco : a.pos '' Ico 0 T ⊆ A := by
      rintro _ ⟨t, ht, rfl⟩
      refine key t ht.1 ?_
      rcases (size_mono ha ht.1 ht.2.le).lt_or_eq with h3 | h3
      · exact h2 ▸ h3
      have h4 : a.pos t = a.pos T := congrArg Complex.exp (eq_of_size ha ht.1 ht.2.le h3)
      exact absurd (h4 ▸ hin t ht) hTo
    refine closure_mono hIco (image_closure_subset_closure_image (continuous_pos ha) ?_)
    refine mem_image_of_mem _ ?_
    rw [closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  · rintro (⟨q, ⟨hq0, hqs⟩, hnone⟩ | hout)
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨tq, -, -, -, hsm⟩ := sample_reached ha hq0 hT.le (hqs.trans hlt.le)
      rw [hpast q hqs, hsm] at hnone
      cases hnone
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨ts, hts, hss⟩ := size_hit ha hs.le hT.le hlt.le
      have htsT : ts < T := hts.2.lt_of_ne fun h => by
        rw [h] at hss
        exact hlt.ne hss.symm
      refine hout ((closure_minimal (t := a.pos '' Icc 0 ts) ?_
        (isCompact_Icc.image (continuous_pos ha)).isClosed).trans ?_)
      · intro x hx
        obtain ⟨q, hx⟩ := mem_iUnion.1 hx
        obtain ⟨⟨hq0, hqs⟩, hx⟩ := mem_iUnion.1 hx
        obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
        rw [hpast q hqs] at hc
        obtain ⟨tq, htq0, htq, hmin, hsm⟩ := sample_reached ha hq0 hts.1 (hqs.trans hss.ge)
        rw [hsm] at hc
        obtain rfl : a.liftedPart tq = c := Option.some.inj hc
        rw [offSet_liftedPart ha htq0] at hx
        have hle : tq ≤ ts := by
          by_contra h
          have h2 := size_mono ha hts.1 (not_le.1 h).le
          exact h (hmin ts hts.1 (le_antisymm (h2.trans htq.le) (hqs.trans hss.ge)))
        exact image_mono (Icc_subset_Icc_right hle) hx
      · rintro _ ⟨t, ht, rfl⟩
        exact hin t ⟨ht.1, ht.2.trans_lt htsT⟩

end Size

/-! ### Measurability -/

/-- A rational time in an open set which holds a point of an interval. -/
theorem rat_near {c d t : ℝ} (hcd : c < d) (ht : t ∈ Icc c d) {V : Set ℝ} (hV : IsOpen V)
    (htV : t ∈ V) : ∃ q : ℚ, (q : ℝ) ∈ Icc c d ∧ (q : ℝ) ∈ V := by
  rw [← closure_Ioo hcd.ne] at ht
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hV.inter isOpen_Ioo)
    (mem_closure_iff.1 ht V hV htV)
  exact ⟨q, Ioo_subset_Icc_self hq.2, hq.1⟩

theorem measurableSet_meets (z : ℂ) (ρ : ℝ) :
    MeasurableSet {c : Curve | ∃ x ∈ offSet c, ρ < dist x z} := by
  have : BorelSpace Sph := ⟨rfl⟩
  set O : Set Sph := pt '' {y : ℂ | ρ < dist (Complex.exp y) z} with hO
  have hOo : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const (Complex.continuous_exp.dist continuous_const))
  have e : {c : Curve | ∃ x ∈ offSet c, ρ < dist x z} =
      ⋃ q : {q : ℚ // (q : ℝ) ∈ unitInterval}, {c : Curve | c.run (q.1 : ℝ) ∈ O} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, ⟨y, ⟨t, ht, hty⟩, rfl⟩, hx⟩
      have htO : c.run t ∈ O := ⟨y, hx, hty.symm⟩
      obtain ⟨q, hq, hqO⟩ := rat_near zero_lt_one ht
        (hOo.preimage (IGBlueprint.Lib.N17_2Window.continuous_run c)) htO
      exact ⟨⟨q, hq⟩, hqO⟩
    · rintro ⟨q, y, hy, hyq⟩
      exact ⟨Complex.exp y, ⟨y, ⟨q.1, q.2, hyq.symm⟩, rfl⟩, hy⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => IGBlueprint.Lib.N1_1.measurable_run _ hOo.measurableSet

theorem closure_subset_ball_iff (A : Set ℂ) (z : ℂ) (r : ℝ) :
    closure A ⊆ ball z r ↔ ∃ m : ℕ, A ⊆ closedBall z (r - 1 / ((m : ℝ) + 1)) := by
  constructor
  · intro h
    have hc : IsCompact (closure A) :=
      isCompact_of_isClosed_isBounded isClosed_closure (isBounded_ball.subset h)
    rcases (closure A).eq_empty_or_nonempty with h0 | h0
    · refine ⟨0, fun x hx => ?_⟩
      have := subset_closure hx
      rw [h0] at this
      exact this.elim
    obtain ⟨x0, hx0, hmax⟩ := hc.exists_isMaxOn h0
      (continuous_id.dist (continuous_const (y := z))).continuousOn
    have h1 : dist x0 z < r := h hx0
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    refine ⟨m, fun x hx => ?_⟩
    have h2 : dist x z ≤ dist x0 z := hmax (subset_closure hx)
    rw [mem_closedBall]
    linarith
  · rintro ⟨m, hm⟩
    refine (closure_minimal hm isClosed_closedBall).trans (closedBall_subset_ball ?_)
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- The set of records which show that the size at the exit is at most `s`. -/
theorem measurableSet_record (z : ℂ) (r s : ℝ) :
    MeasurableSet {R : ℚ → Option Curve |
      (∃ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s) ∧ R q = none) ∨
      ¬ closure (⋃ q : ℚ, ⋃ _ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s, ⋃ c ∈ R q, offSet c)
        ⊆ ball z r} := by
  have hnone : ∀ q : ℚ, MeasurableSet {R : ℚ → Option Curve | R q = none} := fun q =>
    measurable_pi_apply (X := fun _ : ℚ => Option Curve) q
      (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl) :
        MeasurableSet ({none} : Set (Option Curve)))
  have hsome : ∀ (q : ℚ) (B : Set Curve), MeasurableSet B →
      MeasurableSet {R : ℚ → Option Curve | R q ∈ some '' B} := fun q B hB =>
    measurable_pi_apply (X := fun _ : ℚ => Option Curve) q
      (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩) :
        MeasurableSet (some '' B : Set (Option Curve)))
  have e : {R : ℚ → Option Curve |
      (∃ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s) ∧ R q = none) ∨
      ¬ closure (⋃ q : ℚ, ⋃ _ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s, ⋃ c ∈ R q, offSet c)
        ⊆ ball z r} =
      (⋃ q : ℚ, {_R : ℚ → Option Curve | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s} ∩ {R | R q = none}) ∪
      ⋂ m : ℕ, ⋃ q : ℚ, {_R : ℚ → Option Curve | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s} ∩
        {R | R q ∈ some '' {c : Curve | ∃ x ∈ offSet c, r - 1 / ((m : ℝ) + 1) < dist x z}} := by
    ext R
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_iInter,
      closure_subset_ball_iff, not_exists]
    refine or_congr Iff.rfl (forall_congr' fun m => ?_)
    constructor
    · intro h
      obtain ⟨x, hx, hxb⟩ := not_subset.1 h
      obtain ⟨q, hx⟩ := mem_iUnion.1 hx
      obtain ⟨hq, hx⟩ := mem_iUnion.1 hx
      obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
      exact ⟨q, hq, c, ⟨x, hx, not_le.1 hxb⟩, (Option.mem_def.1 hc).symm⟩
    · rintro ⟨q, hq, c, ⟨x, hx, hxd⟩, hc⟩ h
      have hxA : x ∈ ⋃ q : ℚ, ⋃ _ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s, ⋃ c ∈ R q, offSet c :=
        mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq, mem_iUnion₂.2 ⟨c, Option.mem_def.2 hc.symm, hx⟩⟩⟩
      exact absurd (mem_closedBall.1 (h hxA)) (not_le.2 hxd)
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (hnone q))
    (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
      (MeasurableSet.const _).inter (hsome q _ (measurableSet_meets _ _)))

/-- The line is continuous, starts at `u` and leaves the disk. -/
def Leaves (u z : ℂ) (r : ℝ) (a : OffRay) : Prop :=
  Continuous a.u ∧ a.u 0 = u ∧ ∃ t ≥ 0, a.pos t ∉ ball z r

theorem measurableSet_leaves {Ω : Type} [MeasurableSpace Ω] {A : Ω → OffRay} (hA : Measurable A)
    (u z : ℂ) (r : ℝ) : MeasurableSet {x | Leaves u z r (A x)} := by
  have hpair : Measurable fun x => ((A x).u, decide (Continuous (A x).u)) :=
    (comap_measurable fun a : OffRay => (a.u, decide (Continuous a.u))).comp hA
  have hC : MeasurableSet {x | Continuous (A x).u} := by
    have e : {x | Continuous (A x).u} = (fun x => decide (Continuous (A x).u)) ⁻¹' {true} := by
      ext x
      simp
    rw [e]
    exact hpair.snd (measurableSet_singleton true)
  have hu : ∀ t, Measurable fun x => (A x).u t := fun t => (measurable_pi_apply t).comp hpair.fst
  have e : {x | Leaves u z r (A x)} = {x | Continuous (A x).u} ∩ {x | (A x).u 0 = u} ∩
      ⋃ n : ℕ, ⋂ m : ℕ, ⋃ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) (n + 1)},
        {x | r - 1 / ((m : ℝ) + 1) < dist (Complex.exp ((A x).u (q.1 : ℝ))) z} := by
    ext x
    simp only [Leaves, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, and_assoc]
    refine and_congr_right fun hc => and_congr_right fun _ => ?_
    have hf : Continuous fun t => dist ((A x).pos t) z :=
      (Complex.continuous_exp.comp hc).dist continuous_const
    constructor
    · rintro ⟨t, ht, hout⟩
      rw [mem_ball, not_lt] at hout
      obtain ⟨n, hn⟩ := exists_nat_ge t
      refine ⟨n, fun m => ?_⟩
      have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨q, hq, hqV⟩ := rat_near hn0 ⟨ht, by linarith⟩
        (isOpen_lt continuous_const hf) (show r - 1 / ((m : ℝ) + 1) < dist ((A x).pos t) z by
          linarith)
      exact ⟨⟨q, hq⟩, hqV⟩
    · rintro ⟨n, h⟩
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (n : ℝ) + 1)).exists_isMaxOn
        ⟨0, le_rfl, hn0⟩ hf.continuousOn
      refine ⟨t0, ht0.1, ?_⟩
      rw [mem_ball, not_lt]
      by_contra hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
      obtain ⟨q, hq⟩ := h m
      have h2 : dist ((A x).pos (q.1 : ℝ)) z ≤ dist ((A x).pos t0) z := hmax q.2
      have h3 : r - 1 / ((m : ℝ) + 1) < dist ((A x).pos (q.1 : ℝ)) z := hq
      linarith
  rw [e]
  refine (hC.inter (hu 0 (measurableSet_singleton u))).inter
    (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_)
  exact measurableSet_lt measurable_const
    ((Complex.measurable_exp.comp (hu _)).dist measurable_const)

/-- The end of the front of a continuous line. -/
theorem finish_front {a : OffRay} (ha : Continuous a.u) (t : ℝ) :
    (a.front t).finish = pt (a.pos t) := by
  have hf : Continuous fun x : ℝ => pt (a.pos (0 + (t - 0) * x)) :=
    OnePoint.continuous_coe.comp ((continuous_pos ha).comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  change (Curve.ofRaw _).finish = _
  rw [N4_3Rep.finish_ofRaw]
  refine (N1_2.ofFun_spec hf.continuousOn 1).trans ?_
  show pt (a.pos (0 + (t - 0) * 1)) = pt (a.pos t)
  rw [mul_one, sub_zero, zero_add]

end IGBlueprint.Lib.PrintedP5Member

namespace IGBlueprint

open Metric IGBlueprint.Lib.PrintedP5Member

/-- IG IV 1.7, last paragraph: the size of a line at its first exit from a travel disk about its
start is a stopping time of the line, it is positive and it is reached. -/
theorem printed_offStop_member (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U)
    (d : TravelDisk) (hd : d.allowed b.U) (hw : Complex.exp u ∈ points d.inside)
    (μ : Measure ℝ)
    (hμ : (b.U = ⊤ → HaarPhases (period p.q) p.r μ) ∧ (b.U ≠ ⊤ → μ = Measure.dirac 0))
    (F : Fld b.U × ℝ → OffRay) (hF : Measurable F)
    (hG : ∀ v' : ℝ, OffGraph b p u v' (fun h => F (h, v')))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ)
    (hP : IsProbabilityMeasure P) (hh : HasLawOn P h b.law) (hζ : HasLawOn P ζ μ)
    (hi : IndepFun h ζ P) :
    let a := fun x => F (h x, v + ζ x)
    let τ := fun x => (a x).size (sInf {t : ℝ | 0 ≤ t ∧ (a x).pos t ∉ points d.inside})
    RecordStop P (fun x => offPast (a x)) τ ∧
      ∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x := by
  intro a τ
  have hr : 0 < d.r := hd.1
  have hpts : points d.inside = ball d.z d.r := Lib.N28_2Fin.points_ball _ _
  have hwb : Complex.exp u ∈ ball d.z d.r := hpts ▸ hw
  have hcol : (0 : ℂ) ∉ ball d.z (2 * d.r) := by
    intro h0
    have h3 : (0 : ℂ) ∈ points d.outer := by
      rw [show points d.outer = ball d.z (3 * d.r) from Lib.N28_2Fin.points_ball _ _]
      exact ball_subset_ball (by linarith) h0
    exact (hd.2.2.2 (subset_closure h3)).2 rfl
  obtain ⟨N, hN⟩ := Lib.N29_12Fin.exists_sheet (q := d.z) (x := Complex.exp u) (c := u)
    (ρ := 2 * d.r) (by linarith) hcol (ball_subset_ball (by linarith) hwb) rfl
  set l := Lib.N28_2Fin.discSheet 0 d.z N with hl_def
  have hl : l.«over» d.collar := Lib.N28_2Fin.discSheet_over (by linarith) hcol N
  have hlaw : IsProbabilityMeasure b.law :=
    hh.2 ▸ (Measure.isProbabilityMeasure_map_iff hh.1).2 hP
  have hμp : IsProbabilityMeasure μ := hζ.2 ▸ (Measure.isProbabilityMeasure_map_iff hζ.1).2 hP
  -- the end of the graph is outside the disk
  have hout : ∀ᵐ x ∂(b.law.prod μ), ∃ y : ℂ,
      (d.read p (Complex.exp u) (v + x.2) l x.1).finish = pt y ∧ y ∉ points d.inside := by
    obtain ⟨-, hfirst⟩ := printed_offStart_law b p u v hp hk hb h₀ d hd hw l rfl hl hN μ hμ
    have hQ := hfirst (b.law.prod μ) Prod.fst Prod.snd inferInstance
      ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
      ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
      (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
    obtain ⟨-, e, -, -, -, -, -, hE, -⟩ := hQ
    filter_upwards [hE] with x hx
    obtain ⟨hstop, hcan, -, hpath⟩ := hx
    set Z := d.read p (Complex.exp u) (v + x.2) l x.1 with hZdef
    have h1 := Lib.N43_2Fin.finish_prefixTo hcan.1
    have h2 : (Z.map (translate (-Complex.exp u))).finish =
        translate (-Complex.exp u) Z.finish :=
      Lib.N6_3Fin.map_finish_of (Lib.N5_2.continuous_translate _) _
    rw [← hpath] at h2
    have h3 := h1.symm.trans h2
    revert h3
    induction hZ : Z.finish using OnePoint.rec with
    | infty => exact fun h3 => absurd h3 (OnePoint.coe_ne_infty _)
    | coe y =>
      intro h3
      have h4 : (e Z).η ((e Z).exitTime (around d.inside (Complex.exp u))) =
          y + -Complex.exp u := OnePoint.coe_injective h3
      refine ⟨y, rfl, fun hy => hstop.1 ?_⟩
      rw [h4]
      exact Lib.N25_1Fin.mem_around.2 (by rwa [neg_add_cancel_right])
  -- the line leaves the disk
  have hswap : ∀ᵐ y ∂(μ.prod b.law), ∃ z : ℂ,
      (d.read p (Complex.exp u) (v + y.1) l y.2).finish = pt z ∧ z ∉ points d.inside :=
    (Measure.measurePreserving_swap (μ := μ) (ν := b.law)).quasiMeasurePreserving.ae hout
  have hgood : ∀ᵐ c ∂μ, ∀ᵐ g ∂b.law, Leaves u d.z d.r (F (g, v + c)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with c hc
    filter_upwards [hc, (hG (v + c)).2] with g hg hcont
    obtain ⟨hmax, hread, -⟩ := hcont.1
    obtain ⟨t, ht, hfront⟩ := hread d hd hw l rfl hl hN
    obtain ⟨y, hy, hyn⟩ := hg
    refine ⟨hmax.1, hmax.2.1 0 le_rfl, t, ht.le, ?_⟩
    have hfin := finish_front hmax.1 t
    rw [hfront, hy] at hfin
    rw [← show y = (F (g, v + c)).pos t from OnePoint.coe_injective hfin, ← hpts]
    exact hyn
  have hQgood : ∀ᵐ x ∂(b.law.prod μ), Leaves u d.z d.r (F (x.1, v + x.2)) := by
    have hm : MeasurableSet {x : Fld b.U × ℝ | Leaves u d.z d.r (F (x.1, v + x.2))} :=
      measurableSet_leaves (hF.comp (measurable_fst.prodMk (measurable_snd.const_add v))) _ _ _
    rw [ae_iff]
    refine (Measure.prod_apply_symm hm.compl).trans ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hgood] with c hc
    exact ae_iff.1 hc
  have hpair : AEMeasurable (fun x => (h x, ζ x)) P := hh.1.prodMk hζ.1
  have hmap : P.map (fun x => (h x, ζ x)) = b.law.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hh.1 hζ.1).1 hi, hh.2, hζ.2]
  have hPgood : ∀ᵐ x ∂P, Leaves u d.z d.r (a x) := by
    rw [← hmap] at hQgood
    exact ae_of_ae_map hpair hQgood
  -- the samples are measurable
  have hsm : ∀ q : ℚ, AEMeasurable (fun x => (a x).sample q) P := by
    intro q
    set A' := fun x => F ((hpair.mk _ x).1, v + (hpair.mk _ x).2) with hA'def
    have hA' : Measurable A' :=
      hF.comp (hpair.measurable_mk.fst.prodMk (hpair.measurable_mk.snd.const_add v))
    have he : ∀ᵐ x ∂P, A' x = a x := hpair.ae_eq_mk.mono fun x hx => by
      simp only [hA'def, a, ← hx]
    refine (Lib.N46_1.aemeasurable_sample hA' ?_ q).congr
      (he.mono fun x hx => congrArg (fun c : OffRay => c.sample q) hx)
    filter_upwards [he, hPgood] with x h1 h2
    rw [h1]
    exact h2.1
  have hrec : AEMeasurable (fun x (q : ℚ) => (a x).sample q) P := AEMeasurable.of_eval hsm
  -- the exit
  have hexit : ∀ᵐ x ∂P, ∃ T : ℝ, τ x = (a x).size T ∧ Continuous (a x).u ∧ 0 < T ∧
      (a x).pos T ∉ ball d.z d.r ∧ (∀ t ∈ Ico 0 T, (a x).pos t ∈ ball d.z d.r) ∧ 0 < τ x := by
    filter_upwards [hPgood] with x hx
    obtain ⟨hc, h0, hex⟩ := hx
    have hpos0 : (a x).pos 0 ∈ ball d.z d.r := by
      show Complex.exp ((a x).u 0) ∈ ball d.z d.r
      rw [h0]
      exact hwb
    obtain ⟨hT, hTo, hin⟩ := first_out hc hpos0 hex rfl
    have hτ : τ x = (a x).size (sInf {t : ℝ | 0 ≤ t ∧ (a x).pos t ∉ ball d.z d.r}) := by
      simp only [τ, hpts]
    refine ⟨_, hτ, hc, hT, hTo, hin, ?_⟩
    have h1 := size_mono hc le_rfl hT.le
    rw [size_zero hc] at h1
    rw [hτ]
    refine h1.lt_of_ne fun h2 => hTo ?_
    have h3 := eq_of_size hc le_rfl hT.le ((size_zero hc).trans h2)
    have h4 : (a x).pos (sInf {t : ℝ | 0 ≤ t ∧ (a x).pos t ∉ ball d.z d.r}) = (a x).pos 0 :=
      congrArg Complex.exp h3.symm
    rw [h4]
    exact hpos0
  have hknown : ∀ s : ℝ, ∃ B : Set (ℚ → Option Curve), MeasurableSet B ∧
      ∀ᵐ x ∂P, τ x ≤ s ↔ offPast (a x) s ∈ B := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · refine ⟨∅, MeasurableSet.empty, ?_⟩
      filter_upwards [hexit] with x hx
      obtain ⟨T, -, -, -, -, -, hτ0⟩ := hx
      exact iff_of_false (not_le.2 (hs.trans_lt hτ0)) (notMem_empty _)
    refine ⟨_, measurableSet_record d.z d.r s, ?_⟩
    filter_upwards [hexit] with x hx
    obtain ⟨T, hτ, hc, hT, hTo, hin, -⟩ := hx
    rw [hτ]
    exact size_le_iff hc hT hTo hin hs
  have hpast : ∀ s : ℝ, AEMeasurable (fun x => offPast (a x) s) P := by
    intro s
    have hΦ : Measurable fun (R : ℚ → Option Curve) (q : ℚ) =>
        if (q : ℝ) ≤ s then R q else none := by
      refine Measurable.of_eval fun q => ?_
      by_cases hq : (q : ℝ) ≤ s
      · simp only [ite_eq_left hq]
        exact measurable_pi_apply q
      · simp only [ite_eq_right hq]
        exact measurable_const
    exact hΦ.comp_aemeasurable hrec
  refine ⟨⟨?_, fun s => ?_⟩, ?_⟩
  · have hτn : NullMeasurable τ P := by
      refine measurable_of_Iic (δ := NullMeasurableSpace Ω P) fun s => ?_
      obtain ⟨B, hB, he⟩ := hknown s
      have h1 : NullMeasurableSet ((fun x => offPast (a x) s) ⁻¹' B) P :=
        (hpast s).nullMeasurable hB
      exact h1.congr (he.mono fun x hx => propext hx.symm)
    exact hτn.aemeasurable
  · obtain ⟨B, hB, he⟩ := hknown s
    exact ⟨(fun x => offPast (a x) s) ⁻¹' B, ⟨B, hB, rfl⟩, he⟩
  · filter_upwards [hexit] with x hx
    obtain ⟨T, hτ, -, hT, -, -, hτ0⟩ := hx
    exact ⟨hτ0, T, hT.le, hτ.symm⟩

end IGBlueprint
