import IGBlueprint.Lib.N15_5CriticalExchange
import IGBlueprint.Lib.N15_5PlaneArms
import IGBlueprint.Lib.N15_7OverOne
import IGBlueprint.Lib.N15_7Chamber

/-!
# Node 15.7: `Positive μ {z | overOne z.2 ∧ freeArc z}`

Constructs an explicit **Borel** subset `B q₁ q₂ ⊆ {z : Arms | overOne z.2 ∧ freeArc z}`
for rational `0 < q₁ < q₂` (using `N3_2.measurable_wallChart .left`, `N4_5I.measurableSet_simple`,
compact-projection closedness in `C(unitInterval, Sph) × C(BankDomain, Sph)`, and the deterministic
lemmas `overOne_of_visits`, `arc_preimage_Icc`, `freeArc_of_avoid_arc`), and proves `0 < μ (B q₁ q₂)`
for some rational pair `(q₁, q₂)` via `N15_5.planeArms_eq_tilde_at_crit` + `Measure.prod_apply` +
`positive_miss_Icc_right_adj` + `ae_visit_lt_adj` + `ae_visit_gt_adj`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_5 IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-! ### Borel helpers for `Curve` and `wallChart .left` -/

private theorem measurableSet_halfChord : MeasurableSet {c : Curve | halfChord c} := by
  have h0 : MeasurableSet {c : Curve | c.run 0 = pt 0} :=
    N1_1.measurable_run 0 (measurableSet_singleton _)
  have h1 : MeasurableSet {c : Curve | c.run 1 = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have hT : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  exact h0.inter (h1.inter hT)

private theorem measurableSet_freeLeft : MeasurableSet {c : Curve | FreeLeft c} := by
  have hdis : {c : Curve | Disjoint c.realTrace Side.left.ray} =
      ⋂ n : ℕ, {c : Curve | ∃ y ∈ Icc (-((n : ℝ) + 1)) (-(1 / ((n : ℝ) + 1))), y ∈ c.realTrace}ᶜ := by
    ext c; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, Set.disjoint_left]
    constructor
    · intro h n ⟨y, hyI, hy⟩
      exact h hy (show y ∈ Side.left.ray by
        show 0 < Side.left.sign * y; simp [Side.sign]
        linarith [hyI.2, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    · intro h y hy hyL
      have hyneg : y < 0 := by simpa [Side.ray, Side.sign] using hyL
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (neg_pos.2 hyneg)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (-y)
      refine h (max n₁ n₂) ⟨y, ⟨?_, ?_⟩, hy⟩
      · have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
        linarith
      · have hle : 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ 1 / ((n₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)
        linarith
  have hdis_m : MeasurableSet {c : Curve | Disjoint c.realTrace Side.left.ray} := by
    rw [hdis]
    exact MeasurableSet.iInter fun n => (measurableSet_hits_Icc _ _).compl
  exact N4_5I.measurableSet_simple.inter (measurableSet_halfChord.inter hdis_m)

private theorem trace_map_of_compact {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).trace = f '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hf, N19_2.trace_ofRaw]
  ext z; simp only [mem_range, mem_image]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨c.rep u, N17_2Chart.rep_mem_trace c u, rfl⟩
  · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩

private theorem map_simple_ends_local {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) (hi : InjOn f K)
    (hs : c.Simple) :
    (c.map f).Simple ∧ (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish := by
  have hrep_inj : Function.Injective c.rep := fun u v huv =>
    Subtype.ext (hs u.2 v.2 (by rw [N1_2.run_eq_rep, N1_2.run_eq_rep]; exact huv))
  rw [N17_2Chart.map_eq hK hc hf]
  refine ⟨N4_5B.simple_ofRaw fun u v huv =>
      hrep_inj (hi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c v)) huv),
    by rw [N4_3Rep.start_ofRaw]; exact congrArg f (by show c.rep 0 = c.run ((0 : unitInterval) : ℝ); rw [N1_2.run_eq_rep]),
    by rw [N4_3Rep.finish_ofRaw]; exact congrArg f (by show c.rep 1 = c.run ((1 : unitInterval) : ℝ); rw [N1_2.run_eq_rep])⟩

private theorem isClosed_pair_exists {K : Type} [TopologicalSpace K] [CompactSpace K]
    {α : Type} [TopologicalSpace α] {P : α × K → Prop} (hP : IsClosed {x | P x}) :
    IsClosed {a : α | ∃ k : K, P (a, k)} := by
  have heq : {a : α | ∃ k : K, P (a, k)} = Prod.fst '' {x : α × K | P x} := by
    ext a; simp
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hP

/-- For `R` with `FreeLeft R ∧ overOne R`, any real contact in `(0, 1)` lies at or before
`(incident R 1).entry`, and any real contact in `(1, ∞)` lies at or after `(incident R 1).exit`. -/
private theorem preimage_bracket {R : Curve} (hR : FreeLeft R) (hov : overOne R)
    (hR1 : realPt 1 ∉ R.trace)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₁e : (incident R (-1)).chart (realPt x₁) = (incident R 1).entry)
    (hx₂e : (incident R (-1)).chart (realPt x₂) = (incident R 1).exit)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hy₁_in : (incident R (-1)).chart (realPt y₁) ∈ realPt '' Ioo 0 1)
    (hy₂_in : (incident R (-1)).chart (realPt y₂) ∈ realPt '' Ioi 1) :
    y₁ ≤ x₁ ∧ x₂ ≤ y₂ := by
  let D₀ := incident R (-1)
  let J := incident R 1
  have hD₀ : D₀.ofChord R := hR.incident_base.1
  have hJ : N9_8.ispec R 1 J :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hR.1 hR.2.1.1 hR.2.1.2.1 hR.2.1.2.2 hR1)
  have hpi : InjOn D₀.chart (closure half) := hD₀.2.2.2.2.1.2
  have hrec := N6_6Rec.rec_of_simple hR.1 hR.2.1.1 hR.2.1.2.1 hR.2.1.2.2
  obtain ⟨u₁, hu₁, hu₁e⟩ := hy₁_in
  obtain ⟨u₂, hu₂, hu₂e⟩ := hy₂_in
  obtain ⟨e₁, he₁, he₁e⟩ := hov.2.2.1
  obtain ⟨e₂, he₂, he₂e⟩ := hov.2.2.2
  have hbase_pre_conn : IsPreconnected (realPt ⁻¹' J.base) := by
    have hpcJ := hov.1.2.2.2.2.1.1.1.2
    have hray : IsPreconnected J.side.physicalRay :=
      (N4_5ZE.convex_ray J.side).isPreconnected.image realPt N6_6.isEmbedding_realPt.continuous.continuousOn
    have hbc := hray.image J.chart (hpcJ.mono fun _ ⟨y, _, hy⟩ => hy ▸ N9_8.realPt_mem_closure_half y)
    have hsub : J.base ⊆ range realPt := fun z hz => by
      obtain ⟨y, _, hy⟩ := hov.1.2.2.2.2.2.1 hz; exact ⟨y, hy⟩
    exact (N6_6.isEmbedding_realPt.isPreconnected_image).mp
      (by rw [Set.image_preimage_eq_of_subset hsub]; exact hbc)
  have hJbase_Ioo : Ioo e₁ e₂ ⊆ realPt ⁻¹' J.base := by
    -- `J.base` is an open connected interval containing `1` with endpoints `e₁ < 1 < e₂`
    intro r hr
    have hsub_ray : J.base ⊆ Side.right.physicalRay := hov.2.1 ▸ hov.1.2.2.2.2.2.1
    have h0cl : pt 0 ∈ closure J.side.physicalRay := by
      have : pt 0 = realPt 0 := by simp [realPt]
      rw [this]; exact N14_1.zero_mem_closure_ray J.side
    have h1cl : pole ∈ closure J.side.physicalRay := N14_1.pole_mem_closure_ray J.side
    have hpcJ := hov.1.2.2.2.2.1.1.1.2
    have hsub_cl : J.side.physicalRay ⊆ closure half :=
      fun _ ⟨w, _, hw⟩ => hw ▸ N9_8.realPt_mem_closure_half w
    haveI : (𝓝[J.side.physicalRay] pt 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0cl
    haveI : (𝓝[J.side.physicalRay] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1cl
    have he1_cl : realPt e₁ ∈ closure J.base := by
      have : J.entry = realPt e₁ := he₁e.symm
      rw [← this]
      change J.chart (pt 0) ∈ closure J.base
      exact mem_closure_of_tendsto ((hpcJ (pt 0) N6_6.pt_zero_mem_closure_half).mono_left (nhdsWithin_mono _ hsub_cl))
        (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
    have he2_cl : realPt e₂ ∈ closure J.base := by
      have : J.exit = realPt e₂ := he₂e.symm
      rw [← this]
      change J.chart pole ∈ closure J.base
      exact mem_closure_of_tendsto ((hpcJ pole N17_2Chart.pole_mem).mono_left (nhdsWithin_mono _ hsub_cl))
        (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
    have h1_mem : (1 : ℝ) ∈ realPt ⁻¹' J.base := hJ.2.1
    have hcl_pre : e₁ ∈ closure (realPt ⁻¹' J.base) ∧ e₂ ∈ closure (realPt ⁻¹' J.base) := by
      constructor <;> rw [N6_6.isEmbedding_realPt.closure_eq_preimage_closure_image]
      · rw [Set.image_preimage_eq_of_subset (fun z hz => by obtain ⟨y, _, hy⟩ := hsub_ray hz; exact ⟨y, hy⟩)]
        exact he1_cl
      · rw [Set.image_preimage_eq_of_subset (fun z hz => by obtain ⟨y, _, hy⟩ := hsub_ray hz; exact ⟨y, hy⟩)]
        exact he2_cl
    rcases le_or_gt r 1 with hr1 | hr1
    · obtain ⟨w, hw_mem, hw_lt⟩ := Metric.mem_closure_iff.1 hcl_pre.1 (r - e₁) (sub_pos.2 hr.1)
      have hw_r : w < r := by rw [Real.dist_eq, abs_lt] at hw_lt; linarith
      exact hbase_pre_conn.Icc_subset hw_mem h1_mem ⟨hw_r.le, hr1⟩
    · obtain ⟨w, hw_mem, hw_lt⟩ := Metric.mem_closure_iff.1 hcl_pre.2 (e₂ - r) (sub_pos.2 hr.2)
      have hr_w : r < w := by rw [Real.dist_eq, abs_lt] at hw_lt; linarith
      exact hbase_pre_conn.Icc_subset h1_mem hw_mem ⟨hr1.le, hr_w.le⟩
  have hmem_open : ∀ y : ℝ, 0 < y → D₀.chart (realPt y) ∈ R.openTrace := fun y hy => by
    rw [← hR.bank_right]
    exact ⟨realPt y, ⟨y, by show 0 < Side.right.sign * y; simp [Side.sign, hy], rfl⟩, rfl⟩
  obtain ⟨t₁, ht₁, ht₁e⟩ := hmem_open y₁ hy₁
  obtain ⟨t₂, ht₂, ht₂e⟩ := hmem_open y₂ hy₂
  have hJf_pos : 0 < J.first := lt_of_le_of_ne hov.1.1 fun h => by
    have h0 : R.run 0 = realPt e₁ := (h ▸ hov.1.2.2.2.2.1.1.2.1.symm).trans he₁e.symm
    have : (0 : ℝ) = e₁ := N4_5D.realPt_inj (hR.2.1.1.symm.trans h0)
    linarith [he₁.1]
  have hJl_lt1 : J.last < 1 := lt_of_le_of_ne hov.1.2.2.1 fun h => by
    have h1 : R.run 1 = realPt e₂ := (h ▸ hov.1.2.2.2.2.1.1.2.2.symm).trans he₂e.symm
    exact OnePoint.coe_ne_infty _ (hR.2.1.2.1.symm.trans h1).symm
  have hJf_mem : J.first ∈ unitInterval := ⟨hJf_pos.le, hov.1.2.1.le.trans hJl_lt1.le⟩
  have hJl_mem : J.last ∈ unitInterval := ⟨hJf_pos.le.trans hov.1.2.1.le, hJl_lt1.le⟩
  have hrun_f : R.run J.first = realPt e₁ := hov.1.2.2.2.2.1.1.2.1.symm.trans he₁e.symm
  have hrun_l : R.run J.last = realPt e₂ := hov.1.2.2.2.2.1.1.2.2.symm.trans he₂e.symm
  have hrun_1 : R.run t₁ = realPt u₁ := ht₁e.trans hu₁e.symm
  have hrun_2 : R.run t₂ = realPt u₂ := ht₂e.trans hu₂e.symm
  constructor
  · by_contra hgt
    have hlt := not_le.1 hgt
    obtain ⟨hprec, _, _⟩ := freeLeft_right_bank_order hR hx₁ hlt
    have hft1 : R.firstTime {D₀.chart (realPt x₁)} = J.first := by
      rw [hx₁e, show J.entry = R.run J.first from hov.1.2.2.2.2.1.1.2.1]
      exact N15_1.firstTime_run hR.1 hJf_mem
    have hft2 : R.firstTime {D₀.chart (realPt y₁)} = t₁ := by
      rw [← ht₁e]; exact N15_1.firstTime_run hR.1 (Ioo_subset_Icc_self ht₁)
    have hJ_lt_t1 : J.first < t₁ := lt_of_le_of_ne (by rw [← hft1, ← hft2]; exact hprec.2.2) fun he => by
      have hre : R.run J.first = R.run t₁ := congrArg R.run he
      have h1 : D₀.chart (realPt x₁) = R.run J.first := hx₁e.trans hov.1.2.2.2.2.1.1.2.1
      exact hlt.ne (N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half x₁)
        (N9_8.realPt_mem_closure_half y₁) (h1.trans (hre.trans ht₁e))))
    rcases lt_trichotomy u₁ e₁ with hu_lt | rfl | hu_gt
    · have hback := N4_5D.times_lt hR.1 hR.2.1.1 hR.2.1.2.1 hrec (Ioo_subset_Icc_self ht₁) hJf_mem
        hrun_1 hrun_f (by rw [abs_of_pos hu₁.1, abs_of_pos he₁.1]; exact hu_lt)
        (mul_nonneg hu₁.1.le he₁.1.le)
      linarith
    · exact hJ_lt_t1.ne (hR.1 hJf_mem (Ioo_subset_Icc_self ht₁) (hrun_f.trans hrun_1.symm))
    · exact disjoint_left.1 hov.1.2.2.2.2.2.2.1 (hJbase_Ioo ⟨hu_gt, hu₁.2.trans he₂⟩) ⟨t₁, Ioo_subset_Icc_self ht₁, hrun_1⟩
  · by_contra hlt
    have hgt := not_le.1 hlt
    obtain ⟨hprec, _, _⟩ := freeLeft_right_bank_order hR hy₂ hgt
    have hft1 : R.firstTime {D₀.chart (realPt y₂)} = t₂ := by
      rw [← ht₂e]; exact N15_1.firstTime_run hR.1 (Ioo_subset_Icc_self ht₂)
    have hft2 : R.firstTime {D₀.chart (realPt x₂)} = J.last := by
      rw [hx₂e, show J.exit = R.run J.last from hov.1.2.2.2.2.1.1.2.2]
      exact N15_1.firstTime_run hR.1 hJl_mem
    have ht2_lt_J : t₂ < J.last := lt_of_le_of_ne (by rw [← hft1, ← hft2]; exact hprec.2.2) fun he => by
      have hre : R.run t₂ = R.run J.last := congrArg R.run he
      have h2 : D₀.chart (realPt x₂) = R.run J.last := hx₂e.trans hov.1.2.2.2.2.1.1.2.2
      exact hgt.ne (N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half y₂)
        (N9_8.realPt_mem_closure_half x₂) (ht₂e.symm.trans (hre.trans h2.symm))))
    rcases lt_trichotomy u₂ e₂ with hu_lt | rfl | hu_gt
    · exact disjoint_left.1 hov.1.2.2.2.2.2.2.1 (hJbase_Ioo ⟨he₁.2.trans hu₂, hu_lt⟩) ⟨t₂, Ioo_subset_Icc_self ht₂, hrun_2⟩
    · exact ht2_lt_J.ne (hR.1 (Ioo_subset_Icc_self ht₂) hJl_mem (hrun_2.trans hrun_l.symm))
    · have hback := N4_5D.times_lt hR.1 hR.2.1.1 hR.2.1.2.1 hrec hJl_mem (Ioo_subset_Icc_self ht₂)
        hrun_l hrun_2 (by rw [abs_of_pos (one_pos.trans he₂), abs_of_pos (one_pos.trans hu₂)]; exact hu_gt)
        (mul_nonneg (one_pos.trans he₂).le (one_pos.trans hu₂).le)
      linarith

/-- Explicit measurable subset `B(q₁, q₂) ⊆ {z : Arms | overOne z.2 ∧ freeArc z}` for rational
`0 < q₁ < q₂`. -/
def goodFreeSet (q₁ q₂ : ℚ) : Set Arms :=
  {z : Arms |
    FreeLeft z.2 ∧
    realPt 1 ∉ z.2.trace ∧
    (∃ m : ℕ, ∃ t : unitInterval, ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
      wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = z.2.rep t ∧
      z.2.rep t ∈ realPt '' Icc (1 / ((m : ℝ) + 2)) (1 - 1 / ((m : ℝ) + 2))) ∧
    (∃ m : ℕ, ∃ t : unitInterval, ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
      wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = z.2.rep t ∧
      z.2.rep t ∈ realPt '' Icc (1 + 1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)) ∧
    z.1.Simple ∧ halfChord z.1 ∧
    (∀ t : unitInterval, ∃ w : BankDomain, wallChart .left z.2 w = z.1.rep t) ∧
    (∀ t : unitInterval, ∀ y : Icc (q₁ : ℝ) (q₂ : ℝ),
      wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ ≠ z.1.rep t) ∧
    (∃ n : ℕ, ∃ t : unitInterval, ∃ u : Icc (1 / ((n : ℝ) + 1)) (q₁ : ℝ),
      wallChart .left z.2 ⟨realPt u.1, N9_8.realPt_mem_closure_half u.1⟩ = z.1.rep t) ∧
    (∃ n : ℕ, ∃ t : unitInterval, ∃ v : Icc (q₂ : ℝ) ((q₂ : ℝ) + (n : ℝ) + 1),
      wallChart .left z.2 ⟨realPt v.1, N9_8.realPt_mem_closure_half v.1⟩ = z.1.rep t)}

theorem measurableSet_goodFreeSet (q₁ q₂ : ℚ) : MeasurableSet (goodFreeSet q₁ q₂) := by
  let Φ : Arms → (RawCurve × RawCurve × BankMap) :=
    fun z => (z.1.rep, z.2.rep, wallChart .left z.2)
  have hΦm : Measurable Φ :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      ((CurveRepMeasurable.measurable_rep.comp measurable_snd).prodMk
        ((measurable_wallChart .left).comp measurable_snd))
  have h_eval_r : Continuous (fun p : RawCurve × unitInterval => p.1 p.2) := continuous_eval
  have h_eval_b : Continuous (fun p : BankMap × BankDomain => p.1 p.2) := continuous_eval
  have h_real_b : Continuous (fun y : ℝ => (⟨realPt y, N9_8.realPt_mem_closure_half y⟩ : BankDomain)) :=
    Continuous.subtype_mk N6_6.isEmbedding_realPt.continuous _
  have hm_hit_R : ∀ (a b c d : ℝ),
      MeasurableSet {z : Arms | ∃ p : unitInterval × Icc a b,
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.2.rep p.1 ∧
        z.2.rep p.1 ∈ realPt '' Icc c d} := fun a b c d => by
    haveI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hc : IsClosed {x : (RawCurve × RawCurve × BankMap) × (unitInterval × Icc a b) |
        x.1.2.2 ⟨realPt x.2.2.1, N9_8.realPt_mem_closure_half x.2.2.1⟩ = x.1.2.1 x.2.1 ∧
        x.1.2.1 x.2.1 ∈ realPt '' Icc c d} := by
      refine (isClosed_eq ?_ ?_).inter ?_
      · exact h_eval_b.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (h_real_b.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
      · exact h_eval_r.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_snd))
      · exact (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed.preimage
          (h_eval_r.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_snd)))
    exact (isClosed_pair_exists hc).measurableSet.preimage hΦm
  have hm_hit_L : ∀ (a b : ℝ),
      MeasurableSet {z : Arms | ∃ p : unitInterval × Icc a b,
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.1.rep p.1} := fun a b => by
    haveI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hc : IsClosed {x : (RawCurve × RawCurve × BankMap) × (unitInterval × Icc a b) |
        x.1.2.2 ⟨realPt x.2.2.1, N9_8.realPt_mem_closure_half x.2.2.1⟩ = x.1.1 x.2.1} :=
      isClosed_eq
        (h_eval_b.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (h_real_b.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
        (h_eval_r.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))
    exact (isClosed_pair_exists hc).measurableSet.preimage hΦm
  have hm_sub : MeasurableSet {z : Arms | ∀ t : unitInterval, ∃ w : BankDomain, wallChart .left z.2 w = z.1.rep t} := by
    let Q := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}
    have heq : {z : Arms | ∀ t : unitInterval, ∃ w : BankDomain, wallChart .left z.2 w = z.1.rep t} =
        ⋂ q : Q, {z : Arms | ∃ w : BankDomain, wallChart .left z.2 w = z.1.rep ⟨q.1, q.2⟩} := by
      ext z; simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h q; exact h ⟨q.1, q.2⟩
      · intro h t
        have hcl : IsClosed (range (wallChart .left z.2)) :=
          (isCompact_range (wallChart .left z.2).continuous).isClosed
        have hsub : ∀ q : Q, z.1.rep ⟨(q.1 : ℝ), q.2⟩ ∈ range (wallChart .left z.2) :=
          fun q => h q
        let S : Set ℝ := (fun q : ℚ => (q : ℝ)) '' {q : ℚ | (q : ℝ) ∈ Icc (0 : ℝ) 1}
        have hmem_cl : t.1 ∈ closure S := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          rcases t.2.1.eq_or_lt with h0 | hpos
          · exact ⟨0, ⟨0, show ((0 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num, by norm_num⟩,
              by rw [← h0, dist_self]; exact hε⟩
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (0 : ℝ) (t.1 - ε / 2) < t.1 by
              simp [hpos]; linarith)
            refine ⟨(q : ℝ), ⟨q, show (q : ℝ) ∈ Icc (0 : ℝ) 1 from
              ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans t.2.2⟩, rfl⟩, ?_⟩
            rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq2)]
            linarith [le_max_right (0 : ℝ) (t.1 - ε / 2)]
        have hcont : Continuous (fun s : ℝ => z.1.run s) := N17_2Window.continuous_run z.1
        have hmem : z.1.run t.1 ∈ closure (range (wallChart .left z.2)) := by
          haveI : (𝓝[S] t.1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
          exact mem_closure_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ S) => by
              obtain ⟨q, hq, rfl⟩ := hs
              have hq' := hsub ⟨q, hq⟩
              rwa [← N1_2.run_eq_rep] at hq')
        rw [hcl.closure_eq] at hmem
        rwa [N1_2.run_eq_rep] at hmem
    rw [heq]
    refine MeasurableSet.iInter fun q => ?_
    have hc1 : IsClosed {x : (RawCurve × RawCurve × BankMap) × BankDomain |
        x.1.2.2 x.2 = x.1.1 ⟨(q.1 : ℝ), q.2⟩} :=
      isClosed_eq
        (h_eval_b.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        ((continuous_eval_const (⟨(q.1 : ℝ), q.2⟩ : unitInterval)).comp (continuous_fst.comp continuous_fst))
    exact (isClosed_pair_exists hc1).measurableSet.preimage hΦm
  have hm_R1 : MeasurableSet {z : Arms | FreeLeft z.2} := measurableSet_freeLeft.preimage measurable_snd
  have hm_miss1 : MeasurableSet {z : Arms | realPt 1 ∉ z.2.trace} := by
    have hc : IsClosed {x : RawCurve × unitInterval | x.1 x.2 = realPt 1} :=
      isClosed_eq h_eval_r continuous_const
    have hpre : {c : Curve | realPt 1 ∈ c.trace} =
        (fun c : Curve => c.rep) ⁻¹' {p : RawCurve | ∃ t : unitInterval, p t = realPt 1} := by
      ext c; simp [N7_1C.trace_eq_range]
    have hcm : MeasurableSet {c : Curve | realPt 1 ∈ c.trace} := by
      rw [hpre]; exact (isClosed_pair_exists hc).measurableSet.preimage CurveRepMeasurable.measurable_rep
    exact hcm.compl.preimage measurable_snd
  have hm_L1 : MeasurableSet {z : Arms | z.1.Simple} := N4_5I.measurableSet_simple.preimage measurable_fst
  have hm_L2 : MeasurableSet {z : Arms | halfChord z.1} := measurableSet_halfChord.preimage measurable_fst
  have hm_h1 : MeasurableSet {z : Arms | ∃ m : ℕ, ∃ t : unitInterval,
      ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
      wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = z.2.rep t ∧
      z.2.rep t ∈ realPt '' Icc (1 / ((m : ℝ) + 2)) (1 - 1 / ((m : ℝ) + 2))} := by
    have heq : {z : Arms | ∃ m : ℕ, ∃ t : unitInterval,
        ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
        wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = z.2.rep t ∧
        z.2.rep t ∈ realPt '' Icc (1 / ((m : ℝ) + 2)) (1 - 1 / ((m : ℝ) + 2))} =
      ⋃ m : ℕ, {z : Arms | ∃ p : unitInterval × Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.2.rep p.1 ∧
        z.2.rep p.1 ∈ realPt '' Icc (1 / ((m : ℝ) + 2)) (1 - 1 / ((m : ℝ) + 2))} := by
      ext z; simp [Prod.exists]
    rw [heq]; exact MeasurableSet.iUnion fun m => hm_hit_R _ _ _ _
  have hm_h2 : MeasurableSet {z : Arms | ∃ m : ℕ, ∃ t : unitInterval,
      ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
      wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = z.2.rep t ∧
      z.2.rep t ∈ realPt '' Icc (1 + 1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)} := by
    have heq : {z : Arms | ∃ m : ℕ, ∃ t : unitInterval,
        ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
        wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = z.2.rep t ∧
        z.2.rep t ∈ realPt '' Icc (1 + 1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)} =
      ⋃ m : ℕ, {z : Arms | ∃ p : unitInterval × Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.2.rep p.1 ∧
        z.2.rep p.1 ∈ realPt '' Icc (1 + 1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)} := by
      ext z; simp [Prod.exists]
    rw [heq]; exact MeasurableSet.iUnion fun m => hm_hit_R _ _ _ _
  have hm_dis : MeasurableSet {z : Arms | ∀ t : unitInterval, ∀ y : Icc (q₁ : ℝ) (q₂ : ℝ),
      wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ ≠ z.1.rep t} := by
    have heq : {z : Arms | ∀ t : unitInterval, ∀ y : Icc (q₁ : ℝ) (q₂ : ℝ),
        wallChart .left z.2 ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ ≠ z.1.rep t} =
      ({z : Arms | ∃ p : unitInterval × Icc (q₁ : ℝ) (q₂ : ℝ),
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.1.rep p.1})ᶜ := by
      ext z; simp [Prod.exists]
    rw [heq]; exact (hm_hit_L _ _).compl
  have hm_u : MeasurableSet {z : Arms | ∃ n : ℕ, ∃ t : unitInterval, ∃ u : Icc (1 / ((n : ℝ) + 1)) (q₁ : ℝ),
      wallChart .left z.2 ⟨realPt u.1, N9_8.realPt_mem_closure_half u.1⟩ = z.1.rep t} := by
    have heq : {z : Arms | ∃ n : ℕ, ∃ t : unitInterval, ∃ u : Icc (1 / ((n : ℝ) + 1)) (q₁ : ℝ),
        wallChart .left z.2 ⟨realPt u.1, N9_8.realPt_mem_closure_half u.1⟩ = z.1.rep t} =
      ⋃ n : ℕ, {z : Arms | ∃ p : unitInterval × Icc (1 / ((n : ℝ) + 1)) (q₁ : ℝ),
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.1.rep p.1} := by
      ext z; simp [Prod.exists]
    rw [heq]; exact MeasurableSet.iUnion fun n => hm_hit_L _ _
  have hm_v : MeasurableSet {z : Arms | ∃ n : ℕ, ∃ t : unitInterval, ∃ v : Icc (q₂ : ℝ) ((q₂ : ℝ) + (n : ℝ) + 1),
      wallChart .left z.2 ⟨realPt v.1, N9_8.realPt_mem_closure_half v.1⟩ = z.1.rep t} := by
    have heq : {z : Arms | ∃ n : ℕ, ∃ t : unitInterval, ∃ v : Icc (q₂ : ℝ) ((q₂ : ℝ) + (n : ℝ) + 1),
        wallChart .left z.2 ⟨realPt v.1, N9_8.realPt_mem_closure_half v.1⟩ = z.1.rep t} =
      ⋃ n : ℕ, {z : Arms | ∃ p : unitInterval × Icc (q₂ : ℝ) ((q₂ : ℝ) + (n : ℝ) + 1),
        wallChart .left z.2 ⟨realPt p.2.1, N9_8.realPt_mem_closure_half p.2.1⟩ = z.1.rep p.1} := by
      ext z; simp [Prod.exists]
    rw [heq]; exact MeasurableSet.iUnion fun n => hm_hit_L _ _
  exact hm_R1.inter (hm_miss1.inter (hm_h1.inter (hm_h2.inter (hm_L1.inter (hm_L2.inter
    (hm_sub.inter (hm_dis.inter (hm_u.inter hm_v))))))))

theorem positive_overOne_freeArc_of
    {K : ℝ} (hK : narrow K)
    (hrev : (adjLaw (dual K) (dual K - 4) (-dual K / 2)).map Curve.rev =
      inChart exchange (adjLaw (dual K) (-dual K / 2) (dual K - 4)))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) (-dual K / 2) μ)
    (hover : ∀ᵐ R ∂adjLaw (dual K) (-2 - (-dual K / 2)) (-dual K / 2), overOne R)
    (hmiss : ∀ {x₁ x₂ : ℝ}, 0 < x₁ → x₁ < x₂ →
      0 < adjLaw (dual K) (-dual K / 2) (dual K - 4) {c | Disjoint c.realTrace (Icc x₁ x₂)})
    (hdet : ∀ {R : Curve}, FreeLeft R → overOne R →
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ᵐ L₀ ∂adjLaw (dual K) (-dual K / 2) (dual K - 4),
          Disjoint L₀.realTrace (Icc x₁ x₂) → freeArc (L₀.map (incident R (-1)).chart, R))) :
    Positive μ {z | overOne z.2 ∧ freeArc z} := by
  set k := dual K
  have hk := flowing_dual hK
  have hko := ordinary_dual hK
  have hm1 : -2 < k - 4 := neg_two_lt_m hK
  have hr1 : -2 < -k / 2 := by linarith [dual_lt_four hK]
  have hm_av : k - 4 < avoid k := by unfold avoid; linarith [dual_lt_four hK]
  have hμeq : μ = tildeArmsLaw k (-k / 2) := planeArms_eq_tilde_at_crit hK hrev hμ
  let ν₁ := adjLaw k (-2 - (-k / 2)) (-k / 2)
  let ν₂ := adjLaw k (-k / 2) (k - 4)
  haveI : IsProbabilityMeasure ν₁ := StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure ν₂ := StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  let F : Curve × Curve → Arms := fun p => (joinLeft p, p.1)
  have hFm : Measurable F := measurable_joinLeft.prodMk measurable_fst
  have hfl := ae_freeLeft_adj hko (avoid_le_neg_two_sub le_rfl) hr1
  have hha : -2 < -2 - (-k / 2) := neg_two_lt_neg_two_sub hK le_rfl
  have hba : -k / 2 < avoid k := by unfold avoid; linarith [dual_gt_two hK]
  have hlt1 := ae_visit_lt_adj hk hha hr1 hba one_pos
  have hgt1 := ae_visit_gt_adj hk hha hr1 hba one_pos
  -- Countable union over rational pairs `(q₁, q₂)` with `0 < q₁ < q₂` covers ν₁-a.e. `R`!
  let A_R (q₁ q₂ : ℚ) : Set Curve :=
    {R | FreeLeft R ∧ realPt 1 ∉ R.trace ∧
      (∃ m : ℕ, ∃ t : unitInterval, ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
        wallChart .left R ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = R.rep t ∧
        R.rep t ∈ realPt '' Icc (1 / ((m : ℝ) + 2)) (1 - 1 / ((m : ℝ) + 2))) ∧
      (∃ m : ℕ, ∃ t : unitInterval, ∃ y : Icc ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) ((q₂ : ℝ) - 1 / ((m : ℝ) + 1)),
        wallChart .left R ⟨realPt y.1, N9_8.realPt_mem_closure_half y.1⟩ = R.rep t ∧
        R.rep t ∈ realPt '' Icc (1 + 1 / ((m : ℝ) + 1)) ((m : ℝ) + 2))}
  have hcov : ∀ᵐ R ∂ν₁, ∃ q : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2}, R ∈ A_R q.1.1 q.1.2 := by
    have hpol := N5_3.ae_ordinary_word_polar hko (legal_adjacent hha hr1) (side := .right)
      (by show 0 < Side.right.sign * 1; simp [Side.sign])
    filter_upwards [hfl, hpol, hlt1, hgt1] with R hRfl h1 ⟨u, hu, huR⟩ ⟨v, hv, hvR⟩
    have hD₀ : (incident R (-1)).ofChord R := hRfl.incident_base.1
    have hwc : ∀ w : BankDomain, wallChart .left R w = (incident R (-1)).chart w.1 := fun w => by
      have := N3_2.wallChart_spec (s := .left) hRfl.spec w.2; rwa [N3_2.fill_at _ w.2] at this
    have hmem_pre : ∀ r : ℝ, 0 < r → r ∈ R.realTrace →
        ∃ y : ℝ, 0 < y ∧ (incident R (-1)).chart (realPt y) = realPt r := fun r hr hrm => by
      have hop : realPt r ∈ R.openTrace := by
        obtain ⟨t, ht, hte⟩ := hrm
        have ht0 : t ≠ 0 := fun h => by
          rw [h, show R.run 0 = pt 0 from hRfl.2.1.1] at hte
          have := N4_5D.realPt_inj hte; linarith
        have ht1 : t ≠ 1 := fun h => by
          rw [h, show R.run 1 = pole from hRfl.2.1.2.1] at hte
          exact OnePoint.coe_ne_infty _ hte.symm
        exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, hte⟩
      rw [← hRfl.bank_right] at hop
      obtain ⟨_, ⟨y, hyr, rfl⟩, hye⟩ := hop
      exact ⟨y, by simpa [Side.ray, Side.sign] using hyr, hye⟩
    obtain ⟨y₁, hy₁, hy₁e⟩ := hmem_pre u hu.1 huR
    obtain ⟨y₂, hy₂, hy₂e⟩ := hmem_pre v (show 0 < v by linarith [hv.out]) hvR
    obtain ⟨q₁, hq₁_pos, hq₁_lt⟩ := exists_rat_btwn (lt_min hy₁ hy₂)
    obtain ⟨q₂, hq₂_gt, _⟩ := exists_rat_btwn (show max y₁ y₂ < max y₁ y₂ + 1 by linarith)
    refine ⟨⟨(q₁, q₂), by exact_mod_cast hq₁_pos,
      by exact_mod_cast (hq₁_lt.trans_le (min_le_max (a := y₁) (b := y₂)) |>.trans hq₂_gt)⟩,
      hRfl, h1, ?_, ?_⟩
    · have hy1_gt : (q₁ : ℝ) < y₁ := hq₁_lt.trans_le (min_le_left _ _)
      have hy1_lt : y₁ < (q₂ : ℝ) := (le_max_left _ _).trans_lt hq₂_gt
      obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt (sub_pos.2 hy1_gt)
      obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (sub_pos.2 hy1_lt)
      obtain ⟨m₃, hm₃⟩ := exists_nat_one_div_lt hu.1
      obtain ⟨m₄, hm₄⟩ := exists_nat_one_div_lt (sub_pos.2 hu.2)
      let m := max (max m₁ m₂) (max m₃ m₄)
      have hdiv_le : ∀ a b : ℕ, a ≤ b → 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := fun a b hab =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      have hdiv_le2 : ∀ a b : ℕ, a ≤ b → 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 1) := fun a b hab => by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      obtain ⟨t, ht, hte⟩ := huR
      have htrep : R.rep ⟨t, ht⟩ = realPt u := by rw [← N1_2.run_eq_rep]; exact hte
      refine ⟨m, ⟨t, ht⟩, ⟨y₁, by linarith [hdiv_le m₁ m ((le_max_left _ _).trans (le_max_left _ _))],
        by linarith [hdiv_le m₂ m ((le_max_right _ _).trans (le_max_left _ _))]⟩,
        by rw [hwc, htrep]; exact hy₁e,
        ⟨u, ⟨by linarith [hdiv_le2 m₃ m ((le_max_left _ _).trans (le_max_right _ _))],
             by linarith [hdiv_le2 m₄ m ((le_max_right _ _).trans (le_max_right _ _))]⟩, htrep.symm⟩⟩
    · have hy2_gt : (q₁ : ℝ) < y₂ := hq₁_lt.trans_le (min_le_right _ _)
      have hy2_lt : y₂ < (q₂ : ℝ) := (le_max_right _ _).trans_lt hq₂_gt
      obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt (sub_pos.2 hy2_gt)
      obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (sub_pos.2 hy2_lt)
      obtain ⟨m₃, hm₃⟩ := exists_nat_one_div_lt (sub_pos.2 hv.out)
      obtain ⟨m₄, hm₄⟩ := exists_nat_gt v
      let m := max (max m₁ m₂) (max m₃ m₄)
      have hdiv_le : ∀ a b : ℕ, a ≤ b → 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := fun a b hab =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      obtain ⟨t, ht, hte⟩ := hvR
      have htrep : R.rep ⟨t, ht⟩ = realPt v := by rw [← N1_2.run_eq_rep]; exact hte
      refine ⟨m, ⟨t, ht⟩, ⟨y₂, by linarith [hdiv_le m₁ m ((le_max_left _ _).trans (le_max_left _ _))],
        by linarith [hdiv_le m₂ m ((le_max_right _ _).trans (le_max_left _ _))]⟩,
        by rw [hwc, htrep]; exact hy₂e,
        ⟨v, ⟨by linarith [hdiv_le m₃ m ((le_max_left _ _).trans (le_max_right _ _))],
             by have : (m₄ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right m₃ m₄).trans (le_max_right _ _)
                linarith⟩, htrep.symm⟩⟩
  have hex_q : ∃ q : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2}, 0 < ν₁ (A_R q.1.1 q.1.2) := by
    by_contra hall
    push_neg at hall
    have h0 : ν₁ (⋃ q : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2}, A_R q.1.1 q.1.2) = 0 :=
      measure_iUnion_null fun q => nonpos_iff_eq_zero.1 (hall q)
    have h1 : (1 : ℝ≥0∞) ≤ ν₁ (⋃ q : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2}, A_R q.1.1 q.1.2) :=
      calc (1 : ℝ≥0∞) = ν₁ univ := measure_univ.symm
        _ ≤ ν₁ (⋃ q : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2}, A_R q.1.1 q.1.2) :=
            measure_mono_ae (hcov.mono fun R hR _ => mem_iUnion.2 hR)
    rw [h0] at h1; exact not_le_of_gt zero_lt_one h1
  obtain ⟨⟨⟨q₁, q₂⟩, hq₁, hq₁₂⟩, hAR_pos⟩ := hex_q
  have hq₁_r : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₁₂_r : (q₁ : ℝ) < q₂ := by exact_mod_cast hq₁₂
  -- Now prove `goodFreeSet q₁ q₂ ⊆ {z | overOne z.2 ∧ freeArc z}` pointwise!
  have hsub : goodFreeSet q₁ q₂ ⊆ {z | overOne z.2 ∧ freeArc z} := by
    rintro ⟨L, R⟩ ⟨hRfl, hR1, ⟨m₁, t₁, y₁, hy₁e, u₁, hu₁, hu₁e⟩, ⟨m₂, t₂, y₂, hy₂e, u₂, hu₂, hu₂e⟩,
      hLs, hLh, hLsub, hLdis, ⟨n₁, s₁, u₀, hu₀e⟩, ⟨n₂, s₂, v₀, hv₀e⟩⟩
    have hD₀ : (incident R (-1)).ofChord R := hRfl.incident_base.1
    have hpc := hD₀.2.2.2.2.1.1.1.2
    have hpi := hD₀.2.2.2.2.1.2
    have hwc : ∀ w : BankDomain, wallChart .left R w = (incident R (-1)).chart w.1 := fun w => by
      have := N3_2.wallChart_spec (s := .left) hRfl.spec w.2; rwa [N3_2.fill_at _ w.2] at this
    have hu₁_Ioo : u₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by positivity) hu₁.1, lt_of_le_of_lt hu₁.2 (by linarith [show (0 : ℝ) < 1 / ((m₁ : ℝ) + 2) by positivity])⟩
    have hu₂_Ioi : u₂ ∈ Ioi (1 : ℝ) :=
      lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / ((m₂ : ℝ) + 1) by positivity]) hu₂.1
    have hu₁R : u₁ ∈ R.realTrace := ⟨t₁.1, t₁.2, by rw [N1_2.run_eq_rep]; exact hu₁e.symm⟩
    have hu₂R : u₂ ∈ R.realTrace := ⟨t₂.1, t₂.2, by rw [N1_2.run_eq_rep]; exact hu₂e.symm⟩
    have hRov : overOne R := overOne_of_visits hRfl.1 hRfl.2.1 hR1 hu₁_Ioo.1 hu₁_Ioo.2 hu₂_Ioi hu₁R hu₂R
    refine ⟨hRov, ?_⟩
    obtain ⟨x₁, x₂, hx₁, hx₁₂, hx₁e, hx₂e, harc⟩ := arc_preimage_Icc hRfl hRov
    have hy₁_pos : 0 < y₁.1 := lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / ((m₁ : ℝ) + 1) by positivity]) y₁.2.1
    have hy₂_pos : 0 < y₂.1 := lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / ((m₂ : ℝ) + 1) by positivity]) y₂.2.1
    have hy₁_in : (incident R (-1)).chart (realPt y₁.1) ∈ realPt '' Ioo 0 1 :=
      ⟨u₁, hu₁_Ioo, by
        have h1' : (incident R (-1)).chart (realPt y₁.1) = R.rep t₁ := (hwc _).symm.trans hy₁e
        exact hu₁e.trans h1'.symm⟩
    have hy₂_in : (incident R (-1)).chart (realPt y₂.1) ∈ realPt '' Ioi 1 :=
      ⟨u₂, hu₂_Ioi, by
        have h2' : (incident R (-1)).chart (realPt y₂.1) = R.rep t₂ := (hwc _).symm.trans hy₂e
        exact hu₂e.trans h2'.symm⟩
    obtain ⟨hy₁_le, hx₂_le⟩ := preimage_bracket hRfl hRov hR1 hx₁ hx₁₂ hx₁e hx₂e hy₁_pos hy₂_pos hy₁_in hy₂_in
    have hq₁_lt_x₁ : (q₁ : ℝ) < x₁ := by linarith [y₁.2.1, show (0 : ℝ) < 1 / ((m₁ : ℝ) + 1) by positivity]
    have hx₂_lt_q₂ : x₂ < (q₂ : ℝ) := by linarith [y₂.2.2, show (0 : ℝ) < 1 / ((m₂ : ℝ) + 1) by positivity]
    -- Lift `L` back to `L₀ := L.map (InverseOn D₀.chart (closure half))`
    let invD := InverseOn (incident R (-1)).chart (closure half)
    have hL_in_im : L.trace ⊆ (incident R (-1)).chart '' closure half := fun z hz => by
      rw [N7_1C.trace_eq_range] at hz; obtain ⟨t, rfl⟩ := hz
      obtain ⟨w, hwe⟩ := hLsub t
      exact ⟨w.1, w.2, (hwc w).symm.trans hwe⟩
    let L₀ := L.map invD
    have hinv_c : ContinuousOn invD ((incident R (-1)).chart '' closure half) :=
      N14_1.continuousOn_inverseOn isClosed_closure.isCompact hpc hpi
    have hinv_i : InjOn invD ((incident R (-1)).chart '' closure half) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
      have ha' := N6_6Branch.inverse_at hD₀ ha
      have hb' := N6_6Branch.inverse_at hD₀ hb
      change invD ((incident R (-1)).chart a) = a at ha'
      change invD ((incident R (-1)).chart b) = b at hb'
      rw [ha', hb'] at heq; rw [heq]
    have hL0_map : L₀.map (incident R (-1)).chart = L := by
      rw [N17_2Chart.map_map (isClosed_closure.isCompact.image_of_continuousOn hpc) isClosed_closure.isCompact
        hL_in_im hinv_c (fun _ hz => (N14_1.inverseOn_spec hz).1) hpc]
      have hid : ∀ z ∈ L.trace, (incident R (-1)).chart (invD z) = z := fun z hz =>
        (N14_1.inverseOn_spec (hL_in_im hz)).2
      exact (N17_2Chart.map_congr (subset_refl _) hid).trans (N1_1.map_id L)
    obtain ⟨hL0s, hL00, hL01⟩ := map_simple_ends_local
      (isClosed_closure.isCompact.image_of_continuousOn hpc) hL_in_im hinv_c hinv_i hLs
    have hL0h : halfChord L₀ :=
      ⟨by rw [hL00, hLh.1]
          have h0 : (incident R (-1)).chart (pt 0) = pt 0 := hRfl.ends.1
          change invD (pt 0) = pt 0
          have := N6_6Branch.inverse_at hD₀ N6_6.pt_zero_mem_closure_half
          rw [h0] at this; exact this,
       by rw [hL01, hLh.2.1]
          have h1 : (incident R (-1)).chart pole = pole := hRfl.ends.2
          change invD pole = pole
          have := N6_6Branch.inverse_at hD₀ N17_2Chart.pole_mem
          rw [h1] at this; exact this,
       by rw [trace_map_of_compact (isClosed_closure.isCompact.image_of_continuousOn hpc) hL_in_im hinv_c]
          rintro _ ⟨z, hz, rfl⟩; exact (N14_1.inverseOn_spec (hL_in_im hz)).1⟩
    have hL0_miss : Disjoint L₀.realTrace (Icc x₁ x₂) := Set.disjoint_left.2 fun y hy hyI => by
      change realPt y ∈ L₀.trace at hy
      rw [trace_map_of_compact (isClosed_closure.isCompact.image_of_continuousOn hpc) hL_in_im hinv_c] at hy
      obtain ⟨z, hz, hze⟩ := hy
      rw [N7_1C.trace_eq_range] at hz; obtain ⟨t, rfl⟩ := hz
      have hDz : (incident R (-1)).chart (realPt y) = L.rep t := by
        rw [← hze]; exact (N14_1.inverseOn_spec (hL_in_im (N17_2Chart.rep_mem_trace L t))).2
      exact hLdis t ⟨y, ⟨hq₁_lt_x₁.le.trans hyI.1, hyI.2.trans hx₂_lt_q₂.le⟩⟩ ((hwc _).trans hDz)
    have hmem_L0 : ∀ u : ℝ, ∀ s : unitInterval,
        wallChart .left R ⟨realPt u, N9_8.realPt_mem_closure_half u⟩ = L.rep s → u ∈ L₀.realTrace :=
      fun u s hus => by
        change realPt u ∈ L₀.trace
        rw [trace_map_of_compact (isClosed_closure.isCompact.image_of_continuousOn hpc) hL_in_im hinv_c]
        refine ⟨L.rep s, N17_2Chart.rep_mem_trace L s, ?_⟩
        rw [← hus, hwc]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half u)
    have hu0_pos : 0 < u₀.1 := lt_of_lt_of_le (by positivity) u₀.2.1
    rw [← hL0_map]
    exact freeArc_of_avoid_arc hRfl hRov hx₁ hx₁₂ harc hL0s hL0h hL0_miss
      hu0_pos (u₀.2.2.trans_lt hq₁_lt_x₁) (hx₂_lt_q₂.trans_le v₀.2.1)
      (hmem_L0 u₀.1 s₁ hu₀e) (hmem_L0 v₀.1 s₂ hv₀e)
  -- Finally prove `0 < μ (goodFreeSet q₁ q₂)`!
  refine ⟨goodFreeSet q₁ q₂, measurableSet_goodFreeSet q₁ q₂, hsub, ?_⟩
  rw [hμeq, tildeArmsLaw, show -k - -k / 2 = -k / 2 by ring]
  change 0 < ((ν₁.prod ν₂).map F) (goodFreeSet q₁ q₂)
  rw [Measure.map_apply hFm (measurableSet_goodFreeSet q₁ q₂),
      Measure.prod_apply (hFm (measurableSet_goodFreeSet q₁ q₂))]
  have hpos_R : ∀ R ∈ A_R q₁ q₂, 0 < ν₂ (Prod.mk R ⁻¹' (F ⁻¹' goodFreeSet q₁ q₂)) := by
    intro R ⟨hRfl, hR1, h1, h2⟩
    have hD₀ : (incident R (-1)).ofChord R := hRfl.incident_base.1
    have hpc := hD₀.2.2.2.2.1.1.1.2
    have hpi := hD₀.2.2.2.2.1.2
    have hwc : ∀ w : BankDomain, wallChart .left R w = (incident R (-1)).chart w.1 := fun w => by
      have := N3_2.wallChart_spec (s := .left) hRfl.spec w.2; rwa [N3_2.fill_at _ w.2] at this
    have hgood2 := good_adjacent hko hr1 hm1
    have htr := ae_trace hk.1 (ordered_adj (-k / 2) (k - 4))
    have hltL := ae_visit_lt_adj hk hr1 hm1 hm_av hq₁_r
    have hgtL := ae_visit_gt_adj hk hr1 hm1 hm_av (hq₁_r.trans hq₁₂_r)
    have hae_sub : ∀ᵐ L₀ ∂ν₂, Disjoint L₀.realTrace (Icc (q₁ : ℝ) (q₂ : ℝ)) →
        L₀ ∈ Prod.mk R ⁻¹' (F ⁻¹' goodFreeSet q₁ q₂) := by
      filter_upwards [hgood2, htr, hltL, hgtL] with L₀ ⟨hLs, hLh⟩ hLtr ⟨u₀, hu₀, huL⟩ ⟨v₀, hv₀, hvL⟩ hdis
      have hjoin : joinLeft (R, L₀) = L₀.map (incident R (-1)).chart := joinLeft_eq hRfl.spec hLtr
      change (joinLeft (R, L₀), R) ∈ goodFreeSet q₁ q₂
      rw [hjoin]
      have hmtr : (L₀.map (incident R (-1)).chart).trace = (incident R (-1)).chart '' L₀.trace :=
        trace_map_of_compact isClosed_closure.isCompact hLtr hpc
      obtain ⟨hLms, hLm0, hLm1⟩ := map_simple_ends_local isClosed_closure.isCompact hLtr hpc hpi hLs
      have hLmh : halfChord (L₀.map (incident R (-1)).chart) :=
        ⟨by rw [hLm0, hLh.1]; exact hRfl.ends.1,
         by rw [hLm1, hLh.2.1]; exact hRfl.ends.2,
         by rw [hmtr]; rintro _ ⟨z, hz, rfl⟩
            have hmaps_cl : MapsTo (incident R (-1)).chart (closure half) (closure half) := by
              have h := (hD₀.2.2.2.2.1.1.1.1.2.2.1.mapsTo.mono_right (fun _ hw => (N6_6Region.dom_in hD₀ hw).1)).closure_of_continuousOn hpc
              exact h
            exact hmaps_cl (hLtr hz)⟩
      refine ⟨hRfl, hR1, h1, h2, hLms, hLmh, ?_, ?_, ?_, ?_⟩
      · intro t
        have hm : (L₀.map (incident R (-1)).chart).rep t ∈ (L₀.map (incident R (-1)).chart).trace :=
          N17_2Chart.rep_mem_trace _ t
        rw [hmtr] at hm; obtain ⟨z, hz, hze⟩ := hm
        exact ⟨⟨z, hLtr hz⟩, (hwc _).trans hze⟩
      · intro t y heq
        have hm : (L₀.map (incident R (-1)).chart).rep t ∈ (L₀.map (incident R (-1)).chart).trace :=
          N17_2Chart.rep_mem_trace _ t
        rw [hmtr] at hm; obtain ⟨z, hz, hze⟩ := hm
        have he := hpi (N9_8.realPt_mem_closure_half y.1) (hLtr hz)
          ((hwc _).symm.trans (heq.trans hze.symm))
        exact Set.disjoint_left.1 hdis (show realPt y.1 ∈ L₀.trace by rw [he]; exact hz) y.2
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hu₀.1
        have hmem : (incident R (-1)).chart (realPt u₀) ∈ (L₀.map (incident R (-1)).chart).trace := by
          rw [hmtr]; exact ⟨realPt u₀, huL, rfl⟩
        rw [N7_1C.trace_eq_range] at hmem; obtain ⟨t, ht⟩ := hmem
        exact ⟨n, t, ⟨u₀, hn.le, hu₀.2.le⟩, (hwc _).trans ht.symm⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (v₀ - (q₂ : ℝ))
        have hmem : (incident R (-1)).chart (realPt v₀) ∈ (L₀.map (incident R (-1)).chart).trace := by
          rw [hmtr]; exact ⟨realPt v₀, hvL, rfl⟩
        rw [N7_1C.trace_eq_range] at hmem; obtain ⟨t, ht⟩ := hmem
        have hv0_gt : (q₂ : ℝ) < v₀ := hv₀
        exact ⟨n, t, ⟨v₀, hv0_gt.le, by linarith⟩, (hwc _).trans ht.symm⟩
    exact (hmiss hq₁_r hq₁₂_r).trans_le (measure_mono_ae hae_sub)
  by_contra hzero
  have h0 : ∫⁻ R, ν₂ (Prod.mk R ⁻¹' (F ⁻¹' goodFreeSet q₁ q₂)) ∂ν₁ = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hzero)
  have hm_int : Measurable (fun R => ν₂ (Prod.mk R ⁻¹' (F ⁻¹' goodFreeSet q₁ q₂))) :=
    measurable_measure_prodMk_left (hFm (measurableSet_goodFreeSet q₁ q₂))
  have hae0 : ∀ᵐ R ∂ν₁, ν₂ (Prod.mk R ⁻¹' (F ⁻¹' goodFreeSet q₁ q₂)) = 0 :=
    (lintegral_eq_zero_iff hm_int).1 h0
  have hsub0 : A_R q₁ q₂ ⊆ {R | ν₂ (Prod.mk R ⁻¹' (F ⁻¹' goodFreeSet q₁ q₂)) ≠ 0} :=
    fun R hR => (hpos_R R hR).ne'
  have : ν₁ (A_R q₁ q₂) = 0 := measure_mono_null hsub0 (by rwa [ae_iff] at hae0)
  exact hAR_pos.ne' this

end IGBlueprint.Lib.N15_7
