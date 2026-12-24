import IGBlueprint.Lib.PrintedIV1_1UniqueDefs
import IGBlueprint.Lib.PrintedP1Persist
import IGBlueprint.Lib.PrintedP1SameGeom
import IGBlueprint.Lib.PrintedP1SameTest
import IGBlueprint.Lib.N34_2_SelectedProjection
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N21_2FinMeas

/-!
# The number of turns at two stops

A second stop at which the trace has not left the disc of radius `r` about the tip at the first
stop, where `r` is smaller than the diameter of the trace at the first stop, carries the same number
of turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedIV.Same

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N22_1
open scoped Classical N25Bank

/-! ## Facts on stopped and lifted paths -/

theorem trace_stopped (a : PlaneRay) (s : ℝ) (n : ℤ) {t : ℝ} (ht : t ≤ s) :
    (liftRay (a.noLift s) n).trace t = a.trace t := by
  show insert 0 ((a.η ∘ min s) '' Iic t) = insert 0 (a.η '' Iic t)
  congr 1
  refine image_congr fun u hu => ?_
  rw [Function.comp_apply, min_eq_right ((show u ≤ t from hu).trans ht)]

theorem inv_stopped (a : PlaneRay) (s : ℝ) (n : ℤ) {t : ℝ} (ht : t ≤ s) :
    (liftRay (a.noLift s) n).inv t = a.inv t := by
  unfold PlaneRay.inv
  rw [trace_stopped a s n ht]

theorem exterior_stopped (a : PlaneRay) (s : ℝ) (n : ℤ) {t : ℝ} (ht : t ≤ s) :
    (liftRay (a.noLift s) n).exterior t = a.exterior t := by
  unfold PlaneRay.exterior PlaneRay.domain
  rw [trace_stopped a s n ht]

theorem noLift_noLift_le (a : PlaneRay) {s s' : ℝ} (h : s ≤ s') :
    (a.noLift s').noLift s = a.noLift s := by
  have hf : fracTurn (fracTurn (a.U s') + (a.U (min s s') - a.U s')) = fracTurn (a.U s) := by
    have h1 := index_spec a s'
    have h2 : fracTurn (a.U s') + (a.U (min s s') - a.U s') =
        a.U s + ((-(a.index s') : ℤ) : ℝ) * fullTurn := by
      rw [min_eq_left h]
      push_cast
      linarith
    rw [h2]
    exact liftRay_frac a (-(a.index s')) s
  unfold PlaneRay.noLift
  congr 1
  · funext u
    have h3 : min (min u s) s' = min u s := min_eq_left ((min_le_right _ _).trans h)
    dsimp only
    rw [h3, hf, min_eq_left h]
    ring
  · funext u
    simp only [Function.comp_apply, min_eq_right ((min_le_left s u).trans h)]
  · funext u
    simp only [Function.comp_apply, min_eq_right ((min_le_left s u).trans h)]

theorem coherentTo_liftRay {e : PlaneRay} {T : ℝ} (h : e.coherentTo T) (n : ℤ) :
    (liftRay e n).coherentTo T := by
  intro s t hst ht x y hxy
  obtain ⟨g, hs, ht', hg⟩ := hxy
  have hold : e.oldPoint s t x y := by
    refine ⟨fun u => g u + (n : ℝ) * fullTurn, ?_, ?_, fun u hu => ?_⟩
    · show g s + (n : ℝ) * fullTurn + e.U s = x
      rw [← hs]
      show _ = g s + (e.U s + (n : ℝ) * fullTurn)
      ring
    · show g t + (n : ℝ) * fullTurn + e.U t = y
      rw [← ht']
      show _ = g t + (e.U t + (n : ℝ) * fullTurn)
      ring
    · have e1 : g u + (n : ℝ) * fullTurn + e.U u = g u + (liftRay e n).U u := by
        show _ = g u + (e.U u + (n : ℝ) * fullTurn)
        ring
      refine ⟨?_, ?_⟩
      · show g u + (n : ℝ) * fullTurn + e.U u ∈ Ioo 0 fullTurn
        rw [e1]
        exact (hg u hu).1
      · show HasDerivWithinAt (fun u => g u + (n : ℝ) * fullTurn)
          (Real.cot ((g u + (n : ℝ) * fullTurn + e.U u) / 2)) (Icc s t) u
        rw [e1]
        exact (hg u hu).2.add_const _
  exact h s t hst ht x y hold

theorem noLift_eq_lift (a : PlaneRay) (t : ℝ) :
    a.noLift t = liftRay (a.absolute t) (-(a.index t)) := by
  have h1 := index_spec a t
  unfold PlaneRay.noLift PlaneRay.absolute liftRay
  congr 1
  funext u
  push_cast
  simp only [Function.comp_apply]
  rw [min_comm u t]
  linarith

theorem coherentTo_stopped {a : PlaneRay} {T s : ℝ} (h : a.coherentTo T) (hs : s ≤ T) (n : ℤ) :
    (liftRay (a.noLift s) n).coherentTo s := by
  rw [noLift_eq_lift]
  exact coherentTo_liftRay (coherentTo_liftRay
    (IGBlueprint.Lib.N22_1.coherentTo_absolute h hs) _) _

theorem geometricTo_stopped {a : PlaneRay} {T s : ℝ} (h : a.geometricTo T) (hs : s ≤ T)
    (n : ℤ) : (liftRay (a.noLift s) n).geometricTo s :=
  IGBlueprint.Lib.N22_1.liftRay_geometric
    (IGBlueprint.Lib.N26_1.geometricTo_noLift (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono h hs)) n

theorem good_stopped {a : PlaneRay} {T s : ℝ} (h : a.geometricTo T) (hs : s ≤ T) (n : ℤ) :
    liftRay (a.noLift s) n ∈ goodPaths := by
  have hmin : Continuous fun u : ℝ => min s u := continuous_const.min continuous_id
  have hm : ∀ u : ℝ, min s u ∈ Iic T := fun u => (min_le_left s u).trans hs
  have hmin' : Continuous fun u : ℝ => min u s := continuous_id.min continuous_const
  have hm' : ∀ u : ℝ, min u s ∈ Iic T := fun u => (min_le_right u s).trans hs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show Continuous fun u => fracTurn (a.U s) + (a.U (min u s) - a.U s) + (n : ℝ) * fullTurn
    exact (continuous_const.add ((h.2.1.comp_continuous hmin' hm').sub continuous_const)).add
      continuous_const
  · exact h.2.2.1.comp_continuous hmin hm
  · show Tendsto (a.η ∘ min s) atBot (𝓝 0)
    refine h.1.congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    rw [Function.comp_apply, min_eq_right hu]

theorem recip_stopped {a : PlaneRay} {T s : ℝ} (h : a.geometricTo T) (hs : s ≤ T) (n : ℤ) :
    reciprocalDisk ((liftRay (a.noLift s) n).trace s) s ((liftRay (a.noLift s) n).inv s) := by
  rw [trace_stopped a s n le_rfl, inv_stopped a s n le_rfl]
  exact (h.2.2.2 s hs).2.1.1

theorem trace_split (a : PlaneRay) {s s' : ℝ} (h : s ≤ s') :
    a.trace s' = a.trace s ∪ a.η '' Icc s s' := by
  show insert 0 (a.η '' Iic s') = insert 0 (a.η '' Iic s) ∪ a.η '' Icc s s'
  rw [← Iic_union_Icc_eq_Iic h, image_union, insert_union]

/-! ## The first stop is read at the second -/

theorem stop_of_later {P : Measure PlaneRay} {σ : PlaneRay → ℝ}
    (hσ : RecordStop P PlaneRay.past σ) :
    ∃ S : ℝ × PlaneRay → ℝ, Measurable S ∧ ∀ᵐ a ∂P, ∀ (b : PlaneRay) (s' : ℝ), σ a ≤ s' →
      (∀ q : ℚ, (q : ℝ) ≤ s' → b.past q = a.past q) → S (s', b) = σ a := by
  have hk : ∀ q : ℚ, ∃ C : Set (ℝ → ℂ × ℝ × ℂ), MeasurableSet C ∧
      ∀ᵐ a ∂P, σ a ≤ (q : ℝ) ↔ a.past q ∈ C := by
    intro q
    obtain ⟨B, hB, h⟩ := hσ.2 q
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    exact ⟨C, hC, h⟩
  choose C hC h using hk
  refine ⟨fun y => ⨅ q : ℚ, if (q : ℝ) < y.1 ∧ y.2.past q ∈ C q then (q : ℝ) else y.1, ?_, ?_⟩
  · refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_fst
    refine (measurableSet_lt measurable_const measurable_fst).inter ?_
    exact (hC q).preimage
      ((IGBlueprint.Lib.N27_5.measurable_past (q : ℝ)).comp measurable_snd)
  · filter_upwards [ae_all_iff.2 h] with a ha b s' hs hpast
    set F : ℚ → ℝ := fun q => if (q : ℝ) < s' ∧ b.past q ∈ C q then (q : ℝ) else s' with hF
    show ⨅ q, F q = σ a
    have hlow : ∀ q, σ a ≤ F q := by
      intro q
      simp only [hF]
      split_ifs with hc
      · rw [hpast q hc.1.le] at hc
        exact (ha q).2 hc.2
      · exact hs
    have hbdd : BddBelow (range F) := ⟨σ a, by rintro _ ⟨q, rfl⟩; exact hlow q⟩
    refine le_antisymm ?_ (le_ciInf hlow)
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases eq_or_lt_of_le hs with he | hlt
    · refine (ciInf_le hbdd 0).trans ?_
      have : F 0 ≤ s' := by
        simp only [hF]
        split_ifs with hc0
        · exact hc0.1.le
        · exact le_rfl
      exact this.trans (he ▸ hc.le)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hc hlt)
      have hqs : (q : ℝ) < s' := hq2.trans_le (min_le_right _ _)
      have hmem : b.past q ∈ C q := by
        rw [hpast q hqs.le]
        exact (ha q).1 hq1.le
      refine (ciInf_le hbdd q).trans ?_
      have : F q = q := by simp only [hF, if_pos (And.intro hqs hmem)]
      rw [this]
      exact (hq2.trans_le (min_le_left _ _)).le

/-! ## Measurable events on the chart -/

theorem measurable_eta_at {Ω : Type} [MeasurableSpace Ω] {y : Ω → PlaneRay} (hy : Measurable y)
    {g : Ω → ℝ} (hg : Measurable g) :
    Measurable fun x => if y x ∈ goodPaths then (y x).η (g x) else 0 := by
  let G : ℝ → PlaneRay → ℂ := fun u a => if a ∈ goodPaths then a.η u else 0
  have hG : Measurable (Function.uncurry G) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := G) (fun a => ?_)
      (fun u => Measurable.ite measurableSet_goodPaths (measurable_path_apply u)
        measurable_const)
    by_cases h : a ∈ goodPaths
    · have : (fun u => G u a) = a.η := funext fun u => if_pos h
      rw [this]
      exact h.1.2
    · have : (fun u => G u a) = fun _ => (0 : ℂ) := funext fun u => if_neg h
      rw [this]
      exact continuous_const
  exact hG.comp (hg.prodMk hy)

/-- The event that the trace between two times stays off a closed disc. -/
theorem measurableSet_off {Ω : Type} [MeasurableSpace Ω] {y : Ω → PlaneRay} (hy : Measurable y)
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) (c : ℂ) (ρ : ℝ) :
    MeasurableSet {x | ∃ k : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ρ + 1 / ((k : ℝ) + 1) ≤
      dist (if y x ∈ goodPaths then (y x).η (a x + (t : ℝ) * (b x - a x)) else 0) c} := by
  have h : {x | ∃ k : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ρ + 1 / ((k : ℝ) + 1) ≤
      dist (if y x ∈ goodPaths then (y x).η (a x + (t : ℝ) * (b x - a x)) else 0) c} =
      ⋃ k : ℕ, ⋂ t : ℚ, ⋂ (_ : 0 ≤ t), ⋂ (_ : t ≤ 1), {x | ρ + 1 / ((k : ℝ) + 1) ≤
        dist (if y x ∈ goodPaths then (y x).η (a x + (t : ℝ) * (b x - a x)) else 0) c} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
  rw [h]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const ?_
  exact (measurable_eta_at hy (ha.add (measurable_const.mul (hb.sub ha)))).dist
    measurable_const

theorem off_iff {η : ℝ → ℂ} (hη : Continuous η) {a b : ℝ} (hab : a ≤ b) (c : ℂ) {ρ : ℝ} :
    (∃ k : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ρ + 1 / ((k : ℝ) + 1) ≤
      dist (η (a + (t : ℝ) * (b - a))) c) ↔ ∀ u ∈ Icc a b, η u ∉ closedBall c ρ := by
  constructor
  · rintro ⟨k, hk⟩ u hu h
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set F : ℝ → ℝ := fun t => dist (η (a + t * (b - a))) c with hF
    have hFc : Continuous F :=
      (hη.comp (continuous_const.add (continuous_id.mul continuous_const))).dist
        continuous_const
    have hcl : ∀ t ∈ Icc (0 : ℝ) 1, ρ + 1 / ((k : ℝ) + 1) ≤ F t := by
      have h1 : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
        rw [← closure_Ioo (zero_ne_one' ℝ)]
        exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
          isClosed_closure
      have h2 : closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) ⊆
          {t | ρ + 1 / ((k : ℝ) + 1) ≤ F t} := by
        refine closure_minimal ?_ (isClosed_le continuous_const hFc)
        rintro _ ⟨ht, t, rfl⟩
        exact hk t (by exact_mod_cast ht.1.le) (by exact_mod_cast ht.2.le)
      exact fun t ht => h2 (h1 ht)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) = u := by
      rcases eq_or_lt_of_le hab with he | hlt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have h1 := hu.1
        have h2 := hu.2
        linarith
      · refine ⟨(u - a) / (b - a), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (by linarith [hu.1]) (by linarith)
        · rw [div_le_one (by linarith)]
          linarith [hu.2]
        · rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
          ring
    have h3 := hcl t ht
    have h4 : F t ≤ ρ := h
    linarith
  · intro h
    have hK : IsCompact (η '' Icc a b) := isCompact_Icc.image hη
    obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
      (f := fun u => dist (η u) c) (hη.dist continuous_const).continuousOn
    have h1 : ρ < dist (η u0) c := not_le.1 (h u0 hu0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    refine ⟨k, fun t ht0 ht1 => ?_⟩
    have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
    have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
    have hmem : a + (t : ℝ) * (b - a) ∈ Icc a b := by
      constructor
      · nlinarith
      · nlinarith
    have h2 : dist (η u0) c ≤ dist (η (a + (t : ℝ) * (b - a))) c := hmin hmem
    linarith

open IGBlueprint.Lib.N21_2Fin in
/-- Membership of the exterior through the chart on the punctured disc. -/
theorem mem_exterior_iff {e : PlaneRay} {s : ℝ}
    (hr : reciprocalDisk (e.trace s) s (e.inv s)) {F : ℂ → ℂ}
    (hF : ∀ w ∈ (puncDisc : Set ℂ), F w = chart (e.inv s) w) (z : ℂ) :
    z ∈ e.exterior s ↔ ∃ j : ℕ, ∀ k : ℕ, ∃ i : ℕ,
      ctr i ∈ ann j ∧ dist (F (ctr i)) z < 1 / ((k : ℝ) + 1) := by
  have hcont : ContinuousOn (chart (e.inv s)) (puncDisc : Set ℂ) :=
    (isConformalBijection_chart hr).1.continuousOn
  constructor
  · intro hz
    have hwp := jCoord_mem hr hz
    obtain ⟨j, hj⟩ := exists_ann (K := {e.jCoord s z}) isCompact_singleton
      (singleton_subset_iff.2 hwp)
    refine ⟨j, fun k => ?_⟩
    have h1 := (hcont.continuousAt (puncDisc.isOpen.mem_nhds hwp)).eventually
      (ball_mem_nhds _ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
    obtain ⟨O, hO, hOo, hwO⟩ := _root_.mem_nhds_iff.1
      (h1.and ((isOpen_ann j).mem_nhds (hj rfl)))
    obtain ⟨i, hi⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hOo ⟨_, hwO⟩
    have h2 : dist (chart (e.inv s) (ctr i)) (chart (e.inv s) (e.jCoord s z)) <
        1 / ((k : ℝ) + 1) ∧ ctr i ∈ ann j := hO hi
    refine ⟨i, h2.2, ?_⟩
    rw [hF _ (cann_punc j (ann_subset j h2.2))]
    have h3 := h2.1
    rwa [chart_jCoord hr hz] at h3
  · rintro ⟨j, hj⟩
    have hcl : IsClosed (chart (e.inv s) '' cann j) :=
      ((isCompact_cann j).image_of_continuousOn (hcont.mono (cann_punc j))).isClosed
    have h1 : z ∈ chart (e.inv s) '' cann j := by
      rw [← hcl.closure_eq]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨i, hi, h2⟩ := hj k
      rw [hF _ (cann_punc j (ann_subset j hi)), dist_comm] at h2
      exact ⟨_, mem_image_of_mem _ (ann_subset j hi), h2.trans hk⟩
    obtain ⟨w, hw, rfl⟩ := h1
    exact (isConformalBijection_chart hr).2.mapsTo (cann_punc j hw)

/-! ## The chart into the window -/

theorem bank_chart {e : PlaneRay} {s : ℝ} (hr : reciprocalDisk (e.trace s) s (e.inv s))
    (hK : IsClosed (e.trace s)) {i : ℚ × ℚ} (hq0 : (0 : ℝ) < i.2) (hq1 : (i.2 : ℝ) < 1)
    {f : ℂ → ℂ} (hf : EqOn f (fun w => chart (e.inv s) (cay i w)) (halfDisk 1)) {U : Set ℂ}
    (hU : MapsTo f (halfDisk 1) U) : BankChartHyp[U \ e.trace s, (1 : ℝ), f] := by
  have hhd : IsOpen (halfDisk 1) := IGBlueprint.Lib.N26_2.isOpen_halfDisk 1
  have hp : ∀ w ∈ halfDisk 1, cay i w ∈ (puncDisc : Set ℂ) := fun w hw =>
    cay_mem_punc hq0 hq1 hw
  have hext : ∀ w ∈ halfDisk 1, f w ∈ e.exterior s := fun w hw => by
    rw [hf hw]
    exact (isConformalBijection_chart hr).2.mapsTo (hp w hw)
  have hsub : e.exterior s ⊆ (e.trace s)ᶜ := fun z hz h =>
    (connectedComponentIn_subset _ _ (show pt z ∈ unboundedComp (e.trace s) from hz))
      (mem_image_of_mem pt h)
  refine ⟨one_pos, ?_, ?_, fun w hw => ⟨hU hw, hsub (hext w hw)⟩, fun x hx L hL hLc => ?_⟩
  · refine DifferentiableOn.congr ?_ fun w hw => hf hw
    refine (isConformalBijection_chart hr).1.comp (fun w hw => ?_) hp
    exact (differentiableAt_cay hq0 hq1 (mem_ball_zero_iff.1 hw.2).le).differentiableWithinAt
  · intro a ha b hb h
    rw [hf ha, hf hb] at h
    exact injOn_cay hq0 hq1 ha hb
      ((isConformalBijection_chart hr).2.injOn (hp a ha) (hp b hb) h)
  · by_contra hfr
    rw [not_eventually] at hfr
    have hfr' : ∃ᶠ w in 𝓝[halfDisk 1] (x : ℂ), f w ∈ L ∧ w ∈ halfDisk 1 :=
      (hfr.mono fun w hw => not_not.1 hw).and_eventually eventually_mem_nhdsWithin
    obtain ⟨u, hu, huP⟩ := exists_seq_forall_of_frequently hfr'
    obtain ⟨l, hl, φ, hφ, hlim⟩ := hLc.tendsto_subseq fun n => (huP n).1
    have hlex : l ∈ e.exterior s := by
      refine mem_exterior_of_closure hK ?_ (hL hl).2
      exact mem_closure_of_tendsto hlim
        (Eventually.of_forall fun n => hext _ (huP (φ n)).2)
    have hj : ContinuousAt (e.jCoord s) l :=
      ((differentiableOn_jCoord hr).differentiableAt
        ((isOpen_exterior_of hr).mem_nhds hlex)).continuousAt
    have hux : Tendsto (fun n => u (φ n)) atTop (𝓝 (x : ℂ)) :=
      (hu.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
    have h1 : Tendsto (fun n => cay i (u (φ n))) atTop (𝓝 (e.jCoord s l)) := by
      refine (hj.tendsto.comp hlim).congr fun n => ?_
      show e.jCoord s (f (u (φ n))) = _
      rw [hf (huP (φ n)).2]
      exact jCoord_chart hr (hp _ (huP (φ n)).2)
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs]
      exact (abs_lt.2 hx).le
    have h2 : Tendsto (fun n => cay i (u (φ n))) atTop (𝓝 (cay i x)) :=
      (differentiableAt_cay hq0 hq1 hxn).continuousAt.tendsto.comp hux
    have h3 := (jCoord_mem hr hlex).1
    rw [tendsto_nhds_unique h1 h2, mem_ball_zero_iff,
      norm_cay_real hq0 hq1 (abs_lt.2 hx).le] at h3
    exact lt_irrefl _ h3

end IGBlueprint.PrintedIV.Same
