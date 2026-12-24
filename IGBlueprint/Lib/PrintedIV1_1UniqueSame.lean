import IGBlueprint.Lib.PrintedP1SameLemma
import IGBlueprint.Lib.N22_1AeFst
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1FinPlane

/-!
# Theorem 1.1 in a proper domain: the second lift statement

The number of turns of the lifted path is the same at all stops. Stops at rational clock times
between the given stop and the exit are joined one after the other: at two close stops the field
minus the two recorded means has no trace on thin tests at a flat side of the chart, and the two
means differ there by the difference of the two numbers of turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedIV.Same

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N22_1
open scoped Classical

/-! ## Stops of the past -/

theorem recordStop_clock {P : Measure PlaneRay} (s : ℝ) :
    RecordStop P PlaneRay.past fun _ => s := by
  refine ⟨aemeasurable_const, fun t => ?_⟩
  exact ⟨{_a | s ≤ t},
    @MeasurableSet.const _ (observed fun a : PlaneRay => a.past t) (s ≤ t),
    Eventually.of_forall fun _ => Iff.rfl⟩

theorem recordStop_max' {P : Measure PlaneRay} {σ σ' : PlaneRay → ℝ}
    (h : RecordStop P PlaneRay.past σ) (h' : RecordStop P PlaneRay.past σ') :
    RecordStop P PlaneRay.past fun a => max (σ a) (σ' a) := by
  refine ⟨h.1.max h'.1, fun t => ?_⟩
  obtain ⟨B, hB, e1⟩ := h.2 t
  obtain ⟨B', hB', e2⟩ := h'.2 t
  refine ⟨B ∩ B', hB.inter hB', ?_⟩
  filter_upwards [e1, e2] with a h1 h2
  show max (σ a) (σ' a) ≤ t ↔ a ∈ B ∧ a ∈ B'
  rw [max_le_iff]
  exact and_congr h1 h2

theorem recordStop_min' {P : Measure PlaneRay} {σ σ' : PlaneRay → ℝ}
    (h : RecordStop P PlaneRay.past σ) (h' : RecordStop P PlaneRay.past σ') :
    RecordStop P PlaneRay.past fun a => min (σ a) (σ' a) := by
  refine ⟨h.1.min h'.1, fun t => ?_⟩
  obtain ⟨B, hB, e1⟩ := h.2 t
  obtain ⟨B', hB', e2⟩ := h'.2 t
  refine ⟨B ∪ B', hB.union hB', ?_⟩
  filter_upwards [e1, e2] with a h1 h2
  show min (σ a) (σ' a) ≤ t ↔ a ∈ B ∨ a ∈ B'
  rw [min_le_iff]
  exact or_congr h1 h2

/-- **The exit time is a stop of the past.** -/
theorem recordStop_exit_past {P : Measure PlaneRay} {V : Window} (h0V : (0 : ℂ) ∈ points V)
    (hP : ∀ᵐ a ∂P, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧ a.stoppedAt V ∧
      Tendsto a.η atBot (𝓝 0)) :
    RecordStop P PlaneRay.past fun a => a.exitTime V := by
  refine ⟨IGBlueprint.Lib.N22_1.aemeasurable_exitTime measurable_id (hP.mono fun _ h => h.1) V,
    fun t => ?_⟩
  refine ⟨(fun a : PlaneRay => a.past t) ⁻¹' (⋂ k : ℕ, ⋃ q : ℚ,
      {f | (f (q : ℝ)).2.2 ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ}),
    MeasurableSpace.measurableSet_comap.2 ⟨_, ?_, rfl⟩, ?_⟩
  · refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
    exact isOpen_thickening.measurableSet.preimage
      ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply (q : ℝ)))
  filter_upwards [hP] with a ha
  obtain ⟨hc, hs, hz⟩ := ha
  have hη : Continuous a.η := hc.1.2
  show a.exitTime V ≤ t ↔ a.past t ∈ ⋂ k : ℕ, ⋃ q : ℚ,
    {f : ℝ → ℂ × ℝ × ℂ | (f (q : ℝ)).2.2 ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ}
  have hmem : a.past t ∈ (⋂ k : ℕ, ⋃ q : ℚ,
      {f : ℝ → ℂ × ℝ × ℂ | (f (q : ℝ)).2.2 ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ}) ↔
      ∀ k : ℕ, ∃ q : ℚ, a.η (min (q : ℝ) t) ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ := by
    simp only [mem_iInter, mem_iUnion]
    rfl
  rw [hmem]
  constructor
  · intro hT k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ u in 𝓝 (a.exitTime V), dist (a.η u) (a.η (a.exitTime V)) <
        1 / ((k : ℝ) + 1) := Metric.tendsto_nhds.1 (hη.tendsto _) _ hpos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (a.exitTime V) hε)
    refine ⟨q, ?_⟩
    rw [min_eq_left (hq2.le.trans hT)]
    refine mem_thickening_iff.2 ⟨a.η (a.exitTime V), hs.1, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro h
    by_contra hT
    rw [not_le] at hT
    have hK : IsCompact (a.trace t) := isCompact_trace_cont hη hz t
    have hKV : a.trace t ⊆ points V := by
      refine insert_subset h0V ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hs.2.1 u (lt_of_le_of_lt hu hT)
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open V.isOpen hKV
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, hq⟩ := h k
    obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 hq
    refine hw (hsub (mem_thickening_iff.2 ⟨a.η (min (q : ℝ) t), ?_, ?_⟩))
    · exact Or.inr ⟨min (q : ℝ) t, show min (q : ℝ) t ≤ t from min_le_right _ _, rfl⟩
    · rw [dist_comm]
      exact hd.trans hk

/-! ## The trace is not a point -/

theorem exists_ne_zero_trace {e : PlaneRay} {t : ℝ} (h0 : Tendsto e.η atBot (𝓝 0))
    (hf : reciprocalDisk (e.trace t) t (e.inv t)) : ∃ z ∈ e.trace t, z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz0 := IGBlueprint.Lib.N21_3.zero_mem_trace e t
  have htr : ∀ s, s ≤ t → e.trace s = e.trace t := fun s hs =>
    Subset.antisymm (IGBlueprint.Lib.N21_3.trace_mono e hs) fun z hz => by
      rw [hcon z hz]
      exact IGBlueprint.Lib.N21_3.zero_mem_trace e s
  have hall : ∀ z : ℂ, z ∈ recipChart (e.inv t) '' Metric.ball 0 1 := fun z => by
    by_cases hz : z = 0
    · exact ⟨0, Metric.mem_ball_self one_pos, by rw [recipChart_zero hf, hz]⟩
    · obtain ⟨u, hu⟩ := IGBlueprint.Lib.N22_1Fin.starts_exterior h0 (inv_ne_zero hz)
      have h1 : z⁻¹ ∈ e.exterior t := by
        have h2 := hu (min u t) (min_le_left _ _)
        have h3 := htr (min u t) (min_le_right _ _)
        simp only [PlaneRay.exterior, PlaneRay.domain] at h2 ⊢
        rwa [h3] at h2
      have h4 : z⁻¹ ∈ (planePart (unboundedComp (e.trace t)) hf.1.1.2.1.1 : Set ℂ) := h1
      rw [← image_inv_recip hf] at h4
      obtain ⟨w, hw, hwz⟩ := h4
      rw [← inv_injective hwz]
      exact hw.1
  have hconf := isConformalBijection_cInv hf
  have huniv : recipChart (e.inv t) '' Metric.ball 0 1 = univ := eq_univ_of_forall hall
  rw [huniv] at hconf
  have hd : Differentiable ℂ (cInv e t) := fun z =>
    (hconf.1 z trivial).differentiableAt univ_mem
  have hb : Bornology.IsBounded (range (cInv e t)) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    exact hconf.2.mapsTo trivial
  have h5 := hd.apply_eq_apply_of_bounded hb 0 1
  exact zero_ne_one (hconf.2.injOn trivial trivial h5)

theorem absolute_absolute (e : PlaneRay) {a b : ℝ} (h : a ≤ b) :
    (e.absolute b).absolute a = e.absolute a := by
  have hm : ∀ u, min b (min a u) = min a u := fun u =>
    min_eq_right ((min_le_left _ _).trans h)
  unfold PlaneRay.absolute
  congr 1 <;> funext u <;> simp only [Function.comp_apply, hm]

theorem absolute_stoppedAt_self (a : PlaneRay) (n : ℤ) (s : ℝ) :
    (liftRay (a.noLift s) n).absolute s = liftRay (a.noLift s) n := by
  have hm : ∀ u, min s (min s u) = min s u := fun u => min_eq_right (min_le_left _ _)
  have hm' : ∀ u, min (min s u) s = min u s := fun u => by
    rw [min_eq_left (min_le_left s u), min_comm]
  unfold PlaneRay.absolute liftRay PlaneRay.noLift
  congr 1 <;> funext u <;> simp only [Function.comp_apply, hm, hm']

/-! ## The statement -/

/-- **The number of turns is the same at all stops**, given the first lift statement. -/
theorem lift_same_of_law (law : LiftLawStmt) : LiftSameStmt := by
  intro p hp U m hU V hV J hJ τ hτ hτle N NT hN hNT
  have : IsProbabilityMeasure J := hJ.1.1
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hbase : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.N20_0.planeCont ∧ x.1.stoppedAt V ∧
      x.1.geometricTo (x.1.exitTime V) := by
    filter_upwards [hJ.2.1] with x hx
    exact ⟨IGBlueprint.Lib.N22_1.continuous_stopped_plane hx.1 hx.2.1, hx.1, hx.2.1.1⟩
  have hPr : ∀ᵐ a ∂J.map Prod.fst, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧ a.stoppedAt V ∧
      Tendsto a.η atBot (𝓝 0) := by
    refine IGBlueprint.Lib.N22_1.ae_fst_pred
      (A := fun a : PlaneRay => a ∈ IGBlueprint.Lib.N20_0.planeCont ∧ a.stoppedAt V ∧
        Tendsto a.η atBot (𝓝 0)) ?_
    filter_upwards [hbase] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hT := recordStop_exit_past hV.1 hPr
  let σ : ℚ → PlaneRay → ℝ := fun q a => max (τ a) (min (q : ℝ) (a.exitTime V))
  have hσ : ∀ q, RecordStop (J.map Prod.fst) PlaneRay.past (σ q) := fun q =>
    recordStop_max' hτ (recordStop_min' (recordStop_clock _) hT)
  have hσle : ∀ q, ∀ᵐ x ∂J, σ q x.1 ≤ x.1.exitTime V := fun q =>
    hτle.mono fun x hx => max_le hx (min_le_right _ _)
  choose Nq hNq using fun q => law p hp U m hU V hV J hJ (σ q) (hσ q) (hσle q)
  have ha := fun q => step hp hU hV hJ hτ
    (σ' := σ q) (ae_of_all _ fun x => le_max_left _ _) (hσle q) hN (hNq q)
  have hb : ∀ q q' : ℚ, ∀ᵐ x ∂J, q ≤ q' →
      (∃ r : ℝ, 0 ≤ r ∧ (∃ z ∈ x.1.trace (σ q x.1), r < ‖z - x.1.η (σ q x.1)‖) ∧
        ∀ u ∈ Icc (σ q x.1) (σ q' x.1), ‖x.1.η u - x.1.η (σ q x.1)‖ ≤ r) →
      liftRay (x.1.noLift (σ q x.1)) (Nq q x) =
        (liftRay (x.1.noLift (σ q' x.1)) (Nq q' x)).absolute (σ q x.1) := by
    intro q q'
    by_cases h : q ≤ q'
    swap
    · exact ae_of_all _ fun x h' => (h h').elim
    have hle : ∀ x : ExitPair U, σ q x.1 ≤ σ q' x.1 := fun x =>
      max_le_max le_rfl (min_le_min (by exact_mod_cast h) le_rfl)
    exact (step hp hU hV hJ (hσ q) (ae_of_all _ hle) (hσle q') (hNq q) (hNq q')).mono
      fun x hx _ => hx
  have hc := fun q => step hp hU hV hJ (hσ q)
    (σ' := fun a => a.exitTime V) (hσle q) (ae_of_all _ fun _ => le_rfl) (hNq q) hNT
  filter_upwards [hbase, hτle, ae_all_iff.2 ha, ae_all_iff.2 fun q => ae_all_iff.2 (hb q),
    ae_all_iff.2 hc] with x hx hτT h1 h2 h3
  obtain ⟨hcont, -, hg⟩ := hx
  set T := x.1.exitTime V with hTdef
  set t0 := τ x.1 with ht0
  have hη : Continuous x.1.η := hcont.1.2
  -- a point of the trace away from the start
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ x.1.trace t0, z ≠ 0 := by
    have hgood := good_stopped hg hτT 0
    have hrec := recip_stopped hg hτT 0
    obtain ⟨z, hz, hz0⟩ := exists_ne_zero_trace hgood.2 hrec
    rw [trace_stopped x.1 t0 0 le_rfl] at hz
    exact ⟨z, hz, hz0⟩
  set r := ‖z‖ / 4 with hrdef
  have hr : 0 < r := by
    have := norm_pos_iff.2 hz0
    positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := t0) (b := T)).uniformContinuousOn_of_continuous hη.continuousOn) r hr
  -- close stops
  have near : ∀ s s' : ℝ, t0 ≤ s → s ≤ T → s' ≤ T → s' - s < δ →
      s ≤ s' → ∃ r' : ℝ, 0 ≤ r' ∧ (∃ w ∈ x.1.trace s, r' < ‖w - x.1.η s‖) ∧
        ∀ u ∈ Icc s s', ‖x.1.η u - x.1.η s‖ ≤ r' := by
    intro s s' hs hsT hs'T hd hss'
    refine ⟨r, hr.le, ?_, fun u hu => ?_⟩
    · have hmono : x.1.trace t0 ⊆ x.1.trace s :=
        IGBlueprint.Lib.N21_3.trace_mono x.1 hs
      have h4 : ‖z‖ ≤ ‖z - x.1.η s‖ + ‖(0 : ℂ) - x.1.η s‖ := by
        rw [zero_sub, norm_neg]
        exact norm_le_norm_sub_add _ _
      rcases lt_or_ge r ‖z - x.1.η s‖ with h | h
      · exact ⟨z, hmono hz, h⟩
      · refine ⟨0, IGBlueprint.Lib.N21_3.zero_mem_trace _ _, ?_⟩
        have h5 : ‖z‖ = 4 * r := by rw [hrdef]; ring
        linarith
    · have h4 := huc u ⟨hs.trans hu.1, hu.2.trans hs'T⟩ s ⟨hs, hsT⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
        linarith [hu.2])
      rw [dist_eq_norm] at h4
      exact h4.le
  have hσge : ∀ q, t0 ≤ σ q x.1 := fun q => le_max_left _ _
  have hσT : ∀ q, σ q x.1 ≤ T := fun q => max_le hτT (min_le_right _ _)
  -- the chain of rational stops
  set h := δ / 3 with hhdef
  have hh : 0 < h := by positivity
  have hq : ∀ k : ℕ, ∃ q : ℚ, t0 - h + k * h < (q : ℝ) ∧ (q : ℝ) < t0 + k * h := fun k =>
    exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  have hmono : ∀ k, q k ≤ q (k + 1) := by
    intro k
    have h4 := hq1 (k + 1)
    have h5 := hq2 k
    push_cast at h4
    exact_mod_cast (show (q k : ℝ) ≤ q (k + 1) by linarith)
  have hstep : ∀ k, σ (q (k + 1)) x.1 - σ (q k) x.1 < δ := by
    intro k
    have h4 := hq2 (k + 1)
    have h5 := hq1 k
    push_cast at h4
    have h6 : (q (k + 1) : ℝ) - q k < δ := by
      have : δ = 3 * h := by rw [hhdef]; ring
      linarith
    have h7 : σ (q (k + 1)) x.1 - σ (q k) x.1 ≤ (q (k + 1) : ℝ) - q k := by
      have h8 : (q k : ℝ) ≤ q (k + 1) := by exact_mod_cast hmono k
      show max t0 (min (q (k + 1) : ℝ) T) - max t0 (min (q k : ℝ) T) ≤ _
      have h9 : min (q (k + 1) : ℝ) T ≤ min (q k : ℝ) T + ((q (k + 1) : ℝ) - q k) := by
        rw [← min_add_add_right]
        exact le_min ((min_le_left _ _).trans (by linarith))
          ((min_le_right _ _).trans (by linarith))
      have h10 : max t0 (min (q (k + 1) : ℝ) T) ≤
          max t0 (min (q k : ℝ) T) + ((q (k + 1) : ℝ) - q k) :=
        max_le (by linarith [le_max_left t0 (min (q k : ℝ) T)])
          (h9.trans (by linarith [le_max_right t0 (min (q k : ℝ) T)]))
      linarith
    linarith
  have h0 : σ (q 0) x.1 = t0 := by
    have h4 := hq2 0
    push_cast at h4
    exact max_eq_left ((min_le_left _ _).trans (by linarith))
  have chain : ∀ k, liftRay (x.1.noLift t0) (N x) =
      (liftRay (x.1.noLift (σ (q k) x.1)) (Nq (q k) x)).absolute t0 := by
    intro k
    induction k with
    | zero =>
      have h4 := h1 (q 0) (near t0 (σ (q 0) x.1) le_rfl hτT (hσT _) (by rw [h0]; linarith)
        (hσge _))
      exact h4
    | succ k ih =>
      have hle : σ (q k) x.1 ≤ σ (q (k + 1)) x.1 :=
        max_le_max le_rfl (min_le_min (by exact_mod_cast hmono k) le_rfl)
      have h4 := h2 (q k) (q (k + 1)) (hmono k)
        (near _ _ (hσge _) (hσT _) (hσT _) (hstep k) hle)
      rw [ih, h4, absolute_absolute _ (hσge _)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - t0 + h) / h)
  have hqn : σ (q n) x.1 = T := by
    have h4 := hq1 n
    rw [div_lt_iff₀ hh] at hn
    have h5 : T ≤ (q n : ℝ) := by linarith
    show max t0 (min (q n : ℝ) T) = T
    rw [min_eq_right h5, max_eq_right hτT]
  have hlast := h3 (q n) (near (σ (q n) x.1) T (hσge _) (hσT _) le_rfl
    (by rw [hqn, sub_self]; exact hδ) (hσT _))
  rw [chain n, hlast, absolute_absolute _ (hσge _)]

end IGBlueprint.PrintedIV.Same
