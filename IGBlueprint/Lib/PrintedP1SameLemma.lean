import IGBlueprint.Lib.PrintedP1SameStep
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N25_5BankRead

/-!
# Two close stops carry the same number of turns
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedIV.Same

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N22_1
open scoped Classical N25Bank

theorem integrable_thin {g : ℂ → ℝ} (hg : ContinuousOn g (halfDisk 1)) (n : ℕ) :
    Integrable (fun z => g z * thin n z) := by
  have hsub : tsupport (thin n : ℂ → ℝ) ⊆ halfDisk 1 := by
    have := (thin n).tsupport_subset
    rwa [show ((hCap 1 : Window) : Set ℂ) = halfDisk 1 from
      (IGBlueprint.Lib.N26_2.isOpen_halfDisk 1).interior_eq] at this
  have hc : IsCompact (tsupport (thin n : ℂ → ℝ)) := (thin n).hasCompactSupport.isCompact
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport (thin n : ℂ → ℝ))
    (ContinuousOn.integrableOn_compact hc
      ((hg.mono hsub).mul (thin n).continuous.continuousOn)) fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem integral_thin_congr {g g' : ℂ → ℝ} (h : EqOn g g' (halfDisk 1)) (n : ℕ) :
    (∫ z, g z * thin n z) = ∫ z, g' z * thin n z := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ halfDisk 1
  · simp only [h hz]
  · have : (thin n : ℂ → ℝ) z = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hs => hz ?_
      have h1 := (thin n).tsupport_subset hs
      rwa [show ((hCap 1 : Window) : Set ℂ) = halfDisk 1 from
        (IGBlueprint.Lib.N26_2.isOpen_halfDisk 1).interior_eq] at h1
    simp only [this, mul_zero]

theorem cis_turns (u : ℝ) (i : ℤ) : cis (u + (i : ℝ) * fullTurn) = cis u := by
  rw [show (i : ℝ) * fullTurn = 2 * Real.pi * i by unfold fullTurn; ring,
    IGBlueprint.Lib.N21_2.cis_add, IGBlueprint.Lib.N21_2.cis_int, mul_one]

theorem past_stopped (a : PlaneRay) (n : ℤ) {s q : ℝ} (h : q ≤ s) :
    (liftRay (a.noLift s) n).past q = a.past q := by
  funext v
  have hu : min v q ≤ s := (min_le_right _ _).trans h
  have hu' : min q v ≤ s := (min_le_left _ _).trans h
  have h1 := index_spec a s
  have hU : ∀ u ≤ s, cis ((liftRay (a.noLift s) n).U u) = cis (a.U u) := by
    intro u hu
    have : (liftRay (a.noLift s) n).U u = a.U u + ((n - a.index s : ℤ) : ℝ) * fullTurn := by
      show fracTurn (a.U s) + (a.U (min u s) - a.U s) + (n : ℝ) * fullTurn = _
      rw [min_eq_left hu]
      push_cast
      linarith
    rw [this, cis_turns]
  have hX : ∀ u ≤ s, (liftRay (a.noLift s) n).X u = a.X u := fun u hu => by
    show a.X (min s u) = a.X u
    rw [min_eq_right hu]
  have hη : ∀ u ≤ s, (liftRay (a.noLift s) n).η u = a.η u := fun u hu => by
    show a.η (min s u) = a.η u
    rw [min_eq_right hu]
  unfold PlaneRay.past
  first
    | exact Prod.ext (hU _ hu) (Prod.ext (hX _ hu) (hη _ hu))
    | exact Prod.ext (hU _ hu') (Prod.ext (hX _ hu') (hη _ hu'))

theorem absolute_stopped (a : PlaneRay) (n : ℤ) {s s' : ℝ} (h : s ≤ s') :
    (liftRay (a.noLift s') n).absolute s =
      liftRay (a.noLift s) ((a.noLift s').index s + n) := by
  have h1 : (a.noLift s').absolute s =
      liftRay (a.noLift s) ((a.noLift s').index s) := by
    have h2 := noLift_eq_lift (a.noLift s') s
    rw [noLift_noLift_le a h] at h2
    have h3 : ∀ (b : PlaneRay) (k : ℤ), b = liftRay (liftRay b (-k)) k := by
      intro b k
      cases b
      unfold liftRay
      congr 1
      funext u
      push_cast
      ring
    rw [h2]
    exact h3 _ _
  rw [liftRay_absolute, h1]
  unfold liftRay
  congr 1
  funext u
  push_cast
  ring

/-- Before the exit the trace stays in the domain. -/
theorem trace_subset_domain {U V : Window} (hV : exitWindow V U) {a : PlaneRay}
    (hs : a.stoppedAt V) (hg : a.geometricTo (a.exitTime V)) :
    a.trace (a.exitTime V) ⊆ points U := by
  set T := a.exitTime V with hT
  have hlt : ∀ s < T, a.η s ∈ points V := hs.2.1
  have hcl : ∀ s ≤ T, a.η s ∈ closure (points V) := by
    intro s h
    rcases lt_or_eq_of_le h with h | h
    · exact subset_closure (hlt s h)
    · subst h
      have hc : Tendsto a.η (𝓝[<] T) (𝓝 (a.η T)) :=
        ((hg.2.2.1 T self_mem_Iic).mono Iio_subset_Iic_self)
      exact mem_closure_of_tendsto hc
        (eventually_mem_nhdsWithin.mono fun u hu => hlt u hu)
  refine insert_subset (hV.2.2.2 (subset_closure hV.1)) ?_
  rintro _ ⟨s, h, rfl⟩
  exact hV.2.2.2 (hcl s h)

theorem mapsTo_of_dense {f : ℂ → ℂ} {W D : Set ℂ} (hW : IsOpen W) (hf : ContinuousOn f W)
    (hD : IsClosed D) (h : ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ W →
      f (TopologicalSpace.denseSeq ℂ n) ∈ D) : MapsTo f W D := by
  intro w hw
  by_contra hn
  obtain ⟨n, hn'⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open
    (hf.isOpen_inter_preimage hW hD.isOpen_compl) ⟨w, hw, hn⟩
  exact hn'.2 (h n hn'.1)

theorem continuousOn_chart_cay {e : PlaneRay} {s : ℝ}
    (hr : reciprocalDisk (e.trace s) s (e.inv s)) {i : ℚ × ℚ} (hq0 : (0 : ℝ) < i.2)
    (hq1 : (i.2 : ℝ) < 1) :
    ContinuousOn (fun w => chart (e.inv s) (cay i w)) (halfDisk 1) := by
  refine (isConformalBijection_chart hr).1.continuousOn.comp (fun w hw => ?_)
    fun w hw => cay_mem_punc hq0 hq1 hw
  exact (differentiableAt_cay hq0 hq1
    (mem_ball_zero_iff.1 hw.2).le).continuousAt.continuousWithinAt

theorem r_pos {p : Seed} (hp : p.good) : 0 < p.r :=
  mul_pos (by linarith [hp.2]) (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1))

/-- **Two close stops carry the same number of turns.** -/
theorem step {p : Seed} (hp : p.good) {U : Window} {m : ℂ → ℝ} (hU : properData U m)
    {V : Window} (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : PrintedExitPrescription p m V J) {σ σ' : PlaneRay → ℝ}
    (hσ : RecordStop (J.map Prod.fst) PlaneRay.past σ)
    (hle : ∀ᵐ x ∂J, σ x.1 ≤ σ' x.1) (hex : ∀ᵐ x ∂J, σ' x.1 ≤ x.1.exitTime V)
    {N N' : ExitPair U → ℤ} (hN : LiftAt p m J σ N) (hN' : LiftAt p m J σ' N') :
    ∀ᵐ x ∂J, (∃ r : ℝ, 0 ≤ r ∧ (∃ z ∈ x.1.trace (σ x.1), r < ‖z - x.1.η (σ x.1)‖) ∧
        ∀ u ∈ Icc (σ x.1) (σ' x.1), ‖x.1.η u - x.1.η (σ x.1)‖ ≤ r) →
      liftRay (x.1.noLift (σ x.1)) (N x) =
        (liftRay (x.1.noLift (σ' x.1)) (N' x)).absolute (σ x.1) := by
  have : IsProbabilityMeasure J := hJ.1.1
  have hsnd : AEMeasurable (Prod.snd : ExitPair U → Fld U) J := hJ.1.2.1.aemeasurable
  set e : ExitPair U → PlaneRay := fun x => liftRay (x.1.noLift (σ x.1)) (N x) with he
  set e' : ExitPair U → PlaneRay := fun x => liftRay (x.1.noLift (σ' x.1)) (N' x) with he'
  obtain ⟨hF, M, hM, hGG⟩ := hN
  obtain ⟨hF', M', hM', hGG'⟩ := hN'
  set F : ExitPair U → ℝ × PlaneRay := fun x => (σ x.1, e x) with hFdef
  set F' : ExitPair U → ℝ × PlaneRay := fun x => (σ' x.1, e' x) with hF'def
  change AEMeasurable F J at hF
  change AEMeasurable F' J at hF'
  set Fk := hF.mk F with hFk
  set Fk' := hF'.mk F' with hFk'
  have hFkm : Measurable[readSigma J F] Fk :=
    IGBlueprint.Lib.N34_2.measurable_readSigma_version J hF.measurable_mk hF.ae_eq_mk
  have hFk'm : Measurable[readSigma J F'] Fk' :=
    IGBlueprint.Lib.N34_2.measurable_readSigma_version J hF'.measurable_mk hF'.ae_eq_mk
  have hG : readSigma J F ≤ Prod.instMeasurableSpace := IGBlueprint.Lib.N34_2.readSigma_le J F
  have hG' : readSigma J F' ≤ Prod.instMeasurableSpace := IGBlueprint.Lib.N34_2.readSigma_le J F'
  obtain ⟨Φ, hΦm, -, hΦ⟩ := exists_chart_family
  obtain ⟨S, hSm, hS⟩ := stop_of_later hσ
  have hSJ : ∀ᵐ x ∂J, ∀ (b : PlaneRay) (s' : ℝ), σ x.1 ≤ s' →
      (∀ q : ℚ, (q : ℝ) ≤ s' → b.past q = x.1.past q) → S (s', b) = σ x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hS
  -- the charts
  let f : ℚ × ℚ → ExitPair U → ℂ → ℂ := fun i x w =>
    if w ∈ halfDisk 1 then Φ (Fk x) (cay i w) else 0
  let f' : ℚ × ℚ → ExitPair U → ℂ → ℂ := fun i x w =>
    if w ∈ halfDisk 1 then Φ (S (Fk' x), (Fk' x).2) (cay i w) else 0
  have hfm : ∀ i (w : ℂ), Measurable[readSigma J F] fun x => f i x w := by
    intro i w
    by_cases hw : w ∈ halfDisk 1
    · simp only [f, if_pos hw]
      exact (hΦm (cay i w)).comp hFkm
    · simp only [f, if_neg hw]
      exact measurable_const
  have hy' : Measurable[readSigma J F'] fun x => (S (Fk' x), (Fk' x).2) :=
    (hSm.comp hFk'm).prodMk (measurable_snd.comp hFk'm)
  have hfm' : ∀ i (w : ℂ), Measurable[readSigma J F'] fun x => f' i x w := by
    intro i w
    by_cases hw : w ∈ halfDisk 1
    · simp only [f', if_pos hw]
      exact (hΦm (cay i w)).comp hy'
    · simp only [f', if_neg hw]
      exact measurable_const
  -- the events
  let Index := (ℚ × ℚ) × ℕ × ℕ
  let D : Index → Set ℂ := fun j =>
    closedBall (TopologicalSpace.denseSeq ℂ j.2.1) (1 / ((j.2.2 : ℝ) + 1))
  let E : Index → Set (ExitPair U) := fun j =>
    {x | ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ halfDisk 1 →
      f j.1 x (TopologicalSpace.denseSeq ℂ n) ∈ D j}
  let Off : Index → Set (ExitPair U) := fun j =>
    {x | ∃ k : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 / ((j.2.2 : ℝ) + 1) + 1 / ((k : ℝ) + 1) ≤
      dist (if (Fk' x).2 ∈ goodPaths then
        (Fk' x).2.η (S (Fk' x) + (t : ℝ) * ((Fk' x).1 - S (Fk' x))) else 0)
        (TopologicalSpace.denseSeq ℂ j.2.1)}
  let E' : Index → Set (ExitPair U) := fun j =>
    {x | ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ halfDisk 1 →
      f' j.1 x (TopologicalSpace.denseSeq ℂ n) ∈ D j} ∩ Off j
  have hE : ∀ j, MeasurableSet[readSigma J F] (E j) := by
    intro j
    have : E j = ⋂ n : ℕ, ⋂ (_ : TopologicalSpace.denseSeq ℂ n ∈ halfDisk 1),
        (fun x => f j.1 x (TopologicalSpace.denseSeq ℂ n)) ⁻¹' D j := by
      ext x
      simp only [E, mem_setOf_eq, mem_iInter, mem_preimage]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      hfm _ _ isClosed_closedBall.measurableSet
  have hE' : ∀ j, MeasurableSet[readSigma J F'] (E' j) := by
    intro j
    refine MeasurableSet.inter ?_ ?_
    · have : {x | ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ halfDisk 1 →
          f' j.1 x (TopologicalSpace.denseSeq ℂ n) ∈ D j} =
          ⋂ n : ℕ, ⋂ (_ : TopologicalSpace.denseSeq ℂ n ∈ halfDisk 1),
          (fun x => f' j.1 x (TopologicalSpace.denseSeq ℂ n)) ⁻¹' D j := by
        ext x
        simp only [mem_setOf_eq, mem_iInter, mem_preimage]
      rw [this]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        hfm' _ _ isClosed_closedBall.measurableSet
    · exact @measurableSet_off (ExitPair U) (readSigma J F') (fun x => (Fk' x).2) (measurable_snd.comp hFk'm)
        (fun x => S (Fk' x)) (fun x => (Fk' x).1) (hSm.comp hFk'm) (measurable_fst.comp hFk'm)
        _ _
  -- facts which hold almost surely
  have hbase : ∀ᵐ x ∂J, x.1.stoppedAt V ∧ x.1.geometricTo (x.1.exitTime V) ∧
      x.1.coherentTo (x.1.exitTime V) := by
    filter_upwards [hJ.2.1] with x hx
    exact ⟨hx.1, hx.2.1.1, hx.2.1.2⟩
  have hcharts : ∀ᵐ x ∂J, (∀ j : ℚ × ℚ, 0 < (j.2 : ℝ) → (j.2 : ℝ) < 1 →
        EqOn (f j x) (fun w => chart (x.1.inv (σ x.1)) (cay j w)) (halfDisk 1) ∧
        EqOn (f' j x) (fun w => chart (x.1.inv (σ x.1)) (cay j w)) (halfDisk 1)) ∧
      Fk' x = F' x ∧ S (F' x) = σ x.1 := by
    filter_upwards [hbase, hle, hex, hF.ae_eq_mk, hF'.ae_eq_mk, hSJ] with x hx h1 h2 h3 h4 h5
    have hg := hx.2.1
    have h3' : Fk x = F x := h3.symm
    have h4' : Fk' x = F' x := h4.symm
    have hS' : S (F' x) = σ x.1 := by
      refine h5 (e' x) (σ' x.1) h1 fun q hq => ?_
      exact past_stopped x.1 (N' x) hq
    have hs : σ x.1 ≤ x.1.exitTime V := h1.trans h2
    have hr : reciprocalDisk (x.1.trace (σ x.1)) (σ x.1) (x.1.inv (σ x.1)) :=
      (hg.2.2.2 _ hs).2.1.1
    have hb : ∀ (b : PlaneRay), b ∈ goodPaths → b.trace (σ x.1) = x.1.trace (σ x.1) →
        b.inv (σ x.1) = x.1.inv (σ x.1) → ∀ z ∈ (puncDisc : Set ℂ),
          Φ (σ x.1, b) z = chart (x.1.inv (σ x.1)) z := by
      intro b hbg htr hinv z hz
      have := hΦ (σ x.1, b) hbg (by rw [htr, hinv]; exact hr) z hz
      rwa [hinv] at this
    have hall : ∀ j : ℚ × ℚ, 0 < (j.2 : ℝ) → (j.2 : ℝ) < 1 → ∀ w ∈ halfDisk 1,
        f j x w = chart (x.1.inv (σ x.1)) (cay j w) ∧
        f' j x w = chart (x.1.inv (σ x.1)) (cay j w) := by
      intro j hj0 hj1 w hw
      have hz := cay_mem_punc hj0 hj1 hw
      constructor
      · simp only [f, if_pos hw, h3']
        exact hb (e x) (good_stopped hg hs _) (trace_stopped _ _ _ le_rfl)
          (inv_stopped _ _ _ le_rfl) _ hz
      · simp only [f', if_pos hw, h4', hS']
        exact hb (e' x) (good_stopped hg h2 _) (trace_stopped _ _ _ h1)
          (inv_stopped _ _ _ h1) _ hz
    exact ⟨fun j hj0 hj1 => ⟨fun w hw => (hall j hj0 hj1 w hw).1,
      fun w hw => (hall j hj0 hj1 w hw).2⟩, h4', hS'⟩
  have hhd : IsOpen (halfDisk 1) := IGBlueprint.Lib.N26_2.isOpen_halfDisk 1
  have hcl : ∀ᵐ x ∂J, IsClosed (x.1.trace (σ x.1)) ∧ IsClosed (x.1.trace (σ' x.1)) := by
    filter_upwards [hbase, hle, hex] with x hx h1 h2
    have h3 := good_stopped hx.2.1 (h1.trans h2) 0
    have h4 := good_stopped hx.2.1 h2 0
    constructor
    · rw [← trace_stopped x.1 (σ x.1) 0 le_rfl]
      exact (isCompact_trace_cont h3.1.2 h3.2 _).isClosed
    · rw [← trace_stopped x.1 (σ' x.1) 0 le_rfl]
      exact (isCompact_trace_cont h4.1.2 h4.2 _).isClosed
  -- the charts are bank charts on the events
  have hbank : ∀ᵐ x ∂J, ∀ j : Index, 0 < (j.1.2 : ℝ) → (j.1.2 : ℝ) < 1 → D j ⊆ points U →
      (x ∈ E j → BankChartHyp[points U \ x.1.trace (σ x.1), (1 : ℝ), f j.1 x]) ∧
      (x ∈ E' j → BankChartHyp[points U \ x.1.trace (σ' x.1), (1 : ℝ), f' j.1 x]) := by
    filter_upwards [hbase, hle, hex, hcharts, hcl] with x hx h1 h2 hch hc
    intro j hj0 hj1 hDU
    have hg := hx.2.1
    have hs : σ x.1 ≤ x.1.exitTime V := h1.trans h2
    have htr : (e x).trace (σ x.1) = x.1.trace (σ x.1) := trace_stopped _ _ _ le_rfl
    have hinv : (e x).inv (σ x.1) = x.1.inv (σ x.1) := inv_stopped _ _ _ le_rfl
    have hr : reciprocalDisk ((e x).trace (σ x.1)) (σ x.1) ((e x).inv (σ x.1)) :=
      recip_stopped hg hs (N x)
    have hK : IsClosed ((e x).trace (σ x.1)) := htr ▸ hc.1
    have hcont : ContinuousOn (fun w => chart ((e x).inv (σ x.1)) (cay j.1 w)) (halfDisk 1) :=
      continuousOn_chart_cay hr hj0 hj1
    rw [hinv] at hcont
    have main : ∀ g : ℂ → ℂ, EqOn g (fun w => chart (x.1.inv (σ x.1)) (cay j.1 w)) (halfDisk 1) →
        (∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ halfDisk 1 →
          g (TopologicalSpace.denseSeq ℂ n) ∈ D j) →
        MapsTo g (halfDisk 1) (D j) ∧
          BankChartHyp[points U \ x.1.trace (σ x.1), (1 : ℝ), g] := by
      intro g hg1 hd
      have hm : MapsTo g (halfDisk 1) (D j) :=
        mapsTo_of_dense hhd (hcont.congr hg1) isClosed_closedBall hd
      refine ⟨hm, ?_⟩
      have := bank_chart hr hK hj0 hj1 (f := g) (hinv.symm ▸ hg1) (U := points U)
        (hm.mono_right hDU)
      rwa [htr] at this
    refine ⟨fun hxE => (main _ (hch.1 j.1 hj0 hj1).1 hxE).2, fun hxE => ?_⟩
    obtain ⟨hd, hoff⟩ := hxE
    obtain ⟨hm, hB⟩ := main _ (hch.1 j.1 hj0 hj1).2 hd
    have hgood' : e' x ∈ goodPaths := good_stopped hg h2 (N' x)
    change ∃ k : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 / ((j.2.2 : ℝ) + 1) + 1 / ((k : ℝ) + 1) ≤
      dist (if (Fk' x).2 ∈ goodPaths then
        (Fk' x).2.η (S (Fk' x) + (t : ℝ) * ((Fk' x).1 - S (Fk' x))) else 0)
        (TopologicalSpace.denseSeq ℂ j.2.1) at hoff
    rw [hch.2.1, hch.2.2] at hoff
    change ∃ k : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 / ((j.2.2 : ℝ) + 1) + 1 / ((k : ℝ) + 1) ≤
      dist (if e' x ∈ goodPaths then
        (e' x).η (σ x.1 + (t : ℝ) * (σ' x.1 - σ x.1)) else 0)
        (TopologicalSpace.denseSeq ℂ j.2.1) at hoff
    simp only [if_pos hgood'] at hoff
    have hoff' := (off_iff (η := (e' x).η) hgood'.1.2 h1 _).1 hoff
    have hmono : x.1.trace (σ x.1) ⊆ x.1.trace (σ' x.1) := by
      rw [trace_split x.1 h1]
      exact subset_union_left
    refine ⟨hB.1, hB.2.1, hB.2.2.1, fun w hw => ⟨hDU (hm hw), fun h => ?_⟩,
      fun y hy L hL hLc => hB.2.2.2.2 y hy L (hL.trans (diff_subset_diff_right hmono)) hLc⟩
    rw [trace_split x.1 h1] at h
    rcases h with h | ⟨u, hu, hue⟩
    · exact (hB.2.2.2.1 hw).2 h
    · have h5 : (e' x).η u = x.1.η u := by
        show x.1.η (min (σ' x.1) u) = x.1.η u
        rw [min_eq_right hu.2]
      refine hoff' u hu ?_
      rw [h5, hue]
      exact hm hw
  -- the field minus the recorded means has no trace
  have hres : ∀ᵐ x ∂J, ∀ j : Index, 0 < (j.1.2 : ℝ) → (j.1.2 : ℝ) < 1 → D j ⊆ points U →
      (x ∈ E j → Tendsto (fun n => pullAdd (hCap 1) (f j.1 x) 0 (x.2 - M x) (thin n))
        atTop (𝓝 0)) ∧
      (x ∈ E' j → Tendsto (fun n => pullAdd (hCap 1) (f' j.1 x) 0 (x.2 - M' x) (thin n))
        atTop (𝓝 0)) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases h : 0 < (j.1.2 : ℝ) ∧ (j.1.2 : ℝ) < 1 ∧ D j ⊆ points U
    swap
    · exact ae_of_all _ fun x h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
    have r1 := residual_thin (J := J) hG hsnd hGG (hcl.mono fun x hx => hx.1) (f := f j.1)
      (@measurable_pi_lambda (ExitPair U) ℂ (fun _ => ℂ) (readSigma J F) _ _
        (fun w => hfm j.1 w)) (hE j)
      (hbank.mono fun x hx hxE => (hx j h.1 h.2.1 h.2.2).1 hxE)
    have r2 := residual_thin (J := J) hG' hsnd hGG' (hcl.mono fun x hx => hx.2) (f := f' j.1)
      (@measurable_pi_lambda (ExitPair U) ℂ (fun _ => ℂ) (readSigma J F') _ _
        (fun w => hfm' j.1 w)) (hE' j)
      (hbank.mono fun x hx hxE => (hx j h.1 h.2.1 h.2.2).2 hxE)
    filter_upwards [r1, r2] with x h1 h2 _ _ _
    exact ⟨h1, h2⟩
  filter_upwards [hbase, hle, hex, hcharts, hbank, hres, hM, hM'] with x hx h1 h2 hch hbk hrs
    hm1 hm2
  rintro ⟨r, hr0, hfar, hnear⟩
  obtain ⟨hstop, hg, hco⟩ := hx
  have hs : σ x.1 ≤ x.1.exitTime V := h1.trans h2
  have hgood : e x ∈ goodPaths := good_stopped hg hs (N x)
  have hgood' : e' x ∈ goodPaths := good_stopped hg h2 (N' x)
  have htr : (e x).trace (σ x.1) = x.1.trace (σ x.1) := trace_stopped _ _ _ le_rfl
  have hinv : (e x).inv (σ x.1) = x.1.inv (σ x.1) := inv_stopped _ _ _ le_rfl
  have htr' : (e' x).trace (σ' x.1) = x.1.trace (σ' x.1) := trace_stopped _ _ _ le_rfl
  have hrec : reciprocalDisk ((e x).trace (σ x.1)) (σ x.1) ((e x).inv (σ x.1)) :=
    recip_stopped hg hs (N x)
  have htrmono : ∀ t ≤ x.1.exitTime V, x.1.trace t ⊆ points U := fun t ht =>
    (insert_subset_insert (image_mono (Iic_subset_Iic.2 ht))).trans
      (trace_subset_domain hV hstop hg)
  set z1 := x.1.η (σ x.1) with hz1
  set B : Set ℂ := {0, value ((e' x).inv (σ x.1) (cpt (-((e' x).V (σ x.1))))),
    value ((e' x).inv (σ' x.1) (cpt (-((e' x).V (σ' x.1)))))} with hBdef
  have hBfin : B.Finite := ((finite_singleton _).insert _).insert _
  obtain ⟨i, n, k, hi0, hi1, hDU, hDdisj, hDch, hK', hbd⟩ :=
    exists_far_chart (e x) (σ x.1) hgood.1.2 hgood.2 hrec z1 r hr0 (htr.symm ▸ hfar)
      (points U) U.isOpen (htr.symm ▸ htrmono _ hs) B hBfin
  rw [hinv] at hDch hK' hbd
  rw [htr] at hK' hbd
  let j : Index := (i, n, k)
  obtain ⟨hf1, hf2⟩ := hch.1 i hi0 hi1
  have hxE : x ∈ E j := fun q hq => by
    show f i x _ ∈ closedBall _ _
    rw [hf1 hq]
    exact hDch _ hq
  have hmapsf : MapsTo (f i x) (halfDisk 1) (D j) := fun w hw => by
    show f i x w ∈ closedBall _ _
    rw [hf1 hw]
    exact hDch _ hw
  have hmapsf' : MapsTo (f' i x) (halfDisk 1) (D j) := fun w hw => by
    show f' i x w ∈ closedBall _ _
    rw [hf2 hw]
    exact hDch _ hw
  have hetau : ∀ u ≤ σ' x.1, (e' x).η u = x.1.η u := fun u hu => by
    show x.1.η (min (σ' x.1) u) = x.1.η u
    rw [min_eq_right hu]
  have hxE' : x ∈ E' j := by
    refine ⟨fun q hq => hmapsf' hq, ?_⟩
    change ∃ k' : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 / ((k : ℝ) + 1) + 1 / ((k' : ℝ) + 1) ≤
      dist (if (Fk' x).2 ∈ goodPaths then
        (Fk' x).2.η (S (Fk' x) + (t : ℝ) * ((Fk' x).1 - S (Fk' x))) else 0)
        (TopologicalSpace.denseSeq ℂ n)
    rw [hch.2.1, hch.2.2]
    change ∃ k' : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 / ((k : ℝ) + 1) + 1 / ((k' : ℝ) + 1) ≤
      dist (if e' x ∈ goodPaths then
        (e' x).η (σ x.1 + (t : ℝ) * (σ' x.1 - σ x.1)) else 0)
        (TopologicalSpace.denseSeq ℂ n)
    simp only [if_pos hgood']
    refine (off_iff (η := (e' x).η) hgood'.1.2 h1 _).2 fun u hu h => ?_
    rw [hetau u hu.2] at h
    exact hDdisj.le_bot ⟨h, mem_closedBall.2 (by rw [dist_eq_norm]; exact hnear u hu)⟩
  have hA1 := (hbk j hi0 hi1 hDU).1 hxE
  have hA2 := (hbk j hi0 hi1 hDU).2 hxE'
  have R1 := (hrs j hi0 hi1 hDU).1 hxE
  have R2 := (hrs j hi0 hi1 hDU).2 hxE'
  change Tendsto (fun n => pullAdd (hCap 1) (f i x) 0 (x.2 - M x) (thin n)) atTop (𝓝 0) at R1
  change Tendsto (fun n => pullAdd (hCap 1) (f' i x) 0 (x.2 - M' x) (thin n)) atTop (𝓝 0) at R2
  change BankChartHyp[points U \ x.1.trace (σ x.1), (1 : ℝ), f i x] at hA1
  change BankChartHyp[points U \ x.1.trace (σ' x.1), (1 : ℝ), f' i x] at hA2
  have hDc : IsCompact (D j) := isCompact_closedBall _ _
  obtain ⟨g, hgc, -, hgp, hgl⟩ := grounded_thin (e := e x) (τ := σ x.1) (M := M x) hU hm1
    (isCompact_trace_cont hgood.1.2 hgood.2 _) (htr.symm ▸ htrmono _ hs) (f := f i x)
    (by rw [htr]; exact hA1) hDc hDU hmapsf
  obtain ⟨g', hgc', -, hgp', hgl'⟩ := grounded_thin (e := e' x) (τ := σ' x.1) (M := M' x) hU hm2
    (isCompact_trace_cont hgood'.1.2 hgood'.2 _) (htr'.symm ▸ htrmono _ h2) (f := f' i x)
    (by rw [htr']; exact hA2) hDc hDU hmapsf'
  -- the pairing with the thin tests
  have hpts : points (hCap 1) = halfDisk 1 := hhd.interior_eq
  have hswap : ∀ T : Fld U, pullAdd (hCap 1) (f' i x) 0 T = pullAdd (hCap 1) (f i x) 0 T := by
    intro T
    refine IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun w hw => ?_) (fun _ _ => rfl) T
    rw [hpts] at hw
    rw [hf2 hw, hf1 hw]
  have hint : Tendsto (fun n => ∫ z, (g' (f' i x z) - g (f i x z)) * thin n z) atTop (𝓝 0) := by
    have h3 := R1.sub R2
    rw [sub_zero] at h3
    refine h3.congr fun q => ?_
    let A : Window := ⟨points U \ x.1.trace (σ x.1),
      U.isOpen.sdiff (htr ▸ (isCompact_trace_cont hgood.1.2 hgood.2 _).isClosed)⟩
    have hAU : A ≤ U := fun z hz => hz.1
    obtain ⟨t, hrep⟩ : ∃ t, ∀ T : Fld U,
        pullAdd (hCap 1) (f i x) 0 T (thin q) = T t :=
      ⟨_, fun T => IGBlueprint.Lib.N25_5BankRead.pullAdd_zero_bank (A := A) hA1 hAU T (thin q)⟩
    have h4 : pullAdd (hCap 1) (f i x) 0 (M x) (thin q) = ∫ z, g (f i x z) * thin q z := hgp q
    have h5 : pullAdd (hCap 1) (f i x) 0 (M' x) (thin q) = ∫ z, g' (f' i x z) * thin q z := by
      rw [← hswap]
      exact hgp' q
    have h6 : (∫ z, (g' (f' i x z) - g (f i x z)) * thin q z) =
        (∫ z, g' (f' i x z) * thin q z) - ∫ z, g (f i x z) * thin q z := by
      rw [← integral_sub (integrable_thin (g := fun z => g' (f' i x z)) hgc' q)
        (integrable_thin (g := fun z => g (f i x z)) hgc q)]
      congr 1
      funext z
      ring
    rw [h6, ← h4, ← h5, hswap, hrep, hrep, hrep, hrep,
      sub_apply, sub_apply]
    ring
  -- the boundary values
  set n1 : ℤ := (x.1.noLift (σ' x.1)).index (σ x.1) + N' x with hn1
  set κ : ℝ := ((n1 : ℝ) - (N x : ℝ)) * p.r with hκ
  have hbdB : ∀ y ∈ Ioo (-1 : ℝ) 1, ∃ u ≤ σ x.1,
      (e' x).η u = chart (x.1.inv (σ x.1)) (cay i y) := by
    intro y hy
    obtain ⟨-, hmem, hnB, -⟩ := hbd y hy
    rcases hmem with h | ⟨u, hu, hue⟩
    · exact (hnB (Or.inl h)).elim
    · exact ⟨u, hu, by rw [hetau u (le_trans hu h1), hue]⟩
  let τf : ℝ → ℝ := fun y => if h : y ∈ Ioo (-1 : ℝ) 1 then Classical.choose (hbdB y h)
    else σ x.1
  have hτf : ∀ y ∈ Ioo (-1 : ℝ) 1, τf y ≤ σ x.1 ∧
      (e' x).η (τf y) = chart (x.1.inv (σ x.1)) (cay i y) := by
    intro y hy
    simp only [τf, dif_pos hy]
    exact Classical.choose_spec (hbdB y hy)
  have hlimh : ∀ x0 ∈ Ioo (1 / 2 : ℝ) 1,
      Tendsto (fun w => g' (f' i x w) - g (f i x w)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 κ) := by
    intro x0 hx0
    have hx0' : x0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.1], hx0.2⟩
    have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), w ∈ halfDisk 1 := eventually_mem_nhdsWithin
    have hC : Tendsto (fun w => (e' x).mean p (σ' x.1) (f i x w) -
        (e' x).mean p (σ x.1) (f i x w)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
      rcases eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq]
        simp only [sub_self]
        exact tendsto_const_nhds
      set δ := (1 - x0) / 2 with hδdef
      have hδ : 0 < δ := by rw [hδdef]; linarith [hx0.2]
      have hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1 := fun y hy => by
        have h7 := hy.1
        have h8 := hy.2
        rw [hδdef] at h7 h8
        exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
      have hx0I : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
      have := IGBlueprint.Lib.N27_5.mean_persist_to (e := e' x) hp
        (geometricTo_stopped hg h2 (N' x)) hlt le_rfl (coherentTo_stopped hco h2 (N' x))
        (f := f i x) (z0 := 0) hA1.2.1 (fun w hw => ?_) (x0 := x0) (δ := δ) hδ
        (fun w hw => ?_) hI (τ := τf) (fun y hy => (hτf y (hI hy)).1) (fun y hy => ?_)
        (fun u hu h => ?_) (fun h => ?_) (fun h => ?_)
      · simpa only [sub_zero] using this
      · show pt (f i x w - 0) ∈ unboundedComp ((e' x).trace (σ' x.1))
        rw [sub_zero, hf1 hw, htr']
        refine hK' _ ?_ ?_ w hw
        · rw [trace_split x.1 h1]
          exact subset_union_left
        · rw [trace_split x.1 h1]
          refine union_subset_union_right _ ?_
          rintro _ ⟨u, hu, rfl⟩
          exact mem_closedBall.2 (by rw [dist_eq_norm]; exact hnear u hu)
      · refine ⟨hw.2, mem_ball_zero_iff.2 ?_⟩
        have h7 : ‖w - x0‖ < δ := by rw [← dist_eq_norm]; exact hw.1
        have h8 : ‖(x0 : ℂ)‖ = x0 := by
          rw [norm_real, Real.norm_of_nonneg (by linarith [hx0.1])]
        have h9 := norm_le_norm_sub_add w (x0 : ℂ)
        rw [hδdef] at h7
        linarith [hx0.2]
      · rw [(hτf y (hI hy)).2]
        refine (hbd y (hI hy)).1.congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
        show chart (x.1.inv (σ x.1)) (cay i w) = f i x w - 0
        rw [sub_zero, hf1 hw]
      · rw [(hτf x0 hx0').2, hetau u hu.2] at h
        have h7 := (hbd x0 hx0').2.2.2
        rw [h] at h7
        exact absurd (hnear u hu) (not_le.2 h7)
      · have h7 := congrArg value h
        rw [value_pt, (hτf x0 hx0').2] at h7
        exact (hbd x0 hx0').2.2.1 (Or.inr (Or.inl h7.symm))
      · have h7 := congrArg value h
        rw [value_pt, (hτf x0 hx0').2] at h7
        exact (hbd x0 hx0').2.2.1 (Or.inr (Or.inr h7.symm))
    have hD : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), (e' x).mean p (σ x.1) (f i x w) -
        (e x).mean p (σ x.1) (f i x w) = κ := by
      filter_upwards [hev] with w hw
      have hz : f i x w ∈ x.1.exterior (σ x.1) := by
        rw [hf1 hw]
        have hr : reciprocalDisk (x.1.trace (σ x.1)) (σ x.1) (x.1.inv (σ x.1)) :=
          (hg.2.2.2 _ hs).2.1.1
        exact (isConformalBijection_chart hr).2.mapsTo (cay_mem_punc hi0 hi1 hw)
      have hz1' : f i x w ∈ (e x).exterior (σ x.1) := by
        rwa [show (e x).exterior (σ x.1) = x.1.exterior (σ x.1) from
          exterior_stopped _ _ _ le_rfl]
      have hz2 : f i x w ∈ (e' x).exterior (σ x.1) := by
        rwa [show (e' x).exterior (σ x.1) = x.1.exterior (σ x.1) from
          exterior_stopped _ _ _ h1]
      have h3 : (e' x).extMean p (σ x.1) = (liftRay (x.1.noLift (σ x.1)) n1).extMean p (σ x.1) := by
        rw [← extMean_absolute (e := e' x) (T := σ x.1) le_rfl p]
        congr 1
        rw [show (e' x).absolute (σ x.1) = liftRay (x.1.noLift (σ x.1)) n1 from
          absolute_stopped x.1 (N' x) h1]
      unfold PlaneRay.mean
      rw [if_pos hz2, if_pos hz1', h3]
      show (liftRay (x.1.noLift (σ x.1)) n1).extMean p (σ x.1) (f i x w) -
        (liftRay (x.1.noLift (σ x.1)) (N x)).extMean p (σ x.1) (f i x w) = κ
      rw [liftRay_extMean p hp, liftRay_extMean p hp, hκ]
      ring
    have hA := hgl' x0 hx0'
    have hB' := hgl x0 hx0'
    have hA' : Tendsto (fun w => g' (f' i x w) - (e' x).mean p (σ' x.1) (f i x w))
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
      refine hA.congr' (hev.mono fun w hw => ?_)
      have h3 : f' i x w = f i x w := by rw [hf2 hw, hf1 hw]
      show g' (f' i x w) - (e' x).mean p (σ' x.1) (f' i x w) =
        g' (f' i x w) - (e' x).mean p (σ' x.1) (f i x w)
      rw [h3]
    have hsum := ((hA'.add hC).add (tendsto_const_nhds (x := κ))).sub hB'
    rw [show (0 : ℝ) + 0 + κ - 0 = κ by ring] at hsum
    refine hsum.congr' (hD.mono fun w hw => ?_)
    rw [← hw]
    ring
  have hκ0 : κ = 0 :=
    tendsto_nhds_unique (tendsto_integral_thin (h := fun w => g' (f' i x w) - g (f i x w))
      (hgc'.sub hgc) hlimh) hint
  have hn : n1 = N x := by
    rw [hκ] at hκ0
    have h3 := (mul_eq_zero.1 hκ0).resolve_right (r_pos hp).ne'
    exact_mod_cast sub_eq_zero.1 h3
  show liftRay (x.1.noLift (σ x.1)) (N x) =
    (liftRay (x.1.noLift (σ' x.1)) (N' x)).absolute (σ x.1)
  rw [absolute_stopped x.1 (N' x) h1, ← hn1, hn]

end IGBlueprint.PrintedIV.Same
