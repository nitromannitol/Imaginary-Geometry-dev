import IGBlueprint.Lib.N78_KmvBal
import IGBlueprint.Lib.N78_KmvAsm
import IGBlueprint.Lib.N36_3NullAnalytic

/-!
# Node 78.1: `FlowOffStep` from the measurability of `flowMean` and the convergence of the means

`ConvStep` is the one open input about the path: for words which are `ready` but not `legal` (the path may end) the means converge
at the closing time of every point off the path (`MeanConv`). For legal words this is `meanConv`. `flowOff_of` proves
`FlowOffStep` from `FlowMeasStmt` and `ConvStep`: off the path `flowMean` is equal to the Borel mean of `off_mean_stopped`, since
both have the same integral against countably many small bumps (`cond_ball`, `kernel_of_cond`, `zero_of_bumps`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- **Input.** The means of a word which is ready but not legal converge at the closing time of every point off the path. -/
def ConvStep : Prop := ∀ (q : ℝ) (_ : 0 < q) (_ : q < 4) (w : Word) (_ : w.ready) (_ : ¬ w.legal)
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ)
    (h : Ω → HField) (_ : SignedCoupling q w P F X B h) (_ : Measurable X)
    (_ : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated),
  ∀ᵐ ω ∂P, Lib.N18_1Fin.MeanConv q w (X ω)

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmn LQGMetric LQGMetric.HarmLoc
open IGBlueprint.Lib.N4_5K (offTr)

theorem bmp_apply {n : ℕ} {x : ℂ} (h : closedBall x (1 / ((n : ℝ) + 1)) ⊆ points hWin) (z : ℂ) :
    bmp n x z = unitBump _ (rad_pos n) x z := by
  unfold bmp
  rw [dite_eq_left h]
  rfl

theorem bmp_supp (n : ℕ) (x : ℂ) : tsupport (bmp n x) ⊆ closedBall x (1 / ((n : ℝ) + 1)) := by
  by_cases h : closedBall x (1 / ((n : ℝ) + 1)) ⊆ points hWin
  · rw [show (bmp n x : ℂ → ℝ) = unitBump _ (rad_pos n) x from funext (bmp_apply h)]
    exact tsupport_unitBump _ (rad_pos n) x
  · unfold bmp
    rw [dite_eq_right h]
    have : ((0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]
    exact empty_subset _

/-- A continuous function with a positive value has a positive integral against a small bump at a point of a dense sequence. -/
theorem pos_bump {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ points hWin) {f : ℂ → ℝ} (hf : ContinuousOn f O) {x : ℂ} (hx : x ∈ O)
    (h0 : 0 < f x) : ∃ n i : ℕ, closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ O ∧
      0 < ∫ z, f z * bmp n (TopologicalSpace.denseSeq ℂ i) z := by
  have h1 : ∀ᶠ y in 𝓝 x, f x / 2 < f y ∧ y ∈ O :=
    ((hf.continuousAt (hO.mem_nhds hx)).eventually (lt_mem_nhds (half_lt_self h0))).and (hO.mem_nhds hx)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x (half_pos hδ)
  set y := TopologicalSpace.denseSeq ℂ i with hy
  have hsub : closedBall y (1 / ((n : ℝ) + 1)) ⊆ ball x δ := fun z hz => by
    have h2 : dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
    rw [mem_closedBall] at hz
    rw [mem_ball]
    rw [dist_comm] at hi
    linarith
  have hBO : closedBall y (1 / ((n : ℝ) + 1)) ⊆ O := fun z hz => (hb z (hsub hz)).2
  refine ⟨n, i, hBO, ?_⟩
  have hap := bmp_apply (hBO.trans hOH)
  have hi1 : Integrable fun z => f z * bmp n y z :=
    N4_5ZM.integrable_mul_of_cont _ (hf.mono ((bmp_supp n y).trans hBO))
  have hi2 : Integrable fun z => f x / 2 * bmp n y z :=
    ((bmp n y).continuous.integrable_of_hasCompactSupport (bmp n y).hasCompactSupport).const_mul _
  have h3 : ∫ z, f x / 2 * bmp n y z = f x / 2 := by
    rw [integral_const_mul, integral_congr_ae (Eventually.of_forall hap), integral_unitBump, mul_one]
  refine lt_of_lt_of_le (by rw [h3]; exact half_pos h0) (integral_mono hi2 hi1 fun z => ?_)
  by_cases hz : z ∈ tsupport (bmp n y)
  · refine mul_le_mul_of_nonneg_right (hb z (hsub (bmp_supp n y hz))).1.le ?_
    rw [hap, unitBump_apply]
    exact mul_nonneg (inv_nonneg.2 (GM.integral_radProf_pos (rad_pos n)).le) (GM.radProf_nonneg _ _)
  · have h9 : bmp n y z = 0 := image_eq_zero_of_notMem_tsupport hz
    show f x / 2 * bmp n y z ≤ f z * bmp n y z
    rw [h9, mul_zero, mul_zero]

/-- Two continuous functions with the same integrals against the small bumps are equal. -/
theorem eq_of_bumps {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ points hWin) {f g : ℂ → ℝ} (hf : ContinuousOn f O)
    (hg : ContinuousOn g O) (h : ∀ n i : ℕ, closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ O →
      ∫ z, f z * bmp n (TopologicalSpace.denseSeq ℂ i) z = ∫ z, g z * bmp n (TopologicalSpace.denseSeq ℂ i) z) :
    EqOn f g O := by
  have key : ∀ {f g : ℂ → ℝ}, ContinuousOn f O → ContinuousOn g O →
      (∀ n i : ℕ, closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ O →
        ∫ z, f z * bmp n (TopologicalSpace.denseSeq ℂ i) z = ∫ z, g z * bmp n (TopologicalSpace.denseSeq ℂ i) z) →
      ∀ x ∈ O, f x ≤ g x := fun {f g} hf hg h x hx => by
    by_contra hn
    obtain ⟨n, i, hB, hp⟩ := pos_bump hO hOH (hf.sub hg) hx (sub_pos.2 (not_le.1 hn))
    have hs := (bmp_supp n (TopologicalSpace.denseSeq ℂ i)).trans hB
    refine absurd hp (not_lt.2 (le_of_eq ?_))
    have e : ∫ z, (f - g) z * bmp n (TopologicalSpace.denseSeq ℂ i) z =
        (∫ z, f z * bmp n (TopologicalSpace.denseSeq ℂ i) z) - ∫ z, g z * bmp n (TopologicalSpace.denseSeq ℂ i) z := by
      rw [← integral_sub (N4_5ZM.integrable_mul_of_cont _ (hf.mono hs)) (N4_5ZM.integrable_mul_of_cont _ (hg.mono hs))]
      exact integral_congr_ae (Eventually.of_forall fun z => sub_mul _ _ _)
    exact e.trans (sub_eq_zero.2 (h n i hB))
  exact fun x hx => le_antisymm (key hf hg h x hx) (key hg hf (fun n i hB => (h n i hB).symm) x hx)

/-- A projection of a Borel set along the plane is null measurable. -/
theorem proj_null {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {A : Set (Y × ℂ)}
    (hA : MeasurableSet A) : NullMeasurableSet {y | ∃ z, (y, z) ∈ A} μ := by
  let := upgradeStandardBorel Y
  have h := N36_3.nullMeasurableSet_of_analytic μ (hA.analyticSet_image measurable_fst)
  refine (congrArg (NullMeasurableSet · μ) (Set.ext fun y => ?_)).mpr h
  exact ⟨fun ⟨z, h⟩ => ⟨(y, z), h, rfl⟩, fun ⟨q, h, e⟩ => ⟨q.2, e ▸ h⟩⟩

/-- The pairs of a curve and a point off it form a Borel set. -/
theorem measurable_off : MeasurableSet {p : Curve × ℂ | p.2 ∈ (offTr p.1 : Set ℂ)} := by
  have e : {p : Curve × ℂ | p.2 ∈ (offTr p.1 : Set ℂ)} = ⋃ n : ℕ, ⋃ i : ℕ,
      {c : Curve | closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ (offTr c : Set ℂ)} ×ˢ
        ball (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) := by
    ext ⟨c, z⟩
    simp only [mem_iUnion, mem_prod]
    constructor
    · intro hz
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (offTr c).isOpen z hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (rad_pos n)
      refine ⟨n, i, fun y hy => hb ?_, hi⟩
      have h2 := dist_triangle y (TopologicalSpace.denseSeq ℂ i) z
      rw [mem_closedBall] at hy
      rw [mem_ball]
      rw [dist_comm] at hi
      linarith
    · rintro ⟨n, i, h1, h2⟩
      exact h1 (ball_subset_closedBall h2)
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
    (N4_5ZV.measurableSet_compact_subset_offTr (isCompact_closedBall _ _)).prod measurableSet_ball

theorem fst_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Curve} {h : Ω → HField} {μ : Measure (Curve × HField)}
    (hZ : Measurable Z) (hh : Measurable h) (hP : P.map (fun ω => (Z ω, h ω)) = μ) : μ.map Prod.fst = P.map Z := by
  rw [← hP, Measure.map_map measurable_fst (hZ.prodMk hh)]
  rfl

theorem kernel_core {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Curve}
    {h : Ω → HField} {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ] (hZ : Measurable Z) (hh : Measurable h)
    (hP : P.map (fun ω => (Z ω, h ω)) = μ) (φ : HTest)
    (hi : Integrable (fun ω => h ω φ) P) {D : Set Curve} (hD : MeasurableSet D) {g : Curve → ℝ} (hg : Measurable g)
    (h2 : P[(Z ⁻¹' D).indicator (fun ω => h ω φ) | MeasurableSpace.comap Z inferInstance] =ᵐ[P] (Z ⁻¹' D).indicator (g ∘ Z)) :
    ∀ᵐ c ∂μ.map Prod.fst, c ∈ D → testMean μ φ c = g c := by
  rw [fst_law hZ hh hP]
  refine (ae_map_iff hZ.aemeasurable (hD.himp (measurableSet_eq_fun (measurable_testMean φ) hg))).2 ?_
  filter_upwards [condExp_eq hZ hh hP φ hi, h2,
    condExp_indicator (m := MeasurableSpace.comap Z inferInstance) hi ⟨D, hD, rfl⟩] with ω a b c hω
  have hω' : ω ∈ Z ⁻¹' D := hω
  rw [c, indicator_of_mem hω', a, indicator_of_mem hω'] at b
  exact b

/-- A conditional mean given a larger σ-algebra which is a function of the path is the mean of the conditional law. -/
theorem kernel_of_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Curve}
    {h : Ω → HField} {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ] (hZ : Measurable Z) (hh : Measurable h)
    (hP : P.map (fun ω => (Z ω, h ω)) = μ) (φ : HTest)
    (hi : Integrable (fun ω => h ω φ) P) (G : MeasurableSpace Ω) (hG : G ≤ mΩ) (hZG : Measurable[G] Z) {D : Set Curve} (hD : MeasurableSet D) {g : Curve → ℝ} (hg : Measurable g)
    (hY : ∀ᵐ ω ∂P, Z ω ∈ D → P[fun ω => h ω φ | G] ω = g (Z ω)) :
    ∀ᵐ c ∂μ.map Prod.fst, c ∈ D → testMean μ φ c = g c := by
  have hle : MeasurableSpace.comap Z inferInstance ≤ G := hZG.comap_le
  set f : Ω → ℝ := fun ω => h ω φ with hf
  have h1 : P[(Z ⁻¹' D).indicator f | G] =ᵐ[P] (Z ⁻¹' D).indicator (g ∘ Z) := by
    filter_upwards [condExp_indicator (m := G) hi (hZG hD), hY] with ω a b
    rw [a]
    by_cases hω : ω ∈ Z ⁻¹' D
    · rw [indicator_of_mem hω, indicator_of_mem hω, b hω]; rfl
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have hsm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] ((Z ⁻¹' D).indicator (g ∘ Z)) :=
    ((hg.comp (comap_measurable Z)).stronglyMeasurable).indicator ⟨D, hD, rfl⟩
  have h2 : P[(Z ⁻¹' D).indicator f | MeasurableSpace.comap Z inferInstance] =ᵐ[P] (Z ⁻¹' D).indicator (g ∘ Z) := by
    refine (condExp_condExp_of_le hle hG).symm.trans ((condExp_congr_ae h1).trans ?_)
    rw [condExp_of_stronglyMeasurable (hle.trans hG) hsm (integrable_condExp.congr h1)]
  exact @kernel_core Ω mΩ P _ Z h μ _ hZ hh hP φ hi D hD g hg h2

end IGBlueprint.Lib.N78_Kmv

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5K (offTr)

/-- **`FlowOffStep` from the measurability of `flowMean` and the convergence of the means.** -/
theorem flowOff_of (hMeas : FlowMeasStmt) (hConv : ConvStep) : FlowOffStep := by
  intro q hq hq4 w hw S hS _
  unfold stoppedLaw at *
  obtain ⟨M, hM⟩ := off_mean_stopped q hq hq4 w hw.1 hw S hS
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) :=
    Classical.epsilon_spec (n2_3.1 q hq w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  have hfa := ae_facts ⟨hq, hq4.le⟩ hw hC hXm hfg
  have hF : ∀ᵐ ω ∂e.law, N7_3Fin.Facts w (X ω) := hfa.mono fun _ h => h.1
  have hrun : ∀ᵐ ω ∂e.law, IsRunOf w (X ω).path (X ω) := by
    filter_upwards [hF, hC.2.1.1.2.2.2.2] with ω a b using run_of a b
  have hMC : ∀ᵐ ω ∂e.law, N18_1Fin.MeanConv q w (X ω) := by
    by_cases hl : w.legal
    · exact hfa.mono fun ω h => meanConv h.1 (h.2 hl) hl
    · exact hConv q hq hq4 w hw hl e.law F X B h hC hXm hfg
  obtain ⟨R, τ, hR, hτ, hRm, hτm, hle, hRl, hRt, hfree, hvis, Z, hZm, hZe⟩ := stops_with hq hw hC hXm hfg r hS
  have hle' : ∀ n, (hτ n).measurableSpace ≤ e.sigma := fun n => (hτ n).measurableSpace_le
  have hZ : Measurable Z := hZm.mono (iSup_le hle') le_rfl
  have hthr : Measurable fun x : Curve × HField => (x.1.through S, x.2) := measurable_stop hS
  have hpair : e.law.map (fun ω => (Z ω, h ω)) = (paired q w).map fun x => (x.1.through S, x.2) := by
    have h1 := N37_3.aemeasurable_pathPair hq hw.1
    have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
    rw [← hlaw] at h1
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable (hlaw ▸ h1), ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (hthr.comp_aemeasurable h1) hXh.aemeasurable]
    exact Measure.map_congr (hZe.mono fun ω hω => Prod.ext hω rfl)
  set μ := (paired q w).map fun x => (x.1.through S, x.2) with hμ
  have hμP : IsProbabilityMeasure μ := by
    rw [← hpair]
    exact (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hhm).aemeasurable).2 inferInstance
  have hsnd : μ.map Prod.snd = gffLaw hWin (w.mean q) := by
    rw [Measure.map_map measurable_snd hthr]
    exact N37_3.paired_snd hq hw.1
  have hm : Harmonic (points hWin) (w.mean q) := (N2_2Integrand.mean_ext w q).1
  have hflow : Measurable fun p : Curve × ℂ => flowMean q w p.1 p.2 :=
    (hMeas q hq hq4).comp (measurable_const.prodMk measurable_id)
  -- the tests against the small bumps
  have htest : ∀ n i : ℕ, ∀ᵐ c ∂μ.map Prod.fst,
      Metric.closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ (offTr c : Set ℂ) →
      ∫ z, flowMean q w c z * bmp n (TopologicalSpace.denseSeq ℂ i) z =
        ∫ z, M c z * bmp n (TopologicalSpace.denseSeq ℂ i) z := fun n i => by
    set y := TopologicalSpace.denseSeq ℂ i
    set K := Metric.closedBall y (1 / ((n : ℝ) + 1)) with hK
    by_cases hKH : K ⊆ points hWin
    swap
    · exact Eventually.of_forall fun c hc => absurd (hc.trans (N4_5K.offTr_sub c)) hKH
    have hKc : IsCompact K := isCompact_closedBall _ _
    have hD : MeasurableSet {c : Curve | K ⊆ (offTr c : Set ℂ)} := N4_5ZV.measurableSet_compact_subset_offTr hKc
    have hgm : Measurable fun c => ∫ z, flowMean q w c z * bmp n y z :=
      (StronglyMeasurable.integral_prod_right' (f := fun p : Curve × ℂ => flowMean q w p.1 p.2 * bmp n y p.2)
        (hflow.mul ((bmp n y).continuous.measurable.comp measurable_snd)).stronglyMeasurable).measurable
    have hi : Integrable (fun ω => h ω (bmp n y)) e.law := by
      have h1 := integrable_test hm hsnd (bmp n y)
      rw [← hpair] at h1
      exact h1.comp_measurable (hZ.prodMk hhm)
    have hY : ∀ᵐ ω ∂e.law, Z ω ∈ {c : Curve | K ⊆ (offTr c : Set ℂ)} →
        (e.law[fun ω => h ω (bmp n y) | ⨆ n, (hτ n).measurableSpace]) ω = ∫ z, flowMean q w (Z ω) z * bmp n y z := by
      filter_upwards [hZe, cond_ball hq hw hC hF hrun hMC r hS hR hτ (fun n => hRm n.le_succ) (fun n => hτm n.le_succ) hle hRl hRt
        hfree hvis (bmp n y) hKc (convex_closedBall _ _).isPreconnected hKH
        (Metric.mem_closedBall_self (rad_pos n).le) (bmp_supp n y)] with ω a b hω
      rw [a] at hω ⊢
      exact b hω
    filter_upwards [kernel_of_cond hZ hhm hpair (bmp n y) hi _ (iSup_le hle') hZm hD hgm hY, hM.2.2 (bmp n y)] with c a b hc
    exact (a hc).symm.trans (b ((bmp_supp n y).trans hc))
  -- equality off the path, first on the space of the coupling
  have hlaw' : μ.map Prod.fst = e.law.map Z := fst_law hZ hhm hpair
  have hω : ∀ᵐ ω ∂e.law, EqOn (flowMean q w (Z ω)) (M (Z ω)) (offTr (Z ω)) := by
    have h1 := ae_of_ae_map hZ.aemeasurable (hlaw' ▸ (ae_all_iff.2 fun n => ae_all_iff.2 (htest n)))
    have h2 := ae_of_ae_map hZ.aemeasurable (hlaw' ▸ hM.2.1)
    filter_upwards [h1, h2, hF, hrun, hMC, hRl 0, hZe] with ω a b hF hr hMC hl hZω
    refine eq_of_bumps (offTr (Z ω)).isOpen (N4_5K.offTr_sub _) ?_ (fun z hz => (b z hz).1.continuousAt.continuousWithinAt) a
    rw [hZω]
    rcases visit_cases' hF hS with ⟨T, hT, -, -, he⟩ | ⟨-, he⟩
    · rw [he]
      exact cont_stop hF hr hMC hT
    · rw [he]
      exact cont_free hF hr (bot_le.trans_lt hl) hMC
  have heq : ∀ᵐ c ∂μ.map Prod.fst, EqOn (flowMean q w c) (M c) (offTr c) := by
    have hA : MeasurableSet ({p : Curve × ℂ | p.2 ∈ (offTr p.1 : Set ℂ)} ∩ {p | flowMean q w p.1 p.2 = M p.1 p.2}ᶜ) :=
      measurable_off.inter (measurableSet_eq_fun hflow hM.1).compl
    have hn := proj_null (e.law.map Z) hA
    rw [hlaw', ae_iff]
    refine le_antisymm ((measure_mono fun c hc => ?_).trans (le_of_eq ((Measure.map_apply₀ hZ.aemeasurable hn).trans ?_))) bot_le
    · by_contra h
      exact hc fun z hz => by_contra fun h' => h ⟨z, hz, h'⟩
    · refine measure_mono_null ?_ (ae_iff.1 hω)
      rintro ω ⟨z, hz, h'⟩ h
      exact h' (h hz)
  refine ⟨?_, fun φ => ?_⟩
  · filter_upwards [heq, hM.2.1] with c a b
    exact fun z hz => (InnerProductSpace.harmonicAt_congr_nhds ((a.eventuallyEq_of_mem ((offTr c).isOpen.mem_nhds hz)))).2 (b z hz)
  · filter_upwards [heq, hM.2.2 φ] with c a b hc
    rw [b hc]
    exact pair_congr hc fun z hz => (a hz).symm

end IGBlueprint.E3
