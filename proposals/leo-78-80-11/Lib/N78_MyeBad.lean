import IGBlueprint.Lib.N78_MyeWrd
import IGBlueprint.Lib.N78_MyeDat
import IGBlueprint.Lib.N78_MxpBHtr
import IGBlueprint.Lib.N78_MxcEnd
import IGBlueprint.Lib.N78_MxsEnd
import IGBlueprint.Lib.N78_Mxe
import IGBlueprint.Lib.N79_1Standard

/-!
# Node 78.1, the means: the points next to which a held mean is not integrable

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 743 to 1236). One change: that the observation of a success
is good comes from `N78_MxpB.obs_good` (the cut is marked) and not from `goodOn_of_trueData`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The two crossings of a success end at different points: the receivers lie on different observed lines. -/
theorem held_ends (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      let x := S.trial δ u D ω
      x.data.logPoint (value x.crossing.1.finish) ≠ x.data.logPoint (value x.crossing.2.finish) := by
  refine Eventually.of_forall fun ω htst => ?_
  have hS : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htst
  have hsucc : (S.trial δ u D ω).success :=
    (trial_success_spec δ u D _ _ (S.U ω) (N78_MxpB.obs_good hS) hS).1
  have hpole := N78_MxpB.trial_pole e δ u D _ _ (S.U ω) hS
  have h0 := N78_MxpB.exit_eq_aux hS.1 (N78_MxpB.obs_good hS) false
  have h1 := N78_MxpB.exit_eq_aux hS.1 (N78_MxpB.obs_good hS) true
  have hne := N78_MxpB.aux_finish_ne hS.1
  rw [← h0, ← h1] at hne
  obtain ⟨-, hmk, -, -, -, -, hcr, hl1, hl2, -, -⟩ := hsucc
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : S.trial δ u D ω = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ (S.U ω) := by
    change trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos hS]
  obtain ⟨-, ⟨-, -, hex, -⟩, -⟩ := (hS.2 : DeepCut u D (obs e δ x γ) x k)
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, -⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hfull : (S.trial δ u D ω).full = x := by rw [hT]; rfl
  have hdata : (S.trial δ u D ω).data = I := by rw [hT]; rfl
  have e1 := congrArg Curve.finish hl1.1
  have e2 := congrArg Curve.finish hl2.1
  rw [IGBlueprint.Lib.N1_1J.part_finish] at e1 e2
  have m1 := N78_MxpB.finish_map_logPoint _ hmk (S.trial δ u D ω).crossing.1 hpole.1 (hcr.1.1 false).2.2.2.1
  have m2 := N78_MxpB.finish_map_logPoint _ hmk (S.trial δ u D ω).crossing.2 hpole.2 (hcr.1.1 true).2.2.2.1
  change (S.trial δ u D ω).data.logPoint (value (S.trial δ u D ω).crossing.1.finish) ≠
    (S.trial δ u D ω).data.logPoint (value (S.trial δ u D ω).crossing.2.finish)
  rw [← m1, ← m2]
  change (((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish ≠
    ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish)
  change ((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish =
    (S.trial δ u D ω).full.1.run ((S.trial δ u D ω).full.1.firstTime
      (frontier (S.trial δ u D ω).data.outer.region)) at e1
  change ((S.trial δ u D ω).crossing.2.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish =
    (S.trial δ u D ω).full.2.run ((S.trial δ u D ω).full.2.firstTime
      (frontier (S.trial δ u D ω).data.outer.region)) at e2
  rw [e1, e2, hfull, hdata, hIo]
  exact hne

set_option synthInstance.maxSize 1000 in
/-- The cuts form a standard Borel space (as in `N80_4MapAnalytic`, which cannot be imported here). -/
theorem cut_standardQ : StandardBorelSpace AnnularCut := by
  have ho : StandardBorelSpace OuterObservation :=
    IGBlueprint.Lib.N79_1Std.standard_of_observed
      (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
      (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  exact IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem held_standard : StandardBorelSpace Held := by
  have hc := cut_standardQ
  have ho : StandardBorelSpace OuterObservation :=
    IGBlueprint.Lib.N79_1Std.standard_of_observed
      (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
      (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  exact inferInstanceAs (StandardBorelSpace (OuterObservation × AnnularCut × Curve))


/-- The part of the plane next to the point `w` of the closed strip. -/
def nearImage (I : AnnularCut) (w : ℂ) (ε : ℝ) : Set ℂ :=
  (fun z => value (I.logPoint z)) '' (I.openStrip ∩ Metric.ball w ε)

/-- The points of the closed strip next to which `H` is not integrable. -/
def badStrip (I : AnnularCut) (H : ℂ → ℝ) : Set ℂ :=
  {w | w.re ∈ Icc 0 I.modulus ∧ I.logPoint w ≠ pole ∧ ∀ ε > 0, ¬ IntegrableOn H (nearImage I w ε)}

theorem logPoint_deck (J : AnnularCut) (n : ℤ) (w : ℂ) : J.logPoint (deck n w) = J.logPoint w := by
  have : Complex.exp (deck n w - (J.modulus : ℂ)) = Complex.exp (w - (J.modulus : ℂ)) := by
    rw [show deck n w - (J.modulus : ℂ) = (w - J.modulus) + (n : ℂ) * (2 * π * Complex.I) by
      rw [deck, fullTurn]; push_cast; ring]
    exact Complex.exp_periodic.int_mul n _
  unfold AnnularCut.logPoint
  rw [this]

theorem logPoint_mem_region (J : AnnularCut) (hJ : J.marked) {w : ℂ} (hw : w ∈ J.openStrip) :
    J.logPoint w ∈ J.region := by
  obtain ⟨⟨-, -, hbij, -, -⟩, -⟩ := hJ.2.2.2.2.1
  refine hbij.mapsTo ⟨_, ?_, rfl⟩
  change Real.exp (-J.modulus) < ‖Complex.exp (w - (J.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (J.modulus : ℂ))‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  exact ⟨Real.exp_lt_exp.2 (by linarith [hw.1]), Real.exp_lt_one_iff.2 (by linarith [hw.2])⟩

theorem pole_notMem_outer (J : AnnularCut) (hJ : J.marked) : pole ∉ J.outer.region := by
  intro h
  obtain ⟨γ, hγ, h1, -⟩ := exists_outer_point J.outer hJ.1
  have h1' : pole ∈ γ.trace := h1 ▸ finish_mem_trace γ
  have : pole ∈ (J.outer.paths.1.trace ∪ J.outer.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
  rcases hγ with rfl | rfl
  · exact this (Or.inl h1')
  · exact this (Or.inr h1')

theorem mem_closure_openStrip (J : AnnularCut) (h0 : 0 < J.modulus) {w : ℂ} (hw : w.re ∈ Icc 0 J.modulus) :
    w ∈ closure J.openStrip := by
  have e : closure J.openStrip = Complex.re ⁻¹' Icc 0 J.modulus := by
    rw [← closure_Ioo h0.ne, Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re]
    rfl
  rw [e]
  exact hw

/-- The chart goes to infinity only on the outer edge: the base is mapped into the hull. -/
theorem logPoint_ne_pole_of (J : AnnularCut) (hJ : J.marked) (hst : J.stub.trace ⊆ J.fill) {w : ℂ}
    (hw : w.re ∈ Ico 0 J.modulus) : J.logPoint w ≠ pole := by
  have hmod : 0 < J.modulus := hJ.2.2.2.1
  rcases hw.1.lt_or_eq with h | h
  · exact fun e => pole_notMem_outer J hJ (e ▸ (logPoint_mem_region J hJ ⟨h, hw.2⟩).1)
  set L : Set ℂ := range fun y : ℝ => (y : ℂ) * Complex.I with hL
  have hLs : L ⊆ closure J.openStrip := by
    rintro _ ⟨y, rfl⟩
    exact mem_closure_openStrip J hmod (by simp [hmod.le])
  have hC : IsPreconnected (J.logPoint '' L) :=
    (isPreconnected_range (by fun_prop)).image _ ((continuousOn_logPoint J hJ).mono hLs)
  have hsub : J.logPoint '' L ⊆ J.fill ∪ J.outer.regionᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases ho : J.logPoint z ∈ J.outer.region
    · refine Or.inl (by_contra fun hf => ?_)
      have h1 := mem_openStrip_of_logPoint J hJ (hLs hz) ⟨ho, hf⟩
      obtain ⟨y, rfl⟩ := hz
      exact absurd h1.1 (by simp)
    · exact Or.inr ho
  have hfill : J.logPoint '' L ⊆ J.fill := by
    intro c hc
    by_contra hcf
    have hco : c ∈ J.outer.regionᶜ := (hsub hc).resolve_left hcf
    have h1 : J.stub.finish ∈ J.logPoint '' L :=
      ⟨(J.driver : ℂ) * Complex.I, ⟨J.driver, rfl⟩, hJ.2.2.2.2.2.1⟩
    have h2 : J.stub.finish ∈ J.fill := hst ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hopen : IsOpen J.outer.region := by
      have : LocallyConnectedSpace Sph := inferInstance
      have hc : IsClosed (J.outer.paths.1.trace ∪ J.outer.paths.2.trace) :=
        ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).union
          (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _))).isClosed
      exact hc.isOpen_compl.connectedComponentIn
    obtain ⟨d, -, hd1, hd2⟩ := isPreconnected_closed_iff.1 hC _ _ hJ.2.2.1.isClosed hopen.isClosed_compl hsub
      ⟨_, h1, h2⟩ ⟨c, hc, hco⟩
    exact hd2 (hJ.2.1 hd1)
  have hwL : w ∈ L := ⟨w.im, Complex.ext (by simp [← h]) (by simp)⟩
  exact fun e => pole_notMem_outer J hJ (hJ.2.1 (e ▸ hfill ⟨w, hwL, rfl⟩))

theorem nearImage_mono (J : AnnularCut) (w : ℂ) {ε ε' : ℝ} (h : ε ≤ ε') : nearImage J w ε ⊆ nearImage J w ε' :=
  image_mono (inter_subset_inter_right _ (Metric.ball_subset_ball h))

theorem nearImage_deck (J : AnnularCut) (n : ℤ) (w : ℂ) (ε : ℝ) : nearImage J (deck n w) ε = nearImage J w ε := by
  have key : ∀ (n : ℤ) (w : ℂ), nearImage J (deck n w) ε ⊆ nearImage J w ε := by
    rintro n w _ ⟨z, ⟨hz, hzb⟩, rfl⟩
    refine ⟨deck (-n) z, ⟨?_, ?_⟩, by simp only [logPoint_deck]⟩
    · simpa [AnnularCut.openStrip, deck] using hz
    · have e : deck (-n) z - w = z - deck n w := by rw [deck, deck]; push_cast; ring
      rw [Metric.mem_ball, dist_eq_norm] at hzb ⊢
      rwa [e]
  refine (key n w).antisymm ?_
  have e : deck (-n) (deck n w) = w := by rw [deck, deck]; push_cast; ring
  have h := key (-n) (deck n w)
  rwa [e] at h

/-- Next to a point where the chart is finite the images are bounded. -/
theorem near_bounded (J : AnnularCut) (hJ : J.marked) {w : ℂ} (hw : w.re ∈ Icc 0 J.modulus)
    (hpw : J.logPoint w ≠ pole) : ∃ ε > 0, ∃ z₀ : ℂ, nearImage J w ε ⊆ Metric.closedBall z₀ 1 := by
  obtain ⟨z₀, hz₀⟩ := OnePoint.ne_infty_iff_exists.1 hpw
  have ho : pt '' Metric.ball z₀ 1 ∈ 𝓝 (J.logPoint w) :=
    hz₀ ▸ (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨z₀, Metric.mem_ball_self one_pos, rfl⟩
  have hc := (continuousOn_logPoint J hJ w (mem_closure_openStrip J hJ.2.2.2.1 hw)) ho
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hc
  refine ⟨ε, hε, z₀, ?_⟩
  rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := hsub ⟨hzb, subset_closure hz⟩
  have : value (J.logPoint z) = y := by rw [← e]; rfl
  change value (J.logPoint z) ∈ Metric.closedBall z₀ 1
  rw [this]
  exact Metric.ball_subset_closedBall hy

/-- Deterministic part: if one held mean of a success is not locally integrable, then the lowest bad point is the same
for both, it is off the outer edge, it has lifts on both crossings, it is no lift of a start, and the bad points
stay away from the outer edge. -/
theorem bad_point (hp : p.good) (T : OuterTrial) (hT : T.success)
    (hpole : ∀ i : Bool, pole ∉ (pr T.crossing i).trace)
    (hdiff : ∀ j : Bool, LocallyIntegrable fun x => heldValue p T.data (pr T.crossing j) (!j) x -
      heldValue p T.data (pr T.crossing (!j)) j x)
    (hends : T.data.logPoint (value T.crossing.1.finish) ≠ T.data.logPoint (value T.crossing.2.finish)) (j : Bool)
    (h : ¬ LocallyIntegrable (heldValue p T.data (pr T.crossing j) (!j))) :
    lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j))) =
        lowest (badStrip T.data (heldValue p T.data (pr T.crossing (!j)) j)) ∧
      (lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j)))).re ∈ Ico 0 T.data.modulus ∧
      (∀ i : Bool, ∃ k : ℤ,
        pt (deck k (lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j))))) ∈
          (pr T.crossing i).trace) ∧
      (∀ (n : ℤ) (i : Bool),
        pt (deck n (lowest (badStrip T.data (heldValue p T.data (pr T.crossing j) (!j))))) ≠ T.data.start i) ∧
      ∃ η > 0, ∀ z ∈ badStrip T.data (heldValue p T.data (pr T.crossing j) (!j)), z.re ≤ T.data.modulus - η := by
  obtain ⟨-, hmk, hsep, -, -, -, hcr, -⟩ := hT
  set I := T.data with hI
  set H : Bool → ℂ → ℝ := fun i => heldValue p I (pr T.crossing i) (!i) with hH
  have hH2 : ∀ i : Bool, H (!i) = heldValue p I (pr T.crossing (!i)) i := fun i => by simp [hH]
  have hord := hcr.1
  have hHP : ∀ i : Bool, HeldPath I (pr T.crossing i) (!i) := fun i => by
    cases i
    exacts [⟨T.crossing.2, hord⟩, ⟨T.crossing.1, hord⟩]
  have hmeas := fun i => held_measurable p hp I hmk _ _ (hHP i)
  have hmod : 0 < I.modulus := hmk.2.2.2.1
  have hst : I.stub.trace ⊆ I.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
  have hFT : (0 : ℝ) < fullTurn := by
    have := Real.pi_pos
    unfold fullTurn; positivity
  have hdeck : ∀ (n : ℤ) (K : ℂ → ℝ) (w : ℂ), w ∈ badStrip I K → deck n w ∈ badStrip I K := by
    rintro n K w ⟨hw, hpw, hbad⟩
    refine ⟨by simpa [deck] using hw, by rwa [logPoint_deck], fun ε hε => ?_⟩
    rw [nearImage_deck]
    exact hbad ε hε
  have hper : ∀ z : ℂ, ∃ n : ℤ, (deck n z).im ∈ Ico 0 fullTurn := fun z => by
    refine ⟨-⌊z.im / fullTurn⌋, ?_⟩
    have h1 := (le_div_iff₀ hFT).1 (Int.floor_le (z.im / fullTurn))
    have h2 := (div_lt_iff₀ hFT).1 (Int.lt_floor_add_one (z.im / fullTurn))
    have e : (deck (-⌊z.im / fullTurn⌋) z).im = z.im - ⌊z.im / fullTurn⌋ * fullTurn := by
      simp [deck]; ring
    rw [e]
    constructor <;> nlinarith
  have hsame : ∀ i : Bool, badStrip I (H i) ⊆ badStrip I (H (!i)) := by
    rintro i w ⟨hw, hpw, hbad⟩
    refine ⟨hw, hpw, fun ε hε hint => ?_⟩
    obtain ⟨ε₀, hε₀, z₀, hsub⟩ := near_bounded I hmk hw hpw
    have h1 : IntegrableOn (H (!i)) (nearImage I w (min ε ε₀)) :=
      IntegrableOn.mono_set hint (nearImage_mono I w (min_le_left _ _))
    have h2 : IntegrableOn (fun x => H i x - H (!i) x) (nearImage I w (min ε ε₀)) := by
      have h3 : LocallyIntegrable fun x => H i x - H (!i) x := by
        rw [hH2]
        exact hdiff i
      exact (h3.integrableOn_isCompact (isCompact_closedBall z₀ 1)).mono_set
        ((nearImage_mono I w (min_le_right _ _)).trans hsub)
    have e : H i = H (!i) + fun x => H i x - H (!i) x := by
      funext x
      simp
    refine hbad (min ε ε₀) (lt_min hε hε₀) ?_
    rw [e]
    exact h1.add h2
  have heq : badStrip I (H j) = badStrip I (H (!j)) := by
    refine (hsame j).antisymm ?_
    have h := hsame (!j)
    rwa [Bool.not_not] at h
  have hlift : ∀ i : Bool, ∀ w ∈ badStrip I (H i), ∃ n : ℤ, pt (deck n w) ∈ (pr T.crossing i).trace := by
    rintro i w ⟨hw, hpw, hbad⟩
    by_contra hoff
    push Not at hoff
    obtain ⟨C, hC⟩ := held_bounded p hp I hmk _ _ (hHP i) w hw hoff
    obtain ⟨ε₀, hε₀, z₀, hsub⟩ := near_bounded I hmk hw hpw
    obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhdsWithin_iff.1 hC
    refine hbad (min ε₀ ε₁) (lt_min hε₀ hε₁) ?_
    have hfin : volume (nearImage I w (min ε₀ ε₁)) ≠ ∞ :=
      ((measure_mono ((nearImage_mono I w (min_le_left _ _)).trans hsub)).trans_lt
        measure_closedBall_lt_top).ne
    refine Measure.integrableOn_of_bounded hfin (hmeas i).1.aestronglyMeasurable (M := C) ?_
    have hm : MeasurableSet {x | ¬ ‖H i x‖ ≤ C} :=
      (measurableSet_le (hmeas i).1.norm measurable_const).compl
    rw [ae_iff, Measure.restrict_apply hm]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨hx, z, ⟨hz, hzb⟩, e⟩ := hx
    exact hx (e ▸ hb ⟨Metric.ball_subset_ball (min_le_right _ _) hzb, hz⟩)
  have hne : (badStrip I (H j)).Nonempty := by
    by_contra hne
    refine h fun x => ?_
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    set Q : Set ℂ := Icc 0 I.modulus ×ℂ Icc 0 fullTurn with hQ
    set C : Set ℂ := Q ∩ I.logPoint ⁻¹' (pt '' Metric.closedBall x 1) with hC
    have hQc : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
    have hQs : Q ⊆ closure I.openStrip := fun w hw => mem_closure_openStrip I hmod hw.1
    have hCc : IsCompact C :=
      hQc.of_isClosed_subset (((continuousOn_logPoint I hmk).mono hQs).preimage_isClosed_of_isClosed
        hQc.isClosed ((isCompact_closedBall x 1).image OnePoint.continuous_coe).isClosed) inter_subset_left
    have hloc : ∀ w ∈ C, ∃ ε > 0, IntegrableOn (H j) (nearImage I w ε) := by
      intro w hw
      by_contra hn
      push Not at hn
      obtain ⟨y, -, e⟩ := hw.2
      exact hne ⟨w, hw.1.1, e ▸ OnePoint.coe_ne_infty y, hn⟩
    choose ε hε hi using hloc
    obtain ⟨t, ht⟩ := hCc.elim_nhds_subcover' (fun w hw => Metric.ball w (ε w hw))
      (fun w hw => Metric.ball_mem_nhds w (hε w hw))
    obtain ⟨c, hc⟩ := (hmeas j).2
    have hcover : Metric.closedBall x 1 ⊆ (Metric.closedBall x 1 ∩ {y | H j y = c}) ∪
        ⋃ w ∈ t, nearImage I w (ε w w.2) := by
      intro y hy
      by_cases e : H j y = c
      · exact Or.inl ⟨hy, e⟩
      right
      have him : y ∈ (fun z => value (I.logPoint z)) '' I.openStrip := by_contra fun hn => e (hc y hn)
      obtain ⟨z, hz, rfl⟩ := him
      obtain ⟨n, hn⟩ := hper z
      have hz' : deck n z ∈ I.openStrip := by simpa [AnnularCut.openStrip, deck] using hz
      have hlp : I.logPoint z = pt (value (I.logPoint z)) := by
        have h1 : I.logPoint z ≠ pole := fun e => pole_notMem_outer I hmk (e ▸ (logPoint_mem_region I hmk hz).1)
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h1
        rw [← hv]
        rfl
      have hzC : deck n z ∈ C := by
        refine ⟨⟨Ioo_subset_Icc_self hz', Ico_subset_Icc_self hn⟩, ?_⟩
        show I.logPoint (deck n z) ∈ pt '' Metric.closedBall x 1
        rw [logPoint_deck, hlp]
        exact mem_image_of_mem _ hy
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzC)
      exact mem_iUnion₂.2 ⟨w, hw, deck n z, ⟨hz', hzw⟩, by simp only [logPoint_deck]⟩
    refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hcover
    · have hm : MeasurableSet (Metric.closedBall x 1 ∩ {y | H j y = c}) :=
        measurableSet_closedBall.inter ((hmeas j).1 (measurableSet_singleton c))
      have hfin : volume (Metric.closedBall x 1 ∩ {y | H j y = c}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
      exact (integrableOn_const (C := c) hfin).congr_fun (fun y hy => hy.2.symm) hm
    · exact (integrableOn_finset_iUnion).2 fun w _ => hi w w.2
  have heta : ∃ η > 0, ∀ z ∈ badStrip I (H j), z.re ≤ I.modulus - η := by
    by_contra hn
    push Not at hn
    choose z hz hzr using fun k : ℕ => hn (1 / ((k : ℝ) + 1)) (by positivity)
    have hF : ∀ i : Bool, IsCompact (pt ⁻¹' (pr T.crossing i).trace) := fun i => by
      have e : pt '' (pt ⁻¹' (pr T.crossing i).trace) = (pr T.crossing i).trace :=
        image_preimage_eq_of_subset fun y hy =>
          OnePoint.ne_infty_iff_exists.1 fun e => hpole i (by rw [show (pole : Sph) = y from e.symm]; exact hy)
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_iff.2 ?_
      show IsCompact (pt '' (pt ⁻¹' (pr T.crossing i).trace))
      rw [e]
      exact isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)
    choose n0 hn0 using fun k => hlift j (z k) (hz k)
    choose n1 hn1 using fun k => hlift (!j) (z k) (heq ▸ hz k)
    obtain ⟨a, ha, φ, hφ, hlim⟩ := (hF j).tendsto_subseq (x := fun k => deck (n0 k) (z k)) hn0
    obtain ⟨b, hb, ψ, hψ, hlim'⟩ := (hF (!j)).tendsto_subseq (x := fun k => deck (n1 (φ k)) (z (φ k)))
      (fun k => hn1 (φ k))
    have hre : Tendsto (fun k => (z k).re) atTop (𝓝 I.modulus) := by
      have h1 : Tendsto (fun k : ℕ => I.modulus - 1 / ((k : ℝ) + 1)) atTop (𝓝 (I.modulus - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => (hzr k).le)
        fun k => (hz k).1.2
    have har : a.re = I.modulus := by
      refine tendsto_nhds_unique ((Complex.continuous_re.tendsto a).comp hlim) ?_
      refine (hre.comp hφ.tendsto_atTop).congr fun k => ?_
      simp [deck]
    have hbr : b.re = I.modulus := by
      refine tendsto_nhds_unique ((Complex.continuous_re.tendsto b).comp hlim') ?_
      refine (hre.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).congr fun k => ?_
      simp [deck]
    have hfinish : ∀ (i : Bool) (c : ℂ), pt c ∈ (pr T.crossing i).trace → c.re = I.modulus →
        value (pr T.crossing i).finish = c := by
      intro i c hc hcr'
      obtain ⟨s, hs, e⟩ := hc
      have h1 : (pr T.crossing i).firstTime I.oneEdge = 1 := (hord.1 i).2.2.2.2.1
      have h2 : (pr T.crossing i).firstTime I.oneEdge ≤ s := by
        refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hs, ?_⟩)
        · rintro v (rfl | hv)
          exacts [zero_le_one, hv.1.1]
        · rw [e]
          exact ⟨c, hcr', rfl⟩
      have h3 : s = 1 := le_antisymm hs.2 (h1 ▸ h2)
      change value ((pr T.crossing i).run 1) = c
      rw [← h3, e]
      rfl
    have hlp : I.logPoint a = I.logPoint b := by
      have hcont : ∀ (c : ℂ), c.re = I.modulus → ∀ f : ℕ → ℂ, Tendsto f atTop (𝓝 c) →
          (∀ k, (f k).re ∈ Icc 0 I.modulus) → Tendsto (fun k => I.logPoint (f k)) atTop (𝓝 (I.logPoint c)) := by
        intro c hc f hf hfr
        refine (continuousOn_logPoint I hmk c (mem_closure_openStrip I hmod (by rw [hc]; exact ⟨hmod.le, le_rfl⟩))).tendsto.comp ?_
        exact tendsto_nhdsWithin_iff.2 ⟨hf, Eventually.of_forall fun k => mem_closure_openStrip I hmod (hfr k)⟩
      have h1 := hcont a har _ (hlim.comp hψ.tendsto_atTop) fun k => by
        simpa [deck] using (hz (φ (ψ k))).1
      have h2 := hcont b hbr _ hlim' fun k => by
        simpa [deck] using (hz (φ (ψ k))).1
      refine tendsto_nhds_unique (h1.congr fun k => ?_) h2
      simp only [Function.comp_apply, logPoint_deck]
    rw [← hfinish j a ha har, ← hfinish (!j) b hb hbr] at hlp
    cases j
    exacts [hends hlp, hends hlp.symm]
  obtain ⟨η, hη, hηr⟩ := heta
  have hex : ∃ w, w ∈ badStrip I (H j) ∧ w.im ∈ Ico 0 fullTurn ∧
      ∀ w' ∈ badStrip I (H j), w'.im ∈ Ico 0 fullTurn → w.im < w'.im ∨ (w.im = w'.im ∧ w.re ≤ w'.re) := by
    set K : Set ℂ := {w | w ∈ badStrip I (H j) ∧ w.im ∈ Icc 0 fullTurn} with hK
    obtain ⟨z, hz⟩ := hne
    obtain ⟨n, hn⟩ := hper z
    have hzK : deck n z ∈ K := ⟨hdeck n _ z hz, Ico_subset_Icc_self hn⟩
    have hKQ : K ⊆ Icc 0 (I.modulus - η) ×ℂ Icc 0 fullTurn := fun w hw => ⟨⟨hw.1.1.1, hηr w hw.1⟩, hw.2⟩
    have hKcl : IsClosed K := by
      refine isClosed_of_closure_subset fun w hw => ?_
      have hwQ := closure_minimal hKQ (isClosed_Icc.reProdIm isClosed_Icc) hw
      have hwre : w.re ∈ Icc 0 I.modulus := ⟨hwQ.1.1, by linarith [hwQ.1.2]⟩
      refine ⟨⟨hwre, logPoint_ne_pole_of I hmk hst ⟨hwre.1, by linarith [hwQ.1.2]⟩, fun ε hε hint => ?_⟩, hwQ.2⟩
      obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (half_pos hε)
      refine hw'.1.2.2 (ε / 2) (half_pos hε) (IntegrableOn.mono_set hint (image_mono ?_))
      refine inter_subset_inter_right _ (Metric.ball_subset_ball' ?_)
      rw [dist_comm]
      linarith
    have hKc : IsCompact K :=
      (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset hKcl hKQ
    obtain ⟨m, hm, hmin⟩ := hKc.exists_isMinOn ⟨_, hzK⟩ Complex.continuous_im.continuousOn
    have hK2 : IsCompact (K ∩ {w | w.im = m.im}) :=
      hKc.inter_right (isClosed_eq Complex.continuous_im continuous_const)
    obtain ⟨m', hm', hmin'⟩ := hK2.exists_isMinOn ⟨m, hm, rfl⟩ Complex.continuous_re.continuousOn
    have hlt : m.im < fullTurn := (isMinOn_iff.1 hmin _ hzK).trans_lt hn.2
    refine ⟨m', hm'.1.1, ⟨hm'.1.2.1, by rw [hm'.2]; exact hlt⟩, fun w' hw' hi => ?_⟩
    have hw'K : w' ∈ K := ⟨hw', Ico_subset_Icc_self hi⟩
    have h1 : m.im ≤ w'.im := isMinOn_iff.1 hmin _ hw'K
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl (hm'.2 ▸ h1)
    · exact Or.inr ⟨hm'.2.trans h1, isMinOn_iff.1 hmin' _ ⟨hw'K, h1.symm⟩⟩
  have hspec : lowest (badStrip I (H j)) ∈ badStrip I (H j) := (Classical.epsilon_spec hex).1
  set w := lowest (badStrip I (H j)) with hw
  have hboth : ∀ i : Bool, ∃ k : ℤ, pt (deck k w) ∈ (pr T.crossing i).trace := fun i => by
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact hlift _ w hspec
    · exact hlift _ w (heq ▸ hspec)
  have hre : w.re ∈ Ico 0 I.modulus := ⟨hspec.1.1, by linarith [hηr w hspec]⟩
  refine ⟨?_, hre, hboth, fun n i e => ?_, η, hη, hηr⟩
  · change w = lowest (badStrip I (heldValue p I (pr T.crossing (!j)) j))
    rw [← hH2, ← heq]
  obtain ⟨k, hk⟩ := hboth (!i)
  obtain ⟨s, hs, es⟩ := hk
  have hstart : ∀ b : Bool, I.start b = pt (((if b then I.force else I.driver : ℝ) : ℂ) * Complex.I) := fun b => by
    cases b <;> rfl
  have hde : deck n w = (((if i then I.force else I.driver : ℝ) : ℂ) * Complex.I) :=
    OnePoint.coe_injective (e.trans (hstart i))
  have hwre : w.re = 0 := by
    have h1 := congrArg Complex.re hde
    simpa [deck] using h1
  rcases hs.1.lt_or_eq with h0 | h0
  swap
  · have h1 : (pr T.crossing (!i)).start = I.start (!i) := (hord.1 (!i)).2.1
    have h2 : pt (deck k w) = I.start (!i) := by
      rw [← es, ← h0]
      exact h1
    have h3 : deck k w = (((if (!i) then I.force else I.driver : ℝ) : ℂ) * Complex.I) :=
      OnePoint.coe_injective (h2.trans (hstart _))
    have h4 := congrArg Complex.im h3
    have h5 := congrArg Complex.im hde
    have h6 : (deck k w).im - (deck n w).im = fullTurn * ((k - n : ℤ) : ℝ) := by
      simp [deck]; ring
    have h7 : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
    have h8 : fullTurn * ((k - n : ℤ) : ℝ) = I.force - I.driver ∨
        fullTurn * ((k - n : ℤ) : ℝ) = -(I.force - I.driver) := by
      rw [← h6, h4, h5]
      cases i
      · left; simp
      · right; simp
    rcases h8 with h8 | h8
    · have a1 : (0 : ℝ) < ((k - n : ℤ) : ℝ) := by nlinarith [h7.1]
      have a2 : ((k - n : ℤ) : ℝ) < 1 := by nlinarith [h7.2]
      have b1 : 0 < k - n := by exact_mod_cast a1
      have b2 : k - n < 1 := by exact_mod_cast a2
      omega
    · have a1 : ((k - n : ℤ) : ℝ) < 0 := by nlinarith [h7.1]
      have a2 : (-1 : ℝ) < ((k - n : ℤ) : ℝ) := by nlinarith [h7.2]
      have b1 : k - n < 0 := by exact_mod_cast a1
      have b2 : -1 < k - n := by exact_mod_cast a2
      omega
  rcases hs.2.lt_or_eq with h1 | h1
  · have h2 := (hord.1 (!i)).2.2.2.2.2 (k - n) i
    refine h2 ?_
    have h3 : deck (k - n) (value (I.start i)) = deck k w := by
      have h4 : value (I.start i) = deck n w := by
        rw [hde, hstart]
        rfl
      rw [h4, deck, deck, deck]
      push_cast; ring
    rw [h3]
    exact ⟨s, ⟨h0, h1⟩, es⟩
  · have h2 : (pr T.crossing (!i)).finish ∈ I.oneEdge := (hord.1 (!i)).2.2.1
    have h3 : pt (deck k w) ∈ I.oneEdge := by
      rw [← es, h1]
      exact h2
    obtain ⟨c, hc, e3⟩ := h3
    have h4 : c = deck k w := OnePoint.coe_injective e3
    rw [h4] at hc
    have h5 : w.re = I.modulus := by simpa [deck] using hc
    linarith

end IGBlueprint.Lib.N78_Mye
