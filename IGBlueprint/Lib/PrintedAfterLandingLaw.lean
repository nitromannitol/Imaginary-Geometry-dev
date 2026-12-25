import IGBlueprint.Lib.N30_5FinMk
import IGBlueprint.Lib.N30_5FinAsm
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N28_3Rank
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N27_3K7Side
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_3FinMove
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N30_4FinBan
import IGBlueprint.Lib.N30_4FinBanOwn
import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N27_3K1Pull
import IGBlueprint.Lib.N30_2FinB1Move
import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.Lib.PrintedP8eLimits
import IGBlueprint.Lib.P6bCouple
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N27_1FinMy

/-!
# The field outside one stopped flow line

A flow line of an ordinary seed, run in a domain different from the plane and stopped at a time which is
read from its own past, leaves a field outside it that is Gaussian around a harmonic function. This is
read from the marked kernel of one request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace IGBlueprint.PrintedIV.AfterLaw

open IGBlueprint

theorem seed_facts (k α β : ℝ) (hk : flowing k) (hα : -chi k < α) :
    (Seed.flow k α β).good ∧ (Seed.flow k α β).q < 4 ∧ 0 < (Seed.flow k α β).r ∧
      0 < (Seed.flow k α β).σ := by
  have hr : 0 < (Seed.flow k α β).r := by
    rw [Lib.N28_3.flow_r k α β hk.1]
    exact mul_pos (by unfold fullTurn; positivity) (by linarith)
  refine ⟨⟨hk.1, ?_⟩, hk.2, hr, Lib.N27_3K7.chi_pos hk⟩
  by_contra h
  have : (Seed.flow k α β).r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (by
      unfold lam InteractingSLE.sleLambda; positivity)
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {U : Window} {P : Measure Ω}

/-- One ray is independent of the field, being a single variable. -/
theorem independent_one [IsProbabilityMeasure P] {h : Ω → Fld U} {γ : Ω → Ray}
    (hh : AEMeasurable h P) (hγ : AEMeasurable γ P) (hg : ∀ᵐ x ∂P, ∀ n, γ x n ∈ Lib.N22_1Fin.Good) :
    IndependentOver P h (fun x (_ : Fin 1) => γ x) := by
  have hF : AEMeasurable (fun x => Lib.N28_2Fin.encR (γ x)) P :=
    Lib.N28_2Fin.measurable_encR.comp_aemeasurable hγ
  have hT : Measurable (fun (s : Lib.N28_2Fin.RayStd) (_ : Fin 1) => Lib.N28_2Fin.decR s) :=
    measurable_pi_iff.2 fun _ => Lib.N28_2Fin.measurable_decR
  have h1 := Lib.N29_2.given_comp_output (Lib.N21_2.given_condDistrib (P := P) hh hF) hT
  have h2 := Lib.N25_1Fin.given_congr h1 (G' := fun x (_ : Fin 1) => γ x) (by
    filter_upwards [hg] with x hx
    funext _
    exact Lib.N28_2Fin.decR_encR hx)
  refine ⟨_, h2, ?_⟩
  filter_upwards [h2.2.2.2.1] with y hy
  exact iIndepFun.of_subsingleton

/-- The background, seed and point of the single line. -/
abbrev one (U : Window) (m : ℂ → ℝ) (p : Seed) : Survey 1 :=
  ⟨Background.proper U m, p, fun _ => 0, fun _ => 0⟩

/-- The single line, stopped by one request. -/
def run (U : Window) (m : ℂ → ℝ) (p : Seed) (h : Ω → Fld U) (γ : Ω → Ray) (T : Ω → ℝ) :
    SurveyRun (one U m p) 1 Ω :=
  ⟨h, fun x _ => γ x, fun x _ => ⟨0, .cut (T x), true⟩⟩

theorem measurable_optionElim {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (d : β) {f : α → β}
    (hf : Measurable f) : Measurable (fun o : Option α => o.elim d f) := by
  intro B hB
  have h1 : (fun o : Option α => o.elim d f) ⁻¹' B = some '' (f ⁻¹' B) ∪ {o | o = none ∧ d ∈ B} := by
    ext o; cases o <;> simp
  rw [h1]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩)) ?_
  by_cases hd : d ∈ B
  · have e : {o : Option α | o = none ∧ d ∈ B} = {none} := by ext; simp [hd]
    rw [e]; exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · have e : {o : Option α | o = none ∧ d ∈ B} = ∅ := by ext; simp [hd]
    rw [e]; exact MeasurableSet.empty

theorem measurable_some_sigma {α : Type} [MeasurableSpace α] : Measurable (some : α → Option α) := by
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · have e : some ⁻¹' ({none} : Set (Option α)) = ∅ := by ext; simp
    rw [e]; exact MeasurableSet.empty
  · rwa [Set.preimage_image_eq _ (Option.some_injective α)]

theorem measurable_cut : Measurable RayCut.cut :=
  measurable_comap_iff.2 (measurable_some_sigma.comp measurable_some_sigma)

theorem measurable_request : Measurable (fun t : ℝ => (⟨0, .cut t, true⟩ : Request 1)) :=
  measurable_comap_iff.2 (measurable_const.prodMk (measurable_cut.prodMk measurable_const))

/-- The time of a cut. -/
def timeOf (c : RayCut) : ℝ := (RayCut.encode c).elim 0 (fun o => o.elim 0 id)

theorem measurable_timeOf : Measurable timeOf :=
  (measurable_optionElim 0 (measurable_optionElim 0 measurable_id)).comp
    (comap_measurable RayCut.encode)

/-- The marked record read from the record of the run. -/
def readRecord (l : Reports 1) : ℝ × Ray := l[0]?.elim (0, default) (fun r => (timeOf r.2.1, r.2.2.2))

theorem measurable_get : Measurable (fun l : Reports 1 => l[0]?) :=
  (measurable_pi_apply 0).comp (comap_measurable fun l : Reports 1 => fun i : ℕ => l[i]?)

theorem measurable_readRecord : Measurable readRecord :=
  (measurable_optionElim _ ((measurable_timeOf.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp measurable_get

/-- The record of the run built from the marked record. -/
def writeRecord (a : ℝ × Ray) : Reports 1 := [(0, .cut a.1, true, a.2)]

theorem measurable_writeRecord : Measurable writeRecord := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  cases i with
  | zero =>
    exact measurable_some_sigma.comp (measurable_const.prodMk
      ((measurable_cut.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
  | succ n => exact measurable_const

theorem report_one (hU : U ≠ ⊤) (γ : Ray) (t : ℝ) :
    Request.report U (fun _ : Fin 1 => 0) (fun _ => γ) [⟨0, .cut t, true⟩] .all =
      [(0, .cut t, true, Ray.history U γ t)] := by
  simp [Request.report, Request.origin, hU, Request.shows, RayCut.sample, Ray.history]
  rfl

/-- The trace of the line up to a time. -/
def trace (U : Window) (γ : Ray) (t : ℝ) : Set ℂ := ((Ray.atClock U γ t).prefixTo t).finiteTrace

theorem outside_one (γ : Ray) (t : ℝ) :
    points (Schedule.outside U (fun _ : Fin 1 => 0) (fun _ => γ) (fun _ : Fin 1 => ⟨0, .cut t, true⟩)) =
      points U \ closure (trace U γ t) := by
  have h1 : (Ray.front U 0 γ t).finiteTrace = trace U γ t := by
    unfold Ray.front trace
    rw [Lib.N26_3Fin.trace_translate, Lib.N25_6Fin.around_zero]
    simp
  have h2 : Schedule.union U (fun _ : Fin 1 => 0) (fun _ => γ) (fun _ : Fin 1 => ⟨0, .cut t, true⟩) =
      points U ∩ closure (trace U γ t) := by
    unfold Schedule.union
    simp only [Request.seen, RayCut.pointsSeen, iUnion_const, h1]
  unfold Schedule.outside
  rw [h2, sdiff_self_inter]
  exact (U.isOpen.sdiff isClosed_closure).interior_eq

theorem pair_zero {V : Window} {m : ℂ → ℝ} {p : Seed} {h : Ω → Fld U} {γ : Ω → Ray} {c : ℝ}
    (hV : V = U) (hc : c = 0) (hlaw : HasLawOn P (fun x => (γ x, h x)) (maximal p U m)) :
    HasLawOn P (fun x => (γ x, moveField V 0 c (h x))) (maximal p V (fun w => m (w + 0) + c)) := by
  subst hV hc
  simp only [Lib.N27_5.moveField_zero_window, add_zero]
  exact hlaw

theorem samples (U : Window) (m : ℂ → ℝ) (p : Seed) [IsProbabilityMeasure P] (h22 : Lib.N25_1Fin.H22)
    (hp : p.good) (hq : p.q < 4) (hr : 0 < p.r) (hσ : 0 < p.σ) (hu : properData U m)
    (h : Ω → Fld U) (γ : Ω → Ray) (hlaw : HasLawOn P (fun x => (γ x, h x)) (maximal p U m)) :
    (one U m p).samples P h (fun x _ => γ x) ∧ HasLawOn P h (gffLaw U m) := by
  have E := Lib.N25_1Fin.exitLaws_of h22 hp hu
  have hpair := hlaw.1
  have hh : AEMeasurable h P := measurable_snd.comp_aemeasurable hpair
  have hγ : AEMeasurable γ P := measurable_fst.comp_aemeasurable hpair
  have hhl : HasLawOn P h (gffLaw U m) := by
    refine ⟨hh, ?_⟩
    rw [← Lib.N28_2Fin.maximal_snd E, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable
      measurable_snd.aemeasurable hpair]
    rfl
  have hg : ∀ᵐ x ∂P, ∀ n, γ x n ∈ Lib.N22_1Fin.Good := by
    have h1 := Lib.N28_2Fin.ae_good_maximal E
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hpair h1
  have hz : (0 : ℂ) ∈ points U := hu.2.2.1
  have hsample : RaySample (Background.proper U m) p P 0 0 h γ := by
    refine ⟨hz, hγ, ?_⟩
    dsimp only
    rw [if_neg (show (Background.proper U m).U ≠ ⊤ from hu.2.2.2.1)]
    exact pair_zero (Lib.N25_6Fin.around_zero U) (zero_mul _) hlaw
  have hfam : RayFamily (Background.proper U m) p P (fun _ : Fin 1 => 0) (fun _ => 0) h
      (fun x _ => γ x) := by
    refine ⟨⟨Or.inl ⟨hu.1, hu.2.2.2.1, hu.2.2.2.2, rfl⟩, hu.2.1, fun e => absurd e hu.2.2.2.1⟩,
      inferInstance, ?_, fun _ => hsample, independent_one hh hγ hg⟩
    have : (Background.proper U m).law = gffLaw U m := if_neg hu.2.2.2.1
    rw [this]
    exact hhl
  refine ⟨⟨hp, hq, Or.inr ⟨fun _ => rfl, 0, p.r / p.σ / 2, le_rfl, ?_, ?_, ?_⟩, hfam⟩, hhl⟩
  · exact half_pos (div_pos hr hσ)
  · exact half_lt_self (div_pos hr hσ)
  · rintro _ ⟨_, rfl⟩
    exact Or.inl rfl

/-- **The field outside the stopped line**, in a domain with the line from the point zero. -/
theorem stopped [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (p : Seed) (hp : p.good)
    (hq : p.q < 4) (hr : 0 < p.r) (hσ : 0 < p.σ) (hu : properData U m) (h : Ω → Fld U) (γ : Ω → Ray)
    (hlaw : HasLawOn P (fun x => (γ x, h x)) (maximal p U m)) (T : Ω → ℝ)
    (hT : Ray.individual U P γ T) :
    ∃ M : Ω → Fld U,
      (∀ᵐ x ∂P, HarmonicDist (M x) (points U \ closure (trace U (γ x) (T x)))) ∧
      GreenGiven P (readSigma P (Ray.markedRecord U γ T)) h M
        (fun x => points U \ closure (trace U (γ x) (T x))) ∧
      ∀ᵐ x ∂P, ∀ t : ℚ, (t : ℝ) ≤ T x → Ray.live U (γ x) t → (Ray.atClock U (γ x) t).freshTip t →
        ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points U \ closure (trace U (γ x) (T x))) →
          (∀ y ∈ Ioo (-R) R, f y ∈ (Ray.atClock U (γ x) t).trace t) →
          ∀ u ∈ Ioo 0 R, oddAcross u (fun w => hvalue (M x) (f w) - (Ray.atClock U (γ x) t).mean p t (f w)) := by
  have hUt : U ≠ ⊤ := hu.2.2.2.1
  obtain ⟨hs, hhl⟩ := samples U m p (Lib.N22_1Fin.n22_1_of) hp hq hr hσ hu h γ hlaw
  have E := Lib.N25_1Fin.exitLaws_of (Lib.N22_1Fin.n22_1_of) hp hu
  have hγ : AEMeasurable γ P := measurable_fst.comp_aemeasurable hlaw.1
  have hg : ∀ᵐ x ∂P, ∀ n, γ x n ∈ Lib.N20_0.planeCont := by
    have h1 := Lib.N28_2Fin.ae_good_maximal E
    rw [← hlaw.2] at h1
    filter_upwards [ae_of_ae_map hlaw.1 h1] with x hx n
    exact ⟨⟨(hx n).1, (hx n).2.1⟩, (hx n).2.2⟩
  set r : SurveyRun (one U m p) 1 Ω := run U m p h γ T with hrdef
  have hsm : AEMeasurable r.s P :=
    (measurable_pi_iff.2 fun _ => measurable_request).comp_aemeasurable hT.1.1
  have hR : ∀ x, r.R x = [(0, .cut (T x), true, Ray.history U (γ x) (T x))] := by
    intro x
    have e : List.ofFn (r.s x) = [⟨0, .cut (T x), true⟩] := by
      simp [hrdef, run, List.ofFn_succ]
    show Request.report U (fun _ : Fin 1 => 0) (fun _ => γ x) (List.ofFn (r.s x)) .all = _
    rw [e, report_one hUt]
  have hγ1 : AEMeasurable r.γ P :=
    (measurable_pi_iff.2 fun _ => measurable_id).comp_aemeasurable hγ
  have hRm : AEMeasurable r.R P :=
    Lib.N25_1.aemeasurable_schedule_record (U := U) (z := fun _ : Fin 1 => 0) hγ1 hsm
      (by filter_upwards [hg] with x hx i n using hx n) .all
  have ha : Schedule.adapted U (fun _ : Fin 1 => 0) P r.γ r.s .all := by
    refine ⟨hsm, fun j => ?_⟩
    have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.2
    have hp0 : ∀ x, (List.ofFn (r.s x)).take j.val = [] := fun x => by rw [hj, List.take_zero]
    have hI : ∀ x, (r.s x j).label = 0 := fun _ => rfl
    have hc : ∀ x, (r.s x j).atCut = .cut (T x) := fun _ => rfl
    have hm : ∀ x, (r.s x j).showMark = true := fun _ => rfl
    have hγx : ∀ x, r.γ x = fun _ => γ x := fun _ => rfl
    have hnow : ∀ x t, Request.report U (fun _ : Fin 1 => 0) (r.γ x)
        ([] ++ [⟨0, .cut t, true⟩]) .all = [(0, .cut t, true, Ray.history U (γ x) t)] := by
      intro x t
      rw [List.nil_append, hγx, report_one hUt]
    dsimp only
    simp only [hp0, hI, hc, hm, hnow]
    refine ⟨?_, ?_, ?_, fun t => ?_⟩
    · filter_upwards [hT.2] with x hx
      show Ray.live (around U 0) (γ x) (T x)
      rw [Lib.N25_6Fin.around_zero]
      exact hx
    · refine ⟨aemeasurable_const, fun _ => (0, false), measurable_const, ae_of_all _ fun _ => ?_⟩
      simp
    · refine ⟨hRm.congr (ae_of_all _ hR), fun _ => true, measurable_const, ae_of_all _ fun _ => rfl⟩
    · obtain ⟨B, hB, hBe⟩ := hT.1.2 t
      refine ⟨B, ?_, ?_⟩
      · have hle : observed (fun x => Ray.history U (γ x) t) ≤
            observed (fun x => ([(0, .cut t, true, Ray.history U (γ x) t)] : Reports 1)) := by
          rintro _ ⟨C, hC, rfl⟩
          exact ⟨_, (measurable_snd.comp measurable_readRecord) hC, rfl⟩
        exact hle _ hB
      · filter_upwards [hBe] with x hx
        exact hx
  have he : r.escapes P := Or.inr (ae_of_all _ fun x j h => by cases h)
  obtain ⟨M, hM⟩ := Lib.N30_5Fin.markedFull (Lib.N30_5Fin.markedOn (one U m p) 1) P r ⟨hs, ha, he⟩
  have hM' := hM
  obtain ⟨-, -, -, -, -, hharm, hgreen, -⟩ := hM'
  have hpos : r.positive = univ := eq_univ_of_forall fun x => ⟨0, fun h => by cases h⟩
  rw [hpos, Measure.restrict_univ] at hharm hgreen
  have hout : ∀ x, points (r.complement x) = points U \ closure (trace U (γ x) (T x)) :=
    fun x => outside_one (γ x) (T x)
  have hfield : r.field = h := by
    funext x
    have e : r.origin x = 0 := if_neg hUt
    show shift (h x) (-(r.origin x : ℝ) * p.r) = h x
    rw [e, Int.cast_zero, neg_zero, zero_mul]
    exact Lib.N30_2Ker.shift_zero _
  have hsig : readSigma P r.R = readSigma P (Ray.markedRecord U γ T) := by
    refine Lib.N26_1.readSigma_eq_of_mutual_factor readRecord measurable_readRecord
      (ae_of_all _ fun x => ?_) writeRecord measurable_writeRecord (ae_of_all _ fun x => ?_)
    · show readRecord (r.R x) = Ray.markedRecord U γ T x
      rw [hR]
      rfl
    · show writeRecord (Ray.markedRecord U γ T x) = r.R x
      rw [hR]
      rfl
  have hb := Lib.N30_4Fin.banks_of (one U m p) 1 P r M ⟨hs, ha, ae_of_all _ fun x i h => by cases h⟩ hM
  rw [hpos, Measure.restrict_univ] at hb
  refine ⟨M, ?_, ?_, ?_⟩
  · filter_upwards [hharm] with x hx
    rw [← hout]; exact hx
  · have e : (points ∘ r.complement) = fun x => points U \ closure (trace U (γ x) (T x)) := funext hout
    rw [hsig, hfield, e] at hgreen
    exact hgreen
  · filter_upwards [hb] with x hx t ht hlive hfresh f R hR f1 f2 f3 f4 f5 u hu
    have key : Ray.live (around U 0) (γ x) t →
        ((Ray.atClock (around U 0) (γ x) t).addIndex (-r.origin x)).freshTip t →
        ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R → ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points (r.complement x)) →
          (∀ y ∈ Ioo (-R) R, f y - 0 ∈ ((Ray.atClock (around U 0) (γ x) t).addIndex (-r.origin x)).trace t) →
          ∀ u ∈ Ioo 0 R, oddAcross u (fun w => hvalue (M x) (f w)
            - (((Ray.atClock (around U 0) (γ x) t).addIndex (-r.origin x)).mean p t (f w - 0) - 0 * p.σ)) :=
      hx 0 t ht
    have eo : r.origin x = 0 := if_neg hUt
    simp only [Lib.N25_6Fin.around_zero, eo, neg_zero, Lib.N26_1Fin.addIndex_zero, sub_zero, zero_mul] at key
    exact key hlive hfresh f R hR f1 f2 f3 (by rw [hout]; exact f4) f5 u hu

/-- **The field outside the stopped line**, for a line from an interior point of a domain. -/
theorem stopped_at [IsProbabilityMeasure P] (U : Window) (z : ℂ) (c : ℝ) (m : ℂ → ℝ) (p : Seed)
    (hp : p.good) (hq : p.q < 4) (hr : 0 < p.r) (hσ : 0 < p.σ) (hu : properData (around U z) m)
    (h : Ω → Fld U) (γ : Ω → Ray)
    (hlaw : HasLawOn P (fun x => (γ x, moveField (around U z) z c (h x))) (maximal p (around U z) m))
    (T : Ω → ℝ) (hT : Ray.individual (around U z) P γ T) :
    ∃ M : Ω → Fld U,
      (∀ᵐ x ∂P, HarmonicDist (M x) (points U \ closure (Ray.front U z (γ x) (T x)).finiteTrace)) ∧
      GreenGiven P (readSigma P (Ray.markedRecord (around U z) γ T)) h M
        (fun x => points U \ closure (Ray.front U z (γ x) (T x)).finiteTrace) ∧
      ∀ᵐ x ∂P, ∀ t : ℚ, (t : ℝ) ≤ T x → Ray.live (around U z) (γ x) t →
        (Ray.atClock (around U z) (γ x) t).freshTip t →
        ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) →
          MapsTo f (halfDisk R) (points U \ closure (Ray.front U z (γ x) (T x)).finiteTrace) →
          (∀ y ∈ Ioo (-R) R, f y - z ∈ (Ray.atClock (around U z) (γ x) t).trace t) →
          ∀ u ∈ Ioo 0 R, oddAcross u
            (fun w => hvalue (M x) (f w) - ((Ray.atClock (around U z) (γ x) t).mean p t (f w - z) - c)) := by
  obtain ⟨N, hN, hG, hNb⟩ := stopped (around U z) m p hp hq hr hσ hu
    (fun x => moveField (around U z) z c (h x)) γ hlaw T hT
  have hK : ∀ x, closure (Ray.front U z (γ x) (T x)).finiteTrace =
      (· + z) '' closure (trace (around U z) (γ x) (T x)) := by
    intro x
    have e : (Ray.front U z (γ x) (T x)).finiteTrace = (· + z) '' trace (around U z) (γ x) (T x) :=
      Lib.N26_3Fin.trace_translate _ z
    rw [e]
    exact ((Homeomorph.addRight z).image_closure _).symm
  refine ⟨fun x => moveField U (-z) (-c) (N x), ?_, ?_, ?_⟩
  · filter_upwards [hN] with x hx
    rw [hK]
    exact Lib.N30_2FinB1.harmonic_back hx
  · have e : (fun x => points U \ closure (Ray.front U z (γ x) (T x)).finiteTrace) =
        fun x => points U \ (· + z) '' closure (trace (around U z) (γ x) (T x)) := by
      funext x; rw [hK]
    rw [e]
    exact Lib.N27_3K1.green_back (K := fun x => closure (trace (around U z) (γ x) (T x)))
      (ae_of_all _ fun _ => isClosed_closure) hG
  · filter_upwards [hN, hNb] with x hx hb t ht hlive hfresh f R hR f1 f2 f3 f4 f5 u hu
    have hmv : ∀ w ∈ halfDisk R, f w ∈ points U \ (· + z) '' closure (trace (around U z) (γ x) (T x)) := by
      intro w hw
      have h1 := f4 hw
      rw [hK] at h1
      exact h1
    have hmap : MapsTo (fun w => f w - z) (halfDisk R)
        (points (around U z) \ closure (trace (around U z) (γ x) (T x))) := by
      intro w hw
      have h1 := hmv w hw
      refine ⟨?_, fun h => h1.2 ⟨_, h, sub_add_cancel _ _⟩⟩
      rw [Lib.N25_1Fin.mem_around, sub_add_cancel]
      exact h1.1
    have k := hb t ht hlive hfresh (fun w => f w - z) R hR (f1.sub continuousOn_const)
      (fun a ha' b hb' e => f2 ha' hb' (sub_left_injective e)) (f3.sub_const z) hmap f5 u hu
    obtain ⟨g, g1, g2⟩ := hx
    refine Lib.N30_2Fin.oddAcross_congr (fun w hw => ?_) k
    have hw' : w ∈ halfDisk R := Lib.N30_2Fin.halfDisk_mono hu.2.le hw
    have hop : IsOpen (points (around U z) \ closure (trace (around U z) (γ x) (T x))) :=
      (around U z).isOpen.sdiff isClosed_closure
    show hvalue (N x) (f w - z) - _ = hvalue (moveField U (-z) (-c) (N x)) (f w) - (_ - c)
    rw [Lib.N30_4Fin.hvalue_back isClosed_closure g1 g2 (hmv w hw'),
      Lib.N26_2.hvalue_eq hop sdiff_subset g1 g2 (hmap hw')]
    ring

/-- A fixed field added to the field and to the mean keeps the conditional law. -/
theorem greenGiven_add {Ω' : Type} {G mΩ : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    (hGle : G ≤ mΩ) {h M : Ω' → Fld U} {A : Ω' → Set ℂ} (f : Fld U) (hg : GreenGiven P G h M A) :
    GreenGiven P G (fun x => h x + f) (fun x => M x + f) A := by
  obtain ⟨g1, g2, g3⟩ := hg
  have hm : Measurable fun T : Fld U => T + f := Lib.N25_2.measurable_add_fld f
  refine ⟨hm.comp_aemeasurable g1, fun B hB => g2 _ (hm hB), fun φ => ?_⟩
  have e1 : (fun x => cis ((h x + f) φ)) = cis (f φ) • fun x => cis (h x φ) := by
    funext x
    show cis (h x φ + f φ) = cis (f φ) * cis (h x φ)
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [e1]
  refine (condExp_smul (cis (f φ)) (fun x => cis (h x φ)) G).trans ?_
  filter_upwards [g3 φ] with x hx
  rw [Pi.smul_apply, hx]
  show cis (f φ) * charGaussian (M x φ) _ = charGaussian (M x φ + f φ) _
  unfold charGaussian cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem harmonicDist_addReg {g : ℂ → ℝ} (hg : Harmonic (points hWin) g) {A : Set ℂ} (hA : A ⊆ points hWin)
    {T : HField} {g₀ : ℂ → ℝ} (h1 : Harmonic A g₀) (h2 : Represents T A g₀) :
    Represents (T + regular hWin g) A (fun z => g₀ z + g z) := by
  intro φ hφ
  have i1 := Lib.N27_1Fin.integrable_harm (fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt) φ hφ
  have i2 := Lib.N27_1Fin.integrable_harm (fun w hw => ((hg w (hA hw)).1.continuousAt.continuousWithinAt)) φ hφ
  show T φ + regular hWin g φ = _
  rw [h2 φ hφ, Lib.N25_2.regular_apply
    ((Lib.N25_2.continuousOn_of_harmonic hg).locallyIntegrableOn hWin.isOpen.measurableSet), ← integral_add i1 i2]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

theorem mirrorPart_harmonic (α β : ℝ) {z : ℂ} (hz : z ∈ points hWin) :
    Harmonic (points hWin) (PrintedIV.mirrorPart α β z) := by
  intro w hw
  have hw' : 0 < w.im := hw
  have hz' : 0 < z.im := hz
  have hs : w - (starRingEnd ℂ) z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    simp only [Complex.sub_im, Complex.conj_im]
    linarith
  have ha : AnalyticAt ℂ (fun u => Complex.log (u - (starRingEnd ℂ) z)) w :=
    (analyticAt_id.sub analyticAt_const).clog hs
  have h2 := (ha.harmonicAt_im.const_smul (c := -α)).add (ha.harmonicAt_re.const_smul (c := β))
  have e : PrintedIV.mirrorPart α β z = (-α) • (fun u => (Complex.log (u - (starRingEnd ℂ) z)).im)
      + β • fun u => (Complex.log (u - (starRingEnd ℂ) z)).re := by
    funext u
    simp [PrintedIV.mirrorPart, Complex.log_im, Complex.log_re]
  rw [e]
  exact h2

/-- **Everything but the line pieces**, for a line of `h_αβ` from a point of the half plane: the field
outside the stopped line, its conditional law and its limits on the real line. -/
theorem half_plane [IsProbabilityMeasure P] (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (b : Steps) (hb : b.valid) (h : Ω → HField) (γ : Ω → Ray)
    (hγ : RaySample (Background.proper hWin (PrintedIV.mirrorMean b α β z)) (.flow k α β) P z θ h γ)
    (hu : properData (around hWin z) (fun w => PrintedIV.mirrorMean b α β z (w + z) + θ * chi k))
    (T : Ω → ℝ) (hT : Ray.individual (around hWin z) P γ T) :
    let K : Ω → Set ℂ := fun ω => closure (Ray.front hWin z (γ ω) (T ω)).finiteTrace
    let rest : Ω → Set ℂ := fun ω => points hWin \ K ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (Ray.markedRecord (around hWin z) γ T)) h M rest ∧
      (∀ᵐ ω ∂P, ∀ y : ℝ, (y : ℂ) ∉ K ω → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y + PrintedIV.mirrorPart α β z y))) ∧
      ∀ᵐ ω ∂P, ∀ t : ℚ, (t : ℝ) ≤ T ω → Ray.live (around hWin z) (γ ω) t →
        (Ray.atClock (around hWin z) (γ ω) t).freshTip t →
        ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (rest ω) →
          (∀ y ∈ Ioo (-R) R, f y - z ∈ (Ray.atClock (around hWin z) (γ ω) t).trace t) →
          ∀ u ∈ Ioo 0 R, oddAcross u (fun w => hvalue (M ω) (f w)
            - ((Ray.atClock (around hWin z) (γ ω) t).mean (.flow k α β) t (f w - z) - θ * chi k)) := by
  intro K rest
  obtain ⟨hp, hq, hr, hσ⟩ := seed_facts k α β hk hα
  have htop : (hWin : Window) ≠ ⊤ := Lib.N25_6Fin.hWin_ne_top
  obtain ⟨hz, hγm, hlaw0⟩ := hγ
  have hlaw : HasLawOn P (fun x => (γ x, moveField (around hWin z) z (θ * chi k) (h x)))
      (maximal (.flow k α β) (around hWin z)
        (fun w => PrintedIV.mirrorMean b α β z (w + z) + θ * chi k)) := by
    dsimp only at hlaw0
    rw [if_neg (show (Background.proper hWin (PrintedIV.mirrorMean b α β z)).U ≠ ⊤ from htop)] at hlaw0
    exact hlaw0
  obtain ⟨M, hH, hG, hB⟩ := stopped_at hWin z (θ * chi k) _ (.flow k α β) hp hq hr hσ hu h γ hlaw T hT
  refine ⟨M, hH, hG, ?_, hB⟩
  -- the law of the field, read back from the moved field
  have hmir := mirrorPart_harmonic α β hz
  have hbm : Harmonic (points hWin) b.mean := (Lib.N42_1WordField.steps_mean_spec hb).1
  have hmm : Harmonic (points hWin) (PrintedIV.mirrorMean b α β z) := fun w hw => (hbm w hw).add (hmir w hw)
  obtain ⟨-, hhl⟩ := samples (P := P) (around hWin z) _ (.flow k α β) (Lib.N22_1Fin.n22_1_of) hp hq hr hσ hu
    (fun x => moveField (around hWin z) z (θ * chi k) (h x)) γ hlaw
  have hFm : Measurable (moveField (U := around hWin z) hWin (-z) (-(θ * chi k))) :=
    Lib.N28_2Fin.measurable_moveField Lib.N28_2Fin.maps_around
  have hhe : h = fun x => moveField hWin (-z) (-(θ * chi k))
      (moveField (around hWin z) z (θ * chi k) (h x)) :=
    funext fun x => (Lib.N28_2Fin.move_back_self (h x)).symm
  have hgff : HasLawOn P h (gffLaw hWin (PrintedIV.mirrorMean b α β z)) := by
    have hHG : Greenian hWin := ⟨⟨z, hz⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
    have hpts : points hWin = {w : ℂ | w + -z ∈ points (around hWin z)} := by
      ext w
      rw [mem_setOf_eq, Lib.N25_1Fin.mem_around, neg_add_cancel_right]
    have hmap := Lib.P6b.map_moveField_mean (U := around hWin z) (V := hWin) (-z) (-(θ * chi k)) _
      hu.2.2.2.2 hu.1.2 hHG.2 hpts
    refine ⟨(hFm.comp_aemeasurable hhl.1).congr (ae_of_all _ fun x => Lib.N28_2Fin.move_back_self (h x)), ?_⟩
    have e : P.map h = P.map (fun x => moveField hWin (-z) (-(θ * chi k))
        (moveField (around hWin z) z (θ * chi k) (h x))) :=
      congrArg (fun F : Ω → HField => Measure.map F P) hhe
    rw [e]
    refine (AEMeasurable.map_map_of_aemeasurable hFm.aemeasurable hhl.1).symm.trans ?_
    rw [hhl.2, hmap]
    congr 1
    funext w
    simp
  have hneg : Harmonic (points hWin) (-PrintedIV.mirrorPart α β z) := hmir.neg
  have hKc : ∀ ω, IsClosed (K ω) := fun ω => isClosed_closure
  have hrest : ∀ ω, IsOpen (rest ω) := fun ω => hWin.isOpen.sdiff (hKc ω)
  set f : HField := regular hWin (-PrintedIV.mirrorPart α β z) with hf
  set h₁ := hgff.1.mk h with hh₁
  set M₁ := hG.1.mk M with hM₁
  have hhae : h =ᵐ[P] h₁ := hgff.1.ae_eq_mk
  have hMae : M =ᵐ[P] M₁ := hG.1.ae_eq_mk
  have hlaw₀ : HasLawOn P (fun x => h₁ x + f) b.law := by
    have hm : Measurable fun T : HField => T + f := Lib.N25_2.measurable_add_fld f
    refine ⟨(hm.comp hgff.1.measurable_mk).aemeasurable, ?_⟩
    have e1 : P.map (fun x => h₁ x + f) = (P.map h).map (fun T => T + f) := by
      rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hgff.1]
      exact Measure.map_congr (hhae.symm.mono fun x hx => by simp [hx])
    have li : ∀ g : ℂ → ℝ, Harmonic (points hWin) g → LocallyIntegrableOn g (points hWin) := fun g hg =>
      (Lib.N25_2.continuousOn_of_harmonic hg).locallyIntegrableOn hWin.isOpen.measurableSet
    rw [e1, hgff.2, hf, Lib.N37_3Kr.gffLaw_map_add (li _ hmm) (li _ hneg)]
    show gffLaw hWin _ = gffLaw hWin b.mean
    congr 1
    funext w
    simp [PrintedIV.mirrorMean]
  have hG₀ : GreenGiven P (readSigma P (Ray.markedRecord (around hWin z) γ T)) (fun x => h₁ x + f)
      (fun x => M₁ x + f) (fun ω => QuantumZipper.H \ K ω) := by
    have hle : readSigma P (Ray.markedRecord (around hWin z) γ T) ≤ ‹MeasurableSpace Ω› :=
      MeasurableSpace.generateFrom_le fun _ hA => hA.1
    refine greenGiven_add hle f ⟨(hG.1.measurable_mk).aemeasurable, fun B hB => ?_, fun φ => ?_⟩
    · obtain ⟨C, hC, hCe⟩ := hG.2.1 B hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCe, hMae] with x h1 h2
      rw [mem_preimage, ← h2]
      exact h1
    · refine (condExp_congr_ae (hhae.symm.mono fun x hx => by rw [hx])).trans ((hG.2.2 φ).trans ?_)
      filter_upwards [hMae] with x hx
      rw [hx]
      rfl
  have hH₀ : ∀ᵐ ω ∂P, HarmonicDist (M₁ ω + f) (QuantumZipper.H \ K ω) := by
    filter_upwards [hH, hMae] with ω h1 h2
    obtain ⟨g, g1, g2⟩ := h1
    rw [h2] at g2
    exact ⟨_, fun w hw => (g1 w hw).add (hneg w hw.1),
      harmonicDist_addReg hneg (fun w hw => hw.1) g1 g2⟩
  have hM₀ : Measurable fun x => M₁ x + f := (Lib.N25_2.measurable_add_fld f).comp hG.1.measurable_mk
  have hlim := PrintedIV.Segment.line_limits (P := P) hb
    ((Lib.N25_2.measurable_add_fld f).comp hgff.1.measurable_mk) hlaw₀ hM₀ hKc hG₀ hH₀
  filter_upwards [hlim, hH, hMae] with ω h1 h2 h3 y hy hyc
  have hyi : (y : ℂ).im = 0 := Complex.ofReal_im y
  obtain ⟨g, g1, g2⟩ := h2
  have hsub : rest ω ⊆ points hWin := sdiff_subset
  have e : ∀ v ∈ rest ω, hvalue (M ω) v = hvalue (M₁ ω + f) v + PrintedIV.mirrorPart α β z v := by
    intro v hv
    have g2' : Represents (M₁ ω) (rest ω) g := h3 ▸ g2
    have r0 := harmonicDist_addReg hneg hsub g1 g2'
    have h0 : Harmonic (rest ω) fun w => g w + (-PrintedIV.mirrorPart α β z) w :=
      fun w hw => (g1 w hw).add (hneg w hw.1)
    rw [Lib.N26_2.hvalue_eq (hrest ω) hsub h0 r0 hv, Lib.N26_2.hvalue_eq (hrest ω) hsub g1 g2 hv]
    simp
  have hc : ContinuousAt (PrintedIV.mirrorPart α β z) (y : ℂ) := by
    have hz' : 0 < z.im := hz
    have hs : (y : ℂ) - (starRingEnd ℂ) z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
      rw [Complex.sub_im, Complex.conj_im, hyi]
      linarith
    have hl : ContinuousAt (fun u => Complex.log (u - (starRingEnd ℂ) z)) (y : ℂ) :=
      (continuousAt_id.sub continuousAt_const).clog hs
    have e : PrintedIV.mirrorPart α β z = fun u => -α * (Complex.log (u - (starRingEnd ℂ) z)).im
        + β * (Complex.log (u - (starRingEnd ℂ) z)).re := by
      funext u
      simp [PrintedIV.mirrorPart, Complex.log_im, Complex.log_re]
    rw [e]
    exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hl)).add
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hl))
  refine ((h1 y hy hyc).add (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using (e v hv).symm

end IGBlueprint.PrintedIV.AfterLaw
