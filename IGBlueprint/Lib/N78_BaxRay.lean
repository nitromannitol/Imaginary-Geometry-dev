import IGBlueprint.Lib.N29_6Fin
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N22_1Fin

/-!
# 78.1, `AuxReads`: the ray facts on one measurable set of rays

`Stage V e`: a stopped ray is generated, ordinary (23.1) and its fresh tips have banks (29.6), up to its exit of `V`. `ae_stage`: this holds almost surely for the
plane ray stopped at the exit and without its lift. As the exit laws for all boundary data are absolutely continuous to this one law, one measurable set of rays serves for all seeds.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N29_6Fin

variable {p : Seed} {V U : Window} {e : PlaneRay}

/-- What is used of a ray up to its exit. -/
structure Stage (V : Window) (e : PlaneRay) : Prop where
  leaves : Leaves V e
  geo : e.geometricTo (e.exitTime V)
  ord : e.ordinaryTo (e.exitTime V)
  banks : BanksTo V e

theorem bare_eq (V : Window) (e : PlaneRay) : bare V e = (e.exitRay V).addIndex (-turn (e.U (e.exitTime V))) := by
  have h := turn_spec (e.U (e.exitTime V))
  show PlaneRay.mk _ _ _ = PlaneRay.mk _ _ _
  simp only [PlaneRay.mk.injEq]
  refine ⟨funext fun s => ?_, rfl, rfl⟩
  show fracTurn _ + (e.U (min s _) - _) = e.U (min _ s) + _
  rw [min_comm s]; push_cast; linarith

theorem bare_back (V : Window) (e : PlaneRay) : (bare V e).addIndex (turn (e.U (e.exitTime V))) = e.exitRay V := by
  rw [bare_eq, N25_1Fin.addIndex_addIndex, neg_add_cancel, N25_1Fin.addIndex_zero']

theorem ordinary_addIndex {T : ℝ} (n : ℤ) (h : e.ordinaryTo T) : (e.addIndex n).ordinaryTo T := h

theorem stage_bare (h0 : (0 : ℂ) ∈ points V) (hg : e.generated) (hl : Leaves V e) (ho : ∀ T, e.ordinaryTo T) (hb : BanksTo V e) : Stage V (bare V e) := by
  have hT := bare_exit hl
  have hc : Continuous e.η := N24_5.continuous_η_of_generated hg
  refine ⟨?_, ?_, ?_, (bare_banks hl).2 hb⟩
  · have := leaves_congr (SamePast.absolute e (e.exitTime V)) hl le_rfl
    exact this
  · rw [hT, bare_eq]
    exact geometricTo_addIndex _ _ ((SamePast.absolute e _).geometricTo (hg _))
  · exact N23_1Fin.ordinaryTo_exit_congr (e := e.exitRay V) rfl (N23_1Fin.ordinaryTo_exitRay hc (hg 0).1 h0 ho)

/-- The law of the stopped plane ray without its lift. -/
def lawOf (p : Seed) (V : Window) : Measure PlaneRay := p.rayLaw.map (bare V)

theorem ae_stage (hp : p.good) (hk : p.q < 4) (hV : exitWindow V U) : ∀ᵐ e ∂lawOf p V, Stage V e := by
  have hst := ae_rayLaw_starts hp
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hst.mono fun _ h => h.1.1
  have hprob : IsProbabilityMeasure p.rayLaw :=
    (Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists : PlaneLaw p.q p.ρ p.μ p.rayLaw).1
  have hm : AEMeasurable (bare V) p.rayLaw := aemeasurable_noLift hgood (aemeasurable_exitTime hgood V)
  have hq : ∀ᵐ e ∂p.rayLaw, Stage V (bare V e) := by
    filter_upwards [hst, N23_1Fin.ae_ordinary_rayLaw hp hk, ae_banksAt hp hk] with e h1 h2 h3
    have hl := leaves_of hV.1 (Starts.tendsto h1.1) h1.1.1.2.1 (h1.2.2.2 V U hV.2.2)
    exact stage_bare hV.1 h1.2.1 hl h2 fun t _ hf => h3 t hf
  unfold lawOf
  rw [Measure.map_congr hm.ae_eq_mk]
  refine ae_map_of_ae' hm.measurable_mk (stdAe_ray hgood) (stdAe_ray ?_) ?_
  · refine (ae_map_iff hm.measurable_mk.aemeasurable measurableSet_good).2 ?_
    filter_upwards [hgood,hm.ae_eq_mk] with e h1 h2
    rw [←h2]; exact good_noLift h1 _
  · filter_upwards [hq,hm.ae_eq_mk] with e h1 h2
    rwa [←h2]

/-- A measurable version of `bare`. -/
def bareM (V : Window) : PlaneRay → PlaneRay := onGood fun e => e.noLift ((N20_0.planeContinuous e).exitTime V)

theorem bareM_eq (h : e ∈ Good) : bareM V e = bare V e := by
  unfold bareM
  rw [onGood_eq h, show N20_0.planeContinuous e = e from ite_eq_left ⟨⟨h.1, h.2.1⟩, h.2.2⟩]; rfl

theorem measurable_bareM (V : Window) : Measurable (bareM V) := by
  have hτ := N22_1.measurable_exitTime_version V
  set τ : PlaneRay → ℝ := fun e => (N20_0.planeContinuous e).exitTime V with hτd
  refine measurable_onGood ?_
  have hT0 : Measurable fun e : Good => τ e.1 := hτ.comp measurable_subtype_coe
  have hT : ∀ t, Measurable fun e : Good => min (τ e.1) t := fun t => hT0.min measurable_const
  have hT' : ∀ t, Measurable fun e : Good => min t (τ e.1) := fun t => measurable_const.min hT0
  have hU : ∀ {σ : Good → ℝ}, Measurable σ → Measurable fun e : Good => e.1.U (σ e) :=
    fun hσ => measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU hσ
  refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact (measurable_fracTurn.comp (hU hT0)).add ((hU (hT' t)).sub (hU hT0))
  · exact measurable_at_time (u := fun e => e.X) (fun e => e.2.2.2) measurable_rayX (hT t)
  · exact measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη (hT t)
  · have : (fun e : Good => decide (Continuous (e.1.noLift (τ e.1)).U ∧ Continuous (e.1.noLift (τ e.1)).η)) = fun _ => true :=
      funext fun e => decide_eq_true ⟨(good_noLift e.2 _).1, (good_noLift e.2 _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun e : Good => decide (Continuous (e.1.noLift (τ e.1)).X)) = fun _ => true :=
      funext fun e => decide_eq_true (good_noLift e.2 _).2.2
    rw [this]; exact measurable_const

/-- The rays whose stages avoid one null set each, and which are consistent. -/
def Nice (p : Seed) (V : ℕ → Window) : Set Ray :=
  {γ | (∀ i, γ i ∈ Good) ∧ (∀ i, bareM (V i) (γ i) ∉ toMeasurable (lawOf p (V i)) {e | ¬ Stage (V i) e}) ∧
    (∀ i, rayCode ((N20_0.planeContinuous (γ i)).exitRay (V i)) = rayCode (γ i)) ∧
    ∀ i, rayCode ((N20_0.planeContinuous (γ (i+1))).exitRay (V i)) = rayCode (γ i)}

theorem measurableSet_nice (p : Seed) (V : ℕ → Window) : MeasurableSet (Nice p V) := by
  have hr : ∀ i j, Measurable fun γ : Ray => rayCode ((N20_0.planeContinuous (γ i)).exitRay (V j)) := fun i j =>
    measurable_rayCode.comp ((N22_1.measurable_exitRay_version (V j)).comp (measurable_pi_apply i))
  have hc : ∀ i, Measurable fun γ : Ray => rayCode (γ i) := fun i => measurable_rayCode.comp (measurable_pi_apply i)
  have h1 : MeasurableSet (⋂ i, {γ : Ray | γ i ∈ Good}) := MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_good
  have h2 : MeasurableSet (⋂ i, {γ : Ray | bareM (V i) (γ i) ∉ toMeasurable (lawOf p (V i)) {e | ¬ Stage (V i) e}}) :=
    MeasurableSet.iInter fun i => (((measurable_bareM (V i)).comp (measurable_pi_apply i)) (measurableSet_toMeasurable _ _)).compl
  have h3 : MeasurableSet (⋂ i, {γ : Ray | rayCode ((N20_0.planeContinuous (γ i)).exitRay (V i)) = rayCode (γ i)}) :=
    MeasurableSet.iInter fun i => measurableSet_eq_fun (hr i i) (hc i)
  have h4 : MeasurableSet (⋂ i, {γ : Ray | rayCode ((N20_0.planeContinuous (γ (i+1))).exitRay (V i)) = rayCode (γ i)}) :=
    MeasurableSet.iInter fun i => measurableSet_eq_fun (hr (i+1) i) (hc i)
  convert h1.inter (h2.inter (h3.inter h4)) using 1
  ext γ
  simp only [Nice, mem_ofPred_eq, mem_inter_iff, mem_iInter]

/-- **A nice ray.** -/
theorem of_nice {V : ℕ → Window} (hV : ∀ i, exitWindow (V i) U) {γ : Ray} (h : γ ∈ Nice p V) :
    Ray.consistent V γ ∧ ∀ i, Stage (V i) (γ i) := by
  obtain ⟨hg, hb, hf, hc⟩ := h
  have hpc : ∀ i, N20_0.planeContinuous (γ i) = γ i := fun i => ite_eq_left ⟨⟨(hg i).1, (hg i).2.1⟩, (hg i).2.2⟩
  have hgx : ∀ {e : PlaneRay} (W : Window), e ∈ Good → e.exitRay W ∈ Good := fun {e} W he => by
    have hm : Continuous (min (e.exitTime W)) := continuous_const.min continuous_id
    exact ⟨he.1.comp hm, he.2.1.comp hm, he.2.2.comp hm⟩
  have hdec : ∀ {a b : PlaneRay}, a ∈ Good → b ∈ Good → rayCode a = rayCode b → a = b := fun ha hb h => by
    rw [← rayDecode_rayCode ha, h, rayDecode_rayCode hb]
  have hfix : ∀ i, (γ i).exitRay (V i) = γ i := fun i => by
    have := hf i; rw [hpc] at this; exact hdec (hgx _ (hg i)) (hg i) this
  have hnext : ∀ i, (γ (i+1)).exitRay (V i) = γ i := fun i => by
    have := hc i; rw [hpc] at this; exact hdec (hgx _ (hg _)) (hg i) this
  have hst : ∀ i, Stage (V i) (bare (V i) (γ i)) := fun i => by
    by_contra hn
    have h1 := hb i
    rw [bareM_eq (hg i)] at h1
    exact h1 (subset_toMeasurable _ _ hn)
  have hlv : ∀ i, Leaves (V i) (γ i) := fun i => by
    have h1 := (hst i).geo.1
    have h2 : Tendsto (γ i).η atBot (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [Iic_mem_atBot ((γ i).exitTime (V i))] with t ht
      show (γ i).η (min _ t) = _
      rw [min_eq_right ht]
    exact leaves_of (hV i).1 h2 (hg i).2.1 ⟨_, (hst i).leaves.1⟩
  have hS : ∀ i, Stage (V i) (γ i) := fun i => by
    have e1 : γ i = (bare (V i) (γ i)).addIndex (turn ((γ i).U ((γ i).exitTime (V i)))) := by rw [bare_back, hfix]
    have hT := bare_exit (hlv i)
    refine ⟨hlv i, ?_, ?_, (bare_banks (hlv i)).1 (hst i).banks⟩
    · have h1 := geometricTo_addIndex _ (turn ((γ i).U ((γ i).exitTime (V i)))) (hst i).geo
      rwa [← e1, hT] at h1
    · have h1 := (hst i).ord
      rw [hT] at h1
      have h2 := ordinary_addIndex (turn ((γ i).U ((γ i).exitTime (V i)))) h1
      rwa [← e1] at h2
  exact ⟨fun i => ⟨⟨(hlv i).1, (hlv i).2, hfix i⟩, hnext i⟩, hS⟩

/-- **The maximal ray is nice**, for all boundary data. -/
theorem ae_nice (hp : p.good) (hk : p.q < 4) {m : ℂ → ℝ} (hU : properData U m) :
    ∀ᵐ γ ∂(maximal p U m).map Prod.fst, γ ∈ Nice p (exhauster U) := by
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  refine (ae_map_iff measurable_fst.aemeasurable (measurableSet_nice p _)).2 ?_
  have h1 : ∀ᵐ y ∂maximal p U m, ∀ i, y.1 i ∈ Good ∧ bareM (exhauster U i) (y.1 i) ∉ toMeasurable (lawOf p (exhauster U i)) {e | ¬ Stage (exhauster U i) e} := by
    refine ae_all_iff.2 fun i => ?_
    have hV := (hE.ex.1 i).1
    obtain ⟨hJ, hac⟩ := exit_ac hp hU hV (N22_1Fin.uniqueExit _ hp _ _ hU _ hV)
    have hnull : lawOf p (exhauster U i) (toMeasurable (lawOf p (exhauster U i)) {e | ¬ Stage (exhauster U i) e}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 (ae_stage hp hk hV)
    have hmJ : AEMeasurable (fun x : ExitPair U => bare (exhauster U i) x.1) (exitJoint p m (exhauster U i) U) :=
      (aemeasurable_noLift (ae_ray hJ) (aemeasurable_exitTime (ae_ray hJ) _)).comp_measurable measurable_fst
    have h2 := ae_of_ae_map hmJ (measure_eq_zero_iff_ae_notMem.1 (hac hnull))
    have h3 : ∀ᵐ x ∂exitJoint p m (exhauster U i) U, x.1 ∈ Good ∧
        bareM (exhauster U i) x.1 ∉ toMeasurable (lawOf p (exhauster U i)) {e | ¬ Stage (exhauster U i) e} := by
      filter_upwards [h2, ae_good hJ] with x a1 a2
      exact ⟨a2, by rw [bareM_eq a2]; exact a1⟩
    rw [← (hE.max.2.2 i).2] at h3
    exact ae_of_ae_map (hE.max.2.2 i).1 h3
  filter_upwards [h1, hE.max.2.1] with y a1 a2
  have hpc : ∀ i, N20_0.planeContinuous (y.1 i) = y.1 i := fun i => ite_eq_left ⟨⟨(a1 i).1.1, (a1 i).1.2.1⟩, (a1 i).1.2.2⟩
  exact ⟨fun i => (a1 i).1, fun i => (a1 i).2, fun i => by rw [hpc, (a2 i).1.2.2], fun i => by rw [hpc, (a2 i).2]⟩

/-- A nice ray is fine and has its banks. -/
theorem fine_of_nice (hE : Exhausts U (exhauster U)) {γ : Ray} (h : γ ∈ Nice p (exhauster U)) :
    N28_2Fin.Fine U γ ∧ ∀ n, ∀ t ≤ Ray.endTime U γ n, (γ n).atTip t ∧ ((γ n).freshTip t → (γ n).banksAt t) := by
  obtain ⟨hc, hS⟩ := of_nice (fun i => (hE.1 i).1) h
  have hat : ∀ n, (γ n).η (Ray.endTime U γ n) ∈ closure (points (exhauster U n)) := by
    intro n
    have hcont : ContinuousWithinAt (γ n).η (Iio (Ray.endTime U γ n)) (Ray.endTime U γ n) :=
      ((hS n).geo.2.2.1 _ (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self
    exact hcont.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun s hs => (hS n).leaves.2 s hs
  refine ⟨⟨⟨fun i => (hE.1 i).2.2, hat, hc, fun n => (hS n).geo, fun n t ht => ?_⟩, fun n => (hS n).ord, hE.2⟩,
    fun n t ht => ⟨((hS n).geo.2.2.2 t ht).2.1, (hS n).banks t ht⟩⟩
  have hcl : closure (points (exhauster U n)) ⊆ points U := (hE.1 n).1.2.2.2
  rcases ht.lt_or_eq with h1 | rfl
  · exact hcl (subset_closure ((hS n).leaves.2 t h1))
  · exact hcl (hat n)

end IGBlueprint.Lib.N78_Bax
