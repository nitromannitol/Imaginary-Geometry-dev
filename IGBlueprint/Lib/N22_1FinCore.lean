import IGBlueprint.Lib.N22_1FinExhaust
import IGBlueprint.Lib.N22_1FinMax
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N21_2

/-!
# Node 22.1: the statement and the exit comparison from three core facts

For a seed `p` and proper data `(U, m)`:

* `ExistsExit p U m V O`: some law has the exit prescription for `V`, and its local field on `O`
  modulo `r` together with its unlifted stopped ray is absolutely continuous with respect to the
  same observation of the plane coupling;
* `UniqueExit p U m V`: at most one law has the exit prescription;
* `GraphExit p U m V O`: the stopped trace is a function of the local field when the plane trace
  is a function of the plane field.

`n22_1_of_core` derives every clause of node 22.1 from these facts, `exit_transfer_of_core` the
comparison of the pair of local field and stopped trace, and `exit_tilt_of_core` the comparison of
the stopped tips.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

variable {U V O : Window} {p : Seed} {m : ℂ → ℝ}

/-- The local field modulo `r` and the unlifted stopped ray of an exit pair. -/
def localRead (p : Seed) (V O : Window) (x : ExitPair U) : ModField O p.r × PlaneRay :=
  (reduceField p.r (restrictField O x.2), x.1.noLift (x.1.exitTime V))

/-- The same observation of a plane pair. -/
def planeRead (p : Seed) (V O : Window) (x : PlanePair p) : ModField O p.r × PlaneRay :=
  (x.2.part O, x.1.noLift (x.1.exitTime V))

def ExistsExit (p : Seed) (U : Window) (m : ℂ → ℝ) (V O : Window) : Prop :=
  ∃ J : Measure (ExitPair U), ExitPrescription p m V J ∧
    J.map (localRead p V O) ≪ (entrance p).map (planeRead p V O)

def UniqueExit (p : Seed) (U : Window) (m : ℂ → ℝ) (V : Window) : Prop :=
  ∀ J J' : Measure (ExitPair U), ExitPrescription p m V J → ExitPrescription p m V J' → J = J'

def GraphExit (p : Seed) (U : Window) (m : ℂ → ℝ) (V O : Window) : Prop :=
  PlaneGraph p → ExitGraph p m V O U

theorem locallyIntegrableOn_of_proper (hU : properData U m) :
    LocallyIntegrableOn m (points U) := by
  have hc : ContinuousOn m (points U) := fun z hz =>
    ((hU.2.2.2.2 z hz).1.continuousAt).continuousWithinAt
  exact hc.locallyIntegrableOn U.isOpen.measurableSet

theorem exists_exhausts_of_proper (hU : properData U m) : ∃ V, Exhausts U V :=
  exists_exhausts hU.2.1 hU.2.2.1 hU.2.2.2.1

/-- An exit window lies in a larger exit window. -/
theorem exists_outer (hU : properData U m) (hV : exitWindow V U) :
    ∃ O, exitWindow O U ∧ insideCompactly V O := by
  obtain ⟨W, hW⟩ := exists_exhausts_of_proper hU
  have hcov : closure (points V) ⊆ ⋃ i, points (W i) := by rw [hW.2]; exact hV.2.2.2
  obtain ⟨n, hn⟩ := hV.2.2.1.elim_directed_cover _ (fun i => (W i).isOpen) hcov
    (exhausts_mono hW).directed_le
  exact ⟨W n, (hW.1 n).1, hV.2.2.1, hn⟩

theorem ae_adm {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∀ᵐ x ∂J, Adm p V x.1 := hJ.2.1

theorem ae_good {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∀ᵐ x ∂J, x.1 ∈ Good := (ae_adm hJ).mono fun _ h => h.good

section Exit

variable (hE : ∃ J : Measure (ExitPair U), ExitPrescription p m V J) (hQ : UniqueExit p U m V)

theorem exitJoint_spec (hE : ∃ J : Measure (ExitPair U), ExitPrescription p m V J) :
    ExitPrescription p m V (exitJoint p m V U) := Classical.epsilon_spec hE

theorem eq_exitJoint (hQ : UniqueExit p U m V) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) : J = exitJoint p m V U :=
  hQ _ _ hJ (exitJoint_spec ⟨J, hJ⟩)

theorem exitJoint_restrict (hU : properData U m) (hQ : UniqueExit p U m V) (hV : exitWindow V U)
    (hO : ∃ J : Measure (ExitPair U), ExitPrescription p m O J) (hVO : points V ⊆ points O) :
    (exitJoint p m O U).map (exitRestrict V) = exitJoint p m V U :=
  eq_exitJoint hQ
    (prescription_restrict (locallyIntegrableOn_of_proper hU) (exitJoint_spec hO) hV.1 hVO)

end Exit

/-! ### The local field modulo `r` -/

/-- Restriction of a class of fields. -/
def partMap (r : ℝ) (hVU : V ≤ U) : ModField U r → ModField V r :=
  Quot.map (restrictField V) fun h k ⟨j, hj⟩ => ⟨j, by
    rw [hj]
    refine N25_2.fld_ext fun φ => ?_
    have hc : ∀ W : Window, LocallyIntegrableOn (fun _ : ℂ => (j : ℝ) * r) (points W) := fun W =>
      (locallyIntegrable_const _).locallyIntegrableOn _
    have e1 : shift h (j * r) (asTest U φ) = h (asTest U φ) + regular U (fun _ => j * r) (asTest U φ) :=
      rfl
    have e2 : shift (restrictField V h) (j * r) φ =
        restrictField V h φ + regular V (fun _ => j * r) φ := rfl
    rw [N2_3R.restrictField_apply hVU, e1, e2, N2_3R.restrictField_apply hVU,
      N25_2.regular_apply (hc U), N25_2.regular_apply (hc V)]
    congr 2
    funext z
    rw [N2_3R.asTest_eq hVU]
    simp [N2_3R.incl, TestFunction.monoCLM_apply, hVU]⟩

theorem measurable_reduceField (r : ℝ) : Measurable (reduceField (U := U) r) := fun _ hs => hs

theorem partMap_reduce (r : ℝ) (hVU : V ≤ U) (h : Fld U) :
    partMap r hVU (reduceField r h) = reduceField r (restrictField V h) := rfl

theorem measurable_partMap (r : ℝ) (hVU : V ≤ U) : Measurable (partMap r hVU) := by
  intro s hs
  show MeasurableSet (reduceField r ⁻¹' (partMap r hVU ⁻¹' s))
  exact (N2_3R.measurable_restrictField hVU) ((measurable_reduceField r) hs)

/-! ### The two exit theorems -/

theorem noLift_same {e : PlaneRay} {T : ℝ} : (e.noLift T).η = (e.absolute T).η := rfl

theorem exitPath_congr {a b : PlaneRay} (hT : a.exitTime V = b.exitTime V)
    (h : EqOn a.η b.η (Iic (a.exitTime V))) : a.exitPath V = b.exitPath V := by
  unfold PlaneRay.exitPath PlaneRay.prefixTo
  refine N17_2Chart.ofFun_congr fun u => ?_
  by_cases hu : (u : ℝ) ≤ 0
  · simp only [hu, ite_true]
  · simp only [hu, ite_false]
    have h1 : Real.log u ≤ 0 := Real.log_nonpos u.2.1 u.2.2
    rw [← hT, h (mem_Iic.2 (by linarith))]

/-- The stopped trace is read from the unlifted stopped ray. -/
theorem exitCurve_noLift {e : PlaneRay} (hs : e ∈ Starts) (hl : Leaves V e) :
    exitCurve V (e.noLift (e.exitTime V)) = e.exitPath V := by
  have hsp : EqOn e.η (e.noLift (e.exitTime V)).η (Iic (e.exitTime V)) :=
    (SamePast.absolute e _).η
  have h1 : (e.noLift (e.exitTime V)).exitTime V = e.exitTime V := by
    show (e.absolute (e.exitTime V)).exitTime V = e.exitTime V
    exact exitTime_congr (SamePast.absolute e (e.exitTime V)) hl le_rfl
  have h2 : e.noLift (e.exitTime V) ∈ Starts := by
    refine starts_of (good_noLift hs.1 _) ?_
    exact (Starts.tendsto hs).congr' (by
      filter_upwards [eventually_le_atBot (e.exitTime V)] with s hs using hsp hs)
  rw [exitCurve_eq V h2]
  exact (exitPath_congr h1.symm hsp).symm

theorem aemeasurable_exitTime {P : Measure PlaneRay} (h : ∀ᵐ e ∂P, e ∈ Good) (V : Window) :
    AEMeasurable (fun e : PlaneRay => e.exitTime V) P :=
  ⟨onGood fun e => e.exitTime V, measurable_onGood (measurable_exitTime V),
    h.mono fun e he => (onGood_eq (f := fun e : PlaneRay => e.exitTime V) (e := e) he).symm⟩

theorem aemeasurable_localRead (hO : O ≤ U) {J : Measure (ExitPair U)}
    (h : ∀ᵐ x ∂J, x.1 ∈ Good) : AEMeasurable (localRead p V O) J := by
  have h' : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 h
  exact (((measurable_reduceField _).comp ((N2_3R.measurable_restrictField hO).comp
    measurable_snd)).aemeasurable).prodMk
    ((aemeasurable_noLift h' (aemeasurable_exitTime h' V)).comp_measurable measurable_fst)

theorem measurable_part {r : ℝ} (hr : 0 < r) (O : Window) :
    Measurable fun x : WPField r => x.part O :=
  (measurable_reduceField r).comp ((N2_3R.measurable_restrictField le_top).comp
    (N21_2.measurable_rep hr))

section Plane

variable (hp : p.good) (hent : (entrance p).map Prod.fst = p.rayLaw)
include hp hent

theorem ae_entrance_starts : ∀ᵐ x ∂entrance p, x.1 ∈ Starts ∧ x.1.generated ∧ Continuous x.1.X ∧
    ∀ V U : Window, insideCompactly V U → ∃ s, x.1.η s ∉ points V := by
  have h := ae_rayLaw_starts hp
  rw [← hent] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem aemeasurable_planeRead : AEMeasurable (planeRead p V O) (entrance p) := by
  have h' : ∀ᵐ e ∂(entrance p).map Prod.fst, e ∈ Good := by
    rw [hent]; exact (ae_rayLaw_starts hp).mono fun _ h => h.1.1
  exact (((measurable_part (N21_2.seed_r_pos hp) O).comp measurable_snd).aemeasurable).prodMk
    ((aemeasurable_noLift h' (aemeasurable_exitTime h' V)).comp_measurable measurable_fst)

/-- **The comparison of the local field and the stopped trace.** -/
theorem exit_transfer_of_core (hV : exitWindow V U) (hO : exitWindow O U)
    (hE : ExistsExit p U m V O) (hQ : UniqueExit p U m V) :
    (exitJoint p m V U).map (fun x : ExitPair U =>
        (reduceField p.r (restrictField O x.2), x.1.exitPath V)) ≪
      (entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V)) := by
  obtain ⟨J, hJ, hac⟩ := hE
  rw [← eq_exitJoint hQ hJ]
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hG : Measurable fun z : ModField O p.r × PlaneRay => (z.1, exitCurve V z.2) :=
    measurable_fst.prodMk ((measurable_exitCurve V).comp measurable_snd)
  have h := hac.map hG
  rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable
      (aemeasurable_localRead hOU (ae_good hJ)),
    AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (aemeasurable_planeRead hp hent)] at h
  convert h using 1
  · refine Measure.map_congr ((ae_adm hJ).mono fun x hx => ?_)
    exact Prod.ext rfl (exitCurve_noLift (starts_of hx.good hx.tendsto) hx.leaves).symm
  · refine Measure.map_congr ((ae_entrance_starts hp hent).mono fun x hx => ?_)
    exact Prod.ext rfl (exitCurve_noLift hx.1
      (leaves_of hV.1 (Starts.tendsto hx.1) hx.1.1.2.1 (hx.2.2.2 V U hV.2.2))).symm

/-- **The comparison of the stopped tips.** -/
theorem exit_tilt_of_core (hO : exitWindow O U)
    (hE : ExistsExit p U m V O) (hQ : UniqueExit p U m V) :
    (exitJoint p m V U).map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η := by
  obtain ⟨J, hJ, hac⟩ := hE
  rw [← eq_exitJoint hQ hJ]
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hG : Measurable fun z : ModField O p.r × PlaneRay => z.2.η :=
    N20_0.measurable_planeη.comp measurable_snd
  have h := hac.map hG
  rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable
      (aemeasurable_localRead hOU (ae_good hJ)),
    AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (aemeasurable_planeRead hp hent)] at h
  have h' : ∀ᵐ e ∂(entrance p).map Prod.fst, e ∈ Good := by
    rw [hent]; exact (ae_rayLaw_starts hp).mono fun _ h => h.1.1
  have hm : AEMeasurable (fun e : PlaneRay => (e.exitRay V).η) ((entrance p).map Prod.fst) :=
    (N20_0.measurable_planeη.comp (measurable_onGood (measurable_exitRay V))).aemeasurable.congr
      (h'.mono fun e he => by
        show (onGood (fun e => e.exitRay V) e).η = _
        rw [onGood_eq he])
  rw [← hent, AEMeasurable.map_map_of_aemeasurable hm measurable_fst.aemeasurable]
  convert h using 1
  · refine Measure.map_congr ((ae_adm hJ).mono fun x hx => ?_)
    show x.1.η = (x.1.absolute (x.1.exitTime V)).η
    rw [hx.fixed]
  · rfl

end Plane

/-! ### Node 22.1 from the core facts -/

theorem maximal_spec (hU : properData U m) (hE : ∀ V, exitWindow V U →
      ∃ J : Measure (ExitPair U), ExitPrescription p m V J)
    (hQ : ∀ V, exitWindow V U → UniqueExit p U m V) {W : ℕ → Window} (hW : Exhausts U W) :
    ∃! J, Maximal p U m W J := by
  refine existsUnique_maximal_of (J := fun i => exitJoint p m (W i) U) hW (fun i => ?_)
    (fun i => ae_adm (exitJoint_spec (hE _ (hW.1 i).1))) fun i => ?_
  · exact (exitJoint_spec (hE _ (hW.1 i).1)).1.1
  · exact exitJoint_restrict hU (hQ _ (hW.1 i).1) (hW.1 i).1 (hE _ (hW.1 (i + 1)).1)
      (exhausts_mono hW i.le_succ)

theorem properGraph_of (hU : properData U m) (hE : ∀ V, exitWindow V U →
      ∃ J : Measure (ExitPair U), ExitPrescription p m V J)
    (hQ : ∀ V, exitWindow V U → UniqueExit p U m V)
    (hG : ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U) :
    ProperGraph p U m := by
  have hW : Exhausts U (exhauster U) := Classical.epsilon_spec (exists_exhausts_of_proper hU)
  have hM : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (maximal_spec hU hE hQ hW).exists
  refine ⟨((measurable_reduceField p.r).comp measurable_snd).aemeasurable, ?_⟩
  choose _ f hf hfe using fun i => hG _ _ (hW.1 i).1 (hW.1 (i + 1)).1 (hW.1 i).2
  have hle : ∀ i, exhauster U i ≤ U := fun i => subset_closure.trans (hW.1 i).1.2.2.2
  refine ⟨fun h i => f i (partMap p.r (hle (i + 1)) h),
    measurable_pi_iff.2 fun i => (hf i).comp (measurable_partMap p.r (hle (i + 1))), ?_⟩
  have h1 : ∀ᵐ x ∂maximal p U m, ∀ i,
      f i (reduceField p.r (restrictField (exhauster U (i + 1)) x.2)) =
        (x.1 i).exitPath (exhauster U i) := ae_all_iff.2 fun i => by
    have h2 := hfe i
    rw [← (hM.2.2 i).2] at h2
    exact ae_of_ae_map (hM.2.2 i).1 h2
  filter_upwards [h1] with x hx
  funext i
  exact hx i

/-- **Node 22.1 from the three core facts.** -/
theorem n22_1_of_core (hU : properData U m)
    (hE : ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExistsExit p U m V O)
    (hQ : ∀ V, exitWindow V U → UniqueExit p U m V)
    (hG : ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → GraphExit p U m V O) :
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m) := by
  have hE' : ∀ V, exitWindow V U → ∃ J : Measure (ExitPair U), ExitPrescription p m V J :=
    fun V hV => by
      obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
      obtain ⟨J, hJ, -⟩ := hE V O hV hO hVO
      exact ⟨J, hJ⟩
  refine ⟨fun V hV => ⟨?_, fun τ hτ => ?_, fun O hO hVO => ⟨⟨?_, ?_⟩, hG V O hV hO hVO⟩⟩,
    exists_exhausts_of_proper hU, fun W hW => maximal_spec hU hE' hQ hW, fun hp =>
      properGraph_of hU hE' hQ fun V O hV hO hVO => hG V O hV hO hVO hp⟩
  · obtain ⟨J, hJ⟩ := hE' V hV
    exact ⟨J, hJ, fun J' hJ' => hQ V hV _ _ hJ' hJ⟩
  · have hJ := exitJoint_spec (hE' V hV)
    have := hJ.1.1
    exact posterior_of (ae_good hJ) hτ.1.1
  · exact aemeasurable_exitRestrict (ae_good (exitJoint_spec (hE' O hO))) V
  · exact exitJoint_restrict hU (hQ V hV) hV (hE' O hO) (subset_closure.trans hVO.2)

end IGBlueprint.Lib.N22_1Fin
