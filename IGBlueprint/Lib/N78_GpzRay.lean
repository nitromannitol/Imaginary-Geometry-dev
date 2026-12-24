import IGBlueprint.Lib.N27_1FinRdF
import IGBlueprint.Lib.N27_5FinKer
import IGBlueprint.Lib.N78_BonRay
import IGBlueprint.Lib.N78_TrlFinChe

/-!
# 78.1, `GapZero`: one Borel set of regular rays for all seeds

The rays of the auxiliaries have uncountably many laws (one for each pair). The stopped rays of any two of them have the same null sets (`stage_null`), so
one Borel set `Reg` of rays in the class `Nice` of 27.1 carries all these laws (`flow_reg`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Gpz
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_1Fin (Nice exh_V₀ prop_V₀)

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-- **The null sets of the stopped ray do not depend on the mean.** -/
theorem stage_null {p : Seed} (hp : p.good) {U V : Window} {m m' : ℂ → ℝ} (hU : properData U m) (hU' : properData U m') (hV : exitWindow V U)
    {R : PlaneRay → Prop} (h : ∀ᵐ x ∂exitJoint p m V U, R x.1) : ∀ᵐ x ∂exitJoint p m' V U, R x.1 := by
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  obtain ⟨T, M₁, S⟩ := exists_setup hp hU hV.1 hO.2.2 hVO
  obtain ⟨T', M₁', S'⟩ := exists_setup hp hU' hV.1 hO.2.2 hVO
  have h1 : N27_3K8.RefAe p V O fun _ e => R e := by
    refine N27_3K8.lower_Q S (S.of_law (R := fun y => R y.1) ?_)
    rw [eq_exitJoint (uniqueExit p hp _ _ hU V hV) S.prescription]
    exact h
  have h2 : ∀ᵐ y ∂S'.law, R y.1 := S'.ae_law (N27_3K8.upper_Q S' h1)
  rwa [eq_exitJoint (uniqueExit p hp _ _ hU' V hV) S'.prescription] at h2

/-! ### The set -/

/-- What is asked of the stage in the window `V`. -/
def Stage (q : ℝ) (V : Window) (e : PlaneRay) : Prop := Adm (Seed.flow q 0 0) V e ∧ e.ordinaryTo (e.exitTime V)

theorem ae_stage {q : ℝ} (hk : flowing q) {m : ℂ → ℝ} (hU : properData Vw m) (n : ℕ) :
    ∀ᵐ x ∂exitJoint (Seed.flow q 0 0) m (exhauster Vw n) Vw, Stage q (exhauster Vw n) x.1 := by
  have hp := N25_6Fin.good_flow hk
  have hV := (exh_V₀.1 n).1
  filter_upwards [ae_adm (N27_5Fin.joint_pres hp hU hV), (IGBlueprint.n23_1 _ hp hk.2).2.1 _ _ _ hU hV] with x h1 h2
  exact ⟨h1, h2⟩

theorem exists_stage {q : ℝ} (hk : flowing q) (n : ℕ) : ∃ S : Set PlaneRay, MeasurableSet S ∧ (∀ e ∈ S, Stage q (exhauster Vw n) e) ∧
    ∀ m : ℂ → ℝ, properData Vw m → ∀ᵐ x ∂exitJoint (Seed.flow q 0 0) m (exhauster Vw n) Vw, x.1 ∈ S := by
  have hp := N25_6Fin.good_flow hk
  have hV := (exh_V₀.1 n).1
  have h0 := prop_V₀ 0
  have hJ := N27_5Fin.joint_pres hp h0 hV
  have := hJ.1.1
  obtain ⟨S, hS, hm, hs⟩ := (ae_map_fst (ae_good hJ) (ae_stage hk h0 n)).exists_measurable_mem
  exact ⟨S, hm, hs, fun m hU => stage_null hp h0 hU hV (R := fun e => e ∈ S) (ae_of_ae_map measurable_fst.aemeasurable hS)⟩

/-- The Borel set of the stage `n`. -/
def stageSet (q : ℝ) (n : ℕ) : Set PlaneRay := Classical.epsilon fun S => MeasurableSet S ∧ (∀ e ∈ S, Stage q (exhauster Vw n) e) ∧
    ∀ m : ℂ → ℝ, properData Vw m → ∀ᵐ x ∂exitJoint (Seed.flow q 0 0) m (exhauster Vw n) Vw, x.1 ∈ S

theorem stageSet_spec {q : ℝ} (hk : flowing q) (n : ℕ) : MeasurableSet (stageSet q n) ∧ (∀ e ∈ stageSet q n, Stage q (exhauster Vw n) e) ∧
    ∀ m : ℂ → ℝ, properData Vw m → ∀ᵐ x ∂exitJoint (Seed.flow q 0 0) m (exhauster Vw n) Vw, x.1 ∈ stageSet q n :=
  Classical.epsilon_spec (exists_stage hk n)

/-- The ray at the exit, a measurable version. -/
def exR (V : Window) (e : PlaneRay) : PlaneRay := onGood (fun e => e.exitRay V) e

/-- The regular rays. -/
def Reg (q : ℝ) : Set Ray := {γ | (∀ n, γ n ∈ stageSet q n) ∧ (∀ n, γ n ∈ Good) ∧
  ∀ n, rayCode (exR (exhauster Vw n) (γ (n+1))) = rayCode (γ n)}

theorem measurableSet_reg {q : ℝ} (hk : flowing q) : MeasurableSet (Reg q) := by
  have hR : ∀ V, Measurable (exR V) := fun V => measurable_onGood (measurable_exitRay V)
  have hc : ∀ n, Measurable fun γ : Ray => γ n := fun n => measurable_pi_apply n
  refine N78_Bon.meas_and (N78_Bon.meas_all fun n => hc n (stageSet_spec hk n).1) (N78_Bon.meas_and
    (N78_Bon.meas_all fun n => hc n measurableSet_good) (N78_Bon.meas_all fun n => ?_))
  exact measurableSet_eq_fun (measurable_rayCode.comp ((hR _).comp (hc (n+1)))) (measurable_rayCode.comp (hc n))

theorem reg_nice {q : ℝ} (hk : flowing q) {γ : Ray} (h : γ ∈ Reg q) : Nice Vw γ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hst := fun n => (stageSet_spec hk n).2.1 _ (h1 n)
  have hc : Ray.consistent (exhauster Vw) γ := fun n => by
    have b := h3 n
    have e3 : exR (exhauster Vw n) (γ (n+1)) = (γ (n+1)).exitRay (exhauster Vw n) := onGood_eq (f := fun e => e.exitRay (exhauster Vw n)) (h2 (n+1))
    have hg : (γ (n+1)).exitRay (exhauster Vw n) ∈ Good := good_absolute (h2 (n+1)) _
    rw [e3] at b
    exact ⟨(hst n).1.1, by rw [← rayDecode_rayCode hg, b, rayDecode_rayCode (h2 n)]⟩
  exact ⟨⟨N28_2Fin.walks_of_rg ⟨exh_V₀, fun n => (hst n).1, hc⟩, fun n => (hst n).2, exh_V₀.2⟩, h2⟩

theorem maximal_reg {q : ℝ} (hk : flowing q) {m : ℂ → ℝ} (hU : properData Vw m) :
    ∀ᵐ x ∂maximal (Seed.flow q 0 0) Vw m, x.1 ∈ Reg q := by
  have hp := N25_6Fin.good_flow hk
  have hE := exitLaws_of N30_2Fin.h22 hp hU
  have h1 : ∀ n, ∀ᵐ x ∂maximal (Seed.flow q 0 0) Vw m, x.1 n ∈ stageSet q n ∧ x.1 n ∈ Good := fun n => by
    have h2 := ((stageSet_spec hk n).2.2 m hU).and (ae_good (hE.pres _ (exh_V₀.1 n).1))
    rw [← (hE.max.2.2 n).2] at h2
    exact ae_of_ae_map (hE.max.2.2 n).1 h2
  filter_upwards [ae_all_iff.2 h1, hE.max.2.1] with x h2 h3
  refine ⟨fun n => (h2 n).1, fun n => (h2 n).2, fun n => ?_⟩
  unfold exR
  rw [onGood_eq (f := fun e => e.exitRay (exhauster Vw n)) (h2 (n+1)).2, (h3 n).2]

/-! ### The auxiliaries -/

/-- **The law of the flow ray of each pair lives on the one set.** -/
theorem flow_reg {p : PairParameters} (hp : p.good) {e : Exp} {x : DirectedPair} {j : Bool} (h : ∃ l, lensProp e x j l) :
    ∀ᵐ γ ∂flowRayLaw p e x j, γ ∈ Reg p.q := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hu := seed_height h
  have huH : chartSeed e x j ∈ H := by show 0 < (chartSeed e x j).im; rw [hu]; exact one_pos
  set c := rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ with hc
  set M : ℂ → ℝ := fun w => lensMean (bankL p (e.side j)) (bankR p (e.side j)) w + c with hM
  have hH : Harmonic H M := fun z hz => (RayW.lens_harmonicAt _ _ hz).add (InnerProductSpace.harmonicAt_const c)
  have hU := N25_6Fin.proper_around hH huH
  have key : ∀ V : Window, V = Vw → properData V (fun w => M (w + chartSeed e x j)) →
      ∀ᵐ γ ∂(maximal (Seed.flow p.q 0 0) V (fun w => M (w + chartSeed e x j))).map Prod.fst, γ ∈ Reg p.q := by
    rintro _ rfl hV
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_reg hk)).2 (maximal_reg hk hV)
  exact key _ (around_height hu) hU

/-- A Borel set of rays which carries the law of each pair carries the auxiliaries. -/
theorem ae_rays {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) (j : Bool)
    {G : Set Ray} (hG : MeasurableSet G) (h : ∀ x, (∃ l, lensProp e x j l) → ∀ᵐ γ ∂flowRayLaw p e x j, γ ∈ G) :
    ∀ᵐ q ∂(P ⊗ₘ κ), (∃ l, lensProp e q.1 j l) → rayOf q.2 j ∈ G := by
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hAn : NullMeasurableSet A P := lensMeas p P s.good s.resampling e j
  have hA'm : MeasurableSet (toMeasurable P A) := measurableSet_toMeasurable _ _
  have hAA' : toMeasurable P A =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hTm : MeasurableSet {q : DirectedPair × (Ray × Ray) | q.1 ∈ toMeasurable P A → rayOf q.2 j ∈ G} :=
    N78_Bon.meas_imp (measurable_fst hA'm) (measurable_rayOf j hG)
  have h1 : ∀ᵐ q ∂(P ⊗ₘ κ), q.1 ∈ toMeasurable P A → rayOf q.2 j ∈ G := by
    rw [Measure.ae_compProd_iff hTm]
    filter_upwards [s.law, hAA'.mem_iff] with x hx hxA
    by_cases hc : x ∈ toMeasurable P A
    swap
    · exact ae_of_all _ fun _ h' => absurd h' hc
    have hl : ∃ l, lensProp e x j l := hxA.1 hc
    have hprob : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := by
      intro i
      unfold auxLaw
      split_ifs with hh
      · exact hh.2
      · infer_instance
    have := hprob false
    have := hprob true
    have h3 : ∀ᵐ γ ∂auxLaw p e x j, γ ∈ G := by
      unfold auxLaw
      rw [ite_eq_left ⟨hl, N78_Bon.flow_prob s.good hl⟩]
      exact h x hl
    have h4 : ∀ᵐ γ ∂κ x, rayOf γ j ∈ G := by
      rw [hx]
      cases j
      · exact Measure.quasiMeasurePreserving_fst.ae h3
      · exact Measure.quasiMeasurePreserving_snd.ae h3
    exact h4.mono fun _ h5 _ => h5
  exact h1.mono fun q hq hl => hq (subset_toMeasurable P A hl)

end IGBlueprint.Lib.N78_Gpz
