import IGBlueprint.Lib.N78_BaxRay
import IGBlueprint.Lib.N78_TrlFin

/-!
# 78.1, `AuxReads`: the ray facts for the auxiliaries of a sample
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint IGBlueprint.E3 IGBlueprint.E3.RayW

/-- The window of the flow rays; it is the same for all seeds of height one. -/
def Wd : Window := around hWin Complex.I

/-- **What is used of an auxiliary ray.** -/
structure RayOk (γ : Ray) : Prop where
  good : γ ∈ RayW.Good
  fine : N28_2Fin.Fine Wd γ
  banks : ∀ n, ∀ t ≤ Ray.endTime Wd γ n, (γ n).atTip t ∧ ((γ n).freshTip t → (γ n).banksAt t)

theorem flow_nice {p : PairParameters} (hp : p.good) (L R c : ℝ) {u : ℂ} (huH : u ∈ H) (hu : u.im = 1) :
    ∀ᵐ γ ∂(maximal (Seed.flow p.q 0 0) (around hWin u) (fun w => lensMean L R (w+u) + c)).map Prod.fst,
      γ ∈ Nice (Seed.flow p.q 0 0) (exhauster Wd) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hp0 : (Seed.flow p.q 0 0).good := N25_6Fin.good_flow hk
  set b := steps (L+c) (R+c) with hbdef
  have hb : b.valid := steps_valid _ _
  have hmean : ∀ w ∈ points (around hWin u), (fun w => lensMean L R (w+u) + c) w = b.mean (w+u) := by
    intro w hw
    rw [steps_mean _ _ (N25_6Fin.mem_around_hWin.1 hw)]
    unfold lensMean
    ring
  rw [maximal_congr (p := Seed.flow p.q 0 0) hmean]
  have h := ae_nice hp0 hk.2 (N25_6Fin.proper_steps hb huH)
  have e : around hWin u = Wd := around_height hu
  simpa only [e] using h

theorem exhausts_Wd {p : PairParameters} (hp : p.good) : Exhausts Wd (exhauster Wd) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  exact N25_6Fin.exhausts_spec (@IGBlueprint.n22_1) (N25_6Fin.good_flow hk)
    (N25_6Fin.proper_steps (steps_valid 0 0) (show Complex.I ∈ H by show 0 < Complex.I.im; simp))

theorem ae_nice_kernel (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)) (s : Setting p P e κ) (j : Bool) :
    ∀ᵐ q ∂(P ⊗ₘ κ), (∃ l, lensProp e q.1 j l) → rayOf q.2 j ∈ Nice (Seed.flow p.q 0 0) (exhauster Wd) := by
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  set G := Nice (Seed.flow p.q 0 0) (exhauster Wd) with hG
  have hGm : MeasurableSet G := measurableSet_nice _ _
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hAn : NullMeasurableSet A P := lensMeas p P s.good s.resampling e j
  set A' := toMeasurable P A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : A' =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hTm : MeasurableSet {q : DirectedPair × (Ray × Ray) | q.1 ∈ A' → rayOf q.2 j ∈ G} := by
    have e1 : {q : DirectedPair × (Ray × Ray) | q.1 ∈ A' → rayOf q.2 j ∈ G} =
        (Prod.fst ⁻¹' A')ᶜ ∪ (fun q => rayOf q.2 j) ⁻¹' G := by
      ext q
      exact imp_iff_not_or
    rw [e1]
    exact (measurable_fst hA'm).compl.union (measurable_rayOf j hGm)
  have h : ∀ᵐ q ∂(P ⊗ₘ κ), q.1 ∈ A' → rayOf q.2 j ∈ G := by
    rw [Measure.ae_compProd_iff hTm]
    filter_upwards [s.law, hAA'.mem_iff] with x hx hxA
    by_cases h : x ∈ A'
    swap
    · exact ae_of_all _ fun _ h' => absurd h' h
    have hA : ∃ l, lensProp e x j l := hxA.1 h
    have hprob := flow_good N78_TrlFin.halfRayConv s.good (bankL p (e.side j)) (bankR p (e.side j))
      (rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ) (seed_mem hA) (seed_height hA)
    have hfl := flow_nice s.good (bankL p (e.side j)) (bankR p (e.side j))
      (rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ) (seed_mem hA) (seed_height hA)
    have hlaw : auxLaw p e x j = flowRayLaw p e x j := by
      unfold auxLaw
      rw [ite_eq_left ⟨hA, hprob.1⟩]
    have hpr : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := by
      intro i
      unfold auxLaw
      split_ifs with hh
      · exact hh.2
      · infer_instance
    have := hpr false
    have := hpr true
    have h1 : ∀ᵐ γ ∂auxLaw p e x j, γ ∈ G := by
      rw [hlaw]
      exact hfl
    have h2 : ∀ᵐ γ ∂κ x, rayOf γ j ∈ G := by
      rw [hx]
      cases j
      · exact Measure.quasiMeasurePreserving_fst.ae h1
      · exact Measure.quasiMeasurePreserving_snd.ae h1
    exact h2.mono fun _ h3 _ => h3
  exact h.mono fun q hq hl => hq (subset_toMeasurable P A hl)

/-- **The rays of a sample.** -/
theorem ae_rayOk {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {e : Exp} (S : Source p P e) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → ∀ j, RayOk (rayOf (S.Γ ω) j) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := kernel_of_source N78_TrlFin.halfRayConv hp S
  have s : Setting p P e κ := ⟨hp, hP, hκm, hκ⟩
  have h : ∀ᵐ q ∂(P ⊗ₘ κ), ∀ j, (∃ l, lensProp e q.1 j l) → RayOk (rayOf q.2 j) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [ae_nice_kernel p P e κ s j, ae_good lensMeas N78_TrlFin.halfRayConv p P e κ s j] with q h1 h2 hl
    have h3 := fine_of_nice (exhausts_Wd hp) (h1 hl)
    exact ⟨h2 hl, h3.1, h3.2⟩
  rw [← source_law S hκ] at h
  filter_upwards [ae_of_ae_map (S.hX.prodMk S.hΓ) h] with ω h1 hB j
  exact h1 j (hB.2.2.2.2.2.2.1 j).1

end IGBlueprint.Lib.N78_Bax
