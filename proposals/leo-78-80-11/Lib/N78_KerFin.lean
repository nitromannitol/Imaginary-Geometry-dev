import IGBlueprint.Lib.N78_KerFinRay
import IGBlueprint.Lib.N78_TrlFinChe
import IGBlueprint.Lib.N78_TrlFinRay
import IGBlueprint.Lib.N78_TrlFinObs
import IGBlueprint.Lib.N56_3Fin

/-!
# Node 78.1: the kernel of the two auxiliary rays, and the experiment can be sampled

`aux_kernel`, `source_exists`: the words of the other group (`open-pieces/78.1/BaseMeasurable.lean` and `MovingLaw.lean`).
The seed of an auxiliary ray is at height one in the chart of its lens. So the ray law depends on the pair only through the
real part of the seed, and measurably so (`law_eq`, from `N78_KerFinRay`). The seed is measurable in the pair on the null
measurable set where the lens exists (`seedMeas`, `lensMeas`). All is done for the codes of the rays, which form a standard
Borel space; so the same kernel gives the sample (`exists_codes`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_KerFin

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N22_1Fin

/-- The code of the default ray. -/
def s0 : Codes := fun _ => rayCode default

theorem dec_s0 : dec s0 = default := funext fun _ =>
  rayDecode_rayCode ⟨continuous_const, continuous_const, continuous_const⟩

theorem maximal_window {q : Seed} {W W' : Window} (h : W = W') (m : ℂ → ℝ) :
    (maximal q W m).map Prod.fst = (maximal q W' m).map Prod.fst := by subst h; rfl

theorem lens_add (L R c : ℝ) (z : ℂ) : lensMean (L + c) (R + c) z = lensMean L R z + c := by
  unfold lensMean; ring

theorem measurable_lens (L R : ℝ) : Measurable (lensMean L R) :=
  measurable_const.add (measurable_const.mul (Complex.measurable_arg.div_const π))

/-- **The law of the ray is a measurable function of the real part of the seed.** -/
theorem law_eq {p : PairParameters} (hp : p.good) (e : Exp) (j : Bool) :
    ∃ G : ℝ → Measure Codes, Measurable G ∧ (∀ t, IsProbabilityMeasure (G t)) ∧
      ∀ x, (∃ l, lensProp e x j l) → auxLaw p e x j = (G (chartSeed e x j).re).map dec := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  set L := bankL p (e.side j) with hL
  set R := bankR p (e.side j) with hR
  set c := rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ with hc
  let m : ℝ → ℂ → ℝ := fun t w => lensMean (L + c) (R + c) (w + ((t : ℂ) + Complex.I))
  have hm : Measurable fun y : ℝ × ℂ => m y.1 y.2 := (measurable_lens _ _).comp
    (measurable_snd.add ((Complex.measurable_ofReal.comp measurable_fst).add measurable_const))
  have him : ∀ t : ℝ, ((t : ℂ) + Complex.I).im = 1 := fun t => by simp
  have hpr : ∀ t, properData W0 (m t) := fun t => by
    have h1 : ((t : ℂ) + Complex.I) ∈ H := show 0 < ((t : ℂ) + Complex.I).im by rw [him]; exact one_pos
    have h2 := N25_6Fin.proper_around (m := lensMean (L + c) (R + c)) (fun z hz => RayW.lens_harmonicAt _ _ hz) h1
    rw [around_height (him t)] at h2
    exact h2
  obtain ⟨G, hG, hGp, h⟩ := exists_family hk hm hpr
  refine ⟨G, hG, hGp, fun x hx => ?_⟩
  set u := chartSeed e x j with hu
  have hu1 : u.im = 1 := seed_height hx
  have hue : u = (u.re : ℂ) + Complex.I := Complex.ext (by simp) (by simp [hu1])
  have hflow : flowRayLaw p e x j = (G u.re).map dec := by
    rw [← h u.re]
    have e1 : (fun w => lensMean L R (w + u) + c) = m u.re := by
      funext w
      show _ = lensMean (L + c) (R + c) (w + ((u.re : ℂ) + Complex.I))
      rw [← hue, lens_add]
    show (maximal (Seed.flow p.q 0 0) (around hWin u) (fun w => lensMean L R (w + u) + c)).map Prod.fst = _
    rw [e1]
    exact maximal_window (around_height hu1) _
  have := hGp u.re
  have hprob : IsProbabilityMeasure (flowRayLaw p e x j) := by
    rw [hflow]; exact (Measure.isProbabilityMeasure_map_iff measurable_dec.aemeasurable).2 inferInstance
  rw [← hflow]
  unfold auxLaw
  exact ite_eq_left ⟨hx, hprob⟩

/-- The kernel of one coded ray. -/
theorem exists_one {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P)
    (e : Exp) (j : Bool) : ∃ κ : Kernel DirectedPair Codes, IsMarkovKernel κ ∧
      ∀ᵐ x ∂P, auxLaw p e x j = (κ x).map dec := by
  obtain ⟨G, hG, hGp, h⟩ := law_eq hp e j
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hA
  have hAn : NullMeasurableSet A P := lensMeas p P hp hP e j
  have hs : AEMeasurable (fun x => chartSeed e x j) (P.restrict A) := seedMeas p P hp hP e j
  set s := hs.mk with hsd
  set A' := toMeasurable P A with hA'
  have hAA : A' =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hN : Measurable fun x => if x ∈ A' then G (s x).re else Measure.dirac s0 :=
    Measurable.ite (measurableSet_toMeasurable _ _) (hG.comp (Complex.measurable_re.comp hs.measurable_mk))
      measurable_const
  refine ⟨⟨_, hN⟩, ⟨fun x => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if x ∈ A' then G (s x).re else Measure.dirac s0)
    split_ifs
    · exact hGp _
    · infer_instance
  · filter_upwards [hAA.mem_iff, (ae_restrict_iff'₀ hAn).1 hs.ae_eq_mk] with x h1 h2
    show auxLaw p e x j = (if x ∈ A' then G (s x).re else Measure.dirac s0).map dec
    by_cases hx : x ∈ A
    · rw [ite_eq_left (h1.2 hx), h x hx, h2 hx]
    · rw [ite_eq_right fun h3 => hx (h1.1 h3), Measure.map_dirac' measurable_dec, dec_s0]
      unfold auxLaw
      exact ite_eq_right fun h3 => hx h3.1

/-- **The kernel of the two coded rays.** -/
theorem exists_codes {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P)
    (e : Exp) : ∃ κ : Kernel DirectedPair (Codes × Codes), IsMarkovKernel κ ∧
      ∀ᵐ x ∂P, (κ x).map (Prod.map dec dec) = (auxLaw p e x false).prod (auxLaw p e x true) := by
  obtain ⟨κ₁, i₁, h₁⟩ := exists_one hp hP e false
  obtain ⟨κ₂, i₂, h₂⟩ := exists_one hp hP e true
  refine ⟨κ₁ ×ₖ κ₂, inferInstance, ?_⟩
  filter_upwards [h₁, h₂] with x a b
  rw [Kernel.prod_apply, a, b, Measure.map_prod_map _ _ measurable_dec measurable_dec]

theorem measurable_dec2 : Measurable (Prod.map dec dec) := measurable_dec.prodMap measurable_dec

end IGBlueprint.Lib.N78_KerFin

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_KerFin

theorem kernelExists : KernelExists := by
  intro p P hp hP e
  obtain ⟨κ, hκ, h⟩ := exists_codes hp hP e
  refine ⟨κ.map (Prod.map dec dec), Kernel.IsMarkovKernel.map κ measurable_dec2, ?_⟩
  filter_upwards [h] with x hx
  rw [Kernel.map_apply _ measurable_dec2, hx]

section
variable (p : PairParameters) (P : Measure DirectedPair)

set_option linter.unusedVariables false in
/-- E6a. -/
theorem aux_kernel (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (e : Exp) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) :=
  kernelExists p P hp hP e

end

set_option linter.unusedVariables false in
/-- E3a. The experiment can be sampled. A member: the paths and one uniform variable, the two rays a measurable
function of them with the laws `auxLaw` (the flow rays of 24.x in the two lens charts, independent). -/
theorem source_exists (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) : Nonempty (Source p J e) := by
  subst hJ
  have : IsProbabilityMeasure J := hP.1
  obtain ⟨κ, hκ, h⟩ := exists_codes hp hP e
  have i0 : StandardBorelSpace Curve := IGBlueprint.Lib.N56_3Fin.borel_curve
  have i1 : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  have i2 : Nonempty DirectedPair := ⟨(default, default)⟩
  refine ⟨Source.ofPairs (J ⊗ₘ κ) Prod.fst (fun ω => Prod.map dec dec ω.2) measurable_fst.aemeasurable
    (measurable_dec2.comp measurable_snd).aemeasurable (Measure.fst_compProd J κ) fun B C hB hC => ?_⟩
  have e1 : {ω : DirectedPair × (Codes × Codes) | ω.1 ∈ B ∧ Prod.map dec dec ω.2 ∈ C} =
      B ×ˢ (Prod.map dec dec ⁻¹' C) := rfl
  rw [e1, Measure.compProd_apply_prod hB (measurable_dec2 hC)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with x hx
  rw [← hx, Measure.map_apply measurable_dec2 hC]

end IGBlueprint.E3
