import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N21_2Canonical
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_2FinFiber

/-!
# The plane ray stopped at an exit is read from its exit path

Almost every ray of a flow of the plane, with the lift of its driver forgotten, is a Borel
function of the path it has drawn when it leaves a window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N22_1
  IGBlueprint.Lib.N26_1

theorem plane_recover {p : Seed} (hp : p.good) {V U : Window} (hV0 : (0 : ℂ) ∈ points V)
    (hVU : insideCompactly V U) :
    ∃ (rec : Curve → PlaneRay) (T : Curve → ℝ), Measurable rec ∧ Measurable T ∧
      (∀ y, rec y ∈ planeCont) ∧ ∀ᵐ e ∂p.rayLaw, rec (e.exitPath V) = e.noLift (e.exitTime V) ∧
        T (e.exitPath V) = e.exitTime V := by
  have hprob : IsProbabilityMeasure p.rayLaw :=
    (Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists :
      PlaneLaw p.q p.ρ p.μ p.rayLaw).1
  have hst := IGBlueprint.Lib.N22_1Fin.ae_rayLaw_starts hp
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ IGBlueprint.Lib.N22_1Fin.Good := hst.mono fun _ h => h.1.1
  have hτ := IGBlueprint.Lib.N22_1Fin.aemeasurable_exitTime hgood V
  set τ : PlaneRay → ℝ := fun e => e.exitTime V with hτdef
  set τ' : PlaneRay → ℝ := hτ.mk τ with hτ'def
  have hτ'm : Measurable τ' := hτ.measurable_mk
  -- the facts used about one ray
  have hfacts : ∀ᵐ e ∂p.rayLaw, e ∈ planeCont ∧ e.geometricTo (τ' e) ∧ e.passiveTo (τ' e) ∧
      τ' e = e.exitTime V := by
    filter_upwards [hst, rayLaw_canonical p hp, hτ.ae_eq_mk] with e h1 h2 h3
    have h4 : τ' e = e.exitTime V := h3.symm
    refine ⟨⟨⟨h1.1.1.1, h1.1.1.2.1⟩, h1.2.2.1⟩, (h2.2 _).1, (h2.2 _).2, h4⟩
  -- the standard Borel space of codes
  have henc : Measurable encodePlane := measurable_encodePlane
  have hdec : Measurable decodePlane := measurable_decodePlane
  set P : Measure PlaneCode := p.rayLaw.map encodePlane with hPdef
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 inferInstance
  have hPdec : P.map decodePlane = p.rayLaw := by
    rw [hPdef, Measure.map_map hdec henc]
    have hid : decodePlane ∘ encodePlane =ᵐ[p.rayLaw] id :=
      hfacts.mono fun e he => decodePlane_encode he.1
    rw [Measure.map_congr hid, Measure.map_id]
  set A : PlaneCode → Curve := fun c => prefixRead (τ' (decodePlane c), decodePlane c) with hAdef
  set X : PlaneCode → PlaneCode × ℝ := fun c =>
    (encodePlane ((decodePlane c).noLift (τ' (decodePlane c))), τ' (decodePlane c)) with hXdef
  have hA : Measurable A := measurable_prefixRead.comp ((hτ'm.comp hdec).prodMk hdec)
  have hX : Measurable X :=
    (henc.comp (measurable_noLift_cont hdec (fun c => decodePlane_cont c)
      (hτ'm.comp hdec))).prodMk (hτ'm.comp hdec)
  set E : Set PlaneCode := {c | (decodePlane c).geometricTo (τ' (decodePlane c)) ∧
    (decodePlane c).passiveTo (τ' (decodePlane c))} with hEdef
  have hE : ∀ᵐ c ∂P, c ∈ E := by
    have h1 : ∀ᵐ e ∂P.map decodePlane, e.geometricTo (τ' e) ∧ e.passiveTo (τ' e) := by
      rw [hPdec]
      exact hfacts.mono fun e he => ⟨he.2.1, he.2.2.1⟩
    exact ae_of_ae_map hdec.aemeasurable h1
  have hUnique : ∀ c₁ ∈ E, ∀ c₂ ∈ E, A c₁ = A c₂ → X c₁ = X c₂ := by
    intro c₁ h₁ c₂ h₂ hAeq
    have hr₁ : decodePlane c₁ ∈ PrefixRegular :=
      prefixRegular_of_cont (decodePlane_cont c₁) h₁.1.1
    have hr₂ : decodePlane c₂ ∈ PrefixRegular :=
      prefixRegular_of_cont (decodePlane_cont c₂) h₂.1.1
    simp only [hAdef] at hAeq
    rw [prefixRead_eq hr₁, prefixRead_eq hr₂] at hAeq
    obtain ⟨hs, hnl⟩ := prefixTo_inj_noLift (decodePlane_cont c₁) (decodePlane_cont c₂)
      h₁.1 h₂.1 h₁.2 h₂.2 hAeq
    exact Prod.ext (congrArg encodePlane hnl) hs
  have : Nonempty PlaneCode := ⟨default⟩
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  obtain ⟨-, g, hgm, hg⟩ := recovers_of_conull_fiber_unique hA hX hE hUnique
  refine ⟨fun c => decodePlane (g c).1, fun c => (g c).2, hdec.comp (measurable_fst.comp hgm),
    measurable_snd.comp hgm, fun c => decodePlane_cont _, ?_⟩
  have hg' : ∀ᵐ e ∂p.rayLaw, g (A (encodePlane e)) = X (encodePlane e) :=
    ae_of_ae_map henc.aemeasurable hg
  filter_upwards [hfacts, hg'] with e he hge
  obtain ⟨hc, hgeo, -, hτe⟩ := he
  have hreg : e ∈ PrefixRegular := prefixRegular_of_cont hc hgeo.1
  have hAe : A (encodePlane e) = e.exitPath V := by
    simp only [hAdef]
    rw [decodePlane_encode hc, prefixRead_eq hreg, hτe]
    rfl
  have hnlc : e.noLift (e.exitTime V) ∈ planeCont :=
    ⟨⟨continuous_const.add ((hc.1.1.comp (continuous_id.min continuous_const)).sub
      continuous_const), hc.1.2.comp (continuous_const.min continuous_id)⟩,
      hc.2.comp (continuous_const.min continuous_id)⟩
  show decodePlane (g (e.exitPath V)).1 = e.noLift (e.exitTime V) ∧
    (g (e.exitPath V)).2 = e.exitTime V
  rw [← hAe, hge]
  simp only [hXdef]
  rw [decodePlane_encode hc, hτe, decodePlane_encode hnlc]
  exact ⟨rfl, rfl⟩

theorem record_formula (e : PlaneRay) (ρ t : ℝ) :
    e.record ρ t = (t, e.past t, CircleWord.reciprocal (-(cis (e.U t)).arg)
      (-(cis (e.U t)).arg - e.X t) ρ) := by
  rw [IGBlueprint.Lib.N21_3.record_eq e ρ le_rfl]
  simp only [IGBlueprint.Lib.N21_3.recMap, PlaneRay.record, PlaneRay.past, min_self, min_assoc]
  rfl

/-- The record of a continuous ray at a random time is measurable. -/
theorem measurable_record_cont {α : Type} [MeasurableSpace α] {F : α → PlaneRay}
    (hF : Measurable F) (hc : ∀ a, F a ∈ planeCont) {t : α → ℝ} (ht : Measurable t) (ρ : ℝ) :
    Measurable fun a => (F a).record ρ (t a) := by
  have hU : Measurable fun q : ℝ × α => (F q.2).U q.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s a => (F a).U s) (fun a => (hc a).1.1)
      fun s => (((IGBlueprint.Lib.N21_2Fin.measurable_rayU s).comp hF)).stronglyMeasurable).measurable
  have hX : Measurable fun q : ℝ × α => (F q.2).X q.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s a => (F a).X s) (fun a => (hc a).2)
      fun s => (((IGBlueprint.Lib.N21_2Fin.measurable_rayX s).comp hF)).stronglyMeasurable).measurable
  have hη : Measurable fun q : ℝ × α => (F q.2).η q.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s a => (F a).η s) (fun a => (hc a).1.2)
      fun s => (((IGBlueprint.Lib.N21_2Fin.measurable_rayη s).comp hF)).stronglyMeasurable).measurable
  have hcis : Measurable cis := (show Continuous cis by unfold cis; fun_prop).measurable
  have hpast : Measurable fun a => (F a).past (t a) := by
    refine measurable_pi_iff.2 fun u => ?_
    have hm : Measurable fun a => (min u (t a), a) :=
      (measurable_const.min ht).prodMk measurable_id
    exact (hcis.comp (hU.comp hm)).prodMk ((hX.comp hm).prodMk (hη.comp hm))
  have hm : Measurable fun a => (t a, a) := ht.prodMk measurable_id
  have harg : Measurable fun a => -(cis ((F a).U (t a))).arg :=
    (Complex.measurable_arg.comp (hcis.comp (hU.comp hm))).neg
  simp only [record_formula]
  exact ht.prodMk (hpast.prodMk ((IGBlueprint.Lib.N21_3.measurable_reciprocal ρ).comp
    (harg.prodMk (harg.sub (hX.comp hm)))))

end IGBlueprint.PrintedP5
