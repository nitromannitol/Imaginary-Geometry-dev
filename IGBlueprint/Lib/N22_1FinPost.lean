import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N20_0View
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 22.1: the posterior law of the turn index

For every exit law on continuous rays and every stop, the turn index given the unlifted history,
the field given both, and their mixture are regular conditional laws (`posterior_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

section Kernel

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A disintegration of the joint law is a conditional law. -/
theorem given_of_joint {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    {L : X → Measure Y} (hL : Measurable L) (hp : ∀ x, IsProbabilityMeasure (L x))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B →
      P.map (fun ω => (F ω, G ω)) (A ×ˢ B) = ∫⁻ x in A, L x B ∂P.map F) : Given P F G L := by
  refine ⟨hF, hG, hL.aemeasurable, .of_forall hp, fun A B hA hB => ?_⟩
  have h1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = P.map (fun ω => (F ω, G ω)) (A ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]; rfl
  have hLB : Measurable fun x => L x B := (Measure.measurable_coe hB).comp hL
  rw [h1, h A B hA hB, ← lintegral_indicator hA,
    lintegral_map' (hLB.indicator hA).aemeasurable hF,
    ← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA)]
  rfl

theorem given_condDistrib [StandardBorelSpace Y] [Nonempty Y] {F : Ω → X} {G : Ω → Y}
    (hF : AEMeasurable F P) (hG : AEMeasurable G P) : Given P F G (condDistrib G F P) := by
  refine given_of_joint hF hG (condDistrib G F P).measurable (fun x => inferInstance)
    fun A B hA hB => ?_
  rw [← compProd_map_condDistrib hF hG, Measure.compProd_apply_prod hA hB]

/-- The mixture of the conditional laws of the field over a countable label. -/
theorem given_mixture [StandardBorelSpace Y] [Nonempty Y] {F : Ω → X} {B : Ω → ℤ} {G : Ω → Y}
    (hF : AEMeasurable F P) (hB : AEMeasurable B P) (hG : AEMeasurable G P) :
    Given P F G (fun x => Measure.sum fun i : ℤ => condDistrib B F P x {i} •
      condDistrib G (fun ω => (F ω, B ω)) P (x, i)) := by
  set ν := condDistrib B F P with hν
  set K := condDistrib G (fun ω => (F ω, B ω)) P with hK
  have hval : ∀ x S, MeasurableSet S →
      (Measure.sum fun i : ℤ => ν x {i} • K (x, i)) S = ∫⁻ i, K (x, i) S ∂ν x := fun x S hS => by
    rw [Measure.sum_apply _ hS, lintegral_countable']
    exact tsum_congr fun i => by
      rw [Measure.smul_apply, smul_eq_mul, mul_comm]
  have hmeas : ∀ S, MeasurableSet S → Measurable fun z : X × ℤ => K z S := fun S hS =>
    K.measurable_coe hS
  refine given_of_joint hF hG ?_ (fun x => ⟨?_⟩) fun A S hA hS => ?_
  · refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [hval _ S hS]
    exact (hmeas S hS).lintegral_kernel_prod_right'
  · rw [hval x univ MeasurableSet.univ]
    simp
  · simp only [hval _ S hS]
    have hFB : AEMeasurable (fun ω => (F ω, B ω)) P := hF.prodMk hB
    have e1 : P.map (fun ω => (F ω, G ω)) (A ×ˢ S) =
        P.map (fun ω => ((F ω, B ω), G ω)) ((A ×ˢ univ) ×ˢ S) := by
      rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hS),
        Measure.map_apply_of_aemeasurable (hFB.prodMk hG) ((hA.prod MeasurableSet.univ).prod hS)]
      congr 1
      ext ω; simp
    rw [e1, ← compProd_map_condDistrib hFB hG,
      Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hS,
      ← compProd_map_condDistrib hF hB,
      Measure.setLIntegral_compProd (hmeas S hS) hA MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rfl

end Kernel

/-! ### Reading the unlifted history -/

theorem exists_turn (u : ℝ) : ∃ n : ℤ, u = fracTurn u + n * fullTurn := by
  have h : cis (fracTurn u) = cis u := N20_0.cis_fracTurn_view u
  unfold cis at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  have h1 : ((fracTurn u : ℝ) : ℂ) = (u : ℂ) + n * (2 * π) := by
    have := mul_right_cancel₀ Complex.I_ne_zero (b := Complex.I)
      (a := ((fracTurn u : ℝ) : ℂ)) (c := (u : ℂ) + n * (2 * π)) (by
        rw [hn]; ring)
    exact this
  have h2 : fracTurn u = u + n * (2 * π) := by exact_mod_cast h1
  unfold fullTurn
  push_cast
  linarith

theorem measurable_fracTurn : Measurable fracTurn :=
  Complex.measurable_arg.comp continuous_cis.measurable

/-- The turn index of a real angle. -/
def turn (u : ℝ) : ℤ := Classical.epsilon fun n : ℤ => u = fracTurn u + n * fullTurn

theorem turn_spec (u : ℝ) : u = fracTurn u + turn u * fullTurn :=
  Classical.epsilon_spec (exists_turn u)

theorem turn_eq_iff (u : ℝ) (n : ℤ) : turn u = n ↔ u = fracTurn u + n * fullTurn := by
  refine ⟨fun h => h ▸ turn_spec u, fun h => ?_⟩
  have h1 := turn_spec u
  have h2 : ((turn u : ℝ) - n) * fullTurn = 0 := by linarith
  have h3 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have h4 : (turn u : ℝ) = n := by
    have := (mul_eq_zero.1 h2).resolve_right h3; linarith
  exact_mod_cast h4

theorem measurable_turn : Measurable turn := by
  refine measurable_to_countable' fun n => ?_
  have : turn ⁻¹' {n} = {u | u = fracTurn u + n * fullTurn} := by
    ext u; exact turn_eq_iff u n
  rw [this]
  exact measurableSet_eq_fun measurable_id (measurable_fracTurn.add_const _)

theorem index_eq (e : PlaneRay) (t : ℝ) : e.index t = turn (e.U t) := rfl

theorem good_noLift {e : PlaneRay} (h : e ∈ Good) (t : ℝ) : e.noLift t ∈ Good := by
  have hm : Continuous fun s : ℝ => min s t := continuous_id.min continuous_const
  have hm' : Continuous (min t) := continuous_const.min continuous_id
  exact ⟨continuous_const.add ((h.1.comp hm).sub continuous_const), h.2.1.comp hm',
    h.2.2.comp hm'⟩

section

variable {P : Measure PlaneRay} (h : ∀ᵐ x ∂P, x ∈ Good) {τ : PlaneRay → ℝ}
  (hτ : AEMeasurable τ P)
include h hτ

theorem aemeasurable_U_at : AEMeasurable (fun e => e.U (τ e)) P := by
  refine ⟨onGood fun e => e.U (hτ.mk τ e), measurable_onGood ?_, ?_⟩
  · exact measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU
      (hτ.measurable_mk.comp measurable_subtype_coe)
  · filter_upwards [h, hτ.ae_eq_mk] with e he he'
    rw [onGood_eq he, he']

theorem aemeasurable_noLift : AEMeasurable (fun e => e.noLift (τ e)) P := by
  refine ⟨onGood fun e => e.noLift (hτ.mk τ e), measurable_onGood ?_, ?_⟩
  · have hT0 : Measurable fun e : Good => hτ.mk τ e.1 :=
      hτ.measurable_mk.comp measurable_subtype_coe
    have hT : ∀ t, Measurable fun e : Good => min (hτ.mk τ e.1) t := fun t =>
      hT0.min measurable_const
    have hT' : ∀ t, Measurable fun e : Good => min t (hτ.mk τ e.1) := fun t =>
      measurable_const.min hT0
    have hU : ∀ {σ : Good → ℝ}, Measurable σ → Measurable fun e : Good => e.1.U (σ e) :=
      fun hσ => measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU hσ
    refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
    · exact (measurable_fracTurn.comp (hU hT0)).add ((hU (hT' t)).sub (hU hT0))
    · exact measurable_at_time (u := fun e => e.X) (fun e => e.2.2.2) measurable_rayX (hT t)
    · exact measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη (hT t)
    · have : (fun e : Good => decide (Continuous (e.1.noLift (hτ.mk τ e.1)).U ∧
          Continuous (e.1.noLift (hτ.mk τ e.1)).η)) = fun _ => true :=
        funext fun e => decide_eq_true ⟨(good_noLift e.2 _).1, (good_noLift e.2 _).2.1⟩
      rw [this]; exact measurable_const
    · have : (fun e : Good => decide (Continuous (e.1.noLift (hτ.mk τ e.1)).X)) =
          fun _ => true := funext fun e => decide_eq_true (good_noLift e.2 _).2.2
      rw [this]; exact measurable_const
  · filter_upwards [h, hτ.ae_eq_mk] with e he he'
    rw [onGood_eq he, he']

end

/-- **The posterior of the turn index.** -/
theorem posterior_of {U : Window} {J : Measure (ExitPair U)} [IsProbabilityMeasure J]
    (hg : ∀ᵐ x ∂J, x.1 ∈ Good) {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ (J.map Prod.fst)) :
    posterior J τ := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have hg' : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 hg
  have hF : AEMeasurable (fun x : ExitPair U => (τ x.1, x.1.noLift (τ x.1))) J :=
    (hτ.prodMk (aemeasurable_noLift hg' hτ)).comp_measurable measurable_fst
  have hB : AEMeasurable (fun x : ExitPair U => x.1.index (τ x.1)) J :=
    (measurable_turn.comp_aemeasurable (aemeasurable_U_at hg' hτ)).comp_measurable measurable_fst
  exact ⟨_, _, given_condDistrib hF hB, given_condDistrib (hF.prodMk hB)
    measurable_snd.aemeasurable, given_mixture hF hB measurable_snd.aemeasurable⟩

end IGBlueprint.Lib.N22_1Fin
