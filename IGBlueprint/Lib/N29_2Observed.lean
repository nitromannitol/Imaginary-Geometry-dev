import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N24_5E

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- With a sufficiently large exhaustion window, the recorded driver has not stopped by `t`. -/
theorem eventually_driver_eq {e : PlaneRay} (he : N29_1.TipProps e) (j : ℤ) (t : ℝ) :
    ∀ᶠ n in atTop, ((e.addIndex j).sequence n).U t = e.U t + (j : ℝ) * fullTurn := by
  obtain ⟨N, hN⟩ := N29_1.exists_lt_exitTime he t
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hent : t ≤ e.exitTime (exhauster ⊤ n) := by
    by_contra! hnt
    have hin := (N29_1.exitTime_spec he (N29_1.zero_mem_exhauster N)
      (N29_1.isBounded_exhauster N)).2 _ (hnt.trans hN)
    exact (N29_1.exitTime_spec he (N29_1.zero_mem_exhauster n)
      (N29_1.isBounded_exhauster n)).1 (N29_1.exhauster_mono hn hin)
  change e.U (min (e.exitTime (exhauster ⊤ n)) t) + (j : ℝ) * fullTurn = _
  rw [min_eq_right hent]

/-- The zero-time driver of a sampled lift is read by a single Borel function of its compact
exits. -/
def observedDriver (γ : Ray) : ℝ := limUnder atTop fun n => (γ n).U 0

theorem measurable_observedDriver : Measurable observedDriver := by
  exact (StronglyMeasurable.limUnder fun n =>
    ((N24_5.measurable_rayU 0).comp (measurable_pi_apply n)).stronglyMeasurable).measurable

theorem observedDriver_sequence {e : PlaneRay} (he : N29_1.TipProps e) (j : ℤ) :
    observedDriver (e.addIndex j).sequence = e.U 0 + (j : ℝ) * fullTurn := by
  have h : (fun n => ((e.addIndex j).sequence n).U 0) =ᶠ[atTop]
      (fun _ => e.U 0 + (j : ℝ) * fullTurn) := eventually_driver_eq he j 0
  exact (tendsto_const_nhds.congr' h.symm).limUnder_eq

/-- An observed sample and its Borel base lift determine the actual deck index by a Borel
floor formula. -/
theorem exists_measurable_index_of_sequences {Ω : Type} [MeasurableSpace Ω]
    (e : Ω → PlaneRay) (γ : Ω → Ray) (he : Measurable e) (hγ : Measurable γ) :
    ∃ J : Ω → ℤ, Measurable J ∧
      ∀ ω, N29_1.TipProps (e ω) → ∀ j : ℤ, γ ω = ((e ω).addIndex j).sequence → J ω = j := by
  refine ⟨fun ω => ⌊(observedDriver (γ ω) - (e ω).U 0) / fullTurn⌋, ?_, ?_⟩
  · exact (((measurable_observedDriver.comp hγ).sub ((N24_5.measurable_rayU 0).comp he)).div
      measurable_const).floor
  · intro ω hg j hj
    change ⌊(observedDriver (γ ω) - (e ω).U 0) / fullTurn⌋ = j
    have hpos : 0 < fullTurn := by unfold fullTurn; positivity
    rw [hj, observedDriver_sequence hg, add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne',
      Int.floor_intCast]

/-- The aligned representative of an actual `RaySample` can be assembled a.e. with a
measurable integer, once its normalized geometry is decoded and its tip is proper. -/
theorem ae_sample_with_measurable_index {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Seed} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
    {F : WPField p.r → PlaneRay}
    (hγ : RaySample (.plane p.r) p P 0 θ h γ) (hF : PlaneVersion p F)
    (hproper : ∀ᵐ x ∂entrance p, N29_1.TipProps (F x.2)) :
    ∃ J : Ω → ℤ, Measurable J ∧ ∀ᵐ ω ∂P,
      let H := moveField ⊤ 0 (θ * p.σ) (h ω)
      let E := F (reduceField p.r H)
      (E.addIndex (J ω)).aligned p H ∧ γ ω = (E.addIndex (J ω)).sequence := by
  let H := fun ω => moveField ⊤ 0 (θ * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  let E := F ∘ Y
  have hsample := hγ
  obtain ⟨-, hg, hsamp⟩ := hsample
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hsamp
  obtain ⟨e, hpair, -⟩ := hsamp
  have hy : AEMeasurable Y P := measurable_snd.comp_aemeasurable hpair.1
  have he : AEMeasurable E P := hF.1.comp_aemeasurable hy
  obtain ⟨J, hJ, hj⟩ := exists_measurable_index_of_sequences (he.mk E) (hg.mk γ)
    he.measurable_mk hg.measurable_mk
  have ht : ∀ᵐ ω ∂P, N29_1.TipProps (E ω) := by
    refine ae_of_ae_map (p := fun x : PlanePair p => N29_1.TipProps (F x.2)) hpair.1 ?_
    rwa [hpair.2]
  refine ⟨J, hJ, ?_⟩
  filter_upwards [ht, he.ae_eq_mk, hg.ae_eq_mk, N29_1.ae_sample_from_planeVersion hγ hF]
    with ω ht heω hgω ha
  obtain ⟨j, ha, hs⟩ := ha
  change ((E ω).addIndex (J ω)).aligned p (H ω) ∧ γ ω = ((E ω).addIndex (J ω)).sequence
  have h : J ω = j := hj ω (heω ▸ ht) j (by rw [← hgω, ← heω]; exact hs)
  rw [h]
  exact ⟨ha, hs⟩

end IGBlueprint.Lib.N29_2
