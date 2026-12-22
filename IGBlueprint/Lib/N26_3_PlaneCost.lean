import IGBlueprint.Lib.N26_3_ShiftTest
import IGBlueprint.Lib.N26_3_SendCost
import IGBlueprint.Lib.N26_3_PlaneSample
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_3Char

/-! 26.3: in the plane the phase of a resonant test is nearly a reading of the translated geometry. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem plane_cost {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k)
    (hu : b.U = ⊤) (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (φ : Test b.U) (hr : resonant (Seed.flow k 0 0).r φ) (t : ℝ)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hv : ∀ ψ : PlaneTest, (∀ w, ψ w = φ (w+z)) →
      ∀ e : PlaneRay, e.generated → greenCov (e.outside t) ψ ψ ≤ d^2) :
    Cost P (fun x => Ray.geometry b.U z (γ x)) (fun x => cis (h x φ)) d := by
  have hv' : points (⊤ : Window) = (fun w : ℂ => w + z) ⁻¹' points b.U := by
    rw [hu]
    rfl
  obtain ⟨ψ, hψ, hmass, hfield⟩ := shift_test (U := b.U) (V := ⊤) hv' φ
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have hr0 := N21_2.seed_r_pos hp
  have hrψ : resonant (Seed.flow k 0 0).r ψ := by
    obtain ⟨m, hm⟩ := hr
    exact ⟨m, by rw [hmass]; exact hm⟩
  have h3 := hs.2.2
  dsimp only at h3
  rw [if_pos hu] at h3
  obtain ⟨e, hl, ha⟩ := h3
  have ha' : ∀ᵐ x ∂P, ∃ j : ℤ, γ x = ((e x).addIndex j).sequence :=
    ha.mono fun x ⟨j, _, h⟩ => ⟨j, h⟩
  set p := Seed.flow k 0 0 with hpdef
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  haveI := hE.2.1.1
  obtain ⟨M, -, hGG⟩ := hE.2.1.2.2.2 (fun _ => t) (N21_3.recordStop_const (entrance p) t)
  obtain ⟨hZm, g, hg, hge⟩ := plane_read hp t
  have hA : AEMeasurable (fun x : PlanePair p => x.1.record p.ρ t) (entrance p) :=
    (hg.comp_aemeasurable hZm).congr hge
  have hY : AEMeasurable (fun x : PlanePair p => x.2.character ψ) (entrance p) :=
    ((N21_2.measurable_character hr0 hrψ).comp measurable_snd).aemeasurable
  have hcis : ∀ y : ℝ, ‖cis y‖ = 1 := fun y => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I y
  have hu1 : ∀ x : PlanePair p, ‖x.2.character ψ‖ = 1 := fun x => by
    rw [← N21_2.reduce_rep hr0 x.2, N21_2.character_reduce hr0 hrψ]
    exact hcis _
  have hc0 : Cost (entrance p) (fun x => x.1.record p.ρ t) (fun x => x.2.character ψ) d := by
    refine mean_cost (m := fun x => M x ψ) (v := fun x => greenCov (x.1.outside t) ψ ψ)
      hA hY (ae_of_all _ hu1) hd0 ?_ (fun q => ?_) (hGG.2.2 ψ hrψ)
    · filter_upwards [hE.2.1.2.2.1] with x hx
      exact hv ψ hψ x.1 (fun T => (hx.2 T).1)
    · exact hGG.2.1 {T | T ψ < (q : ℝ)}
        (measurableSet_lt (LQGMetric.measurable_distOn_apply ψ) measurable_const)
  have hgeo : (fun x => Ray.geometry b.U z (γ x)) = fun x => Ray.geometry ⊤ z (γ x) := by rw [hu]
  rw [hgeo]
  refine send_cost (c := cis (-(θ * p.σ * mass φ))) (A := fun y : PlanePair p => y.1.record p.ρ t)
    (B := fun y : PlanePair p => y.2.character ψ) hl (plane_sample hp hl ha' z t) hA hY hc0
    (hcis _) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [N21_2.character_reduce hr0 hrψ]
  show cis (h x φ) = cis (-(θ * p.σ * mass φ)) * cis (pullAdd ⊤ (fun w => w + z)
    (fun _ => θ * p.σ) (h x) ψ)
  have hf := hfield (h x) (θ * p.σ)
  unfold moveField at hf
  rw [hf]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N26_3
