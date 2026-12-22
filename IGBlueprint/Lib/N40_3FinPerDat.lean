import IGBlueprint.Lib.N40_3FinPerSea
import IGBlueprint.Lib.N40_3FinPerSto
import IGBlueprint.Lib.N40_3FinRecHit
import IGBlueprint.Lib.N40_3FinPerGeo
import IGBlueprint.Lib.N40_2RepExit

/-!
# Node 40.3: a run at a stop after its last change

`run_dat`: a statement which holds almost surely for every random continuation of a state holds for the run at a stop after
its last change, if this is before the exit of a large ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast Adm StdAe Good)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ}

/-- The triple of the run at a stop. -/
theorem after_cutV {S : List (ℝ × ℤ)} {j : ℕ} {V : St → Radial → ℝ≥0} {x : St × DiskField} (h : rd F x ∈ N21_3.Cset) :
    after F (cutV p S j V) x = (ctS S j (V x.1 (rd F x)) x.1 (rd F x), ctD p (V x.1 (rd F x)) (rd F x, x.2)) := by
  show (ctS S j (V x.1 (radC (rd F x))) x.1 (radC (rd F x)), ctD p (V x.1 (radC (rd F x))) (rd F x, x.2)) = _
  rw [radC_of_mem h]

/-- The run is the continuation of its state at the stop. -/
theorem Inv.at {S : List (ℝ × ℤ)} {j : ℕ} {θ : ℝ} {g : PlaneField} {c : HeldRay} {x : St × DiskField}
    (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) {V : St → Radial → ℝ≥0} {U : Window} (h0 : (0 : ℂ) ∈ points U)
    (hcpt : IsCompact (closure (points U))) (hf : N40_2RepGrm.Fl c.e)
    (hlt : (after F (cutV p S j V) x).1.2.2.1 < c.e.exitTime U) :
    At p S j U (after F (cutV p S j V) x) c.e (shift g (θ * p.σ)) := by
  have hc : rd F x ∈ N21_3.Cset := h.ok.frm.reg.cont
  rw [after_cutV hc] at hlt ⊢
  refine ⟨N40_3Fin.Inv.later h hs _, ?_, fun e he => N40_3Fin.Inv.cnt h hs _ he, goodPlane_of_nice hf.gen hf.ne hf.nice,
    hf.lv h0 hcpt, hf.adm h0 hcpt, hlt⟩
  show (radC (rd F x)).rest _ ∈ N21_3.Cset
  rw [radC_of_mem hc]
  exact ⟨hc.1.comp (continuous_const.add continuous_id), fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩

theorem run_dat (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) (W : End p (WPField p.r))
    (hW : ∀ N, Nul p W.S W.j N → ∀ᵐ x ∂wpField p.r, W.X x ∉ N)
    (hI : ∀ᵐ x ∂wpField p.r, x ∈ W.E → Inv F p x.rep W.S W.j W.θ (runF F u p x.rep) (W.X x))
    {V : St → Radial → ℝ≥0} (hV : Stp p W.S W.j V) {U : Window}
    (h0 : (0 : ℂ) ∈ points U) (hcpt : IsCompact (closure (points U))) {P : WPField p.r → Prop}
    (hP : ∀ (J : Measure (WPField p.r)) [IsProbabilityMeasure J], Dat p W.S W.j U J
      (fun x => after F (cutV p W.S W.j V) (W.X x)) (fun x => (runF F u p x.rep).e) (fun x => shift x.rep (W.θ * p.σ)) →
        ∀ᵐ x ∂J, P x) :
    ∀ᵐ x ∂wpField p.r, x ∈ W.E → (after F (cutV p W.S W.j V) (W.X x)).1.2.2.1 <
      (runF F u p x.rep).e.exitTime U → P x := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hpr : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hC := cutm_stop hp W.stage hV
  set Φ : WPField p.r → St × DiskPair := fun x => after F (cutV p W.S W.j V) (W.X x) with hΦ
  have mΦ : Measurable Φ := (measurable_after hF hC).comp W.mX
  have mb := (exit_read hp hF hu U).1
  have hfl := ae_fl hp hF hu
  have mE : AEMeasurable (fun x : WPField p.r => (runF F u p x.rep).e.exitTime U) (wpField p.r) := by
    refine ((N22_1Fin.measurable_onGood (f := fun e => e.exitTime U)
      (N22_1Fin.measurable_exitTime U)).comp_aemeasurable mb).congr ?_
    filter_upwards [hfl] with x hx
    refine N22_1Fin.onGood_eq ⟨(N20_0.continuous_of_generated hx.gen).1, N24_5.continuous_η_of_generated hx.gen,
      N28_1Fin.continuous_X (goodPlane_of_nice hx.gen hx.ne hx.nice)⟩
  set G : Set (WPField p.r) := W.E ∩ {x | (Φ x).1.2.2.1 < mE.mk _ x} with hG
  have mG : MeasurableSet G := W.mE.inter (measurableSet_lt mΦ.fst.snd.snd.fst mE.measurable_mk)
  have key : ∀ᵐ x ∂wpField p.r, x ∈ G → P x := by
    by_cases hG0 : wpField p.r G = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 hG0).mono fun x h1 h2 => absurd h2 h1
    have hJ : IsProbabilityMeasure (cond (wpField p.r) G) := cond_isProbabilityMeasure hG0
    have hac : cond (wpField p.r) G ≪ wpField p.r := cond_absolutelyContinuous
    have hmem : ∀ᵐ x ∂cond (wpField p.r) G, x ∈ G := ae_cond_mem mG
    have h1 := hP (cond (wpField p.r) G) ⟨stdAe_wp hr, mΦ, mb.mono_ac hac,
      ((N29_7Fin.measurable_shift _).comp (N21_2.measurable_rep hr)).aemeasurable,
      fun M hM => hac.ae_le (after_null hp hF W hW hC hM), by
        filter_upwards [hmem, hac.ae_le hI, hac.ae_le hfl, hac.ae_le mE.ae_eq_mk] with x a1 a2 a3 a4
        refine N40_3Fin.Inv.at (a2 a1.1) W.stage h0 hcpt a3 ?_
        rw [a4]; exact a1.2⟩
    have h2 : ∀ᵐ x ∂(wpField p.r).restrict G, P x := by
      have h3 : cond (wpField p.r) G {x | ¬ P x} = 0 := ae_iff.1 h1
      rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul] at h3
      refine ae_iff.2 ((mul_eq_zero.1 h3).resolve_left ?_)
      exact ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    exact (ae_restrict_iff' mG).1 h2
  filter_upwards [key, mE.ae_eq_mk] with x h1 h2 h3 h4
  exact h1 ⟨h3, by show (Φ x).1.2.2.1 < _; rw [← h2]; exact h4⟩

end IGBlueprint.Lib.N40_3Fin
