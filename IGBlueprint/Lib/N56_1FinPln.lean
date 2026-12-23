import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N55_1FinMov
import IGBlueprint.Lib.N55_1FinAsm
import IGBlueprint.Lib.N53_5FinTrc
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N22_1Local

/-!
# Node 56.1: the plane ray

`planeStep`: on the space of fields the inverted plane ray is the projected strip path, so its visits are the visits of the strip path
(`visits_inv`), and its collisions are on the walls. Almost sure statements pass to the law of the ray, measurable or not.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin

theorem path_ends {e : PlaneRay} (hg : e.generated) (hl : Tendsto e.η atTop (Bornology.cobounded ℂ)) : e.path.run 0 ≠ e.path.run 1 := by
  have h0 : e.path.start = pt 0 := by rw [N24_5Ray.path_eq_ofRaw hg hl, N4_3Rep.start_ofRaw]; exact N24_5Ray.pathFun_zero e
  have h1 : e.path.finish = pole := by
    rw [N24_5Ray.path_eq_ofRaw hg hl, N4_3Rep.finish_ofRaw]
    show N24_5Ray.pathFun e ((1 : unitInterval) : ℝ) = pole
    simp [N24_5Ray.pathFun]
  show e.path.start ≠ e.path.finish
  rw [h0, h1]
  exact OnePoint.coe_ne_infty _

/-- The visits of the ray and of its inversion. -/
theorem visits_inv {e : PlaneRay} (hg : e.generated) (hl : Tendsto e.η atTop (Bornology.cobounded ℂ)) (x : Sph) :
    (e.path.map invert).visits (invert x) = e.path.visits x :=
  visits_homeo (path_ends hg hl) SphereTopology.continuous_invert (Function.LeftInverse.injective SphereTopology.invert_invert) x

theorem invert_pt {z : ℂ} (hz : z ≠ 0) : invert (pt z) = pt z⁻¹ := ite_eq_right hz

/-- **One ray.** -/
theorem pl_of (h2 : ColStep) {e : PlaneRay} {a c : Passage} {Y : Curve} (hg : e.generated) (hl : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) (S : N48_4Fin.Str a c) (hT : Y.trace ⊆ pt '' N29_5Fin.Adm a.pos c.pos) (hm : e.marksInward Y)
    (he : Y.map expPacked = e.path.map invert) (hB : Bk a c (Y.map expPacked)) : Pl e := by
  have hv : ∀ x, (Y.map expPacked).visits (invert x) = e.path.visits x := fun x => by rw [he, visits_inv hg hl]
  obtain ⟨⟨b1, x, hx, b2⟩, b3, b4⟩ := hB
  refine ⟨⟨fun y hy => hv y ▸ b1 _ (invert_mem hy), invert x, invert_mem hx, ?_⟩, fun t ht => ?_, ?_⟩
  · rw [← hv, SphereTopology.invert_invert]; exact b2
  · obtain ⟨u, hu, e1⟩ := h2 a c Y e S hT hm t ht
    rw [← hv, invert_pt (hne t), e1]
    exact b3 u hu
  · refine (b4.image fun z => z⁻¹).mono ?_
    rintro z ⟨hz, h3⟩
    refine ⟨z⁻¹, ⟨inv_ne_zero hz, ?_⟩, inv_inv z⟩
    rw [← invert_pt hz, hv]; exact h3

/-- **Step 3.** -/
theorem planeStep : PlaneStep := by
  intro h1 h2 hI K ρ μ hK hr
  have hK4 : 4 < K := by linarith
  set p := counterSource K ρ μ with hpd
  have hp : p.sector K := par_sector hK4 hr
  have hpr : p.r = (ρ + 2) * lam K := par_r hK4
  have hl := lam_pos hK4
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hlow : period p.q / 2 < p.r := by rw [hpr]; exact par_low hK4 hr
  have eρ : p.r / lam K - 2 = ρ := by rw [hpr, mul_div_cancel_right₀ _ hl.ne']; ring
  have eμ : -p.b / Real.sqrt K = μ := by
    show -(-μ * Real.sqrt K) / Real.sqrt K = μ
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hs.ne']
  have hin := hI K p hK hp
  have ep : conicalPath K p = highStrip K p := funext fun _ => ite_eq_right (not_lt.2 hK)
  have hT : conicalTraceLaw K p (conicalPath K p) := by rw [ep]; exact N53_5Fin.traceStep K p hK hp hin
  have hB := h1 K p hK hp hlow hT ⟨ρ, hr, hpr⟩
  obtain ⟨hq, -, -, -, -, -, -, hlaw, hae, -⟩ := hin
  have hX : AEMeasurable (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) (wpField p.r) :=
    measurable_fst.comp_aemeasurable hlaw.1
  have hXl : (wpField p.r).map (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) = (p.exteriorSeed K).rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hq, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have hreg : ∀ᵐ e ∂(p.exteriorSeed K).rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ ∀ t, e.η t ≠ 0 :=
    N38_6Fin.wp_reg _ hq.1 hq.2
  have hreg' := ae_of_ae_map hX (hXl.symm ▸ hreg)
  have hprob := N42_4Fin.prob_wp hp
  have key : ∀ᵐ x ∂wpField p.r, Pl (planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)) := by
    filter_upwards [hB, hae, hreg', sec_ae hp] with x a1 a2 a3 a4
    unfold Pj at a1
    rw [ep] at a1
    exact pl_of h2 a3.1 a3.2.1 a3.2.2 a4.two.str (a4.two.trace hK).subset a2.1 a2.2 a1
  have h3 := N27_3Fin.ae_map_std' (N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)) hX (hXl ▸ N22_1Local.stdAe_rayLaw hq) key
  rw [hXl] at h3
  have e3 : (p.exteriorSeed K).rayLaw = wpLaw K ρ μ := by
    show wpLaw K (p.r / lam K - 2) (-p.b / Real.sqrt K) = _
    rw [eρ, eμ]
  rwa [e3] at h3

end IGBlueprint.Lib.N56_1Fin
