import IGBlueprint.Lib.N40_2CorRay
import IGBlueprint.Lib.N21_2FinCanon
import IGBlueprint.Lib.N25_1FinPos

/-!
# Node 40.2, repaired form: generated rays with a nice gap are regular sequences

`pas_of_nice`: the gap of a generated ray with nice drivers solves the passive equation on all windows, so the ray is
passive and coherent. `esc`: a ray with a proper log line leaves every compact window. `Fl.rg`: the stopped rays of such a
ray form a regular sequence (`N25_1Fin.Rg`). No normalization of the integer of the ray is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2RepGrm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N20_0 (exteriorDriver)

variable {e : PlaneRay} {p : Seed} {W O : Window}

/-- The gap of a nice pair of drivers solves the passive equation. -/
theorem gapEq_of_nice {a : ℝ} (h : Nice (exteriorDriver e.U a) fun u => fullTurn - e.X (a + u)) :
    N21_3.PassiveFrom e.U e.X a := by
  have hX : ∀ u : ℝ≥0, 2 * π - (fullTurn - e.X (a + u)) = e.X (a + u) := fun u => by unfold fullTurn; ring
  have hn : ∀ t, noCollisionTime (fun u : ℝ≥0 => e.X (a + u)) t := fun t => by
    have h1 := N21_3.noCollisionTime_reflect (h.force.coll t)
    simp only [hX] at h1
    exact h1
  have hm : ∀ t : ℝ≥0, e.X (a + t) ∈ Icc 0 (2 * π) := fun t => by
    have h1 := h.force.mem t
    unfold fullTurn at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  refine ⟨?_, hm 0, fun t => ⟨hm t, hn t, ?_⟩⟩
  · have h1 : Continuous fun u : ℝ≥0 => 2 * π - (fullTurn - e.X (a + u)) := continuous_const.sub h.force.cont
    simpa only [hX] using h1
  · have h1 := h.force.eqn t
    have h2 : cotInt (fun u : ℝ≥0 => fullTurn - e.X (a + u)) t = -cotInt (fun u : ℝ≥0 => e.X (a + u)) t := by
      unfold cotInt fullTurn
      simp only [N21_3.cot_two_pi_sub, intervalIntegral.integral_neg]
    rw [h2] at h1
    simp only [exteriorDriver, NNReal.coe_zero, add_zero] at h1
    simp only [NNReal.coe_zero, add_zero, Real.sqrt_one]
    linarith

/-- **A nice ray is passive.** -/
theorem passiveFrom_of_nice (h : RayNice e) (s : ℝ) : N21_3.PassiveFrom e.U e.X s := by
  obtain ⟨a, ha, hn⟩ := h s
  have h1 := N20_0.gapEq_shift (gapEq_of_nice hn) (s - a).toNNReal
  have hc : ((s - a).toNNReal : ℝ) = s - a := Real.coe_toNNReal _ (sub_nonneg.2 ha)
  unfold N21_3.PassiveFrom
  convert h1 using 1
  · funext t
    simp only [NNReal.coe_add, hc]
    rw [show a + (s - a + (t : ℝ)) = s + t by ring, show a + (s - a) = s by ring]
    ring
  · funext t
    simp only [NNReal.coe_add, hc]
    rw [show a + (s - a + (t : ℝ)) = s + t by ring]

theorem continuous_gap (h : RayNice e) : Continuous e.X := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : Continuous fun x : ℝ => e.X (t - 1 + (x - (t - 1)).toNNReal) :=
    (passiveFrom_of_nice h (t - 1)).1.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (show t - 1 < t by linarith)] with x hx
  rw [Real.coe_toNNReal _ (sub_nonneg.2 (le_of_lt hx)), add_sub_cancel]

theorem pas_of_nice (hg : e.generated) (h : RayNice e) : N21_2Fin.Pas e :=
  ⟨(N20_0.continuous_of_generated hg).1, continuous_gap h, fun t => N21_3.passive_mem (passiveFrom_of_nice h t),
    fun s _ hst => N21_3Fin.WP_of_passive hst (passiveFrom_of_nice h s)⟩

/-- What is used of a path of a plan. -/
structure Fl (e : PlaneRay) : Prop where
  gen : e.generated
  nice : RayNice e
  esc : ∀ W : Window, IsCompact (closure (points W)) → ∃ s, e.η s ∉ points W
  ne : ∀ t, e.η t ≠ 0

/-- A path with a proper log line leaves every compact window. -/
theorem esc {pos : ℝ → ℂ} (h1 : Tendsto (Complex.re ∘ pos) atTop atTop) (h2 : ∀ t, Complex.exp (pos t) = e.η t)
    (hW : IsCompact (closure (points W))) : ∃ s, e.η s ∉ points W := by
  obtain ⟨R, hR⟩ := hW.isBounded.exists_norm_le
  obtain ⟨s, hs⟩ := (h1.eventually (eventually_gt_atTop (Real.log (max R 1)))).exists
  refine ⟨s, fun hh => ?_⟩
  have h3 := hR _ (subset_closure hh)
  rw [← h2, Complex.norm_exp] at h3
  have h4 : max R 1 < Real.exp (pos s).re := (Real.log_lt_iff_lt_exp (by positivity)).1 hs
  exact absurd (h3.trans (le_max_left _ _)) (not_le.2 h4)

theorem fl_of_proper {u : HeldRay} {θ : ℝ} (h : u.proper p θ) (hn : RayNice u.e) : Fl u.e :=
  ⟨h.1, hn, fun _ hW => esc h.2.1.2.2.2.2 (fun t => (h.2.2 t).2.1) hW, fun t => (h.2.2 t).1⟩

namespace Fl

theorem tendsto (h : Fl e) : Tendsto e.η atBot (𝓝 0) := (h.gen 0).1

theorem lv (h : Fl e) (h0 : (0 : ℂ) ∈ points W) (hW : IsCompact (closure (points W))) : Leaves W e :=
  leaves_of h0 h.tendsto (N20_0.continuous_of_generated h.gen).2 (h.esc W hW)

theorem adm (h : Fl e) (h0 : (0 : ℂ) ∈ points W) (hW : IsCompact (closure (points W))) : Adm p W (e.exitRay W) := by
  have hsp : SamePast e (e.exitRay W) (e.exitTime W) := SamePast.absolute e _
  have hl := h.lv h0 hW
  have hT : (e.exitRay W).exitTime W = e.exitTime W := exitTime_congr hsp hl le_rfl
  have hl' := leaves_congr hsp hl le_rfl
  have hp := (pas_of_nice h.gen h.nice).passiveTo (e.exitTime W)
  refine ⟨⟨hl'.1, hl'.2, ?_⟩, ?_, fun _ => ?_⟩
  · show (e.exitRay W).absolute ((e.exitRay W).exitTime W) = e.exitRay W
    rw [hT]
    exact absolute_absolute e le_rfl
  · rw [hT]; exact hsp.admissibleTo ⟨h.gen _, hp.1⟩
  · rw [hT]; exact hsp.passiveTo hp

theorem exit_exit (h : Fl e) (h0 : (0 : ℂ) ∈ points W) (hWO : points W ⊆ points O)
    (hO : IsCompact (closure (points O))) : (e.exitRay O).exitRay W = e.exitRay W := by
  have hl := h.lv h0 (hO.of_isClosed_subset isClosed_closure (closure_mono hWO))
  have hle : e.exitTime W ≤ e.exitTime O :=
    exitTime_le h0 h.tendsto fun hh => (h.lv (hWO h0) hO).1 (hWO hh)
  unfold PlaneRay.exitRay
  rw [exitTime_congr (SamePast.absolute e _) hl hle, absolute_absolute _ hle]

/-- **The stopped rays of a path of a plan form a regular sequence.** -/
theorem rg (h : Fl e) : Rg p ⊤ e.sequence := by
  have hex : Exhausts ⊤ (exhauster ⊤) := N29_1.exhauster_top
  have ha : ∀ n, Adm p (exhauster ⊤ n) (e.exitRay (exhauster ⊤ n)) := fun n =>
    h.adm (hex.1 n).1.1 (hex.1 n).1.2.2.1
  exact ⟨hex, ha, fun n => ⟨(ha n).1, h.exit_exit (hex.1 n).1.1
    (subset_closure.trans (hex.1 n).2.2) (hex.1 (n + 1)).1.2.2.1⟩⟩

/-- The pieces of the path are nontrivial. -/
theorem nontrivial (h : Fl e) (m : ℕ) (t : ℝ) : ∃ z ∈ (e.sequence m).trace t, z ≠ 0 :=
  ⟨_, mem_insert_of_mem _ ⟨t, mem_Iic.2 le_rfl, rfl⟩, h.ne _⟩

end Fl

end IGBlueprint.Lib.N40_2RepGrm
