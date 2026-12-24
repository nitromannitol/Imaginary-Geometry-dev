import IGBlueprint.Lib.N14_1FinTrcRfiRec

/-!
# Node 11.4 for models without returns: the completion of the right record

**`rFill : RFill`**: the record of a right curve is completed at both tips by the straight ray of the angle of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinOvl (high_log low_log)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem value_cont : ContinuousOn value {p | p ≠ pole} := fun p hp => by
  have h1 : ContinuousAt value (pt (value p)) := (OnePoint.continuousAt_coe).2 (by
    show ContinuousAt (fun w : ℂ => value (pt w)) _
    exact continuousAt_id)
  rw [N17_2Chart.pt_value hp] at h1
  exact h1.continuousWithinAt

/-- The straight segment from `0` to the point `p`. -/
def ray (p : Sph) : Curve := Curve.ofFun fun s => pt ((s : ℂ) * value p)

theorem measurable_ray : Measurable ray := by
  classical
  have h1 : ContinuousOn ray {p | p ≠ pole} := cont_ofFun (Φ := fun p s => pt ((s : ℂ) * value p))
    (OnePoint.continuous_coe.comp_continuousOn ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
      (value_cont.comp continuous_fst.continuousOn fun _ hq => hq.1)))
  have h2 : ContinuousOn ray {p | p ≠ pole}ᶜ := by
    have e : {p : Sph | p ≠ pole}ᶜ = {pole} := by ext p; simp
    rw [e]; exact continuousOn_singleton _ _
  have e : ray = {p : Sph | p ≠ pole}.piecewise ray ray := (Set.piecewise_same _ _).symm
  rw [e]
  exact ContinuousOn.measurable_piecewise h1 h2 (isOpen_ne).measurableSet

variable {α c c₀ : ℝ}

theorem ray_cont (p : Sph) : Continuous fun s : ℝ => pt ((s : ℂ) * value p) := OnePoint.continuous_coe.comp (by fun_prop)

theorem ray_val {s : ℝ} (hs : 0 < s) : pt ((s : ℂ) * value (logPoint ⟨c, α⟩)) = logPoint ⟨Real.log s + c, α⟩ := by
  show pt ((s : ℂ) * Complex.exp ⟨c, α⟩) = pt (Complex.exp ⟨Real.log s + c, α⟩)
  congr 1
  have e : (⟨Real.log s + c, α⟩ : ℂ) = ((Real.log s : ℝ) : ℂ) + ⟨c, α⟩ := Complex.ext (by simp) (by simp)
  rw [e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs]

theorem ray_mem {q : Sph} : q ∈ (ray (logPoint ⟨c, α⟩)).trace ↔ q = pt 0 ∨ ∃ y : ℝ, y ≤ c ∧ q = logPoint ⟨y, α⟩ := by
  rw [ray, N5_2.trace_ofFun (ray_cont _).continuousOn]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with h | h
    · left; beta_reduce; rw [← h]; simp
    · exact Or.inr ⟨_, by linarith [Real.log_nonpos hs.1 hs.2], ray_val h⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨0, I0, by simp⟩
    · refine ⟨Real.exp (y - c), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      beta_reduce
      rw [ray_val (Real.exp_pos _), Real.log_exp, sub_add_cancel]

theorem ray_start (p : Sph) : (ray p).start = pt 0 := by
  rw [ray, (ends_ofFun (ray_cont _).continuousOn).1]; simp

theorem ray_finish {p : Sph} (hp : p ≠ pole) : (ray p).finish = p := by
  rw [ray, (ends_ofFun (ray_cont _).continuousOn).2]
  simp only [Complex.ofReal_one, one_mul]
  exact N17_2Chart.pt_value hp

theorem ray_simple : (ray (logPoint ⟨c, α⟩)).Simple := by
  refine simple_ofFun (ray_cont _).continuousOn fun s _ t _ h => ?_
  have h1 : (s : ℂ) * Complex.exp ⟨c, α⟩ = (t : ℂ) * Complex.exp ⟨c, α⟩ := OnePoint.coe_injective h
  exact Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h1)

theorem area_low {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∀ p ∈ (rayBox θ).area, ¬ high n p := by
  rintro _ ⟨z, hz, rfl⟩ hp
  have hp : high n (logPoint _) := hp
  rw [ray_arg, high_log] at hp
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := hz.1.2
  dsimp only at hp
  nlinarith [Real.pi_lt_four]

theorem rext_low {a θ : ℝ} (ha : 1 ≤ a) (h1 : θ < Real.pi / 8) {n : ℕ} (hn : 1 ≤ n) : ∀ p ∈ rext a θ, low n p := by
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rintro p (hp | ⟨ζ, hζ, rfl⟩)
  · rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
    · exact Or.inl rfl
    · exact absurd hp (N14_1FinOvl.not_low_pole _)
    · have hp : low _ (logPoint ζ) := hp
      rw [low_log] at hp ⊢; linarith
  · rw [low_log]; linarith [hζ.1, Real.pi_lt_four]

/-- **The straight ray completes a right record.** -/
theorem ray_ext {a θ : ℝ} (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8) {R : Curve} (hR : Tip (rayBox θ) R)
    (hV : ((rayBox θ).fromW R).trace ⊆ rrec a θ) : Ext (rayBox θ) (rext a θ) R (ray R.start) := by
  obtain ⟨z, hz, z0, z1, e⟩ := hR.start
  have e1 : R.start = logPoint ⟨0, θ / 32 * z.im + θ⟩ := by
    rw [e]; show logPoint _ = _; rw [ray_arg, z0, mul_zero]
  obtain ⟨z2, z3⟩ := abs_le.1 z1
  have hp := Real.pi_gt_three
  have i0 : 0 < θ / 32 * z.im + θ := by nlinarith
  have i1 : θ / 32 * z.im + θ < Real.pi := by nlinarith
  have i2 : |θ / 32 * z.im + θ - θ| < θ / 8 := by rw [abs_lt]; constructor <;> nlinarith
  have low0 : ∀ q ∈ (ray R.start).trace, ¬ high 0 q := fun q hq h => by
    rw [e1] at hq
    rcases ray_mem.1 hq with rfl | ⟨y, hy, rfl⟩
    · exact N14_1FinOvl.not_high_zero _ h
    · rw [high_log] at h; exact absurd h (not_lt.2 hy)
  have hb : ∀ w : ℂ, 0 < w.re → high 0 ((rayBox θ).F w) := fun w hw => by
    show high 0 (logPoint _)
    rw [ray_arg, high_log]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact ray_simple
  · exact ray_start _
  · exact ray_finish (by rw [e1]; exact OnePoint.coe_ne_infty _)
  · rw [disjoint_left]
    rintro q hq ⟨w, ⟨-, h2, -⟩, rfl⟩
    exact low0 _ hq (hb w (by linarith))
  · intro q hq
    rw [e1] at hq
    rcases ray_mem.1 hq with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨_, ⟨by show y < _; linarith, i2⟩, rfl⟩
  · rw [disjoint_left]
    rintro q hq ⟨w, ⟨-, h2⟩, rfl⟩
    exact low0 _ hq (hb w (by rw [h2]; norm_num))
  · intro q hq hq'
    rcases hR.rest q hq' with h2 | ⟨w, -, h2, -, rfl⟩ | ⟨h2, -⟩
    · exact h2
    · exact absurd (hb w h2) (low0 _ hq)
    · refine absurd ?_ (low0 _ hq)
      rcases hV h2 with h3 | ⟨ζ, h3, rfl⟩
      · have h3 : high (3 * a / 2) q := h3
        rcases point_cases q with rfl | rfl | ⟨ζ, rfl⟩
        · exact absurd h3 (N14_1FinOvl.not_high_zero _)
        · exact Or.inl rfl
        · rw [high_log] at h3 ⊢; linarith
      · rw [high_log]; linarith [h3.1]
  · intro q hq
    rw [e1] at hq
    rcases ray_mem.1 hq with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (half_log.2 ⟨_, i0, i1, rfl⟩)

/-- **Step 5.** The measurable completion of the right record. -/
theorem rFill : RFill := by
  intro a θ ha h0 h1
  refine ⟨1, fun n hn => ⟨glued n fun r e => ray (cen n e r).start, ?_, fun y hy hR => ?_⟩⟩
  · exact measurable_glued fun e => measurable_ray.comp (N1_1.measurable_start.comp (measurable_cen n e))
  · have hG : ∀ _ : End, (rayBox θ).valid := fun _ => rayBox_valid h0 h1
    have hA : ∀ _ : End, ∀ p ∈ (rayBox θ).area, ¬ high n p := fun _ => area_low h0 h1 hn
    have hU : ∀ _ : End, ∀ p ∈ rext a θ, low n p := fun _ => rext_low ha h1 hn
    have t := fun e => tip_facts (U := fun _ => rext a θ) hG hA hU hR.chord hR.simple (fun e => (hy e).1) e
    have hE := fun e => ray_ext ha h0 h1 (t e) (hy e).2
    have d := complete (U := fun _ => rext a θ) hG hA hU hR.chord hR.simple (fun e => (hy e).1) hE
    have e : glued n (fun r e => ray (cen n e r).start) (recR θ n y) =
        comp n (fun e => ray (cen n e (recR θ n y)).start) (recR θ n y) := glued_eq fun e => (hE e).fin
    rw [e]
    have same : recR θ n (comp n (fun e => ray (cen n e (recR θ n y)).start) (recR θ n y)) = recR θ n y := d.same
    refine ⟨fun e => ⟨d.pass e, ?_⟩, ⟨d.chord, d.simple, d.off _ hR.off⟩, same⟩
    rw [same]; exact (hy e).2

end IGBlueprint.Lib.N14_1FinTrc
