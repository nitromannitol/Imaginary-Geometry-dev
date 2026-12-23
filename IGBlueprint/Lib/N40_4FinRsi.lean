import IGBlueprint.Lib.N40_4FinRmk
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 40.4: the mean at the fresh sides of the run

`run_side`: at a point of the bank of the run drawn after the last change, except at the finitely many places of the marks, the
mean of the residual field has the boundary value of the exterior mean of the run alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

variable {p : Seed} {K : ℝ} {u : StrictPlan}

/-- The point `θ` of the bank of `e` at the time `q` was drawn after the time `a`. -/
structure Fresh (e : PlaneRay) (a q θ : ℝ) : Prop where
  vis : Vis e q (θ : ℂ)
  at_ : ∃ b ∈ Icc a q, e.η b = Complex.exp (Psi e q (θ : ℂ))
  side : θ + e.U q ∈ Ioo 0 (2 * π - e.X q) ∨ θ + e.U q ∈ Ioo (-e.X q) 0

/-- The finitely many places of the marks of the word `a`, on both sides of the tip. -/
def spots (e : PlaneRay) (q : ℝ) (a : CircleWord) : Set ℝ := places e q a ∪ (fun θ : ℝ => θ + 2 * π) ⁻¹' places e q a

theorem spots_finite (e : PlaneRay) (q : ℝ) (a : CircleWord) : (spots e q a).Finite :=
  (places_finite e q a).union ((places_finite e q a).preimage (add_left_injective (2 * π)).injOn)

/-- The mean `J` has the boundary value of the exterior mean of `e` at the point `θ` of the circle. -/
def SideVal (e : PlaneRay) (p : Seed) (q φ : ℝ) (J : ℂ → ℝ) (θ : ℝ) : Prop :=
  Tendsto (fun v => J (Complex.exp (Psi e q v)) - (e.extMean p q (Complex.exp (Psi e q v)) - φ * p.σ)) (𝓝[H] (θ : ℂ)) (𝓝 0)

theorem exp_turn (v : ℂ) : Complex.exp (Complex.I * (v + ((2 * π : ℝ) : ℂ))) = Complex.exp (Complex.I * v) := by
  rw [mul_add, Complex.exp_add]
  have : Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [mul_comm]; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

/-- The flank limit at a fresh point. -/
theorem fresh_lim {e : PlaneRay} {ρ a q θ : ℝ} {m : ℝ → CircleWord} (h : Fine e) (hm : MkAt e ρ a m)
    (hF : Fresh e a q θ) (hpl : θ ∉ spots e q (m q)) (Q C : ℝ) :
    Tendsto (fun v : ℂ => (m q).harmonic Q C (Complex.exp (Complex.I * v)) -
      (e.lifted ρ q).harmonic Q C (Complex.exp (Complex.I * v))) (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  obtain ⟨b, hb, hbz⟩ := hF.at_
  obtain ⟨c, hl, hcz⟩ := bank_last h hF.vis
  have hac : a ≤ c := by
    by_contra hcon
    exact hl.2 b (by linarith [hb.1]) hb.2 (hbz.trans hcz.symm)
  rcases hF.side with hθ | hθ
  · exact flank_lim h hm hF.vis hl hcz hac (fun h' => hpl (Or.inl h')) (Or.inl hθ) Q C
  · have hv : Vis e q ((θ + 2 * π : ℝ) : ℂ) := by
      refine ⟨by simp, ?_⟩
      rw [show ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + ((2 * π : ℝ) : ℂ) by push_cast; ring, exp_turn]
      exact hF.vis.2
    have hcz' : e.η c = Complex.exp (Psi e q ((θ + 2 * π : ℝ) : ℂ)) := by
      have h1 := inv_exp h.gen hv
      rw [show ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + ((2 * π : ℝ) : ℂ) by push_cast; ring, exp_turn, inv_exp h.gen hF.vis] at h1
      rw [hcz, show ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + ((2 * π : ℝ) : ℂ) by push_cast; ring]
      exact OnePoint.coe_injective h1
    have h2 := flank_lim h hm hv hl hcz' hac (fun h' => hpl (Or.inr h')) (Or.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) Q C
    have h3 : Tendsto (fun v : ℂ => v + ((2 * π : ℝ) : ℂ)) (𝓝[H] (θ : ℂ)) (𝓝[H] ((θ + 2 * π : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [Complex.ofReal_add]
        exact ((by fun_prop : Continuous fun v : ℂ => v + ((2 * π : ℝ) : ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        show 0 < (v + ((2 * π : ℝ) : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv
    refine (h2.comp h3).congr fun v => ?_
    simp only [Function.comp_apply, exp_turn]

/-- **The mean at the fresh sides of the run.** -/
theorem run_side (hp : p.sector K) (hu : u.valid) {q : ℚ} {D : WPField p.r → PlaneField} (R : RunRes u p q D) :
    ∀ᵐ x ∂wpField p.r, let c := run u p (sectorField p x)
      c.done = false → ∀ a : ℝ, (∀ i ∈ c.stages, i.2 ≤ a) → a < q → ∀ θ ρ : ℝ, Fresh c.e a q θ →
        θ ∉ spots c.e q (c.marks q) → 0 < ρ →
        (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi c.e q v) ∈ offRun u p q x) →
        SideVal c.e p q c.angle (hvalue (sectorField p x - D x)) θ := by
  filter_upwards [bank_run hp hu R, run_mk hp hu] with x h1 ⟨h2, h3⟩
  intro c hd a ha haq θ ρ hF hpl hρ hmap
  have h4 := h1 hd (fun i hi => (ha i hi).trans_lt haq) θ ρ hρ hmap
  have h5 := (h4.add (fresh_lim h2 (h3 a ha) hF hpl p.q p.C))
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  unfold gapJ PlaneRay.extMean
  rw [(ext_Psi h2.gen q hv).2]
  ring

end IGBlueprint.Lib.N40_4Fin
