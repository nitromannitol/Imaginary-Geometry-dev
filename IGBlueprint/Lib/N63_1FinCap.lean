import IGBlueprint.Lib.N63_1FinShw

/-!
# Node 63.1: the cap at a contact with the old shore of the other side

`cap_old`: near a point of the old shore of the other side the launch word has one weight, and the map of the half-plane to the plane gives a cap
whose bank is a piece of the arm of the lower label. `carry_contact`: the arc goes on along the ray on which it comes to this point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid StageGoodD Reads Carried)

variable {d : Host} {s : Side}

theorem Pw_facts {E : PlaneRay} (hE : Nice E) {n : ℤ} {i : ℕ} (h : d.b.ray i s = (E.addIndex n).sequence) :
    (Pw d i s).pos = N28_4Fin.pos E (d.b.label i) ∧ (Pw d i s).I = univ ∧ (Pw d i s).offset = -s.opp.θ * chi (dual d.K) := by
  unfold Pw
  rw [h]
  refine ⟨funext fun t => hE.pos_eq t, hE.dom, ?_⟩
  show -s.opp.θ * (Seed.flow (dual d.K) 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow (dual d.K) 0 0).r = _
  push_cast
  rw [zero_mul, sub_zero]; rfl

/-- **The cap at a contact with the old shore of the other side.** -/
theorem cap_old (hK : narrow d.K) (S : N50_2Fin.Site d) (R : resolved d) (X : Sit d) {E : Side → PlaneRay}
    (hE : ∀ s, Nice (E s) ∧ ∃ n : ℤ, d.b.ray d.j s = ((E s).addIndex n).sequence) (hs : ft (depth d) s ≠ pole) {x₀ : ℝ} (h0 : 0 < s.opp.sign * x₀)
    (h1 : ft (depth d) s.opp ≠ pole → s.opp.sign * x₀ < s.opp.sign * pos (depth d) s.opp) {arg : ℂ → ℝ} (hL : Lift H (localCoord (Fo d s)) arg) :
    ∃ D : Receiver, D.F = Fo d s ∧ D.arg = arg ∧ x₀ - pos (depth d) s ∈ D.base ∧ points D.cap ⊆ H ∧
      D.meets (Pw d d.j s.opp) (lau d.K (depth d) s) (-(dual d.K / 2)) ∧ MapsTo D.F D.rim (onSphere ⊤) := by
  have he := depths R
  have hp := pos_ray he hs
  set y₀ := x₀ - pos (depth d) s with hy₀
  set P := pos (depth d) s with hP
  -- the interval of one weight
  let U : Set ℝ := {y | 0 < s.opp.sign * (y + P) ∧ (ft (depth d) s.opp ≠ pole → s.opp.sign * (y + P) < s.opp.sign * pos (depth d) s.opp)}
  have hU : ∀ᶠ y in 𝓝 y₀, y ∈ U := by
    have hc : Continuous fun y : ℝ => s.opp.sign * (y + P) := by fun_prop
    have e1 : y₀ + P = x₀ := by rw [hy₀]; ring
    refine (hc.continuousAt.eventually_const_lt (show 0 < s.opp.sign * (y₀ + P) by rw [e1]; exact h0)).and ?_
    by_cases hf : ft (depth d) s.opp = pole
    · exact Eventually.of_forall fun y h => absurd hf h
    · exact (hc.continuousAt.eventually_lt_const (show s.opp.sign * (y₀ + P) < _ by rw [e1]; exact h1 hf)).mono fun y hy _ => hy
  have hUr : ∀ y ∈ U, 0 < s.opp.sign * y := fun y hy => by
    have h2 := hy.1
    rw [mul_add] at h2
    have h3 := sign_opp s
    rw [h3] at h2 ⊢; linarith
  -- the wall
  obtain ⟨T, t1, t2, t3⟩ := v_wall S hE s.opp
  obtain ⟨nE, n, hn⟩ := hE s.opp
  obtain ⟨p1, p2, -⟩ := Pw_facts nE hn
  obtain ⟨r₀, hr₀, HR⟩ := cap_at X.extV (inc_shift (phi_inc S R) P) (e := s.opp) (y₀ := y₀) (hU.mono fun y hy => by
      show ∃ p : ℝ, Phi d (translate (P : ℂ) (realPt y)) = realPt p ∧ _
      rw [N7_3Fin.translate_realPt]
      exact phi_old S he hy.1 hy.2) (a := Pw d d.j s.opp) p2 (fun t => by rw [p1]; exact (nE.ridge d.u).arc t) t1 t2 (fun y hy => by rw [p1]; exact t3 y hy) arg
  obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 hU
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  obtain ⟨c1, c2, c3, c4⟩ := HR _ hr (min_le_left _ _)
  have hb : ∀ y ∈ Ioo (y₀ - min r₀ r₁) (y₀ + min r₀ r₁), y ∈ U := fun y hy => h2 y (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1, min_le_right r₀ r₁], by linarith [hy.2, min_le_right r₀ r₁]⟩)
  have hcap : points (win (H ∩ ball (y₀ : ℂ) (min r₀ r₁))) ⊆ H := fun z hz => (interior_subset hz).1
  refine ⟨⟨y₀, min r₀ r₁, s.opp, Fo d s, arg⟩, rfl, rfl, ⟨by show y₀ - _ < y₀; linarith, by show y₀ < y₀ + _; linarith⟩, hcap, ⟨hr, ⟨isOpen_Ioo,
    isConnected_Ioo (by linarith), fun y hy => hUr y (hb y hy), fun y hy => ?_⟩, c1, c2, ?_, ⟨hL.1.mono hcap, fun z hz => hL.2 z (hcap hz)⟩, c4⟩, c3⟩
  · have := hb y hy
    exact cum_opp hK he hs this.1 this.2
  · exact fun z hz => (differentiableAt_of_deriv_ne_zero (hL.2 z (hcap hz)).1).differentiableWithinAt

end IGBlueprint.Lib.N63_1Fin
