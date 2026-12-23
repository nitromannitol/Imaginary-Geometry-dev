import IGBlueprint.Lib.N34_4RoomExitReduce
import IGBlueprint.Lib.N28_4Clean
import IGBlueprint.Lib.N28_4Polarity
import IGBlueprint.Lib.N27_1TurnShift

/-! # Node 34.4: the flow line from another point merges with the wall, `κ ≤ 8/3`

Two lines of the same angle which meet share their tails from the meeting point on (node 28.4).
So once the line from `w` reaches the wall of its own angle it stays on it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N24_5Ray

local notation "I" => unitInterval

variable {Ω : Type} [MeasurableSpace Ω]

private theorem exp_deck (j : ℤ) (q : ℂ) : Complex.exp (deck j q) = Complex.exp q := by
  unfold deck
  rw [Complex.exp_add]
  have : Complex.exp ((fullTurn : ℂ) * (j : ℂ) * Complex.I) = 1 := by
    have h2 : (fullTurn : ℂ) * (j : ℂ) * Complex.I = j * (2 * Real.pi * Complex.I) := by
      unfold fullTurn
      push_cast
      ring
    rw [h2]
    exact Complex.exp_int_mul_two_pi_mul_I j
  rw [this, mul_one]

private theorem ray_pos (z : ℂ) (y : Ray) (k θ v : ℝ) :
    (Passage.ray ⊤ z y k θ).pos v = Complex.exp (Ray.logPath ⊤ y v) + z := by
  change Complex.exp ((Passage.logLine (around ⊤ z) y (.flow k 0 0) θ 0).pos v) + z = _
  rw [around_top]
  change Complex.exp (deck 0 (Ray.logPath ⊤ y v)) + z = _
  rw [exp_deck]

/-- A point of the own wall passage, read in the plane, is a point of the ray from `z`. -/
theorem own_pos {z : ℂ} {L R : Ω → Ray} {k θ : ℝ} (hθ : θ = π/2 ∨ θ = -π/2) {x : Ω} {e : Side}
    {q : ℂ} (hq : q ∈ range (ownPassage k (wallData L R x) e θ).pos) :
    ∃ v, (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ).pos v = z + Complex.exp q := by
  obtain ⟨v, rfl⟩ := hq
  refine ⟨v, ?_⟩
  rw [ray_pos, add_comm]
  congr 1
  rcases hθ with rfl | rfl
  · rw [ite_eq_left rfl]
    have h1 : (ownPassage k (wallData L R x) e (π/2)).pos v =
        deck 0 (Ray.logPath ⊤ ((L x).addIndex (L x).groundIndex) v) := by
      unfold ownPassage
      rw [ite_eq_left rfl]
      cases e <;> rfl
    rw [h1, N27_1.TurnShift.logPath_addIndex, exp_deck, exp_deck]
  · have hne : -π/2 ≠ π/2 := by
      have := Real.pi_pos
      intro h
      linarith
    rw [ite_eq_right hne]
    have h1 : ∃ j : ℤ, (ownPassage k (wallData L R x) e (-π/2)).pos v =
        deck j (Ray.logPath ⊤ ((R x).addIndex (L x).groundIndex) v) := by
      unfold ownPassage
      rw [ite_eq_right hne]
      cases e
      all_goals first | exact ⟨1, rfl⟩ | exact ⟨0, rfl⟩
    obtain ⟨j, h1⟩ := h1
    rw [h1, N27_1.TurnShift.logPath_addIndex, exp_deck, exp_deck]

private theorem sig_strict : StrictMono sig := by
  intro a b hab
  unfold sig
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_lt_exp.2 hab]

/-- For `κ ≤ 8/3`, the line from `w` of the angle `θ` stays on the wall from `z` of the same
angle once it has reached the wall passage. -/
theorem line_merges_low (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (h83 : k ≤ 8/3) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (hwz : w ≠ z) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ) :
    ∀ᵐ x ∂P, ∀ (e : Side), ∀ s ∈ Icc (0:ℝ) 1, ∀ q : ℂ,
      (planeBranch w (Lθ x)).run s = pt (z + Complex.exp q) →
      q ∈ range (ownPassage k (wallData L R x) e θ).pos →
      ∀ t ∈ Icc s 1, (planeBranch w (Lθ x)).run t ∈ (ownWall z L R θ x).trace := by
  have hk' : flowing k := ⟨by linarith, by linarith⟩
  set X : Ω → Ray := fun x => if θ = π/2 then L x else R x with hXdef
  have hX : ordinarySample P (.plane (period k)) k z θ h X := by
    rcases hθ with h1 | h1
    · have : X = L := by
        funext x
        simp only [hXdef, ite_eq_left h1]
      rw [this, h1]
      exact hl
    · have hne : θ ≠ π/2 := by
        have := Real.pi_pos
        intro h2
        linarith
      have : X = R := by
        funext x
        simp only [hXdef, ite_eq_right hne]
      rw [this, h1]
      exact hr
  have hown : ∀ x, ownWall z L R θ x = planeBranch z (X x) := by
    intro x
    unfold ownWall
    by_cases h1 : θ = π/2
    · simp only [hXdef, ite_eq_left h1]
    · simp only [hXdef, ite_eq_right h1]
  have hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η := by
    intro y hy
    exact polarity (Seed.flow k 0 0) (flow_good hk') (show k < 4 by linarith) hy
  have hfit := hLθ.1
  have hlaw := hLθ.2.1
  filter_upwards [ae_pair_rep k θ hk' hpol (Background.plane (period k)) P h hfit rfl hp hlaw w z Lθ X hwz hLθ.2.2 hX.2.2,
    ae_meetRule k θ hk' h83 (Background.plane (period k)) P h hfit rfl hp hlaw w z Lθ X hwz hLθ.2.2 hX.2.2] with x hx hm
  obtain ⟨g, g', R'⟩ := hx
  intro e s hs q hrun hq t ht
  obtain ⟨v, hv⟩ := own_pos (z := z) hθ hq
  change (Passage.ray ⊤ z (X x) k θ).pos v = z + Complex.exp q at hv
  have hc : planeBranch w (Lθ x) = Curve.ofFun g := R'.left
  have hd : planeBranch z (X x) = Curve.ofFun g' := R'.right
  rw [hown, hd]
  rw [hc] at hrun ⊢
  obtain ⟨φ, hφ⟩ := run_param_of_noPause R'.contg (noPause_of_sig R'.tamea R'.sigg)
  obtain ⟨χ, hχ⟩ := run_param_of_noPause R'.conth (noPause_of_sig R'.tameb R'.sigh)
  have htr : ∀ u : I, g' u ∈ (Curve.ofFun g').trace := by
    intro u
    refine ⟨(χ.symm u : ℝ), (χ.symm u).2, ?_⟩
    rw [hχ, χ.apply_symm_apply]
  have hφ1 : φ 1 = 1 := by
    refine le_antisymm (φ 1).2.2 ?_
    have h1 := φ.monotone (show φ.symm 1 ≤ 1 from (φ.symm 1).2.2)
    rwa [φ.apply_symm_apply] at h1
  have hg1 : g ((1 : I) : ℝ) = pole := R'.g1
  have hgs : g (φ ⟨s, hs⟩) = pt (z + Complex.exp q) := by
    rw [← hφ]
    exact hrun
  set σ : ℝ := (φ ⟨s, hs⟩ : ℝ) with hσ
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne (φ ⟨s, hs⟩).2.1 fun h0 => ?_
    rw [← h0, R'.g0, ← hv] at hgs
    exact R'.missb v (OnePoint.coe_injective hgs).symm
  have hσ1 : σ < 1 := by
    refine lt_of_le_of_ne (φ ⟨s, hs⟩).2.2 fun h1 => ?_
    rw [h1, R'.g1] at hgs
    exact OnePoint.infty_ne_coe _ hgs
  have hpos : (Passage.ray ⊤ w (Lθ x) k θ).pos (logit σ) =
      (Passage.ray ⊤ z (X x) k θ).pos v := by
    have h1 := R'.sigg (logit σ)
    rw [sig_logit hσ0 hσ1, hgs] at h1
    rw [hv]
    exact (OnePoint.coe_injective h1).symm
  obtain ⟨c, -, -, -, hEq, -⟩ := clk_of_meet hk' h83 R'.tamea R'.tameb hm.2.2 hpos
  have hrt := hφ ⟨t, hs.1.trans ht.1, ht.2⟩
  change (Curve.ofFun g).run t = g (φ ⟨t, hs.1.trans ht.1, ht.2⟩) at hrt
  rw [hrt]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have : (⟨t, hs.1.trans ht.1, ht.2⟩ : I) = 1 := Subtype.ext h1
    rw [this, hφ1, hg1, ← R'.h1]
    exact htr 1
  · set τ : ℝ := (φ ⟨t, hs.1.trans ht.1, ht.2⟩ : ℝ) with hτ
    have hστ : σ ≤ τ := φ.monotone (show (⟨s, hs⟩ : I) ≤ ⟨t, hs.1.trans ht.1, ht.2⟩ from ht.1)
    have hτ1 : τ < 1 := by
      have h2 := φ.strictMono (show (⟨t, hs.1.trans ht.1, ht.2⟩ : I) < 1 from h1)
      rw [hφ1] at h2
      exact h2
    have hτ0 : 0 < τ := hσ0.trans_le hστ
    have hle : logit σ ≤ logit τ := by
      rw [← sig_strict.le_iff_le, sig_logit hσ0 hσ1, sig_logit hτ0 hτ1]
      exact hστ
    have h2 := R'.sigg (logit τ)
    rw [sig_logit hτ0 hτ1] at h2
    have h3 : (Passage.ray ⊤ z (X x) k θ).pos (c (logit τ)) =
        (Passage.ray ⊤ w (Lθ x) k θ).pos (logit τ) := hEq hle
    have h4 := R'.sigh (c (logit τ))
    rw [h3, ← h2] at h4
    rw [← h4]
    refine htr ⟨sig (c (logit τ)), ?_⟩
    have h5 : 0 ≤ sig (c (logit τ)) := by
      unfold sig
      positivity
    have h6 : sig (c (logit τ)) ≤ 1 := by
      unfold sig
      rw [div_le_one (by positivity)]
      linarith [Real.exp_pos (c (logit τ))]
    exact ⟨h5, h6⟩

end IGBlueprint.Lib.N34_4
