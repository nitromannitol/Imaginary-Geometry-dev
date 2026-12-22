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

/-- A common tail of the two clocks from the passage time of the meeting puts the rest of the
line on the wall. -/
private theorem tail_on_wall {a b : Passage} {w z : ℂ} {c d : Curve} {g g' : ℝ → Sph}
    (R : PairRep a b w z c d g g') {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {v : ℝ}
    (hrun : c.run s = pt (b.pos v))
    (hclk : ∀ φ : I ≃o I, (∀ t : I, c.run t = g (φ t)) → ∀ u : ℝ, sig u = φ ⟨s, hs⟩ →
      a.pos u = b.pos v → ∃ v', Clk a b u v') :
    ∀ t ∈ Icc s 1, c.run t ∈ d.trace := by
  intro t ht
  have hc : c = Curve.ofFun g := R.left
  have hd : d = Curve.ofFun g' := R.right
  rw [hd]
  obtain ⟨φ, hφ'⟩ := run_param_of_noPause R.contg (noPause_of_sig R.tamea R.sigg)
  obtain ⟨χ, hχ⟩ := run_param_of_noPause R.conth (noPause_of_sig R.tameb R.sigh)
  have hφ : ∀ u : I, c.run u = g (φ u) := by
    rw [hc]
    exact hφ'
  have htr : ∀ u : I, g' u ∈ (Curve.ofFun g').trace := by
    intro u
    refine ⟨(χ.symm u : ℝ), (χ.symm u).2, ?_⟩
    rw [hχ, χ.apply_symm_apply]
  have hφ1 : φ 1 = 1 := by
    refine le_antisymm (φ 1).2.2 ?_
    have h1 := φ.monotone (show φ.symm 1 ≤ 1 from (φ.symm 1).2.2)
    rwa [φ.apply_symm_apply] at h1
  have hg1 : g ((1 : I) : ℝ) = pole := R.g1
  have hgs : g (φ ⟨s, hs⟩) = pt (b.pos v) := by
    rw [← hφ]
    exact hrun
  set σ : ℝ := (φ ⟨s, hs⟩ : ℝ) with hσ
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne (φ ⟨s, hs⟩).2.1 fun h0 => ?_
    rw [← h0, R.g0] at hgs
    exact R.missb v (OnePoint.coe_injective hgs).symm
  have hσ1 : σ < 1 := by
    refine lt_of_le_of_ne (φ ⟨s, hs⟩).2.2 fun h1 => ?_
    rw [h1, R.g1] at hgs
    exact OnePoint.infty_ne_coe _ hgs
  have hpos : a.pos (logit σ) = b.pos v := by
    have h1 := R.sigg (logit σ)
    rw [sig_logit hσ0 hσ1, hgs] at h1
    exact (OnePoint.coe_injective h1).symm
  obtain ⟨v', e, -, -, -, hEq, -⟩ := hclk φ hφ (logit σ) (sig_logit hσ0 hσ1) hpos
  have hrt := hφ ⟨t, hs.1.trans ht.1, ht.2⟩
  change c.run t = g (φ ⟨t, hs.1.trans ht.1, ht.2⟩) at hrt
  rw [hrt]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have : (⟨t, hs.1.trans ht.1, ht.2⟩ : I) = 1 := Subtype.ext h1
    rw [this, hφ1, hg1, ← R.h1]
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
    have h2 := R.sigg (logit τ)
    rw [sig_logit hτ0 hτ1] at h2
    have h3 : b.pos (e (logit τ)) = a.pos (logit τ) := hEq hle
    have h4 := R.sigh (e (logit τ))
    rw [h3, ← h2] at h4
    rw [← h4]
    refine htr ⟨sig (e (logit τ)), ?_⟩
    have h5 : 0 ≤ sig (e (logit τ)) := by
      unfold sig
      positivity
    have h6 : sig (e (logit τ)) ≤ 1 := by
      unfold sig
      rw [div_le_one (by positivity)]
      linarith [Real.exp_pos (e (logit τ))]
    exact ⟨h5, h6⟩

/-- The sample of the wall from `z` of the angle `θ`. -/
private theorem wall_sample {P : Measure Ω} {z : ℂ} {h : Ω → PlaneField} {L R : Ω → Ray}
    {k θ : ℝ} (hθ : θ = π/2 ∨ θ = -π/2)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ordinarySample P (.plane (period k)) k z θ h (fun x => if θ = π/2 then L x else R x) := by
  rcases hθ with h1 | h1
  · have : (fun x => if θ = π/2 then L x else R x) = L := by
      funext x
      rw [ite_eq_left h1]
    rw [this, h1]
    exact hl
  · have hne : θ ≠ π/2 := by
      have := Real.pi_pos
      intro h2
      linarith
    have : (fun x => if θ = π/2 then L x else R x) = R := by
      funext x
      rw [ite_eq_right hne]
    rw [this, h1]
    exact hr

private theorem ownWall_eq (z : ℂ) (L R : Ω → Ray) (θ : ℝ) (x : Ω) :
    ownWall z L R θ x = planeBranch z (if θ = π/2 then L x else R x) := by
  unfold ownWall
  by_cases h1 : θ = π/2
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- The two passages, of the line from `w` and of the wall, are represented together. -/
private theorem ae_wall_rep (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (hwz : w ≠ z) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ) :
    ∀ᵐ x ∂P, ∃ g g' : ℝ → Sph, PairRep (Passage.ray ⊤ w (Lθ x) k θ)
      (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ) w z
      (planeBranch w (Lθ x)) (ownWall z L R θ x) g g' := by
  have hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η := by
    intro y hy
    exact polarity (Seed.flow k 0 0) (flow_good hk) (show k < 4 from hk.2) hy
  have hX := wall_sample hθ hl hr
  filter_upwards [ae_pair_rep k θ hk hpol (Background.plane (period k)) P h hLθ.1 rfl hp hLθ.2.1
    w z Lθ _ hwz hLθ.2.2 hX.2.2] with x hx
  obtain ⟨g, g', R'⟩ := hx
  refine ⟨g, g', ?_⟩
  rw [ownWall_eq]
  exact R'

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
  have hX := wall_sample hθ hl hr
  filter_upwards [ae_wall_rep k P z h L R hk' hp hl hr θ hθ w hwz Lθ hLθ,
    ae_meetRule k θ hk' h83 (Background.plane (period k)) P h hLθ.1 rfl hp hLθ.2.1
      w z Lθ _ hwz hLθ.2.2 hX.2.2] with x hx hm
  obtain ⟨g, g', R'⟩ := hx
  intro e s hs q hrun hq
  obtain ⟨v, hv⟩ := own_pos (z := z) hθ hq
  rw [← hv] at hrun
  refine tail_on_wall R' hs hrun fun _ _ u _ hu => ⟨v, ?_⟩
  exact clk_of_meet hk' h83 R'.tamea R'.tameb hm.2.2 hu

/-- For every `κ`: the line stays on the wall once the two passages leave a common point
together. The rule `hcont` is the continuation of common incoming arcs, and `hpinch` says that
the line and the wall leave a pinch point together. What `Q` records of the way there is free. -/
theorem line_merges_of_pinch (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (hwz : w ≠ z) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ)
    (Q : Ω → Side → ℝ → ℂ → Prop)
    (hcont : ∀ᵐ x ∂P, ContRule (Passage.ray ⊤ w (Lθ x) k θ)
      (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ))
    (hpinch : ∀ᵐ x ∂P, ∀ (e : Side), ∀ s ∈ Icc (0:ℝ) 1, ∀ q : ℂ,
      (planeBranch w (Lθ x)).run s = pt (z + Complex.exp q) →
      q ∈ range (incidentPair k (wallData L R x) e).1.pos →
      q ∈ range (incidentPair k (wallData L R x) e).2.pos → Q x e s q →
      ∀ g : ℝ → Sph, ContinuousOn g I →
      (∀ u, g (sig u) = pt ((Passage.ray ⊤ w (Lθ x) k θ).pos u)) →
      ∀ φ : I ≃o I, (∀ t : I, (planeBranch w (Lθ x)).run t = g (φ t)) →
      ∀ hs : s ∈ Icc (0:ℝ) 1, ∀ u : ℝ, sig u = φ ⟨s, hs⟩ →
        ∃ v, (Passage.ray ⊤ w (Lθ x) k θ).sameOut
          (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ) u v) :
    ∀ᵐ x ∂P, ∀ (e : Side), ∀ s ∈ Icc (0:ℝ) 1, ∀ q : ℂ,
      (planeBranch w (Lθ x)).run s = pt (z + Complex.exp q) →
      q ∈ range (incidentPair k (wallData L R x) e).1.pos →
      q ∈ range (incidentPair k (wallData L R x) e).2.pos → Q x e s q →
      ∀ t ∈ Icc s 1, (planeBranch w (Lθ x)).run t ∈ (ownWall z L R θ x).trace := by
  filter_upwards [ae_wall_rep k P z h L R hk hp hl hr θ hθ w hwz Lθ hLθ, hcont, hpinch]
    with x hx hc hm
  obtain ⟨g, g', R'⟩ := hx
  intro e s hs q hrun h1 h2 hQ
  have hq : q ∈ range (ownPassage k (wallData L R x) e θ).pos := by
    have key : ∀ (c : Prop) [Decidable c] (a b : Passage), q ∈ range a.pos → q ∈ range b.pos →
        q ∈ range (if c then e.select a b else e.select b a).pos := by
      intro c _ a b ha hb
      unfold Side.select
      split_ifs
      exacts [ha, hb, hb, ha]
    exact key _ _ _ h1 h2
  obtain ⟨v, hv⟩ := own_pos (z := z) hθ hq
  have hrun' := hrun
  rw [← hv] at hrun'
  refine tail_on_wall R' hs hrun' fun φ hφ u hu _ => ?_
  obtain ⟨v', hout⟩ := hm e s hs q hrun h1 h2 hQ g R'.contg R'.sigg φ hφ hs u hu
  obtain ⟨u1, -, v1, -, hsu, htv, hpiece⟩ := hout
  exact ⟨v', exists_tail_clock R'.tamea R'.tameb fun T =>
    match_unbounded R'.tamea R'.tameb hc (match_of_piece R'.tamea R'.tameb hsu htv hpiece) T⟩

end IGBlueprint.Lib.N34_4
