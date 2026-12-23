import IGBlueprint.Lib.N11_4TfsGeo
import IGBlueprint.Lib.N11_4TfsInn

/-! # Node 11.4, the third gate: the two sides of a chord

`sideStepW_redraw : SideStepW .redraw`. The near flanks meet at the end only and reach the circle in the right order (`Pln.only`, `Pln.order`); the part
which the domain of the chord sees lies between them up to the level `6L` (`Pln.inner`). -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tfa (keyArcs lev up rad turn_turn mem_lev endPt outArc on cut dom Meet InnerW SideStepW)

variable {J₀ J₁ : Junction} {x : MidChord} {u : Side → ℝ} {A B R : ℝ}

/-- A point of the closed half plane on the circle, on the side of `cr R A` away from the finish of the other arc. -/
theorem outer_right (hR : 0 < R) (hA : A ∈ Icc 0 Real.pi) {z w : ℂ} (e : pt w = cr R A) (hz : 0 ≤ z.im) (hn : ‖z‖ = ‖w‖) (h : w.re ≤ z.re) :
    pt z ∈ Rnd R 0 A := by
  have hw : ‖w‖ = R := (congrArg (fun p => ‖value p‖) e).trans (cr_norm hR A)
  obtain ⟨θ, hθ, e'⟩ := cr_surj (p := pt z) (StrongMarkov.pt_mem_closure_half' hz) (OnePoint.coe_ne_infty _) (hn.trans hw)
  have h1 : w.re = R * Real.cos A := congrArg (fun p => (value p).re) e
  have h2 : z.re = R * Real.cos θ := congrArg (fun p => (value p).re) e'
  rw [h1, h2] at h
  exact ⟨θ, ⟨hθ.1, (Real.strictAntiOn_cos.le_iff_ge hA hθ).1 (le_of_mul_le_mul_left h hR)⟩, e'.symm⟩

theorem outer_left (hR : 0 < R) (hB : B ∈ Icc 0 Real.pi) {z w : ℂ} (e : pt w = cr R B) (hz : 0 ≤ z.im) (hn : ‖z‖ = ‖w‖) (h : z.re ≤ w.re) :
    pt z ∈ Rnd R B Real.pi := by
  have hw : ‖w‖ = R := (congrArg (fun p => ‖value p‖) e).trans (cr_norm hR B)
  obtain ⟨θ, hθ, e'⟩ := cr_surj (p := pt z) (StrongMarkov.pt_mem_closure_half' hz) (OnePoint.coe_ne_infty _) (hn.trans hw)
  have h1 : w.re = R * Real.cos B := congrArg (fun p => (value p).re) e
  have h2 : z.re = R * Real.cos θ := congrArg (fun p => (value p).re) e'
  rw [h1, h2] at h
  exact ⟨θ, ⟨(Real.strictAntiOn_cos.le_iff_ge hθ hB).1 (le_of_mul_le_mul_left h hR), hθ.2⟩, e'.symm⟩

/-- The fixed point beyond the circle. -/
theorem turn_base (J : Junction) : J.e.turn (pt (N11_4Tfa.basePt J)) = pt ((Real.exp (21 * J.L) : ℂ) * I) := by
  unfold N11_4Tfa.basePt
  cases J.e
  · show pt _ = pt _
    simp [End.sign]
  · show exchange (pt _) = pt _
    have h0 : ((Real.exp (-(End.top.sign * (21 * J.L))) : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') I_ne_zero
    rw [N17_2Raw.exchange_pt h0]
    congr 1
    rw [show End.top.sign * (21 * J.L) = 21 * J.L by simp [End.sign], Real.exp_neg, mul_inv, Complex.inv_I]
    push_cast
    rw [inv_inv]; ring

/-- The domain between the near arcs, back in the coordinates of the shields. -/
theorem cm_dom (hL : 0 < J₁.L) (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ Real.pi)
    (hD : Off (Real.exp (20 * J₁.L)) (full (Real.exp (20 * J₁.L)) (cs J₁ x) u A B) (Cm (Real.exp (20 * J₁.L)) (full (Real.exp (20 * J₁.L)) (cs J₁ x) u A B)))
    (ei : cs J₁ x .right (u .right) = cr (Real.exp (20 * J₁.L)) A) (eo : cs J₁ x .left (u .left) = cr (Real.exp (20 * J₁.L)) B)
    (h1 : ∀ s p, p ∈ (keyArcs J₁ x (departSide J₁.e s)).trace ↔ J₁.e.turn p ∈ NA (cs J₁ x) u s)
    (h2 : ∀ s, J₁.e.turn (keyArcs J₁ x (departSide J₁.e s)).finish = cs J₁ x s (u s)) :
    J₁.e.turn '' Cm (Real.exp (20 * J₁.L)) (full (Real.exp (20 * J₁.L)) (cs J₁ x) u A B) ⊆ dom J₁ ∅ (keyArcs J₁ x) := by
  have hR : 0 < Real.exp (20 * J₁.L) := Real.exp_pos _
  have hAm : A ∈ Icc 0 Real.pi := ⟨hA, hAB.le.trans hB⟩
  have hBm : B ∈ Icc 0 Real.pi := ⟨hA.trans hAB.le, hB⟩
  refine IsPreconnected.subset_connectedComponentIn (isPreconnected_connectedComponentIn.image _ (mob_turn J₁.e).cont.continuousOn) ?_ ?_
  · refine ⟨J₁.e.turn (pt (N11_4Tfa.basePt J₁)), hD.far ?_, turn_turn _ _⟩
    rw [turn_base]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show 0 < (((Real.exp (21 * J₁.L) : ℝ) : ℂ) * I).im
      simp [-Complex.ofReal_exp, Real.exp_pos]
    · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_exp.2 (by linarith)
  · rintro _ ⟨q, hq, rfl⟩ hk
    refine hD.off hq ?_
    rcases hk with (hk | hk) | hk
    · exact Or.inl (Or.inl (Or.inl (Or.inl fun k => hk ((mob_turn J₁.e).half.mapsTo k))))
    · exact absurd hk (notMem_empty _)
    · obtain ⟨s, hs | ⟨z, w, e1, e2, hz, hn, hle⟩⟩ := mem_iUnion.1 hk
      · have := (h1 s _).1 hs
        rw [turn_turn] at this
        exact Or.inl (Or.inl (na_base s this))
      · have e3 : q = pt z := N11_4Tfa.turn_inj J₁.e e1
        have e4 : pt w = cs J₁ x s (u s) := by rw [← h2 s, ← turn_turn J₁.e (pt w), ← e2]; rfl
        rw [e3]
        cases s
        · refine Or.inr (outer_left hR hBm (e4.trans eo) hz hn ?_)
          have : (-1 : ℝ) * w.re ≤ -1 * z.re := hle
          linarith
        · refine Or.inl (Or.inr (outer_right hR hAm (e4.trans ei) hz hn ?_))
          have : (1 : ℝ) * w.re ≤ 1 * z.re := hle
          linarith

/-- **`SideStepW .redraw`: the two sides of a chord.** -/
theorem sideStepW_redraw : SideStepW .redraw := by
  intro J₀ J₁ E _ _ r₀ r₁ _ _ ρ _ N₀ B₀ N Q ε _ _ x ok hf hr
  obtain ⟨u, P, h1, h2⟩ := pln E ok hf hr
  have hR : 0 < Real.exp (20 * J₁.L) := Real.exp_pos _
  obtain ⟨A, B, hA, hAB, hB, ei, eo⟩ := P.order
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨hp, hq⟩
    have key : ∀ t, p ∈ (keyArcs J₁ x t).trace := by rintro (_ | _); exacts [hp, hq]
    have h3 := P.only ⟨(h1 .left p).1 (key _), (h1 .right p).1 (key _)⟩
    have h4 : J₁.e.turn p = pt 0 := h3
    show p = J₁.e.turn (pt 0)
    rw [← h4, turn_turn]
  · show (value (J₁.e.turn (keyArcs J₁ x (departSide J₁.e .left)).finish)).re < (value (J₁.e.turn (keyArcs J₁ x (departSide J₁.e .right)).finish)).re
    rw [h2, h2, ei, eo, cr_re, cr_re]
    exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨hA, hAB.le.trans hB⟩ ⟨hA.trans hAB.le, hB⟩ hAB) hR
  · rintro b ⟨-, hb⟩ p ⟨hp, q, hq, rfl⟩
    refine ⟨q, ?_, rfl⟩
    obtain ⟨X, x1, x2, x3, x4⟩ := P.germ
    have hrR : Dsk (Real.exp (6 * J₁.L)) ⊆ Dsk (Real.exp (20 * J₁.L)) := image_mono (ball_subset_ball P.rR.le)
    have pf := (P.germ_in (i := .right) hA hAB hB ei eo x1 (fun p hp => ⟨(x2 hp).1, hrR (x2 hp).2⟩) x4 x3).1
    refine cm_dom E.ok₁.pos hA hAB hB (pf.off hR) ei eo h1 h2 ⟨J₁.e.turn q, ?_, turn_turn _ _⟩
    refine P.inner (i := .right) hA hAB hB ei eo (b := Th J₁.e (J₁.deep x.D₁) b) ⟨b, hb, rfl⟩ ⟨?_, ?_⟩
    · have hbS := region_off ok hb
      have hs : Th J₁.e (J₁.deep x.D₁) '' connectedComponentIn (half \ ⋃ t, (x.c t).trace) b ⊆
          connectedComponentIn (half \ ⋃ s, cs J₁ x s '' Icc 0 1) (Th J₁.e (J₁.deep x.D₁) b) :=
        (isPreconnected_connectedComponentIn.image _ (mob_th _ _).cont.continuousOn).subset_connectedComponentIn
          ⟨b, mem_connectedComponentIn hbS, rfl⟩ (th_off J₁ x (connectedComponentIn_subset _ _))
      exact hs ⟨_, hp, th_up J₁ x.D₁ q⟩
    · obtain ⟨h3, h4⟩ := (mem_lev J₁).1 hq
      rw [N11_4Tfa.turn_pt J₁ h3]
      exact mem_dsk.2 h4

end IGBlueprint.Lib.N11_4Tfs
