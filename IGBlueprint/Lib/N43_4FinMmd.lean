import IGBlueprint.Lib.N43_4FinMmc
import IGBlueprint.Lib.N43_4FinTre

/-!
# Node 43.4: a ray which ends at a contact of a full arm

`missArm`: the statement `MissArm` of `N43_4FinTre`, from `ae_meetT` by the four symmetries of 43.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

local notation "𝕀" => unitInterval

variable {K : ℝ} {w : Word} {z v : ℂ}

theorem realPt_zero : realPt 0 = pt 0 := congrArg pt Complex.ofReal_zero

theorem MeetArm.back {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (hρ : Symm ρ r τ) {c d e : Curve} (h : MeetArm c e)
    (he : e = d.map ρ) : MeetArm (c.map ρ) d := by
  subst he
  intro h1 h2 h3 t ht e hL
  rw [realPt_zero] at h2
  have hz : ∀ p, ρ p = pole ∨ ρ p = pt 0 → p = pole ∨ p = pt 0 := fun p hp => by
    have h4 := hρ.invol p
    rcases hp with hp | hp <;> rw [hp] at h4 <;> rw [← h4]
    · exact hρ.atPole
    · exact hρ.atZero
  have hfd : (d.map ρ).finish = ρ d.finish := hρ.finish d
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := h (fun e1 => h1 (by rw [hρ.finish c, ← e1, hfd, hρ.invol]))
    (fun e1 => by rw [realPt_zero, hfd] at e1; exact (hz _ (.inr e1)).elim h3 h2)
    (fun e1 => by rw [hfd] at e1; exact (hz _ (.inl e1)).elim h3 h2) t ht
    (by rw [hfd, ← e, hρ.run, hρ.invol])
    (fun ⟨r, hr, h4⟩ => hL ⟨r, hr, by
      rintro _ ⟨s, hs, rfl⟩
      rw [hρ.run]; exact hρ.hmap _ (h4 ⟨s, hs, rfl⟩)⟩)
  rw [hρ.trace] at p2
  obtain ⟨y, hy, rfl⟩ := p2
  exact ⟨y, ⟨by rw [hρ.trace]; exact ⟨_, p1, hρ.invol y⟩, hy⟩, by rw [← hρ.invol y]; exact hρ.hmap _ p3⟩

theorem not_two_rays {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray) : x ∉ s.ray := fun h0 => by
  have k1 : 0 < s.sign * x := h0
  have k2 : 0 < s.opp.sign * x := hx
  cases s <;> simp only [Side.opp, Side.sign] at k1 k2 <;> linarith

/-- The full arm of a colour whose first ray lands on the wrong shore. -/
theorem full_two {h : HField} {s : Side} (hw : w.ordered) (h7 : Rays (inp K w z h)) (hs : (inp K w z h).land s ∉ s.ray)
    (h6 : Second (launch flip (inp K w z h) s) ∅) :
    full K w s z h = (two (launch flip (inp K w z h) s)).map (restore flip (inp K w z h) s) := by
  obtain ⟨r, τ, hL⟩ := exists_launch hw h7 s
  have e1 : full K w s z h = ((inp K w z h).initial s).join
      (((launch flip (inp K w z h) s).slit.tail (launch flip (inp K w z h) s)).map (restore flip (inp K w z h) s)) := by
    show (arm flip (inp K w z h) s).path = _
    unfold arm; simp only []; rw [if_neg hs]
  rw [e1, two, hL.sym.join h6.start.symm, hL.first]

theorem full_one {h : HField} {s : Side} (hs : (inp K w z h).land s ∈ s.ray) : full K w s z h = (inp K w z h).initial s := by
  show (arm flip (inp K w z h) s).path = _
  unfold arm; simp only []; rw [if_pos hs]

/-- **A ray which ends at a contact of a full arm** has met it. -/
theorem missArm_of (R : R25.Repaired25_6) (hG : GapStep) (h43 : N43_3Fin.Statement N43_3Fin.flip) : MissArm := by
  intro K w s c v z hK hw hv hz hvz
  have hk := dual_flowing hK
  have hne : z ≠ v := hvz.symm
  have hK0 := K_pos hK
  have hR : RestartStep := restartStep_of R hG Rst.valueStep
  have hP : PositiveStep := positiveStep R hR
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hvJ : -v⁻¹ ∈ H := N7_1F.J_mem hv
  have hc := compl_twoEnded hw
  have n1 : -star z ≠ -star v := fun e => hne (star_injective (neg_injective e))
  have n2 : -z⁻¹ ≠ -v⁻¹ := fun e => hne (inv_injective (neg_injective e))
  have n3 : -star (-z⁻¹) ≠ -star (-v⁻¹) := fun e => n2 (star_injective (neg_injective e))
  have h1 := ae_meetT R hR hK hw hz hv hne
  have h2 := ae_pull meas_flip (law_swap hw.1.1) (ae_meetT R hR hK (swap_twoEnded hw) (sigma_H hz) (sigma_H hv) n1)
  have h3 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_meetT R hR hK hc hzJ hvJ n2)
  have h4 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_pull meas_flip (law_swap hc.1.1)
    (ae_meetT R hR hK (swap_twoEnded hc) (sigma_H hzJ) (sigma_H hvJ) n3))
  have m2 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_mir hK hc hvJ)
  filter_upwards [h1, h2, h3, h4, m2, ae_mir hK hw hv, ae_rays mirrorStep exchangeStep hK hw hz,
    ae_rays mirrorStep exchangeStep hK hw hv, ae_launch (frozen43_2 R) (vertexStep R) hG mirrorStep exchangeStep hK hw hz s,
    ae_second hP hK hw hz ∅, shapeStep h43 K w s z hK hw hz, ae_one (θ := s.θ) hk.1 hk.2 (steps_valid K w) hz]
    with h a1 a2 a3 a4 b2 b4 r1 r2 hL h6 c0 o x hx e1 t ht e2 hnL
  by_cases hs : (inp K w z h).land s ∈ s.ray
  · exfalso
    rw [full_one hs] at e2
    have o1 : ((inp K w z h).initial s).start = pt z := o.start
    have o2 : ((inp K w z h).initial s).openTrace ⊆ half := o.inside
    rcases ht.2.eq_or_lt with t1 | t1
    · rw [t1] at e2
      have hland : (inp K w z h).land s = x := by
        show (value ((inp K w z h).initial s).finish).re = x
        rw [show ((inp K w z h).initial s).finish = realPt x from e2]; exact Complex.ofReal_re x
      rw [hland] at hs
      exact not_two_rays hx hs
    · refine real_not_half x ?_
      rw [← e2]
      rcases ht.1.eq_or_lt with t0 | t0
      · rw [← t0]; exact ⟨z, hz, o1.symm⟩
      · exact o2 ⟨t, ⟨t0, t1⟩, rfl⟩
  have hW := hL hs
  suffices hM : MeetArm (full K w s z h) ((inp K w v h).initial c) by
    have hf : ((inp K w v h).initial c).finish = realPt x := e1
    have hx0 : x ≠ 0 := ne_of_ray hx
    obtain ⟨p, ⟨p1, p2⟩, p3⟩ := hM (fun e => by
        obtain ⟨y, hy, e'⟩ := c0.2.2.1
        rw [hf, ← e'] at e
        have : x = y := by exact_mod_cast (OnePoint.coe_injective e : (x : ℂ) = y)
        exact not_two_rays hx (this ▸ hy))
      (fun e => hx0 (by rw [hf] at e; exact_mod_cast (OnePoint.coe_injective e : (x : ℂ) = ((0 : ℝ) : ℂ))))
      (fun e => by rw [hf] at e; exact OnePoint.coe_ne_infty _ e) t ht (e2.trans hf.symm) hnL
    exact ⟨p, ⟨p2, p1⟩, p3⟩
  rw [full_two hw.1.1 r1 hs (h6 s hW)]
  by_cases hLg : Lg (inp K w z h) s
  · have e : launch flip (inp K w z h) s = mirrored flip (asLeft flip (inp K w z h) s).reversed := if_pos hLg
    have e' : restore flip (inp K w z h) s = ArmInput.flipMap s ∘ antiExchange := restore_pos hLg
    rw [e] at hW ⊢
    rw [e']
    cases s
    · have q2 : (mirrored flip (inp K w v h).reversed).initial c = ((inp K w v h).initial c).map antiExchange := by
        have : (mirrored flip (inp K w v h).reversed).initial c.opp.opp = ((inp K w v h).reversed.initial c.opp).map mirror := b2 c.opp
        rw [r2.exch c, map_comp N6_3.iso_exchange N1_1.iso_mirror] at this
        cases c <;> exact this
      exact MeetArm.back sym_anti ((a4 : MeetT _ _ _ _ _) hW c) q2
    · have e'' : mirrored flip (asLeft flip (inp K w z h) .right).reversed = (inp K w z h).reversed := by
        show mirrored flip (mirrored flip (inp K w z h)).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]
      rw [e''] at hW ⊢
      rw [show ArmInput.flipMap .right ∘ antiExchange = exchange from funext mirror_anti]
      exact MeetArm.back sym_exchange ((a3 : MeetT _ _ _ _ _) hW c.opp) (r2.exch c)
  · have e : launch flip (inp K w z h) s = asLeft flip (inp K w z h) s := if_neg hLg
    have e' : restore flip (inp K w z h) s = ArmInput.flipMap s ∘ id := restore_neg hLg
    rw [e] at hW ⊢
    rw [e']
    cases s
    · exact MeetArm.back sym_id ((a1 : MeetT _ _ _ _ _) hW c) (map_id _).symm
    · exact MeetArm.back sym_mirror ((a2 : MeetT _ _ _ _ _) hW c.opp) (b4 c)

/-- **`MissArm`** from 25.6 and 27.6. -/
theorem missArm (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) : MissArm := missArm_of h25 (gapStep h27) (n43_3_of h25 h27)

end IGBlueprint.Lib.N43_4Fin
