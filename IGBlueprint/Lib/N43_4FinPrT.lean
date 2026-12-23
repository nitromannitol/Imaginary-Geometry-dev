import IGBlueprint.Lib.N43_4FinPrF
import IGBlueprint.Lib.N43_4FinTrn

/-!
# Node 43.4: two rays with the same end

`pairStep`: the step `PairStep`, from `wrong_pair` by the four symmetries of 43.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

variable {K : ℝ} {w : Word} {z v : ℂ}

/-- The two curves meet in the half-plane if they have the same end. -/
def MeetIf (c d : Curve) : Prop := d.finish = c.finish → (c.trace ∩ d.trace ∩ half).Nonempty

theorem MeetIf.back {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (hρ : Symm ρ r τ) {c d : Curve} (h : MeetIf (c.map ρ) (d.map ρ)) :
    MeetIf c d := fun e => by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h (by rw [hρ.finish, hρ.finish, e])
  rw [hρ.trace] at h1 h2
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨y, hy, e2⟩ := h2
  obtain rfl := hρ.inj e2
  exact ⟨y, ⟨hx, hy⟩, by rw [← hρ.invol y]; exact hρ.hmap _ h3⟩

/-- Both rays of the mirrored input. -/
def Mir (a : ArmInput) : Prop := ∀ c : Side, (mirrored flip a).initial c.opp = (a.initial c).map mirror

theorem ae_mir (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) : ∀ᵐ h ∂(w.unsigned K).law, Mir (inp K w z h) := by
  have h2 := ae_pull meas_flip (law_swap hw.1.1) (ae_rays mirrorStep exchangeStep hK (swap_twoEnded hw) (sigma_H hz))
  filter_upwards [ae_rays mirrorStep exchangeStep hK hw hz, h2] with h a1 a2 c
  cases c
  · have h3 : (mirrored flip (mirrored flip (inp K w z h))).first = ((mirrored flip (inp K w z h)).initial .right).map mirror := a2.mir
    rw [mirrored_mirrored] at h3
    show (mirrored flip (inp K w z h)).initial .right = (inp K w z h).first.map mirror
    rw [h3, sym_mirror.map_map]
  · exact a1.mir

/-- The claim in the frame of a word. -/
def Meet (K : ℝ) (v : Word) (u u' : ℂ) (g : HField) : Prop :=
  Wrong (inp K v u g) → ∀ c : Side, MeetIf (inp K v u g).first ((inp K v u' g).initial c)

theorem ae_meet (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hv : v ∈ H) (hne : z ≠ v) :
    ∀ᵐ h ∂(w.unsigned K).law, Meet K w z v h := by
  filter_upwards [wrong_pair R hR hK hw hz hv hne .left, wrong_pair R hR hK hw hz hv hne .right] with h h1 h2 h3 c
  cases c
  · exact h1 h3
  · exact h2 h3

/-- **Two rays with the same end**, in the terms of the first landing. -/
theorem pairStep_of (R : R25.Repaired25_6) (hG : GapStep) : PairStep := by
  intro K w s c z v hK hw hz hv hne
  have hK0 := K_pos hK
  have hR : RestartStep := restartStep_of R hG Rst.valueStep
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hvJ : -v⁻¹ ∈ H := N7_1F.J_mem hv
  have hc := compl_twoEnded hw
  have n1 : -star z ≠ -star v := fun e => hne (star_injective (neg_injective e))
  have n2 : -z⁻¹ ≠ -v⁻¹ := fun e => hne (inv_injective (neg_injective e))
  have n3 : -star (-z⁻¹) ≠ -star (-v⁻¹) := fun e => n2 (star_injective (neg_injective e))
  have h1 := ae_meet R hR hK hw hz hv hne
  have h2 := ae_pull meas_flip (law_swap hw.1.1) (ae_meet R hR hK (swap_twoEnded hw) (sigma_H hz) (sigma_H hv) n1)
  have h3 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_meet R hR hK hc hzJ hvJ n2)
  have h4 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_pull meas_flip (law_swap hc.1.1)
    (ae_meet R hR hK (swap_twoEnded hc) (sigma_H hzJ) (sigma_H hvJ) n3))
  have m1 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_mir hK hc hzJ)
  have m2 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_mir hK hc hvJ)
  filter_upwards [h1, h2, h3, h4, m1, m2, ae_mir hK hw hz, ae_mir hK hw hv, ae_rays mirrorStep exchangeStep hK hw hz,
    ae_rays mirrorStep exchangeStep hK hw hv, ae_launch (frozen43_2 R) (vertexStep R) hG mirrorStep exchangeStep hK hw hz s]
    with h a1 a2 a3 a4 b1 b2 b3 b4 r1 r2 hL x hx e1 e2
  have hland : (inp K w z h).land s = x := by
    show (value ((inp K w z h).initial s).finish).re = x
    rw [show ((inp K w z h).initial s).finish = realPt x from e1]; exact Complex.ofReal_re x
  have hnot : x ∉ s.ray := fun h0 => by
    have k1 : 0 < s.sign * x := h0
    have k2 : 0 < s.opp.sign * x := hx
    cases s <;> simp only [Side.opp, Side.sign] at k1 k2 <;> linarith
  have hW := hL (by rw [hland]; exact hnot)
  suffices hM : MeetIf ((inp K w z h).initial s) ((inp K w v h).initial c) from hM (e2.trans e1.symm)
  by_cases hLg : Lg (inp K w z h) s
  · have e : launch flip (inp K w z h) s = mirrored flip (asLeft flip (inp K w z h) s).reversed := if_pos hLg
    rw [e] at hW
    cases s
    · have k := (a4 : Meet _ _ _ _ _) hW c
      have q1 : (mirrored flip (inp K w z h).reversed).initial .left = ((inp K w z h).initial .left).map antiExchange := by
        have : (mirrored flip (inp K w z h).reversed).initial .left = ((inp K w z h).reversed.initial .right).map mirror := b1 .right
        rw [show (inp K w z h).reversed.initial .right = _ from r1.exch .left, map_comp N6_3.iso_exchange N1_1.iso_mirror] at this
        exact this
      have q2 : (mirrored flip (inp K w v h).reversed).initial c = ((inp K w v h).initial c).map antiExchange := by
        have : (mirrored flip (inp K w v h).reversed).initial c.opp.opp = ((inp K w v h).reversed.initial c.opp).map mirror := b2 c.opp
        rw [r2.exch c, map_comp N6_3.iso_exchange N1_1.iso_mirror] at this
        cases c <;> exact this
      refine MeetIf.back sym_anti ?_
      rw [← q1, ← q2]; exact k
    · have e' : mirrored flip (asLeft flip (inp K w z h) .right).reversed = (inp K w z h).reversed := by
        show mirrored flip (mirrored flip (inp K w z h)).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]
      rw [e'] at hW
      have k := (a3 : Meet _ _ _ _ _) hW c.opp
      refine MeetIf.back sym_exchange ?_
      rw [← r1.exch .right, ← r2.exch c]; exact k
  · have e : launch flip (inp K w z h) s = asLeft flip (inp K w z h) s := if_neg hLg
    rw [e] at hW
    cases s
    · exact (a1 : Meet _ _ _ _ _) hW c
    · have k := (a2 : Meet _ _ _ _ _) hW c.opp
      refine MeetIf.back sym_mirror ?_
      rw [← b3 .right, ← b4 c]; exact k

/-- `PairStep` from 25.6 and 27.6. -/
theorem pairStep (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) : PairStep := pairStep_of h25 (gapStep h27)

end IGBlueprint.Lib.N43_4Fin
