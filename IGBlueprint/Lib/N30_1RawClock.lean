import IGBlueprint.Lib.N30_1RecordedBlocks

/-! The canonical clock of a genuine traversal with no constant
nondegenerate interval is a directed homeomorphism of the unit interval,
even when the traversal has returns to earlier points. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1RawClock

open N4_3Rep

/-- No constant interval implies a strictly increasing canonical clock. -/
theorem strictMono_Phi_of_no_constant {p : RawCurve}
    (h : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a) :
    0 < Curve.clock p 1 ∧ StrictMono (Phi p) := by
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h0
    · exact h
    · obtain ⟨x,hx,hne⟩ := h 0 1 (by norm_num : (0 : unitInterval) < 1)
      exact (hne (N6_2.const_of_clock_one h0.symm x)).elim
  refine ⟨hL,fun a b hab => lt_of_le_of_ne (Phi_mono p hab.le) ?_⟩
  intro he
  obtain ⟨x,hx,hne⟩ := h a b hab
  have he' : Phi p x = Phi p a := le_antisymm ((Phi_mono p hx.2).trans_eq he.symm) (Phi_mono p hx.1)
  exact hne (eq_of_Phi_eq p hL he')

/-- The increasing canonical clock admits a continuous increasing
inverse which gives the actual raw parameter at each canonical time. -/
theorem exists_raw_clock {p : RawCurve}
    (h : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a) :
    ∃ E : unitInterval ≃ₜ unitInterval, StrictMono E ∧ StrictMono E.symm ∧
      E 0 = 0 ∧ E 1 = 1 ∧ ∀ t : unitInterval, (Curve.ofRaw p).run (E t) = p t := by
  obtain ⟨hL,hφ⟩ := strictMono_Phi_of_no_constant h
  let e := Equiv.ofBijective (Phi p) ⟨hφ.injective,Phi_surj p hL⟩
  let E := e.toHomeomorphOfContinuousClosed (Phi_continuous p) (Phi_continuous p).isClosedMap
  have hE : StrictMono E := hφ
  have hE' : StrictMono E.symm := by
    intro x y hxy
    by_contra! h
    exact hxy.not_ge (by simpa only [E.apply_symm_apply] using hE.monotone h)
  refine ⟨E,hE,hE',Phi_zero p hL,Phi_one p hL,?_⟩
  intro t
  change (Curve.ofRaw p).run (Phi p t) = p t
  rw [N1_2.run_eq_rep]
  exact N1_1.rep_ofRaw_Phi hL t

end IGBlueprint.Lib.N30_1RawClock
