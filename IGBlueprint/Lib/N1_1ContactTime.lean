import IGBlueprint.Lib.N1_1Contact

/-! The first logarithmic contact gives exactly the capped physical
downcrossing. The inverse is required only up to the contact. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {X : Ω → ℝ → ℝ} {ω : Ω} {u v : ℝ≥0} {k : ℕ} {ε : ℝ}

theorem first_contact_time (huv : u ≤ v)
    (hc : ∀ ω, Continuous (control X · ω)) (hu : u ≤ exitT (control X) k ω)
    {T : ℝ≥0 → ℝ≥0} (hT : Continuous T) (h0 : T 0 = u) (hmono : Monotone T)
    {τ : ℝ≥0}
    (hl : IsLeast {s | (v ≤ T s ∨ (k : ℝ≥0) ≤ T s) ∨
        X ω (T s) ≤ ε ∨ (k : ℝ) ≤ control X (T s) ω} τ) :
    min (hittingBtwn (fun t : ℝ≥0 => fun a => X a t) (Iic ε) u v ω)
        (exitT (control X) k ω) = T τ := by
  let Y (t : ℝ≥0) (a : Ω) := X a t
  let H := hittingBtwn Y (Iic ε) u v ω
  let R := exitT (control X) k ω
  have hh : u ≤ H := le_hittingBtwn huv ω
  have hv : H ≤ v := hittingBtwn_le _
  have hR : R ≤ (k : ℝ≥0) := exitT_le _ _ _
  have ht : ∀ t, u ≤ t → t < T τ →
      ¬ ((v ≤ t ∨ (k : ℝ≥0) ≤ t) ∨ X ω t ≤ ε ∨ (k : ℝ) ≤ control X t ω) := by
    intro t hut hlt h
    obtain ⟨s,hs,he⟩ := intermediate_value_Ico (show (0 : ℝ≥0) ≤ τ from bot_le)
      hT.continuousOn (show t ∈ Ico (T 0) (T τ) from ⟨h0.symm ▸ hut,hlt⟩)
    exact (not_le.mpr hs.2) (hl.2 (by simp only [mem_setOf_eq,he]; exact h))
  have htv : T τ ≤ v := le_of_not_gt fun hv' => ht v huv hv' (.inl (.inl le_rfl))
  have hth : T τ ≤ H := by
    by_contra! h
    obtain ⟨j,hj,hj'⟩ := (hittingBtwn_lt_iff _ htv).mp h
    exact ht j hj.1 hj.2 (.inr (.inl hj'))
  have htr : T τ ≤ R := by
    by_contra! h
    apply ht R hu h
    rcases exitT_mem hc (k : ℝ≥0) ω with hm|hm
    · right; right
      change ((k : ℝ≥0) : ℝ) ≤ |control X R ω| at hm
      rwa [NNReal.coe_natCast,abs_of_nonneg (show 0 ≤ control X R ω from
        add_nonneg (abs_nonneg _) (abs_nonneg _))] at hm
    · exact .inl (.inr (le_of_eq (show R = k from hm).symm))
  refine le_antisymm ?_ (le_min hth htr)
  change min H R ≤ T τ
  rcases hl.1 with (hv' | hk) | he | he
  · exact (min_le_left _ _).trans (hv.trans hv')
  · exact (min_le_right _ _).trans (hR.trans hk)
  · have hut : u ≤ T τ := h0 ▸ hmono (show (0 : ℝ≥0) ≤ τ from bot_le)
    refine (min_le_left _ _).trans ?_
    exact hittingBtwn_le_of_mem hut htv he
  · refine (min_le_right _ _).trans ((exitT_le_iff hc _ _ _).2 (.inr ⟨T τ,le_rfl,?_⟩))
    rw [NNReal.coe_natCast]
    exact he.trans (le_abs_self _)

end IGBlueprint.Lib.N1_1.GapCutoff
