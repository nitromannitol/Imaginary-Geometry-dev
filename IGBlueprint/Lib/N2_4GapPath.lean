import IGBlueprint.Lib.N2_4FirstExit

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

/-- The two gap equations and regularity before the first contact of a separated mark. -/
structure GapPathBefore (sk ρ x y : ℝ) (B : ℝ≥0 → ℝ) (u v : ℝ → ℝ) (τ : ℝ≥0) : Prop where
  pos_time : 0 < τ
  force_zero : u 0 = x
  passive_zero : v 0 = y
  force_cont : ContinuousOn u (Ico 0 τ)
  passive_cont : ContinuousOn v (Ico 0 τ)
  ordered : ∀ t ∈ Ico (0 : ℝ) τ, 0 < u t ∧ u t < v t
  force_eq : ∀ t ∈ Ico (0 : ℝ) τ,
    u t + sk * B t.toNNReal - x = ∫ s in (0 : ℝ)..t, (2 + ρ) / u s
  passive_eq : ∀ t ∈ Ico (0 : ℝ) τ,
    v t + sk * B t.toNNReal - y - (∫ s in (0 : ℝ)..t, ρ / u s) =
      ∫ s in (0 : ℝ)..t, 2 / v s

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {sk ρ x y a d : ℝ}
  {T τ : ℝ≥0} {u v : ℝ → ℝ}

/-- On a compact interval before contact, the force gap is bounded below and the
one-mark state is bounded. -/
theorem GapPathBefore.compact_bounds
    (h : GapPathBefore sk ρ x y (B · ω) u v τ) (hBc : Continuous (B · ω)) (hT : T < τ) :
    (∃ c₀ > 0, ∀ t ∈ Icc (0 : ℝ) T, c₀ ≤ u t ∧ c₀ ≤ v t) ∧
    ∃ R₀ : ℝ, ∀ t : ℝ≥0, t ≤ T → ‖liftGaps sk (B t ω) (u t) (v t)‖ ≤ R₀ := by
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 τ := fun _ ht =>
    ⟨ht.1, ht.2.trans_lt (NNReal.coe_lt_coe.2 hT)⟩
  constructor
  · obtain ⟨t, ht, htmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 T.2) (h.force_cont.mono hsub)
    exact ⟨u t, (h.ordered t (hsub ht)).1, fun s hs =>
      ⟨htmin hs, (htmin hs).trans (h.ordered s (hsub hs)).2.le⟩⟩
  · have huc : ContinuousOn (fun t : ℝ≥0 => u t) (Icc 0 T) :=
      h.force_cont.comp NNReal.continuous_coe.continuousOn
        (fun t ht => ⟨t.2, NNReal.coe_lt_coe.2 (ht.2.trans_lt hT)⟩)
    have hvc : ContinuousOn (fun t : ℝ≥0 => v t) (Icc 0 T) :=
      h.passive_cont.comp NNReal.continuous_coe.continuousOn
        (fun t ht => ⟨t.2, NNReal.coe_lt_coe.2 (ht.2.trans_lt hT)⟩)
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_liftGaps sk).comp_continuousOn (hBc.continuousOn.prodMk (huc.prodMk hvc)))
    exact ⟨R, fun t ht => hR t ⟨zero_le, ht⟩⟩

/-- A first crossing before contact is seen by every large enough compact localization. -/
theorem GapPathBefore.eventually_first_exit
    (h : GapPathBefore sk ρ x y (B · ω) u v τ) (hBc : Continuous (B · ω))
    (hT : T < τ) (hc : ∀ n : ℕ, 0 < x / (n + 2))
    {R : ℕ → ℝ} (hR : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, t ≤ T →
      ‖liftGaps sk (B t ω) (u t) (v t)‖ < R n)
    (hbefore : ∀ t : ℝ≥0, t < T → u t < a * v t ∧ d < v t - u t)
    (hbarrier : a * v T ≤ u T ∨ v T - u T ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      let c := x / ((n : ℝ) + 2)
      let Λ := pairState sk ρ c y x B
      statePath Λ B (hitStop Λ B (landingExit sk c a d (R n)) (n : ℝ≥0) ω) ω =
        liftGaps sk (B T ω) (u T) (v T) := by
  obtain ⟨⟨c₀, hc₀, hmin⟩, -⟩ := h.compact_bounds hBc hT
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 τ := fun _ ht =>
    ⟨ht.1, ht.2.trans_lt (NNReal.coe_lt_coe.2 hT)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (x / c₀ + (T : ℝ))
  have hx : 0 < x := by simpa using hc 0
  filter_upwards [hR, eventually_ge_atTop m] with n hnR hn
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast hn
  have htN : T ≤ (n : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    linarith [div_nonneg hx.le hc₀.le]
  have hcn : x / ((n : ℝ) + 2) < c₀ := by
    have h₁ : x / c₀ < (n : ℝ) + 2 := by linarith only [hm, hnm, NNReal.coe_nonneg T]
    rw [div_lt_iff₀ hc₀] at h₁
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  exact (first_exit_eq (hc n) hBc (h.force_cont.mono hsub) (h.passive_cont.mono hsub)
    (fun s hs => ⟨hcn.le.trans (hmin s hs).1, hcn.le.trans (hmin s hs).2⟩)
    (fun s hs => h.force_eq s (hsub hs)) (fun s hs => h.passive_eq s (hsub hs)) htN hnR
    (fun t ht => hcn.trans_le (hmin t ⟨t.2,NNReal.coe_le_coe.2 ht.le⟩).1)
    hbefore (Or.inr hbarrier)).2

end IGBlueprint.Lib.N2_4
