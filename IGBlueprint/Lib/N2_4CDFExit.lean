import IGBlueprint.Lib.N2_4CDFLow
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N2_4
open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
  {u v : ℝ → ℝ} {τ : ℝ≥0} {sk ρ x y b : ℝ}

/-- The first time the force gap reaches a strictly positive cutoff is before contact. -/
theorem first_cutoff {c : ℝ} (hc : 0 < c) (hx : c < x)
    (h : GapPathBefore sk ρ x y (B · ω) u v τ)
    (hu : Continuous (fun t : ℝ≥0 => u t)) (hτ : u τ = 0) :
    ∃ T < τ, u T = c ∧ ∀ t : ℝ≥0, t < T → c < u t := by
  let f (t : ℝ≥0) := u t
  have he : f 0 = x := by simpa only [f,NNReal.coe_zero] using h.force_zero
  have hc' : c ∈ Icc (f τ) (f 0) := ⟨hτ.trans_le hc.le,he.symm ▸ hx.le⟩
  obtain ⟨t,ht,htc⟩ := intermediate_value_Icc' (show 0 ≤ τ from bot_le) hu.continuousOn hc'
  have hne : t ≠ τ := fun e => hc.ne ((e ▸ htc : f τ = c).symm.trans hτ).symm
  let K := Icc 0 t ∩ f ⁻¹' {c}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_singleton.preimage hu)) inter_subset_left
  obtain ⟨T,hT,hmin⟩ := hk.exists_isMinOn ⟨t,⟨zero_le,le_rfl⟩,htc⟩ continuous_id.continuousOn
  refine ⟨T,hT.1.2.trans_lt (lt_of_le_of_ne ht.2 hne),hT.2,?_⟩
  intro s hs
  by_contra! hsc
  obtain ⟨r,hr,hrc⟩ := intermediate_value_Icc' (show 0 ≤ s from bot_le) hu.continuousOn
    (show c ∈ Icc (f s) (f 0) from ⟨hsc,he.symm ▸ hx.le⟩)
  exact (hr.2.trans_lt hs).not_ge (hmin ⟨⟨hr.1,hr.2.trans (hs.le.trans hT.1.2)⟩,hrc⟩)

theorem eventually_low_exit
    (h : GapPathBefore sk ρ x y (B · ω) u v τ)
    (hB : Continuous (B · ω)) (hu : Continuous (fun t : ℝ≥0 => u t)) (hτ : u τ = 0)
    (hR : ∃ R : ℝ, ∀ t : ℝ≥0, t < τ → ‖liftGaps sk (B t ω) (u t) (v t)‖ ≤ R)
    (hd : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ≥0, t < τ → d ≤ v t - u t)
    {a R c : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hRn : Tendsto R atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hcx : ∀ n, c n ∈ Ioo 0 x) (hb : 0 < b) :
    ∀ᶠ n in atTop,
      let Λ := pairState sk ρ (c n) y x B
      gapRatio sk 0 (statePath Λ B (hitStop Λ B
        (landingExit sk (c n) (a n) 0 (R n)) (n : ℝ≥0) ω) ω) ≤ b := by
  obtain ⟨M,hM⟩ := hR
  obtain ⟨d,hd,hsep⟩ := hd
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Icc 0 τ))
  have he : Tendsto (fun n => (1 - a n) * L - a n * d) atTop (𝓝 (-d)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ha).mul_const L).sub (ha.mul_const d)
  filter_upwards [hRn.eventually (eventually_gt_atTop M), hc.eventually (gt_mem_nhds (mul_pos hb hd)),
    ha.eventually (lt_mem_nhds zero_lt_one), he.eventually (gt_mem_nhds (neg_neg_of_pos hd)),
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (eventually_ge_atTop τ)]
    with n hMn hcn han hneg hN
  obtain ⟨T,hT,hTc,hbefore⟩ := first_cutoff (hcx n).1 (hcx n).2 h hu hτ
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 τ := fun s hs =>
    ⟨hs.1,hs.2.trans_lt (NNReal.coe_lt_coe.2 hT)⟩
  have hcut (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : c n ≤ u s ∧ c n ≤ v s := by
    have hle : c n ≤ u s := by
      rcases hs.2.eq_or_lt with heq|hlt
      · exact heq.symm ▸ hTc.ge
      · simpa only [Real.coe_toNNReal _ hs.1] using
          (hbefore s.toNNReal ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hlt)).le
    exact ⟨hle,hle.trans (h.ordered s (hsub hs)).2.le⟩
  have hbar (t : ℝ≥0) (ht : t < T) : u t < a n * v t ∧ 0 < v t - u t := by
    have ht' := ht.trans hT
    have hbound := le_trans (le_abs_self _) (hL t ⟨zero_le,ht'.le⟩)
    refine ⟨?_,hd.trans_le (hsep t ht')⟩
    by_cases ha' : a n ≤ 1
    · nlinarith only [hneg,mul_le_mul_of_nonneg_left (hsep t ht') han.le,
        mul_le_mul_of_nonneg_left hbound (sub_nonneg.2 ha')]
    · have hpos := h.ordered t ⟨t.2,NNReal.coe_lt_coe.2 ht'⟩
      exact hpos.2.trans_le (le_mul_of_one_le_left (hpos.1.trans hpos.2).le (le_of_not_ge ha'))
  have heq := (first_exit_eq (hcx n).1 hB (h.force_cont.mono hsub) (h.passive_cont.mono hsub)
    hcut (fun s hs => h.force_eq s (hsub hs)) (fun s hs => h.passive_eq s (hsub hs))
    (hT.le.trans hN) (fun t ht => (hM t (ht.trans_lt hT)).trans_lt hMn)
    hbefore hbar (Or.inl hTc.le)).2
  dsimp only
  rw [heq,gapRatio,gapU_liftGaps,gapX_liftGaps,hTc]
  have hv : d ≤ v T := by linarith [hsep T hT,(hcx n).1]
  exact (div_le_iff₀ (hd.trans_le hv)).2 (hcn.le.trans (mul_le_mul_of_nonneg_left hv hb.le))

end IGBlueprint.Lib.N2_4
