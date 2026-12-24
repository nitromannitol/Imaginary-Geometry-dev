import IGBlueprint.Lib.N79_1FedLaw

/-!
# `follows_edge` of node 79.1: contacts in the clock of the path

`param_hit`: the statement `Hitf` for a curve which is given by a function, in the clock of this function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {c ε : ℚ} {Υ : ℂ → ℂ} {x₀ δ : ℝ}

theorem aff_in {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc (0:ℝ) 1) : a + (b - a) * u ∈ Icc a b :=
  ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

/-- **Contacts in the clock of the function.** -/
theorem param_hit {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {f : Fld (halfDisc c ε)} (hC : Cht Υ x₀ δ)
    (hh : Hitf p I r₁ Υ x₀ δ c ε f (Curve.ofFun fun t => pt (γ t))) {t x₁ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : γ t = x₁) (h0 : γ 0 ≠ x₁)
    (h1 : γ 1 ≠ x₁) (hxδ : |x₁ - x₀| < δ) (hxε : ‖Υ x₁ + (c : ℝ)‖ < ε) {m₁ m₂ : ℝ} (hm₁ : m₁ < t) (hm₂ : t < m₂) :
    ∃ y : ℚ, OkT p I r₁ c ε y ∧ ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ m₁ < t₁ ∧ t₁ < t ∧ t < t₂ ∧ t₂ < m₂ ∧ t₂ ≤ 1 ∧
      (∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im) ∧
      (Curve.ofFun fun u => pt (Υ (γ (t₁ + (t₂ - t₁) * u)))).subarc (rdr p I c ε y f) := by
  have hF : ContinuousOn (fun t => pt (γ t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hγ
  obtain ⟨φ, k1, k2, k3, k4, k5, -, k6⟩ := N11_1FinFin.clock_exists hF
  have mt : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have hrun : (Curve.ofFun fun t => pt (γ t)).run (φ t) = pt x₁ := by rw [k6 t mt, hx]
  have hτ : φ t ∈ Ioo (0:ℝ) 1 := by
    refine ⟨(k3 mt).1.lt_of_ne fun e => h0 ?_, (k3 mt).2.lt_of_ne fun e => h1 ?_⟩
    · have := k6 0 ⟨le_rfl, zero_le_one⟩
      rw [k4] at this
      exact OnePoint.coe_injective (this.symm.trans ((congrArg _ e).trans hrun))
    · have := k6 1 ⟨zero_le_one, le_rfl⟩
      rw [k5] at this
      exact OnePoint.coe_injective (this.symm.trans ((congrArg _ e.symm).trans hrun))
  obtain ⟨y, hy, u, v, u0, u1, v1, v2, hin, hsub⟩ := hh (φ t) hτ x₁ hrun hxδ hxε
  -- times near `t`
  have hev : ∀ᶠ s in 𝓝 t, φ s ∈ Ioo u v := (k2.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually (Ioo_mem_nhds u1 v1)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t₁, a1, a2⟩ := exists_between (show max (max 0 m₁) (t - ρ) < t from max_lt (max_lt ht.1 hm₁) (by linarith))
  obtain ⟨t₂, b1, b2⟩ := exists_between (show t < min (min 1 m₂) (t + ρ) from lt_min (lt_min ht.2 hm₂) (by linarith))
  have a3 := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt a1)
  have a4 := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt a1)
  have a5 := (le_max_right _ _).trans_lt a1
  have b3 := (b2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have b4 := (b2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have b5 := b2.trans_le (min_le_right _ _)
  have m1 : t₁ ∈ Icc (0:ℝ) 1 := ⟨a3.le, a2.le.trans ht.2.le⟩
  have m2 : t₂ ∈ Icc (0:ℝ) 1 := ⟨ht.1.le.trans b1.le, b3.le⟩
  have h12 : t₁ ≤ t₂ := (a2.trans b1).le
  have c1 := hρ' (y := t₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c2 := hρ' (y := t₂) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hpt : ∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im := fun s hs => by
    have ms : s ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans hs.1, hs.2.trans m2.2⟩
    obtain ⟨z, z1, z2, z3⟩ := hin (φ s) ⟨c1.1.le.trans (k1 m1 ms hs.1), (k1 ms m2 hs.2).trans c2.2.le⟩
    rw [k6 s ms] at z3
    have := OnePoint.coe_injective z3
    rw [this]; exact ⟨z1, z2⟩
  refine ⟨y, hy, t₁, t₂, a3.le, a4, a2, b1, b4, b3.le, hpt, ?_⟩
  have e1 := part_clock (F := fun t => pt (γ t)) hF k1 k2 k3 k6 m1 m2 h12
  have h3 : ((Curve.ofFun fun t => pt (γ t)).part (φ t₁) (φ t₂)).subarc ((Curve.ofFun fun t => pt (γ t)).part u v) :=
    N79_1Pos.part_subarc _ c1.1.le (k1 m1 m2 h12) c2.2.le (u1.trans v1)
  have hΥ : ∀ z ∈ ball (x₀ : ℂ) δ, ContinuousAt (fun x : Sph => pt (Υ (value x))) (pt z) := fun z hz =>
    OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp (hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)))
  have h4 := N60_1Fin.subarc_map (f := fun x : Sph => pt (Υ (value x))) h3 (by
    rw [N15_1.trace_part _ u0 (u1.trans v1).le v2]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, -, e⟩ := hin s hs
    rw [e]; exact (hΥ z hz).continuousWithinAt)
  have hγ' : ContinuousOn (fun w => pt (γ (t₁ + (t₂ - t₁) * w))) (Icc 0 1) :=
    hF.comp (by fun_prop) fun w hw => ⟨m1.1.trans (aff_in h12 hw).1, (aff_in h12 hw).2.trans m2.2⟩
  rw [e1, N47_2Fin.map_ofFun hγ' (by
    rintro _ ⟨w, hw, rfl⟩
    exact (hΥ _ (hpt _ (aff_in h12 hw)).1).continuousWithinAt)] at h4
  exact N63_1Fin.subarc_trans h4 hsub

end IGBlueprint.Lib.N79_1Fed
