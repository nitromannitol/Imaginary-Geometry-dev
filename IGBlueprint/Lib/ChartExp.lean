import IGBlueprint.Lib.ChartLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # The exponential martingales of the chart coordinate

Under the hypotheses of `martingale_chartΦ_stopped` on a time-`0` event `G` (now for every
level), with `M₀ = 0`, `U₀ = 0` and `U` bounded before `S`, the processes
`X = M_{·∧S} + (B - B_{·∧S})`, `C = U_{·∧S} + (· - ·∧S)` on `G` (and `X = B`, `C = t` off `G`)
give martingales `exp(ν X - ν² C/2)` for every `ν` (`martingale_ex_chart`). Here
`M = (A cot((Θ - √q B)/2) + K)/√q`. -/

namespace IGBlueprint.Lib.ChartIto

open IGBlueprint.Lib.ChartGen InteractingSLE
open scoped Classical

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- The martingale part of the chart observable. -/
def mOf (q : ℝ) (p : St × ℝ) : ℝ :=
  (p.1.2.1 * Real.cot ((p.1.1 - Real.sqrt q * p.2) / 2) + p.1.2.2.1) / Real.sqrt q

/-- The clock part of the chart observable. -/
def uOf (p : St × ℝ) : ℝ := p.1.2.2.2

theorem chartH_eq_mOf (q ν : ℝ) (p : St × ℝ) :
    chartH q ν p = ν * mOf q p - ν ^ 2 / 2 * uOf p := by
  simp only [chartH, mOf, uOf]
  ring

theorem measurable_mOf (q : ℝ) : Measurable (mOf q) := by
  have h1 : Measurable fun p : St × ℝ => Real.cot ((p.1.1 - Real.sqrt q * p.2) / 2) :=
    ChartProc.measurable_cot.comp
      (by fun_prop : Continuous fun p : St × ℝ => (p.1.1 - Real.sqrt q * p.2) / 2).measurable
  have h2 : Continuous fun p : St × ℝ => p.1.2.1 := by fun_prop
  have h3 : Continuous fun p : St × ℝ => p.1.2.2.1 := by fun_prop
  exact ((h2.measurable.mul h1).add h3.measurable).div_const _

theorem measurable_uOf : Measurable uOf := by
  have h : Continuous uOf := by unfold uOf; fun_prop
  exact h.measurable

theorem continuousOn_cot_half {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ContinuousOn (fun y => Real.cot (y / 2)) (Icc ε₁ (2 * π - ε₁)) := by
  have e : (fun y : ℝ => Real.cot (y / 2)) = fun y => Real.cos (y / 2) / Real.sin (y / 2) :=
    funext fun y => Real.cot_eq_cos_div_sin _
  rw [e]
  refine (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.div
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn fun y hy => ?_
  have h1 : 0 < y / 2 := by linarith [hy.1]
  have h2 : y / 2 < π := by linarith [hy.2]
  exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

theorem exists_cot_bound {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ cb, 0 ≤ cb ∧ ∀ y ∈ Icc ε₁ (2 * π - ε₁), |Real.cot (y / 2)| ≤ cb := by
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_cot_half hε₁)
  exact ⟨max c 0, le_max_right _ _, fun y hy => (by simpa using hc y hy : _ ≤ c).trans
    (le_max_left _ _)⟩

theorem abs4 (a b c d : ℝ) : |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  calc |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
    _ ≤ |a - b| + |c| + |d| := by gcongr; exact abs_sub _ _
    _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_sub _ _

/-- The size process of the localization. -/
def fsz (Θ A K U Bt I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (max (max |Θ t ω| |A t ω|) (max |K t ω| |U t ω|)) (max |Bt t ω| (I t ω))

variable {q : ℝ} {Θ A K U Bt I : ℝ≥0 → Ω → ℝ} {G : Set Ω} {S : Ω → ℝ≥0}

theorem phi_of_mem {n : ℕ} {t : ℝ≥0} {ω : Ω} (h : ω ∈ G) :
    phi Θ A K U Bt I G n t ω = fsz Θ A K U Bt I t ω - n := by
  simp only [phi, h, if_true, fsz]

variable (q Θ A K U Bt I G S)

/-- The time-`0` events of the localization. -/
def Gn (n : ℕ) : Set Ω := G ∩ {ω | phi Θ A K U Bt I G n 0 ω ≤ 0}

/-- The localized coordinate. -/
def Xn (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mOf q (stateG Θ A K U (Gn Θ A K U Bt I G n) (min t (sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω)) ω,
    Bt (min t (sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω)) ω) +
  (Bt t ω - Bt (min t (sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω)) ω)

/-- The localized clock. -/
def Cn (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  uOf (stateG Θ A K U (Gn Θ A K U Bt I G n) (min t (sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω)) ω,
    Bt (min t (sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω)) ω) +
  ((t : ℝ) - (min t (sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω) : ℝ))

/-- The coordinate. -/
def Xlim (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then mOf q (stateG Θ A K U G (min t (S ω)) ω, Bt (min t (S ω)) ω) +
    (Bt t ω - Bt (min t (S ω)) ω) else Bt t ω

/-- The clock. -/
def Clim (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then (stateG Θ A K U G (min t (S ω)) ω).2.2.2 + ((t : ℝ) - (min t (S ω) : ℝ)) else t

variable {q Θ A K U Bt I G S}

theorem min_zero' (t : ℝ≥0) : min t 0 = 0 := min_eq_right bot_le

theorem sig_of_not_mem {n : ℕ} {ω : Ω} (h : ω ∉ G) : sig Θ A K U Bt I G S n ω = 0 := by
  simp only [sig, h, if_false]

theorem sig_le_S {n : ℕ} {ω : Ω} (h : ω ∈ G) : sig Θ A K U Bt I G S n ω ≤ S ω := by
  simp only [sig, h, if_true]; exact min_le_left _ _

theorem sig_le_n {n : ℕ} {ω : Ω} (h : ω ∈ G) : sig Θ A K U Bt I G S n ω ≤ n := by
  simp only [sig, h, if_true]; exact (min_le_right _ _).trans (hittingBtwn_le _)

theorem phi_le_of_le_sig {n : ℕ} {t : ℝ≥0} {ω : Ω} (h : ω ∈ G)
    (hc : Continuous (phi Θ A K U Bt I G n · ω)) (h0 : phi Θ A K U Bt I G n 0 ω ≤ 0)
    (ht : t ≤ sig Θ A K U Bt I G S n ω) : phi Θ A K U Bt I G n t ω ≤ 0 := by
  refine le_zero_of_le_hitting (N := (n : ℝ≥0)) hc h0 (ht.trans ?_)
  simp only [sig, h, if_true]; exact min_le_right _ _

/-- For a path in `G`, eventually in `n` the path is in `Gn n` and `sig = S`. -/
theorem eventually_sig {ω : Ω} (h : ω ∈ G) (hc : Continuous (fsz Θ A K U Bt I · ω)) :
    ∀ᶠ n : ℕ in atTop, ω ∈ Gn Θ A K U Bt I G n ∧
      sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω = S ω := by
  obtain ⟨Bd, hBd⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S ω)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (max Bd (S ω : ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : ∀ t ∈ Icc (0 : ℝ≥0) (S ω), fsz Θ A K U Bt I t ω - n < 0 := fun t ht => by
    have := (le_abs_self _).trans (by simpa using hBd t ht : |fsz Θ A K U Bt I t ω| ≤ Bd)
    linarith [le_max_left Bd (S ω : ℝ)]
  have hmem : ω ∈ Gn Θ A K U Bt I G n := by
    refine ⟨h, ?_⟩
    show phi Θ A K U Bt I G n 0 ω ≤ 0
    rw [phi_of_mem h]
    exact (hlt 0 ⟨le_rfl, bot_le⟩).le
  refine ⟨hmem, ?_⟩
  simp only [sig, hmem, if_true]
  refine min_eq_left (not_lt.1 fun hlt' => ?_)
  have hSn : S ω ≤ (n : ℝ≥0) := by
    have : (S ω : ℝ) ≤ n := by linarith [le_max_right Bd (S ω : ℝ)]
    exact_mod_cast this
  obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (S ω) hSn).1 hlt'
  rw [mem_Ici, phi_of_mem hmem] at hjs
  linarith [hlt j ⟨hj.1, hj.2.le⟩]

end IGBlueprint.Lib.ChartIto
