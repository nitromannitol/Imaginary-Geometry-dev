import IGBlueprint.Lib.N76_5Discs
import IGBlueprint.Lib.N76_5Index

/-! The map between the futures of two overlap loops whose beads correspond. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (edge sgn bdry_cases pt_closure_half pole_closure_half)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {γ lam κ : ℝ} {D D' : BeadSequence} {A A' : Curve} {n₀ n₀' : ℕ} {σ : ℕ → ℕ} {x₀ : ℝ}
  {xs : Side → ℝ}

theorem run_one (C : Chain γ D A) : A.run 1 = pole := by
  rcases (C.geom 0).1 with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · rw [C.start] at h
    exact absurd h (OnePoint.coe_ne_infty _)

theorem run_ne_pole (C : Chain γ D A) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : A.run t ≠ pole := by
  obtain ⟨p, a, b, U, F, -, -, hp, -⟩ := (C.geom 0).2
  rw [← hp t ht]
  exact OnePoint.coe_ne_infty _

theorem loop_in_disk (M : Maps D A) {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half ∧
      loopPt M n₀ xs θ = N76_4Rigid.disc (M.F n₀) (stretchS xs (pt (Complex.exp (θ * Complex.I)))) ∧
      loopPt M n₀ xs θ ∈ (D n₀).2.openDisk := by
  have h1 : stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half := by
    rw [stretchS_pt, pt_mem_half]
    refine stretch_im_pos ?_
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have h2 : loopPt M n₀ xs θ = N76_4Rigid.disc (M.F n₀) (stretchS xs (pt (Complex.exp (θ * Complex.I)))) := by
    rw [loopPt, clamp_eq (Ioo_subset_Icc_self h)]
  refine ⟨h1, h2, ?_⟩
  rw [h2, ← M.image]
  exact mem_image_of_mem _ h1

theorem loop_off (M : Maps D A) {θ : ℝ} (h : θ ∈ Ioo 0 π) (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
    loopPt M n₀ xs θ ≠ A.run τ :=
  fun e => openDisk_sub M n₀ (loop_in_disk M h).2.2 ⟨τ, ⟨hτ.1, hτ.2⟩, e.symm⟩

theorem loop_injOn (M : Maps D A) : InjOn (loopPt M n₀ xs) (Ioo 0 π) := by
  intro θ h θ' h' e
  rw [(loop_in_disk (n₀ := n₀) M h).2.1, (loop_in_disk (n₀ := n₀) M h').2.1] at e
  have e1 := M.inj n₀ (loop_in_disk (n₀ := n₀) M h).1 (loop_in_disk (n₀ := n₀) M h').1 e
  have e2 := stretch_injective (pt_injective e1)
  have := congrArg angle e2
  rwa [angle_exp (Ioo_subset_Icc_self h), angle_exp (Ioo_subset_Icc_self h')] at this

theorem clock_surj (C : Chain γ D A) {y : ℝ} (hy : 0 ≤ y) : ∃ τ ∈ Ico (0:ℝ) 1, clk γ D τ = y := by
  have ht : Tendsto (clk γ D) (𝓝[<] 1) atTop := (C.seam.1 .left).2.2.2.2
  have h0 : clk γ D 0 = 0 := (C.seam.1 .left).2.2.1
  obtain ⟨τ₁, h1, h2⟩ := ((ht.eventually_ge_atTop y).and
    (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hc : ContinuousOn (clk γ D) (Icc 0 τ₁) :=
    (clk_cont C).mono fun t ht => ⟨ht.1, ht.2.trans_lt h2.2⟩
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc h2.1.le hc ⟨by rw [h0]; exact hy, h1⟩
  exact ⟨τ, ⟨hτ.1, hτ.2.trans_lt h2.2⟩, e⟩

/-- The data of two futures which correspond. -/
structure Pair (γ lam κ : ℝ) (D D' : BeadSequence) (A A' : Curve) (n₀ n₀' : ℕ) (σ : ℕ → ℕ)
    (x₀ : ℝ) (xs : Side → ℝ) : Type where
  C : Chain γ D A
  M : Maps D A
  C' : Chain γ D' A'
  M' : Maps D' A'
  meet : Meet γ D n₀ x₀ xs
  pos : 0 < lam
  corr : Corr γ lam D D' n₀ n₀' σ
  shift : ∀ s, shiftBy γ lam D D' n₀ n₀' s = κ

namespace Pair

variable (P : Pair γ lam κ D D' A A' n₀ n₀' σ x₀ xs)

include P in
theorem meet' : Meet γ D' n₀' (lam * x₀ + κ) xs := P.corr.meet P.pos P.meet P.shift

def t₀ : ℝ := tmeet P.M n₀ xs
def t₀' : ℝ := tmeet P.M' n₀' xs

theorem t_mem : P.t₀ ∈ Ioo (0:ℝ) 1 := tmeet_mem P.M
theorem t_mem' : P.t₀' ∈ Ioo (0:ℝ) 1 := tmeet_mem P.M'
theorem clk_t : clk γ D P.t₀ = x₀ := clk_tmeet P.C P.M P.meet
theorem clk_t' : clk γ D' P.t₀' = lam * x₀ + κ := clk_tmeet P.C' P.M' P.meet'

/-- The time change of the seam. -/
def g (τ : ℝ) : ℝ :=
  if τ < 1 then invFunOn (clk γ D') (Ico 0 1) (lam * clk γ D (max τ P.t₀) + κ) else 1

theorem g_one : P.g 1 = 1 := if_neg (lt_irrefl _)

theorem g_spec {τ : ℝ} (hτ : τ ∈ Ico P.t₀ 1) :
    P.g τ ∈ Ico (0:ℝ) 1 ∧ clk γ D' (P.g τ) = lam * clk γ D τ + κ := by
  have h0 : τ ∈ Ico (0:ℝ) 1 := ⟨P.t_mem.1.le.trans hτ.1, hτ.2⟩
  have ht : P.t₀ ∈ Ico (0:ℝ) 1 := ⟨P.t_mem.1.le, P.t_mem.2⟩
  have hx : x₀ ≤ clk γ D τ := P.clk_t ▸ (clk_mono P.C).monotoneOn ht h0 hτ.1
  have hy : 0 ≤ lam * clk γ D τ + κ := by
    have h1 : 0 ≤ clk γ D' P.t₀' := by
      have := (clk_mono P.C').monotoneOn (a := 0) ⟨le_rfl, one_pos⟩
        ⟨P.t_mem'.1.le, P.t_mem'.2⟩ P.t_mem'.1.le
      rwa [show clk γ D' 0 = 0 from (P.C'.seam.1 .left).2.2.1] at this
    rw [P.clk_t'] at h1
    exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx P.pos.le) _)
  have e : P.g τ = invFunOn (clk γ D') (Ico 0 1) (lam * clk γ D τ + κ) := by
    rw [g, if_pos hτ.2, max_eq_left hτ.1]
  have hex : ∃ a ∈ Ico (0:ℝ) 1, clk γ D' a = lam * clk γ D τ + κ := clock_surj P.C' hy
  rw [e]
  exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩

theorem g_eq {τ τ' : ℝ} (hτ : τ ∈ Ico P.t₀ 1) (hτ' : τ' ∈ Ico (0:ℝ) 1)
    (e : clk γ D' τ' = lam * clk γ D τ + κ) : P.g τ = τ' :=
  (clk_mono P.C').injOn (P.g_spec hτ).1 hτ' ((P.g_spec hτ).2.trans e.symm)

theorem g_t : P.g P.t₀ = P.t₀' :=
  P.g_eq ⟨le_rfl, P.t_mem.2⟩ ⟨P.t_mem'.1.le, P.t_mem'.2⟩ (by rw [P.clk_t, P.clk_t'])

theorem g_strict : StrictMonoOn P.g (Icc P.t₀ 1) := by
  intro a ha b hb hab
  have ha1 : a < 1 := hab.trans_le hb.2
  have h1 := P.g_spec ⟨ha.1, ha1⟩
  rcases hb.2.lt_or_eq with hb1 | hb1
  swap
  · rw [hb1, g_one]; exact h1.1.2
  have h2 := P.g_spec ⟨hb.1, hb1⟩
  rw [← (clk_mono P.C').lt_iff_lt h1.1 h2.1, h1.2, h2.2]
  have h3 := clk_mono P.C (a := a) ⟨P.t_mem.1.le.trans ha.1, ha1⟩
    ⟨P.t_mem.1.le.trans hb.1, hb1⟩ hab
  exact add_lt_add_left (mul_lt_mul_of_pos_left h3 P.pos) _

theorem g_ge {τ : ℝ} (hτ : τ ∈ Icc P.t₀ 1) : P.g τ ∈ Icc P.t₀' 1 := by
  have h1 : P.t₀ ∈ Icc P.t₀ 1 := ⟨le_rfl, P.t_mem.2.le⟩
  refine ⟨P.g_t ▸ P.g_strict.monotoneOn h1 hτ hτ.1, ?_⟩
  have := P.g_strict.monotoneOn hτ ⟨P.t_mem.2.le, le_rfl⟩ hτ.2
  rwa [g_one] at this

theorem g_surj {τ' : ℝ} (hτ' : τ' ∈ Icc P.t₀' 1) : ∃ τ ∈ Icc P.t₀ 1, P.g τ = τ' := by
  rcases hτ'.2.lt_or_eq with h1 | h1
  swap
  · exact ⟨1, ⟨P.t_mem.2.le, le_rfl⟩, h1 ▸ P.g_one⟩
  have hm : τ' ∈ Ico (0:ℝ) 1 := ⟨P.t_mem'.1.le.trans hτ'.1, h1⟩
  have h2 : lam * x₀ + κ ≤ clk γ D' τ' :=
    P.clk_t' ▸ (clk_mono P.C').monotoneOn ⟨P.t_mem'.1.le, P.t_mem'.2⟩ hm hτ'.1
  have h3 : x₀ ≤ (clk γ D' τ' - κ) / lam := by
    rw [le_div_iff₀ P.pos]; linarith [mul_comm x₀ lam]
  have h4 : 0 ≤ x₀ := by
    have := (clk_mono P.C).monotoneOn (a := 0) ⟨le_rfl, one_pos⟩
      ⟨P.t_mem.1.le, P.t_mem.2⟩ P.t_mem.1.le
    rwa [show clk γ D 0 = 0 from (P.C.seam.1 .left).2.2.1, P.clk_t] at this
  obtain ⟨τ, hτ, e⟩ := clock_surj P.C (h4.trans h3)
  have h5 : P.t₀ ≤ τ := by
    rwa [← (clk_mono P.C).le_iff_le ⟨P.t_mem.1.le, P.t_mem.2⟩ hτ, P.clk_t, e]
  refine ⟨τ, ⟨h5, hτ.2.le⟩, P.g_eq ⟨h5, hτ.2⟩ hm ?_⟩
  rw [e, mul_div_cancel₀ _ P.pos.ne']
  ring

/-- The time of the point of the future curve at the parameter `s`. -/
def time (s : ℝ) : ℝ := P.t₀ + (2 * s - 1) * (1 - P.t₀)

theorem time_mem {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 1) : P.time s ∈ Icc P.t₀ 1 := by
  have h3 : 0 ≤ 1 - P.t₀ := by linarith [P.t_mem.2]
  have h4 := mul_nonneg (show 0 ≤ 2 * s - 1 by linarith) h3
  have h5 := mul_le_of_le_one_left h3 (show 2 * s - 1 ≤ 1 by linarith)
  unfold time
  exact ⟨by linarith, by linarith⟩

/-- The parameter change of the future curve. -/
def h (s : unitInterval) : unitInterval :=
  if (s:ℝ) ≤ 1 / 2 then s
  else projIcc 0 1 zero_le_one (1 / 2 + (P.g (P.time s) - P.t₀') / (2 * (1 - P.t₀')))

theorem h_low {s : unitInterval} (hs : (s:ℝ) ≤ 1 / 2) : P.h s = s := if_pos hs

theorem h_high {s : unitInterval} (hs : 1 / 2 < (s:ℝ)) :
    (P.h s : ℝ) = 1 / 2 + (P.g (P.time s) - P.t₀') / (2 * (1 - P.t₀')) ∧ 1 / 2 < (P.h s : ℝ) := by
  have ht := P.time_mem hs.le s.2.2
  have h1 : 0 < 2 * (1 - P.t₀') := by linarith [P.t_mem'.2]
  have h2 := P.g_ge ht
  have h3 : P.t₀' < P.g (P.time s) := by
    rw [← P.g_t]
    refine P.g_strict ⟨le_rfl, P.t_mem.2.le⟩ ht ?_
    have := mul_pos (show 0 < 2 * (s:ℝ) - 1 by linarith)
      (show 0 < 1 - P.t₀ by linarith [P.t_mem.2])
    unfold time
    linarith
  have h4 : 0 < (P.g (P.time s) - P.t₀') / (2 * (1 - P.t₀')) := div_pos (by linarith) h1
  have h5 : (P.g (P.time s) - P.t₀') / (2 * (1 - P.t₀')) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1]; linarith [h2.2]
  have e : (P.h s : ℝ) = 1 / 2 + (P.g (P.time s) - P.t₀') / (2 * (1 - P.t₀')) := by
    rw [Pair.h, if_neg (not_le.2 hs), projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  exact ⟨e, by rw [e]; linarith⟩

theorem h_time {s : unitInterval} (hs : 1 / 2 < (s:ℝ)) :
    P.t₀' + (2 * (P.h s : ℝ) - 1) * (1 - P.t₀') = P.g (P.time s) := by
  have h1 : (1 - P.t₀') ≠ 0 := by linarith [P.t_mem'.2]
  rw [(P.h_high hs).1]
  field_simp
  ring

theorem h_mono : Monotone P.h := by
  intro a b hab
  have hab' : (a:ℝ) ≤ b := hab
  by_cases ha : (a:ℝ) ≤ 1 / 2
  · rw [P.h_low ha]
    by_cases hb : (b:ℝ) ≤ 1 / 2
    · rwa [P.h_low hb]
    · exact Subtype.coe_le_coe.1 (ha.trans (P.h_high (not_le.1 hb)).2.le)
  have ha' := not_le.1 ha
  have hb := ha'.trans_le hab'
  refine Subtype.coe_le_coe.1 ?_
  rw [(P.h_high ha').1, (P.h_high hb).1]
  have h1 : 0 ≤ 2 * (1 - P.t₀') := by linarith [P.t_mem'.2]
  have h2 : P.g (P.time a) ≤ P.g (P.time b) := by
    refine P.g_strict.monotoneOn (P.time_mem ha'.le a.2.2) (P.time_mem hb.le b.2.2) ?_
    unfold time
    have := mul_le_mul_of_nonneg_right (show 2 * (a:ℝ) - 1 ≤ 2 * (b:ℝ) - 1 by linarith)
      (show 0 ≤ 1 - P.t₀ by linarith [P.t_mem.2])
    linarith
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) h1) _

theorem h_surj : Surjective P.h := by
  intro y
  by_cases hy : (y:ℝ) ≤ 1 / 2
  · exact ⟨y, P.h_low hy⟩
  have hy' := not_le.1 hy
  have h3 : 0 < 1 - P.t₀' := by linarith [P.t_mem'.2]
  have h4 : 0 < 1 - P.t₀ := by linarith [P.t_mem.2]
  have hτ' : P.t₀' + (2 * (y:ℝ) - 1) * (1 - P.t₀') ∈ Icc P.t₀' 1 := by
    have h5 := mul_nonneg (show 0 ≤ 2 * (y:ℝ) - 1 by linarith) h3.le
    have h6 := mul_le_of_le_one_left h3.le (show 2 * (y:ℝ) - 1 ≤ 1 by linarith [y.2.2])
    exact ⟨by linarith, by linarith⟩
  obtain ⟨τ, hτ, e⟩ := P.g_surj hτ'
  have h7 : P.t₀ < τ := by
    refine lt_of_le_of_ne hτ.1 fun c => ?_
    rw [← c, g_t] at e
    have := mul_pos (show 0 < 2 * (y:ℝ) - 1 by linarith) h3
    linarith
  set r := (τ - P.t₀) / (1 - P.t₀) with hr
  have hr0 : 0 < r := div_pos (by linarith) h4
  have hr1 : r ≤ 1 := (div_le_one h4).2 (by linarith [hτ.2])
  set s : unitInterval := ⟨(1 + r) / 2, by linarith, by linarith⟩ with hs
  have hs' : 1 / 2 < (s:ℝ) := by change 1 / 2 < (1 + r) / 2; linarith
  have ht : P.time s = τ := by
    change P.t₀ + (2 * ((1 + r) / 2) - 1) * (1 - P.t₀) = τ
    rw [show 2 * ((1 + r) / 2) - 1 = r by ring, hr, div_mul_cancel₀ _ h4.ne']
    ring
  refine ⟨s, Subtype.ext ?_⟩
  have := P.h_time hs'
  rw [ht, e] at this
  have h8 := mul_right_cancel₀ h3.ne' (add_left_cancel this)
  linarith

theorem h_cont : Continuous P.h := P.h_mono.continuous_of_surjective P.h_surj

theorem g_cont : ContinuousOn P.g (Icc P.t₀ 1) := by
  have h4 : 0 < 1 - P.t₀ := by linarith [P.t_mem.2]
  have hc : Continuous fun τ => P.t₀' + (2 * (P.h (projIcc 0 1 zero_le_one
      (1 / 2 + (τ - P.t₀) / (2 * (1 - P.t₀)))) : ℝ) - 1) * (1 - P.t₀') := by
    have := P.h_cont
    fun_prop
  refine hc.continuousOn.congr fun τ hτ => ?_
  have h1 : 0 ≤ (τ - P.t₀) / (2 * (1 - P.t₀)) := div_nonneg (by linarith [hτ.1]) (by linarith)
  have h2 : (τ - P.t₀) / (2 * (1 - P.t₀)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [hτ.2]
  have e : ((projIcc (0:ℝ) 1 zero_le_one (1 / 2 + (τ - P.t₀) / (2 * (1 - P.t₀)))) : ℝ) =
      1 / 2 + (τ - P.t₀) / (2 * (1 - P.t₀)) := by
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  set s := projIcc (0:ℝ) 1 zero_le_one (1 / 2 + (τ - P.t₀) / (2 * (1 - P.t₀))) with hs
  change P.g τ = P.t₀' + (2 * (P.h s : ℝ) - 1) * (1 - P.t₀')
  rcases hτ.1.eq_or_lt with h5 | h5
  · have es : (s:ℝ) = 1 / 2 := by rw [e, ← h5, sub_self, zero_div, add_zero]
    rw [P.h_low es.le, es, ← h5, g_t]
    ring
  have h6 : 1 / 2 < (s:ℝ) := by
    rw [e]
    have : 0 < (τ - P.t₀) / (2 * (1 - P.t₀)) := div_pos (by linarith) (by linarith)
    linarith
  have ht : P.time s = τ := by
    unfold time
    rw [e]
    field_simp
    ring
  rw [P.h_time h6, ht]

/-! ### The boundary of the discs -/

theorem g_bank {n : ℕ} (hn : n ∈ lateSet D n₀) (s : Side) (y : ℝ)
    (hy : P.M.u n s y ∈ Ico P.t₀ 1) : P.g (P.M.u n s y) = P.M'.u (σ n) s y := by
  refine P.g_eq hy ⟨(u_mem01 P.M' _ _ _).1.le, (u_mem01 P.M' _ _ _).2⟩ ?_
  have e : (upto γ D' (σ n) s y).toReal = lam * (upto γ D n s y).toReal := by
    rw [upto, P.corr.len n hn s, ENNReal.toReal_mul, ENNReal.toReal_ofReal P.pos.le]
    rfl
  rw [clk_at P.C' P.M', clk_at P.C P.M, e,
    P.corr.before_eq P.pos P.C P.M P.C' P.M' hn, P.shift]
  ring

theorem a_ge (n : ℕ) (hn : n ∈ lateSet D n₀) (h : n ≠ n₀) (s : Side) : P.t₀ < P.M.a n s :=
  tmeet_lt_a P.C P.M P.meet (late_lt P.C hn h) s

theorem g_a {n : ℕ} (hn : n ∈ lateSet D n₀) (h : n ≠ n₀) (s : Side) :
    P.g (P.M.a n s) = P.M'.a (σ n) s := by
  have hab := (P.M.lt n s).2.1
  have hab' := (P.M'.lt (σ n) s).2.1
  have ha := P.a_ge n hn h s
  have h1 : P.M.a n s < 1 := hab.trans (P.M.lt n s).2.2
  have l1 : Tendsto (P.M.u n s) atBot (𝓝 (P.M.a n s)) :=
    tendsto_atBot_isGLB (P.M.umono n s).monotone (P.M.urange n s ▸ isGLB_Ioo hab)
  have l2 : Tendsto (P.M'.u (σ n) s) atBot (𝓝 (P.M'.a (σ n) s)) :=
    tendsto_atBot_isGLB (P.M'.umono _ s).monotone (P.M'.urange _ s ▸ isGLB_Ioo hab')
  have hin : ∀ y, P.M.u n s y ∈ Ico P.t₀ 1 := fun y =>
    ⟨ha.le.trans (u_mem P.M n s y).1.le, (u_mem01 P.M n s y).2⟩
  have hc := (P.g_cont (P.M.a n s) ⟨ha.le, h1.le⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨l1, Eventually.of_forall fun y => Ico_subset_Icc_self (hin y)⟩)
  exact tendsto_nhds_unique (hc.congr fun y => P.g_bank hn s y (hin y)) l2

theorem g_b {n : ℕ} (hn : n ∈ lateSet D n₀) (s : Side) (y₀ : ℝ) (h0 : P.t₀ ≤ P.M.u n s y₀) :
    P.g (P.M.b n s) = P.M'.b (σ n) s := by
  have hab := (P.M.lt n s).2.1
  have hab' := (P.M'.lt (σ n) s).2.1
  have h1 : P.M.b n s < 1 := (P.M.lt n s).2.2
  have l1 : Tendsto (P.M.u n s) atTop (𝓝 (P.M.b n s)) :=
    tendsto_atTop_isLUB (P.M.umono n s).monotone (P.M.urange n s ▸ isLUB_Ioo hab)
  have l2 : Tendsto (P.M'.u (σ n) s) atTop (𝓝 (P.M'.b (σ n) s)) :=
    tendsto_atTop_isLUB (P.M'.umono _ s).monotone (P.M'.urange _ s ▸ isLUB_Ioo hab')
  have hin : ∀ᶠ y in atTop, P.M.u n s y ∈ Ico P.t₀ 1 :=
    (eventually_ge_atTop y₀).mono fun y hy =>
      ⟨h0.trans ((P.M.umono n s).monotone hy), (u_mem01 P.M n s y).2⟩
  have hb : P.M.b n s ∈ Icc P.t₀ 1 := ⟨h0.trans (u_mem P.M n s y₀).2.le, h1.le⟩
  have hc := (P.g_cont _ hb).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨l1, hin.mono fun y hy => Ico_subset_Icc_self hy⟩)
  refine tendsto_nhds_unique (hc.congr' ?_) l2
  exact hin.mono fun y hy => P.g_bank hn s y hy

/-! ### The matching of the curves -/

/-- The future curve. -/
def α : unitInterval → Sph := futureCurve P.M n₀ xs
def α' : unitInterval → Sph := futureCurve P.M' n₀' xs

theorem repr (u : unitInterval) :
    (∃ θ ∈ Ioo 0 π, θ = 2 * π * u ∧ P.h u = u ∧ P.α u = loopPt P.M n₀ xs θ ∧
      P.α' (P.h u) = loopPt P.M' n₀' xs θ) ∨
    (∃ τ ∈ Icc P.t₀ 1, P.α u = A.run τ ∧ P.α' (P.h u) = A'.run (P.g τ)) := by
  have ht : P.t₀ ∈ Icc P.t₀ 1 := ⟨le_rfl, P.t_mem.2.le⟩
  by_cases hu : (u:ℝ) ≤ 1 / 2
  · have eh := P.h_low hu
    have e1 : P.α u = loopPt P.M n₀ xs (2 * π * u) := if_pos hu
    have e2 : P.α' (P.h u) = loopPt P.M' n₀' xs (2 * π * u) := by
      rw [eh]; exact if_pos hu
    have h0 : 0 ≤ 2 * π * u := mul_nonneg (by positivity) u.2.1
    have h1 : 2 * π * u ≤ π := by
      have := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 * π by positivity)
      linarith
    rcases h0.eq_or_lt with c0 | c0
    · refine Or.inr ⟨P.t₀, ht, ?_, ?_⟩
      · rw [e1, ← c0, loopPt_zero P.C P.M P.meet]; rfl
      · rw [e2, ← c0, loopPt_zero P.C' P.M' P.meet', g_t]; rfl
    rcases h1.eq_or_lt with c1 | c1
    · refine Or.inr ⟨P.t₀, ht, ?_, ?_⟩
      · rw [e1, c1, loopPt_pi]; rfl
      · rw [e2, c1, loopPt_pi, g_t]; rfl
    exact Or.inl ⟨_, ⟨c0, c1⟩, rfl, eh, e1, e2⟩
  have hu' := not_le.1 hu
  refine Or.inr ⟨P.time u, P.time_mem hu'.le u.2.2, if_neg hu, ?_⟩
  change futureCurve P.M' n₀' xs (P.h u) = _
  rw [futureCurve, if_neg (not_le.2 (P.h_high hu').2), ← P.h_time hu']
  rfl

/-- Multiple points of the seam after the meeting time are kept. -/
theorem run_eq {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ Icc P.t₀ 1) (h2 : τ₂ ∈ Icc P.t₀ 1)
    (e : A.run τ₁ = A.run τ₂) : A'.run (P.g τ₁) = A'.run (P.g τ₂) := by
  have h0 : ∀ τ ∈ Icc P.t₀ 1, τ < 1 → τ ∈ Ico (0:ℝ) 1 := fun τ h hl =>
    ⟨P.t_mem.1.le.trans h.1, hl⟩
  have pole_time : ∀ τ ∈ Icc P.t₀ 1, A.run τ = pole → τ = 1 := by
    intro τ hτ hp
    by_contra hne
    exact run_ne_pole P.C ⟨P.t_mem.1.trans_le hτ.1, lt_of_le_of_ne hτ.2 hne⟩ hp
  rcases h1.2.eq_or_lt with c1 | c1
  · rw [c1, pole_time τ₂ h2 (by rw [← e, c1, run_one P.C])]
  rcases h2.2.eq_or_lt with c2 | c2
  · rw [c2, pole_time τ₁ h1 (by rw [e, c2, run_one P.C])]
  have m1 := h0 τ₁ h1 c1
  have m2 := h0 τ₂ h2 c2
  have mt : P.t₀ ∈ Ico (0:ℝ) 1 := ⟨P.t_mem.1.le, P.t_mem.2⟩
  have hq := (P.C.seam.2.2.2 τ₁ m1 τ₂ m2).1 e
  have hg : Continuous fun z : ℝ => lam * z + κ := by fun_prop
  have key := eqvGen_transport (D' := D') P.C P.M P.meet hg
    (fun z hz => P.corr.pinches_mem P.pos P.C P.M P.C' P.M' P.shift hz) hq
  have hle : ∀ τ ∈ Icc P.t₀ 1, τ < 1 → x₀ ≤ clk γ D τ := fun τ h hl =>
    P.clk_t ▸ (clk_mono P.C).monotoneOn mt (h0 τ h hl) h.1
  rcases (hle τ₁ h1 c1).eq_or_lt with d1 | d1
  · have d2 : clk γ D τ₂ = x₀ := by
      refine le_antisymm (not_lt.1 fun c => ?_) (hle τ₂ h2 c2)
      exact (key.2.1.2 c).ne d1
    have : τ₁ = τ₂ := (clk_mono P.C).injOn m1 m2 (d1.symm.trans d2.symm)
    rw [this]
  have s1 := P.g_spec ⟨h1.1, c1⟩
  have s2 := P.g_spec ⟨h2.1, c2⟩
  refine (P.C'.seam.2.2.2 _ s1.1 _ s2.1).2 ?_
  change Relation.EqvGen _ (clk γ D' (P.g τ₁)) (clk γ D' (P.g τ₂))
  rw [s1.2, s2.2]
  exact key.2.2 d1

theorem hA (s t : unitInterval) (e : P.α s = P.α t) : P.α' (P.h s) = P.α' (P.h t) := by
  have m : ∀ τ ∈ Icc P.t₀ 1, τ ∈ Icc (0:ℝ) 1 := fun τ h => ⟨P.t_mem.1.le.trans h.1, h.2⟩
  rcases P.repr s with ⟨θ, hθ, es, -, e1, e2⟩ | ⟨τ, hτ, e1, e2⟩ <;>
    rcases P.repr t with ⟨θ', hθ', et, -, e3, e4⟩ | ⟨τ', hτ', e3, e4⟩
  · rw [e2, e4, loop_injOn P.M hθ hθ' (e1.symm.trans (e.trans e3))]
  · exact absurd (e1.symm.trans (e.trans e3)) (loop_off P.M hθ _ (m _ hτ'))
  · exact absurd (e3.symm.trans (e.symm.trans e1)) (loop_off P.M hθ' _ (m _ hτ))
  · rw [e2, e4]
    exact P.run_eq hτ hτ' (e1.symm.trans (e.trans e3))

/-- A point of a disc boundary is a crosscut point or a seam point, and the two sides agree. -/
theorem bdry_match {n : ℕ} (hn : n ∈ lateSet D n₀) {q : Sph} (hq : q ∈ famH n₀ n)
    (hqI : q ∉ famI n₀ n) :
    (∃ θ ∈ Ioo 0 π, famG P.M n₀ xs n q = loopPt P.M n₀ xs θ ∧
      famG P.M' n₀' xs (σ n) q = loopPt P.M' n₀' xs θ) ∨
    (∃ τ ∈ Icc P.t₀ 1, famG P.M n₀ xs n q = A.run τ ∧
      famG P.M' n₀' xs (σ n) q = A'.run (P.g τ)) := by
  have hσ : σ n = n₀' ↔ n = n₀ := by
    refine ⟨fun h => P.corr.bij.injOn hn (le_refl (D n₀).1) (h.trans P.corr.base.symm), fun h => ?_⟩
    rw [h, P.corr.base]
  have mem1 : ∀ τ, τ ∈ Ico P.t₀ 1 → τ ∈ Icc P.t₀ 1 := fun τ h => Ico_subset_Icc_self h
  by_cases e : n = n₀
  · have eG : famG P.M n₀ xs n = fun q => N76_4Rigid.disc (P.M.F n₀) (stretchS xs q) := if_pos e
    have eG' : famG P.M' n₀' xs (σ n) = fun q => N76_4Rigid.disc (P.M'.F n₀') (stretchS xs q) :=
      if_pos (hσ.2 e)
    have en : σ n₀ = n₀' := P.corr.base
    have h0 : n₀ ∈ lateSet D n₀ := le_refl (D n₀).1
    rw [eG, eG']
    dsimp only
    unfold famH at hq
    unfold famI at hqI
    rw [if_pos e] at hq hqI
    have hb : ∀ s y, xs s ≤ y → P.M.u n₀ s y ∈ Ico P.t₀ 1 := fun s y hy =>
      ⟨(tmeet_eq P.C P.M P.meet s).symm.le.trans ((P.M.umono n₀ s).monotone hy),
        (u_mem01 P.M n₀ s y).2⟩
    rcases cutH_cases hq with rfl | ⟨w, rfl, hw, hw1⟩
    · refine Or.inr ⟨P.M.b n₀ .right, ⟨?_, (P.M.lt n₀ .right).2.2.le⟩,
        by rw [stretchS_pole, P.M.atPole], ?_⟩
      · exact (hb .right _ le_rfl).1.trans (u_mem P.M n₀ .right _).2.le
      rw [stretchS_pole, P.M'.atPole, P.g_b h0 .right (xs .right) (hb .right _ le_rfl).1, en]
    rcases hw.eq_or_lt with him | him
    · have far : ∀ (s : Side), 1 ≤ |w.re| → stretch xs w = (edge s (Real.log |w.re| + xs s) : ℝ) →
          ∃ τ ∈ Icc P.t₀ 1, N76_4Rigid.disc (P.M.F n₀) (stretchS xs (pt w)) = A.run τ ∧
            N76_4Rigid.disc (P.M'.F n₀') (stretchS xs (pt w)) = A'.run (P.g τ) := by
        intro s h1 es
        have hy := hb s (Real.log |w.re| + xs s) (by linarith [Real.log_nonneg h1])
        refine ⟨_, mem1 _ hy, by rw [stretchS_pt, es, P.M.edge], ?_⟩
        rw [stretchS_pt, es, P.M'.edge, P.g_bank h0 s _ hy, en]
      have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
      have hn1 : 1 ≤ |w.re| := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
      refine Or.inr ?_
      rcases le_or_gt 0 w.re with hr | hr
      · have hr1 : 1 ≤ w.re := by rwa [abs_of_nonneg hr] at hn1
        refine far .right hn1 ?_
        have hang : angle (w.re : ℂ) = 0 := by
          rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr,
            div_self (by linarith : w.re ≠ 0), Real.arccos_one]
        have : edge .right (Real.log |w.re| + xs .right) = Real.exp (xs .right) * w.re := by
          simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
          rw [abs_of_nonneg hr, if_neg (by decide), Real.exp_add, Real.exp_log (by linarith),
            mul_comm]
        have el : line xs 0 = xs .right := by simp [line]
        rw [this, hwr, stretch, hang, el, Complex.ofReal_mul, Complex.ofReal_re]
      · have hr1 : 1 ≤ -w.re := by rwa [abs_of_neg hr] at hn1
        refine far .left hn1 ?_
        have hang : angle (w.re : ℂ) = π := by
          rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
            div_neg, div_self hr.ne, Real.arccos_neg_one]
        have : edge .left (Real.log |w.re| + xs .left) = Real.exp (xs .left) * w.re := by
          simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
          rw [abs_of_neg hr, if_pos trivial, Real.exp_add, Real.exp_log (by linarith)]
          ring
        have el : line xs π = xs .left := by
          unfold line; rw [div_self Real.pi_ne_zero]; ring
        rw [this, hwr, stretch, hang, el, Complex.ofReal_mul, Complex.ofReal_re]
    · refine Or.inl ?_
      have h1 : ‖w‖ = 1 := by
        refine le_antisymm ?_ hw1
        by_contra hlt
        exact hqI ⟨w, ⟨him, not_le.1 hlt⟩, rfl⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
      have ha : angle w = Complex.arg w := by
        rw [angle, ← Complex.cos_arg hw0,
          Real.arccos_cos (Complex.arg_nonneg_iff.2 him.le) (Complex.arg_le_pi _)]
      have hw' : Complex.exp ((angle w : ℝ) * Complex.I) = w := by
        have := Complex.norm_mul_exp_arg_mul_I w
        rwa [h1, Complex.ofReal_one, one_mul, ← ha] at this
      have hmem : angle w ∈ Ioo 0 π := by
        have hs : Real.sin (angle w) = w.im := by
          have := congrArg Complex.im hw'
          rwa [Complex.exp_ofReal_mul_I_im] at this
        refine ⟨lt_of_le_of_ne (Real.arccos_nonneg _) fun c => ?_,
          lt_of_le_of_ne (Real.arccos_le_pi _) fun c => ?_⟩
        · change (0:ℝ) = angle w at c
          rw [← c, Real.sin_zero] at hs
          exact him.ne hs
        · change angle w = π at c
          rw [c, Real.sin_pi] at hs
          exact him.ne hs
      refine ⟨angle w, hmem, ?_, ?_⟩
      · rw [loopPt, clamp_eq (Ioo_subset_Icc_self hmem), hw']
      · rw [loopPt, clamp_eq (Ioo_subset_Icc_self hmem), hw']
  · have eG : famG P.M n₀ xs n = N76_4Rigid.disc (P.M.F n) := if_neg e
    have eG' : famG P.M' n₀' xs (σ n) = N76_4Rigid.disc (P.M'.F (σ n)) := if_neg fun h => e (hσ.1 h)
    rw [eG, eG']
    unfold famH at hq
    unfold famI at hqI
    rw [if_neg e] at hq hqI
    refine Or.inr ?_
    have ha := fun s => P.a_ge n hn e s
    have hb : ∀ s y, P.M.u n s y ∈ Ico P.t₀ 1 := fun s y =>
      ⟨(ha s).le.trans (u_mem P.M n s y).1.le, (u_mem01 P.M n s y).2⟩
    rcases bdry_cases hq hqI with rfl | ⟨x, rfl⟩
    · refine ⟨P.M.b n .right, ⟨?_, (P.M.lt n .right).2.2.le⟩, P.M.atPole n, ?_⟩
      · exact ((ha .right).trans (P.M.lt n .right).2.1).le
      rw [P.M'.atPole, P.g_b hn .right 0 (hb .right 0).1]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have es : edge .left (Real.log (-x)) = x := by
        unfold N76_4Rigid.edge N76_4Rigid.sgn
        rw [if_pos rfl, Real.exp_log (neg_pos.2 hx), neg_neg]
      refine ⟨_, mem1 _ (hb .left (Real.log (-x))), by rw [← P.M.edge, es], ?_⟩
      rw [P.g_bank hn .left _ (hb _ _), ← P.M'.edge, es]
    · refine ⟨P.M.a n .left, ⟨(ha .left).le, ((P.M.lt n .left).2.1.trans
        (P.M.lt n .left).2.2).le⟩, by exact_mod_cast P.M.atZero n .left, ?_⟩
      rw [P.g_a hn e .left]
      exact_mod_cast P.M'.atZero (σ n) .left
    · have es : edge .right (Real.log x) = x := by
        unfold N76_4Rigid.edge N76_4Rigid.sgn
        rw [if_neg (by decide), Real.exp_log hx]
      refine ⟨_, mem1 _ (hb .right (Real.log x)), by rw [← P.M.edge, es], ?_⟩
      rw [P.g_bank hn .right _ (hb _ _), ← P.M'.edge, es]

/-- The future of the loop: the closure of the side of the pole. -/
def body₁ : Set Sph := body P.α (lateSet D n₀) (famH n₀) (famG P.M n₀ xs)

theorem exists_map : ∃ Φ : Sph → Sph, ContinuousOn Φ P.body₁ ∧
    (∀ n ∈ lateSet D n₀, ∀ q ∈ famH n₀ n, Φ (famG P.M n₀ xs n q) = famG P.M' n₀' xs (σ n) q) ∧
    (∀ θ ∈ Icc 0 π, Φ (loopPt P.M n₀ xs θ) = loopPt P.M' n₀' xs θ) ∧
    (∀ τ ∈ Icc P.t₀ 1, Φ (A.run τ) = A'.run (P.g τ)) := by
  have hbij : BijOn σ (lateSet D n₀) (lateSet D' n₀') := P.corr.bij
  have hσ : ∀ n ∈ lateSet D n₀, (σ n = n₀' ↔ n = n₀) := fun n hn =>
    ⟨fun h => P.corr.bij.injOn hn (le_refl (D n₀).1) (h.trans P.corr.base.symm),
      fun h => by rw [h, P.corr.base]⟩
  have P1 := future_discs P.C P.M P.meet
  have P2 : Discs P.α' (lateSet D n₀) (famH n₀) (famI n₀)
      (fun n => famG P.M' n₀' xs (σ n)) := by
    refine (future_discs P.C' P.M' P.meet').reindex (σ := σ) hbij (fun n hn => ?_)
      (fun n hn => ?_) (fun _ _ => rfl)
    · unfold famH; exact if_congr (hσ n hn).symm rfl rfl
    · unfold famI; exact if_congr (hσ n hn).symm rfl rfl
  have m : ∀ τ ∈ Icc P.t₀ 1, τ ∈ Icc (0:ℝ) 1 := fun τ h => ⟨P.t_mem.1.le.trans h.1, h.2⟩
  have onBdry : ∀ n ∈ lateSet D n₀, ∀ q ∈ famH n₀ n, q ∉ famI n₀ n → ∀ u,
      famG P.M n₀ xs n q = P.α u → famG P.M' n₀' xs (σ n) q = P.α' (P.h u) := by
    intro n hn q hq hqI u e
    rcases P.bdry_match hn hq hqI with ⟨θ, hθ, b1, b2⟩ | ⟨τ, hτ, b1, b2⟩ <;>
      rcases P.repr u with ⟨θ', hθ', -, -, e3, e4⟩ | ⟨τ', hτ', e3, e4⟩
    · rw [b2, e4, loop_injOn P.M hθ hθ' (b1.symm.trans (e.trans e3))]
    · exact absurd (b1.symm.trans (e.trans e3)) (loop_off P.M hθ _ (m _ hτ'))
    · exact absurd (e3.symm.trans (e.symm.trans b1)) (loop_off P.M hθ' _ (m _ hτ))
    · rw [b2, e4]
      exact P.run_eq hτ hτ' (b1.symm.trans (e.trans e3))
  obtain ⟨Φ, h1, h2, h3⟩ := glueOn P1 P2 P.h_cont P.hA onBdry
  refine ⟨Φ, h1, h3, fun θ hθ => ?_, fun τ hτ => ?_⟩
  · have h2π : (0:ℝ) < 2 * π := by positivity
    have hu : θ / (2 * π) ≤ 1 / 2 := by rw [div_le_iff₀ h2π]; linarith [hθ.2]
    set u : unitInterval := ⟨θ / (2 * π), div_nonneg hθ.1 h2π.le, hu.trans (by norm_num)⟩
    have e : 2 * π * (u:ℝ) = θ := mul_div_cancel₀ _ h2π.ne'
    have a1 : P.α u = loopPt P.M n₀ xs θ := by
      rw [← e]; exact if_pos hu
    have a2 : P.α' (P.h u) = loopPt P.M' n₀' xs θ := by
      rw [P.h_low hu, ← e]; exact if_pos hu
    rw [← a1]
    exact (h2 u).trans a2
  · obtain ⟨u, hu⟩ := run_mem_range P.M hτ P.C P.meet
    have hu' : P.α u = A.run τ := hu
    rw [← hu']
    refine (h2 u).trans ?_
    rcases P.repr u with ⟨θ', hθ', -, -, e3, -⟩ | ⟨τ', hτ', e3, e4⟩
    · exact absurd (e3.symm.trans hu') (loop_off P.M hθ' _ (m _ hτ))
    · rw [e4]
      exact P.run_eq hτ' hτ (e3.symm.trans hu')

end Pair

end IGBlueprint.Lib.N76_5Tail
