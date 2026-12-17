import IGBlueprint.Lib.N10_5Phase

/-!
# Node 10.5, case (d): the growth between the good phases

* `growth_eq`: the growth of `G = P - M` on `[a, b]` is `∫ (2/(P-W) + 2/(W-M))`, a nonnegative
  integrand; so `G` is nondecreasing.
* `PhD.Ok.bad_factor`: **the product of the growth factors between the good phases is at most
  `e`** once `G ≥ 2D(0)/q₀`, from `bad_growth`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ} {Ω : Type*}

section Growth

variable {S : Proc Ω nL nR} {ω : Ω}

/-- The growth rate of `G = VR iP - VL jM`. -/
def gRate (S : Proc Ω nL nR) (iP : Fin nR) (jM : Fin nL) (ω : Ω) (s : ℝ) : ℝ :=
  2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) + 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω)

theorem gRate_nonneg (h : S.Path ω) (iP : Fin nR) (jM : Fin nL) {s : ℝ}
    (hs : (s.toNNReal : ℝ≥0∞) < S.ζ ω) : 0 ≤ gRate S iP jM ω s :=
  add_nonneg (div_nonneg zero_le_two (sub_nonneg.2 (h.2.2.2.2.2.2.2.2.1 _ hs iP)))
    (div_nonneg zero_le_two (sub_nonneg.2 (h.2.2.2.2.2.2.2.1 _ hs jM)))

theorem intervalIntegrable_right (h : S.Path ω) (iP : Fin nR) {a b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < S.ζ ω) (hab : a ≤ b) : IntervalIntegrable
      (fun s : ℝ => 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω)) volume a b := by
  have h1 : IntervalIntegrable (fun s : ℝ => 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω))
      volume 0 b :=
    ((h.2.2.2.2.2.2.2.2.2.2.2.1 b hb iP).const_mul (-2)).congr fun u _ => by
      simp only
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
  exact h1.mono_set (by
    rw [uIcc_of_le b.coe_nonneg, uIcc_of_le (by exact_mod_cast hab)]
    exact Icc_subset_Icc a.coe_nonneg le_rfl)

theorem intervalIntegrable_left (h : S.Path ω) (jM : Fin nL) {a b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < S.ζ ω) (hab : a ≤ b) : IntervalIntegrable
      (fun s : ℝ => 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω)) volume a b := by
  have h1 : IntervalIntegrable (fun s : ℝ => 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω))
      volume 0 b :=
    ((h.2.2.2.2.2.2.2.2.2.2.1 b hb jM).const_mul 2).congr fun u _ => by
      simp only
      rw [div_eq_mul_inv]
  exact h1.mono_set (by
    rw [uIcc_of_le b.coe_nonneg, uIcc_of_le (by exact_mod_cast hab)]
    exact Icc_subset_Icc a.coe_nonneg le_rfl)

theorem intervalIntegrable_gRate (h : S.Path ω) (iP : Fin nR) (jM : Fin nL) {a b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < S.ζ ω) (hab : a ≤ b) :
    IntervalIntegrable (gRate S iP jM ω) volume a b :=
  (intervalIntegrable_right h iP hb hab).add (intervalIntegrable_left h jM hb hab)

/-- **The growth of `G` is the integral of its rate.** -/
theorem growth_eq_integral (h : S.Path ω) (iP : Fin nR) (jM : Fin nL) {a b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < S.ζ ω) (hab : a ≤ b) :
    (S.VR iP b ω - S.VL jM b ω) - (S.VR iP a ω - S.VL jM a ω) =
      ∫ s in (a : ℝ)..b, gRate S iP jM ω s := by
  have ha : (a : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hab) hb
  have hvLeq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∀ j, S.VL j t ω =
      S.xL j + ∫ s in (0 : ℝ)..t, 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω) :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvReq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∀ i, S.VR i t ω =
      S.xR i + ∫ s in (0 : ℝ)..t, 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω) :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have r1 := intervalIntegrable_right h iP hb (a := 0) zero_le
  have r2 := intervalIntegrable_right h iP ha (a := 0) zero_le
  have l1 := intervalIntegrable_left h jM hb (a := 0) zero_le
  have l2 := intervalIntegrable_left h jM ha (a := 0) zero_le
  rw [NNReal.coe_zero] at r1 r2 l1 l2
  have eR : S.VR iP b ω - S.VR iP a ω =
      ∫ s in (a : ℝ)..b, 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) := by
    rw [hvReq b hb iP, hvReq a ha iP, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left r1 r2]
  have eL : S.VL jM a ω - S.VL jM b ω =
      ∫ s in (a : ℝ)..b, 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω) := by
    have e : (fun s : ℝ => 2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω)) =
        fun s => -(2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω)) := by
      funext s
      rw [← neg_sub, div_neg]
    rw [hvLeq b hb jM, hvLeq a ha jM, e, intervalIntegral.integral_neg,
      intervalIntegral.integral_neg, ← intervalIntegral.integral_interval_sub_left l1 l2]
    ring
  have hsplit : ∫ s in (a : ℝ)..b, gRate S iP jM ω s =
      (∫ s in (a : ℝ)..b, 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω)) +
        ∫ s in (a : ℝ)..b, 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω) :=
    intervalIntegral.integral_add (intervalIntegrable_right h iP hb hab)
      (intervalIntegrable_left h jM hb hab)
  rw [hsplit]
  linarith

/-- `G` is nondecreasing. -/
theorem growth_nonneg (h : S.Path ω) (iP : Fin nR) (jM : Fin nL) {a b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < S.ζ ω) (hab : a ≤ b) :
    S.VR iP a ω - S.VL jM a ω ≤ S.VR iP b ω - S.VL jM b ω := by
  have := growth_eq_integral h iP jM hb hab
  have hnn : 0 ≤ ∫ s in (a : ℝ)..b, gRate S iP jM ω s :=
    intervalIntegral.integral_nonneg (by exact_mod_cast hab) fun s hs =>
      gRate_nonneg h iP jM (lt_of_le_of_lt (ENNReal.coe_le_coe.2
        (Real.toNNReal_le_iff_le_coe.2 hs.2)) hb)
  linarith

/-- **The growth as a Lebesgue integral** over `[a, b)`. -/
theorem growth_eq_lintegral (h : S.Path ω) (iP : Fin nR) (jM : Fin nL) {a b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < S.ζ ω) (hab : a ≤ b) :
    ENNReal.ofReal ((S.VR iP b ω - S.VL jM b ω) - (S.VR iP a ω - S.VL jM a ω)) =
      ∫⁻ s in Ico (a : ℝ) b, ENNReal.ofReal (gRate S iP jM ω s) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlt : ∀ s ∈ Ioc (a : ℝ) b, (s.toNNReal : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hb
  have hint : IntegrableOn (gRate S iP jM ω) (Ioc (a : ℝ) b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab').1 (intervalIntegrable_gRate h iP jM hb hab)
  rw [growth_eq_integral h iP jM hb hab, intervalIntegral.integral_of_le hab',
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
        gRate_nonneg h iP jM (hlt s hs))),
    setLIntegral_congr Ico_ae_eq_Ioc.symm]

/-- **Near a finite lifetime the gauge is close to `1`**, and the right group stays apart: on a
path with continuous coordinates that dies at a finite time, past some time `t*` (after any given
`t₁`) the gauge `D/Y` exceeds `q₁ < 1`, and `D > 0` before the lifetime. -/
theorem death_window (h : S.Path ω) (hW : Continuous fun t => S.W t ω)
    (hVL : ∀ j, Continuous fun t => S.VL j t ω) (hVR : ∀ i, Continuous fun t => S.VR i t ω)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR)
    (hcum : ∀ j, -2 < ∑ i ∈ Finset.univ.filter (fun i => S.xL j ≤ S.xL i), S.ρL i)
    (hr : -2 < ∑ i, S.ρR i) {i0 iP : Fin nR} (hi0 : ∀ i, i0 ≤ i) (hiP : ∀ i, i ≤ iP)
    (hζ : S.ζ ω < ⊤) {t1 : ℝ≥0} (ht1 : (t1 : ℝ≥0∞) < S.ζ ω) {q1 : ℝ} (hq1 : q1 < 1) :
    (∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω → 0 < S.VR iP u ω - S.VR i0 u ω) ∧
    ∃ ts : ℝ≥0, t1 ≤ ts ∧ (ts : ℝ≥0∞) < S.ζ ω ∧ ∀ u : ℝ≥0, ts ≤ u → (u : ℝ≥0∞) < S.ζ ω →
      q1 < (S.VR iP u ω - S.VR i0 u ω) / (S.VR iP u ω - S.W u ω) := by
  set T := (S.ζ ω).toNNReal with hTdef
  have hT : (T : ℝ≥0∞) = S.ζ ω := ENNReal.coe_toNNReal hζ.ne
  have hlt : ∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω ↔ u < T := fun u => by
    rw [← hT, ENNReal.coe_lt_coe]
  have hT0 : 0 < T := lt_of_le_of_lt zero_le ((hlt t1).1 ht1)
  obtain ⟨hd1, hd2⟩ := death_group h hW hVL hVR hord hcum hr hi0 hiP hT0 hT
  refine ⟨fun u hu => ?_, ?_⟩
  · have huT := (hlt u).1 hu
    have := le_at_of_lt ((hVR iP).sub (hVR i0))
      (continuous_const (y := S.VR iP u ω - S.VR i0 u ω)) huT fun v huv hvT =>
        right_gap_le h (hi0 iP) huv ((hlt v).2 hvT)
    simp only [Pi.sub_apply] at this
    linarith
  · set f : ℝ≥0 → ℝ := fun u => (S.VR iP u ω - S.VR i0 u ω) / (S.VR iP u ω - S.W u ω) with hf
    have hden : S.VR iP T ω - S.W T ω ≠ 0 := (sub_pos.2 hd2).ne'
    have hfc : ContinuousAt f T :=
      (((hVR iP).sub (hVR i0)).continuousAt).div ((hVR iP).sub hW).continuousAt hden
    have hf1 : f T = 1 := by
      simp only [hf, hd1]
      exact div_self hden
    have hev : ∀ᶠ u in 𝓝 T, q1 < f u := hfc.eventually (lt_mem_nhds (hf1 ▸ hq1))
    obtain ⟨l, r, ⟨hlT, hTr⟩, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, hT0⟩ ⟨T + 1, lt_add_one T⟩).1 hev
    set a := max l t1 with ha
    have haT : a < T := max_lt hlT ((hlt t1).1 ht1)
    refine ⟨(a + T) / 2, (le_max_right l t1).trans (left_lt_add_div_two.2 haT).le,
      (hlt _).2 (add_div_two_lt_right.2 haT), fun u hu huζ => hsub ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_lt (le_max_left l t1) ((left_lt_add_div_two.2 haT).trans_le hu)
    · exact ((hlt u).1 huζ).trans hTr

end Growth

/-! ### The localized path on the good set -/

namespace PhD

variable {D : PhD nL nR Ω}

theorem tau_mono (D : PhD nL nR Ω) (ω : Ω) : Monotone fun k => D.tau k ω :=
  monotone_nat_of_le_succ fun k => (D.tau_le_sig k ω).trans (D.sig_le_tau k ω)

namespace Ok

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {m : ℝ}

theorem lt_zeta (h : D.Ok P 𝓖 m) {ω : Ω} (hω : ω ∈ D.G) {u : ℝ≥0} (hu : u ≤ D.s ω) :
    (u : ℝ≥0∞) < D.S.ζ ω :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hu.trans (ssig_le_T ω))) ((h.hG ω hω).2.2 D.n)

theorem g_eq (_h : D.Ok P 𝓖 m) {ω : Ω} (hω : ω ∈ D.G) {u : ℝ≥0} (hu : u ≤ D.s ω) :
    D.g u ω = D.S.VR D.A.iP u ω - D.S.VL D.A.jM u ω := by
  simp only [g, D.z_of_le hu, Proc.Lam_of_le hω (hu.trans (ssig_le_T ω)), sG, sP, sM, Proc.cof]

theorem Q_eq (h : D.Ok P 𝓖 m) {ω : Ω} (hω : ω ∈ D.G) {u : ℝ≥0} (hu : u ≤ D.s ω) :
    D.Q u ω = (D.S.VR D.A.iP u ω - D.S.VR D.A.i0 u ω) / (D.S.VR D.A.iP u ω - D.S.W u ω) := by
  simp only [Q, D.z_of_le hu, Proc.Lam_of_le hω (hu.trans (ssig_le_T ω)), sQ, sD, sY, sP, s0,
    sW, Proc.cof, Proc.Bg, hω, ↓reduceIte, h.hAq, sub_add_cancel]

/-- **The growth factors between the good phases multiply to at most `e`**, once
`G ≥ 2D(0)/q₀` at the start. -/
theorem bad_factor (h : D.Ok P 𝓖 m) {ω : Ω} (hω : ω ∈ D.G) (hq0 : 0 < D.q0)
    (hD0 : 0 < D.S.xR D.A.iP - D.S.xR D.A.i0) {H : ℝ}
    (hH : 2 * (D.S.xR D.A.iP - D.S.xR D.A.i0) / D.q0 ≤ H) (h0 : H ≤ D.g (D.tau 0 ω) ω)
    {K : ℕ} {t : ℝ≥0} (hτK : D.tau K ω ≤ t) (htσ : t < D.sig K ω) :
    (∏ j ∈ Finset.range K, D.g (D.sig j ω) ω / D.g (D.tau j ω) ω) *
      (D.g t ω / D.g (D.tau K ω) ω) ≤ Real.exp 1 := by
  have hpath := (h.hG ω hω).1
  have hts : t ≤ D.s ω := htσ.le.trans (D.sig_le_s K ω)
  have htζ := h.lt_zeta hω hts
  have hHp : 0 < H := lt_of_lt_of_le (by positivity) hH
  set u : ℕ → ℝ≥0 := fun j => min (D.sig j ω) t with hu
  have huj : ∀ j < K, u j = D.sig j ω := fun j hj =>
    min_eq_left ((D.sig_le_tau j ω).trans ((D.tau_mono ω (by omega : j + 1 ≤ K)).trans hτK))
  have huK : u K = t := min_eq_right htσ.le
  have hτu : ∀ j ≤ K, D.tau j ω ≤ u j := fun j hj =>
    le_min (D.tau_le_sig j ω) ((D.tau_mono ω hj).trans hτK)
  have hus : ∀ j, u j ≤ D.s ω := fun j => (min_le_right _ _).trans hts
  have hτs : ∀ j ≤ K, D.tau j ω ≤ D.s ω := fun j hj => (hτu j hj).trans (hus j)
  -- the product over the stretches
  have hprod : (∏ j ∈ Finset.range K, D.g (D.sig j ω) ω / D.g (D.tau j ω) ω) *
      (D.g t ω / D.g (D.tau K ω) ω) =
      ∏ j ∈ Finset.range (K + 1), D.g (u j) ω / D.g (D.tau j ω) ω := by
    rw [Finset.prod_range_succ, huK]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [huj j (Finset.mem_range.1 hj)]
  rw [hprod]
  -- the growth on each stretch
  set Δ : ℕ → ℝ := fun j => D.g (u j) ω - D.g (D.tau j ω) ω with hΔ
  have hG0 : ∀ j ≤ K, H ≤ D.g (D.tau j ω) ω := fun j hj => by
    refine h0.trans ?_
    rw [h.g_eq hω (hτs 0 (Nat.zero_le _)), h.g_eq hω (hτs j hj)]
    exact growth_nonneg hpath _ _ (h.lt_zeta hω (hτs j hj)) (D.tau_mono ω (Nat.zero_le j))
  have hΔn : ∀ j ≤ K, 0 ≤ Δ j := fun j hj => by
    simp only [hΔ, sub_nonneg]
    rw [h.g_eq hω (hτs j hj), h.g_eq hω (hus j)]
    exact growth_nonneg hpath _ _ (h.lt_zeta hω (hus j)) (hτu j hj)
  have hfac : ∀ j ∈ Finset.range (K + 1), D.g (u j) ω / D.g (D.tau j ω) ω ≤
      Real.exp (Δ j / H) := fun j hj => by
    have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hgp : 0 < D.g (D.tau j ω) ω := lt_of_lt_of_le hHp (hG0 j hjK)
    have e : D.g (u j) ω / D.g (D.tau j ω) ω = Δ j / D.g (D.tau j ω) ω + 1 := by
      simp only [hΔ]
      field_simp
      ring
    rw [e]
    refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
    exact div_le_div_of_nonneg_left (hΔn j hjK) hHp (hG0 j hjK)
  -- the total growth on the stretches
  have hsum : ∑ j ∈ Finset.range (K + 1), Δ j ≤ H := by
    have hbad := bad_growth hpath h.hi0 h.hiP D.A.jM htζ hq0 hD0
    set Bad := {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ D.q0 * (D.S.VR D.A.iP s.toNNReal ω -
        D.S.W s.toNNReal ω) ≤ D.S.VR D.A.iP s.toNNReal ω - D.S.VR D.A.i0 s.toNNReal ω ∧
        2 * (D.S.xR D.A.iP - D.S.xR D.A.i0) / D.q0 ≤
          D.S.VR D.A.iP s.toNNReal ω - D.S.VL D.A.jM s.toNNReal ω} with hBad
    have hsub : ∀ j ∈ Finset.range (K + 1), Ico (D.tau j ω : ℝ) (u j) ⊆ Bad := by
      intro j hj x hx
      have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hx0 : 0 ≤ x := (D.tau j ω).coe_nonneg.trans hx.1
      have hxτ : D.tau j ω ≤ x.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        exact hx.1
      have hxu : x.toNNReal < u j := (Real.toNNReal_lt_iff_lt_coe hx0).2 hx.2
      have hxs : x.toNNReal ≤ D.s ω := hxu.le.trans (hus j)
      refine ⟨⟨hx0, hx.2.le.trans (by exact_mod_cast min_le_right _ _)⟩, ?_, ?_⟩
      · -- the gauge is above `q₀` before the next start
        have hlt : x.toNNReal < hitAfter D.Q (Iic D.q0) (D.tau j) D.n ω :=
          hxu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hQ := notMem_of_lt_hitAfter (U := D.Q) (K := Iic D.q0) hxτ hlt
        simp only [mem_Iic, not_le] at hQ
        rw [h.Q_eq hω hxs] at hQ
        have hY : 0 < D.S.VR D.A.iP x.toNNReal ω - D.S.W x.toNNReal ω := by
          have := (h.z_region x.toNNReal ω).2.1
          have e : sY D.A (D.z x.toNNReal ω) =
              D.S.VR D.A.iP x.toNNReal ω - D.S.W x.toNNReal ω := by
            have := h.Q_eq hω hxs
            simp only [sY, sP, sW, D.z_of_le hxs, Proc.Lam_of_le hω (hxs.trans (ssig_le_T ω)),
              Proc.cof, Proc.Bg, hω, ↓reduceIte, h.hAq, sub_add_cancel]
          linarith
        exact ((lt_div_iff₀ hY).1 hQ).le
      · have := hG0 j hjK
        rw [h.g_eq hω (hτs j hjK)] at this
        exact hH.trans (this.trans (growth_nonneg hpath _ _ (h.lt_zeta hω hxs) hxτ))
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)))
        fun j => Ico (D.tau j ω : ℝ) (u j) := by
      intro j hj j' hj' hne
      have key : ∀ a b, a < b → b ≤ K → Disjoint (Ico (D.tau a ω : ℝ) (u a))
          (Ico (D.tau b ω : ℝ) (u b)) := fun a b hab hb => by
        have h1 : u a ≤ D.tau b ω :=
          (min_le_left _ _).trans ((D.sig_le_tau a ω).trans (D.tau_mono ω hab))
        exact disjoint_left.2 fun x hx hx' => by
          have : (u a : ℝ) ≤ D.tau b ω := by exact_mod_cast h1
          linarith [hx.2, hx'.1]
      have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj))
      have hjK' : j' ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj'))
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact key j j' hl hjK'
      · exact (key j' j hl hjK).symm
    have hlin : ENNReal.ofReal (∑ j ∈ Finset.range (K + 1), Δ j) ≤
        ENNReal.ofReal (2 * (D.S.xR D.A.iP - D.S.xR D.A.i0) / D.q0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j hj => hΔn j (Nat.lt_succ_iff.1
        (Finset.mem_range.1 hj))]
      have he : ∀ j ∈ Finset.range (K + 1), ENNReal.ofReal (Δ j) =
          ∫⁻ x in Ico (D.tau j ω : ℝ) (u j), ENNReal.ofReal (gRate D.S D.A.iP D.A.jM ω x) := by
        intro j hj
        have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        simp only [hΔ]
        rw [h.g_eq hω (hus j), h.g_eq hω (hτs j hjK)]
        exact growth_eq_lintegral hpath _ _ (h.lt_zeta hω (hus j)) (hτu j hjK)
      rw [Finset.sum_congr rfl he, ← lintegral_biUnion_finset hdisj
        (fun j _ => measurableSet_Ico)]
      exact le_trans (lintegral_mono_set (iUnion₂_subset hsub)) hbad
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
    linarith
  calc ∏ j ∈ Finset.range (K + 1), D.g (u j) ω / D.g (D.tau j ω) ω
      ≤ ∏ j ∈ Finset.range (K + 1), Real.exp (Δ j / H) :=
        Finset.prod_le_prod₀ (fun j hj => by
          have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hgp : 0 < D.g (D.tau j ω) ω := lt_of_lt_of_le hHp (hG0 j hjK)
          exact div_nonneg (h.z_region (u j) ω).2.2.le hgp.le) hfac
    _ = Real.exp ((∑ j ∈ Finset.range (K + 1), Δ j) / H) := by
        rw [← Real.exp_sum, Finset.sum_div]
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 ((div_le_one hHp).2 hsum)

/-- **The event at the localization level.** If the gauge stays above `q₁` after a time `t`
before the localizing time, and `G(t) ≥ L`, then some phase end before the localizing time has
weight at least `(L/e)^ε`. -/
theorem exists_V_ge (h : D.Ok P 𝓖 m) {ω : Ω} (hω : ω ∈ D.G) (hq0 : 0 < D.q0)
    (hlt01 : D.q0 < D.q1) (hD0 : 0 < D.S.xR D.A.iP - D.S.xR D.A.i0) {H L : ℝ}
    (hH : 2 * (D.S.xR D.A.iP - D.S.xR D.A.i0) / D.q0 ≤ H) (h0 : H ≤ D.g (D.tau 0 ω) ω)
    {t : ℝ≥0} (ht : t < D.s ω) (hτ0 : D.τ0 ω ≤ t)
    (hQ : ∀ u, t ≤ u → u ≤ D.s ω → D.q1 < D.Q u ω) (hLp : 0 < L) (hL : L ≤ D.g t ω) :
    ∃ k, D.tau k ω < D.s ω ∧ ENNReal.ofReal ((L / Real.exp 1) ^ D.A.ε) ≤ D.V D.A.ε k ω := by
  obtain ⟨K, hτK, htσ⟩ := h.exists_last hlt01 ht hτ0 hQ
  refine ⟨K, lt_of_le_of_lt hτK ht, ?_⟩
  rw [h.V_eq ω K]
  have hbf := h.bad_factor hω hq0 hD0 hH h0 hτK htσ
  have hpos : ∀ u, 0 < D.g u ω := fun u => (h.z_region u ω).2.2
  set B := ∏ j ∈ Finset.range K, D.g (D.sig j ω) ω / D.g (D.tau j ω) ω with hB
  have hBp : 0 < B := Finset.prod_pos fun j _ => div_pos (hpos _) (hpos _)
  have hτp := hpos (D.tau K ω)
  have he := Real.exp_pos 1
  have hLe : L / Real.exp 1 ≤ D.g (D.tau K ω) ω / B := by
    rw [div_le_div_iff₀ he hBp]
    have h1 : B * D.g t ω ≤ Real.exp 1 * D.g (D.tau K ω) ω := by
      have := (mul_div_assoc B (D.g t ω) (D.g (D.tau K ω) ω)).symm ▸ hbf
      rwa [div_le_iff₀ hτp] at this
    nlinarith
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_pos hLp he).le hLe h.hok.ε_nn)

/-- **The start of the phases**, the first time `G ≥ H`, comes before any time with `G ≥ H`, and
there `G ≥ H`. -/
theorem start_ge (h : D.Ok P 𝓖 m) {H : ℝ}
    (hτ0 : ∀ ω, D.τ0 ω = hitAfter D.g (Ici H) (fun _ => 0) D.n ω) {ω : Ω} {t : ℝ≥0}
    (ht : t < D.s ω) (hgt : H ≤ D.g t ω) : D.τ0 ω ≤ t ∧ H ≤ D.g (D.tau 0 ω) ω := by
  have hle : D.τ0 ω ≤ t := by
    rw [hτ0]
    exact hittingBtwn_le_of_mem zero_le (ht.le.trans (D.s_le_n ω)) hgt
  refine ⟨hle, ?_⟩
  have e : D.tau 0 ω = D.τ0 ω := min_eq_left (hle.trans ht.le)
  rw [e, hτ0]
  exact mem_of_hitAfter_lt isClosed_Ici (h.continuous_g ω)
    (lt_of_le_of_lt (hτ0 ω ▸ hle) (ht.trans_le (D.s_le_n ω)))

/-- **At the start of the phases `G ≤ H`** if `G ≤ H` at time `0`. -/
theorem start_le (h : D.Ok P 𝓖 m) {H : ℝ}
    (hτ0 : ∀ ω, D.τ0 ω = hitAfter D.g (Ici H) (fun _ => 0) D.n ω)
    (hG0 : sG D.A D.S.z0 ≤ H) (ω : Ω) : D.g (D.tau 0 ω) ω ≤ H := by
  set hit := hitAfter D.g (Ici H) (fun _ => 0) D.n ω with hhit
  have hr : D.tau 0 ω ≤ hit := (min_le_left _ _).trans (hτ0 ω).le
  have hbefore : ∀ u < hit, D.g u ω ≤ H := fun u hu => by
    have := notMem_of_lt_hitAfter (U := D.g) (K := Ici H) (τ := fun _ => 0) zero_le hu
    simp only [mem_Ici, not_le] at this
    exact this.le
  rcases hr.lt_or_eq with hlt | heq
  · exact hbefore _ hlt
  · rw [heq]
    rcases (zero_le (a := hit)).lt_or_eq with hpos | h0
    · have hcl : IsClosed {u | D.g u ω ≤ H} := isClosed_le (h.continuous_g ω) continuous_const
      have hsub : closure (Ico 0 hit) ⊆ {u | D.g u ω ≤ H} :=
        hcl.closure_subset_iff.2 fun u hu => hbefore u hu.2
      rw [closure_Ico hpos.ne] at hsub
      exact hsub ⟨zero_le, le_rfl⟩
    · rw [← h0]
      have : D.z 0 ω = D.S.z0 := by
        rw [D.z_of_le zero_le]
        exact Prod.ext (Proc.Lam_zero h.hq h.hG D.n ω) (Proc.Bg_zero h.hq h.hG ω)
      simp only [g, this]
      exact hG0

theorem lintegral_V0_le [IsProbabilityMeasure P] (h : D.Ok P 𝓖 m) {H : ℝ}
    (hτ0 : ∀ ω, D.τ0 ω = hitAfter D.g (Ici H) (fun _ => 0) D.n ω)
    (hG0 : sG D.A D.S.z0 ≤ H) :
    ∫⁻ ω, D.V D.A.ε 0 ω ∂P ≤ ENNReal.ofReal (H ^ D.A.ε) := by
  calc ∫⁻ ω, D.V D.A.ε 0 ω ∂P ≤ ∫⁻ _, ENNReal.ofReal (H ^ D.A.ε) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (h.z_region _ ω).2.2.le (h.start_le hτ0 hG0 ω) h.hok.ε_nn)
    _ = ENNReal.ofReal (H ^ D.A.ε) := by simp

end Ok

end PhD

end IGBlueprint.Lib.N10_5
