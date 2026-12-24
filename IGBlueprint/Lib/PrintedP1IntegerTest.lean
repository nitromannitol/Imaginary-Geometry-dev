import IGBlueprint.Lib.PrintedP1IntegerMix
import QuantumZipper.Proofs.GFF.K3.BubbleHardy

/-! Tests of small variance near a continuum.

In a window, take a compact connected set which contains the origin and another
point. Off the set there are tests of mass one with support near the set and
arbitrarily small variance. They are averages of bumps in disjoint annuli about
one point of the set, and they can be chosen measurably in the set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper

variable {U : Window}

/-- A disc with rational centre and radius. -/
abbrev QDisc := ℚ × ℚ × ℚ

def QDisc.center (d : QDisc) : ℂ := ((d.1 : ℝ) : ℂ) + ((d.2.1 : ℝ) : ℂ) * Complex.I

def QDisc.radius (d : QDisc) : ℝ := (d.2.2 : ℝ)

/-- The closed disc is not degenerate and lies in the window. -/
def QDisc.Good (U : Window) (d : QDisc) : Prop :=
  0 < d.radius ∧ closedBall d.center d.radius ⊆ points U

open Classical in
/-- The bump of mass one on a disc. -/
def discBump (U : Window) (d : QDisc) : ℂ → ℝ :=
  if h : d.Good U then
    (⟨d.radius / 2, d.radius, half_pos h.1, half_lt_self h.1⟩ : ContDiffBump d.center).normed volume
  else 0

theorem discBump_contDiff (d : QDisc) : ContDiff ℝ ∞ (discBump U d) := by
  unfold discBump
  split_ifs
  · exact ContDiffBump.contDiff_normed _
  · exact contDiff_const

theorem discBump_nonneg (d : QDisc) (x : ℂ) : 0 ≤ discBump U d x := by
  unfold discBump
  split_ifs
  · exact ContDiffBump.nonneg_normed _ _
  · exact le_rfl

theorem discBump_zero {d : QDisc} {x : ℂ} (h : d.Good U → x ∉ closedBall d.center d.radius) :
    discBump U d x = 0 := by
  unfold discBump
  split_ifs with hg
  · refine Function.notMem_support.1 ?_
    rw [ContDiffBump.support_normed_eq]
    exact fun hx => h hg (ball_subset_closedBall hx)
  · rfl

/-- The average of the bumps of a list of discs. -/
def discSum (U : Window) (l : List QDisc) (x : ℂ) : ℝ :=
  (l.length : ℝ)⁻¹ * (l.map fun d => discBump U d x).sum

def discSet (U : Window) (l : List QDisc) : Set ℂ :=
  ⋃ d ∈ {d : QDisc | d ∈ l ∧ d.Good U}, closedBall d.center d.radius

theorem discSet_compact (l : List QDisc) : IsCompact (discSet U l) :=
  (l.finite_toSet.subset fun _ h => h.1).isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem discSet_subset (l : List QDisc) : discSet U l ⊆ points U :=
  iUnion₂_subset fun _ h => h.2.2

theorem discSum_zero {l : List QDisc} {x : ℂ} (hx : x ∉ discSet U l) : discSum U l x = 0 := by
  have : (l.map fun d => discBump U d x).sum = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    exact discBump_zero fun hg hb => hx (mem_biUnion (show d ∈ l ∧ d.Good U from ⟨hd, hg⟩) hb)
  rw [discSum, this, mul_zero]

theorem discSum_contDiff (l : List QDisc) : ContDiff ℝ ∞ (discSum U l) := by
  have : ∀ m : List QDisc, ContDiff ℝ ∞ fun x => (m.map fun d => discBump U d x).sum := by
    intro m
    induction m with
    | nil => simpa using contDiff_const
    | cons d m ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (discBump_contDiff d).add ih
  exact contDiff_const.mul (this l)

theorem discSum_tsupport (l : List QDisc) : tsupport (discSum U l) ⊆ discSet U l :=
  closure_minimal (fun _ hx => by_contra fun h => hx (discSum_zero h))
    (discSet_compact l).isClosed

/-- The average of the bumps as a test of the window. -/
def discTest (U : Window) (l : List QDisc) : Test U :=
  ⟨discSum U l, discSum_contDiff l,
    HasCompactSupport.intro (discSet_compact l) fun _ h => discSum_zero h,
    (discSum_tsupport l).trans (discSet_subset l)⟩

theorem coe_discTest (l : List QDisc) : ⇑(discTest U l) = discSum U l := rfl

theorem discBump_integrable (d : QDisc) : Integrable (discBump U d) := by
  refine (discBump_contDiff d).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall d.center d.radius) fun x hx => ?_)
  exact discBump_zero fun _ => hx

theorem integral_discBump {d : QDisc} (h : d.Good U) : ∫ x, discBump U d x = 1 := by
  unfold discBump
  rw [dif_pos h]
  exact ContDiffBump.integral_normed _

theorem integral_discSum {l : List QDisc} (hl : l ≠ []) (hg : ∀ d ∈ l, d.Good U) :
    ∫ x, discSum U l x = 1 := by
  have : ∀ m : List QDisc, (∀ d ∈ m, d.Good U) →
      Integrable (fun x => (m.map fun d => discBump U d x).sum) ∧
      ∫ x, (m.map fun d => discBump U d x).sum = m.length := by
    intro m
    induction m with
    | nil => simp
    | cons d m ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, List.sum_cons]
      refine ⟨(discBump_integrable d).add h1, ?_⟩
      rw [integral_add (discBump_integrable d) h1, integral_discBump (h d List.mem_cons_self), h2,
        List.length_cons]
      push_cast
      ring
  unfold discSum
  rw [integral_const_mul, (this l hg).2]
  have : (l.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.2 hl).ne'
  exact inv_mul_cancel₀ this

/-- One disc in one annulus: the square of the reading of a function by the bump
is bounded by the weighted square integral over the annulus. -/
theorem sq_disc_le {d : QDisc} (hg : d.Good U) {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hc : ‖d.center - z‖ < 17 / 16 * s) (hc' : 15 / 16 * s < ‖d.center - z‖)
    (hρ : s / 5 < d.radius) (hρ' : d.radius < s / 4) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ x, f x * discBump U d x) ^ 2 ≤
      60 * ∫ x in {x : ℂ | s / 2 < ‖x - z‖ ∧ ‖x - z‖ < 3 * s / 2}, f x ^ 2 / ‖x - z‖ ^ 2 := by
  set b : ℂ → ℝ := discBump U d with hb
  set Om : Set ℂ := {x : ℂ | s / 2 < ‖x - z‖ ∧ ‖x - z‖ < 3 * s / 2} with hOm
  have hOmm : MeasurableSet Om := by
    have h1 : Continuous fun x : ℂ => ‖x - z‖ := by fun_prop
    exact ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)).measurableSet
  have hbc : Continuous b := (discBump_contDiff d).continuous
  have hbs : HasCompactSupport b := HasCompactSupport.intro
    (isCompact_closedBall d.center d.radius) fun x hx => discBump_zero fun _ => hx
  have i1 : Integrable fun x => f x * b x :=
    (hf.mul hbc).integrable_of_hasCompactSupport hbs.mul_left
  have i2 : Integrable fun x => f x ^ 2 * b x :=
    ((hf.pow 2).mul hbc).integrable_of_hasCompactSupport hbs.mul_left
  set a : ℝ := ∫ x, f x * b x with ha
  have h1 : a ^ 2 ≤ ∫ x, f x ^ 2 * b x := by
    have h0 : 0 ≤ ∫ x, (f x - a) ^ 2 * b x :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (discBump_nonneg d x)
    have e : (fun x => (f x - a) ^ 2 * b x)
        = fun x => f x ^ 2 * b x - 2 * a * (f x * b x) + a ^ 2 * b x := by
      funext x
      ring
    have ib : Integrable b := discBump_integrable d
    have j1 : Integrable fun x => f x ^ 2 * b x - 2 * a * (f x * b x) := i2.sub (i1.const_mul _)
    have j2 : Integrable fun x => a ^ 2 * b x := ib.const_mul _
    rw [e, integral_add j1 j2, integral_sub i2 (i1.const_mul _), integral_const_mul,
      integral_const_mul, ← ha] at h0
    have : ∫ x, b x = 1 := integral_discBump hg
    rw [this] at h0
    nlinarith
  have i3 : IntegrableOn (fun x => f x ^ 2 / ‖x - z‖ ^ 2) Om := by
    have hcl : IsCompact {x : ℂ | s / 2 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 * s / 2} := by
      have h1 : Continuous fun x : ℂ => ‖x - z‖ := by fun_prop
      refine (isCompact_closedBall z (3 * s / 2)).of_isClosed_subset
        ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)) fun x hx => ?_
      rw [mem_closedBall, dist_eq_norm]
      exact hx.2
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact hcl ?_)
      fun x hx => ⟨hx.1.le, hx.2.le⟩
    refine (hf.pow 2).continuousOn.div (by fun_prop) fun x hx => ?_
    have : 0 < ‖x - z‖ := lt_of_lt_of_le (by positivity) hx.1
    positivity
  have h2 : ∀ x, f x ^ 2 * b x ≤ Om.indicator (fun x => 60 * (f x ^ 2 / ‖x - z‖ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ closedBall d.center d.radius
    · have hx' : ‖x - d.center‖ ≤ d.radius := by rwa [mem_closedBall, dist_eq_norm] at hx
      have e1 : x - z = (d.center - z) + (x - d.center) := by ring
      have up : ‖x - z‖ < 21 / 16 * s := by
        have := norm_add_le (d.center - z) (x - d.center)
        rw [← e1] at this
        linarith
      have lo : 11 / 16 * s < ‖x - z‖ := by
        have := norm_sub_le (x - z) (x - d.center)
        have e2 : x - z - (x - d.center) = d.center - z := by ring
        rw [e2] at this
        linarith
      have hxO : x ∈ Om := ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hxO]
      have hn : 0 < ‖x - z‖ := lt_trans (by positivity) lo
      have hbx : b x ≤ 100 / (π * s ^ 2) := by
        have h3 : b x ≤ 1 / volume.real (closedBall d.center (d.radius / 2)) := by
          simp only [hb, discBump, dif_pos hg]
          exact ContDiffBump.normed_le_div_measure_closedBall_rIn _ _ _
        have h4 : volume.real (closedBall d.center (d.radius / 2)) = π * (d.radius / 2) ^ 2 := by
          rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by linarith [hg.1])]
          simp [mul_comm]
        rw [h4] at h3
        refine h3.trans ?_
        rw [div_le_div_iff₀ (by have := hg.1; positivity) (by positivity)]
        have : s ^ 2 ≤ 25 * d.radius ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]
      have h5 : b x * ‖x - z‖ ^ 2 ≤ 60 := by
        have h6 : ‖x - z‖ ^ 2 ≤ 7 / 4 * s ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) up.le 2
          nlinarith [sq_nonneg s]
        refine (mul_le_mul hbx h6 (sq_nonneg _) (by positivity)).trans ?_
        have e3 : 100 / (π * s ^ 2) * (7 / 4 * s ^ 2) = 175 / π := by
          field_simp
          ring
        rw [e3, div_le_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three]
      have e4 : f x ^ 2 * b x = f x ^ 2 / ‖x - z‖ ^ 2 * (b x * ‖x - z‖ ^ 2) := by
        field_simp
      rw [e4, mul_comm (60 : ℝ)]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    · have : b x = 0 := discBump_zero fun _ => hx
      rw [this, mul_zero]
      exact indicator_nonneg (fun y _ => by positivity) x
  refine h1.trans ?_
  rw [← integral_const_mul, ← integral_indicator hOmm]
  refine integral_mono i2 ?_ h2
  exact (integrable_indicator_iff hOmm).2 (i3.const_mul 60)

/-- Off a continuum there are tests near it with small variance. -/
theorem exists_discs {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (h0 : (0 : ℂ) ∈ K)
    (hw : ∃ z ∈ K, z ≠ 0) (hKU : K ⊆ points U) (hne : (points U \ K).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List QDisc, l ≠ [] ∧
      (∀ d ∈ l, d.Good U ∧ d.radius < infDist d.center K ∧ infDist d.center K + d.radius < ε) ∧
      greenCov (points U \ K) (discTest U l) (discTest U l) ≤ ε := by
  have hAn : AnchAt (points U \ K) := anchAt_diff hK.isClosed hKc h0 hw hne
  obtain ⟨c0, hc0U, hc0K⟩ := hne
  obtain ⟨z, hzK, hz⟩ := hK.exists_infDist_eq_dist ⟨0, h0⟩ c0
  set δ : ℝ := dist c0 z with hδ
  have hδ0 : 0 < δ := dist_pos.2 fun h => hc0K (h ▸ hzK)
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 (show IsOpen (points U) from U.isOpen) z (hKU hzK)
  obtain ⟨w, hwK, hw0⟩ := hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨w', hw'K, hw'⟩ : ∃ w' ∈ K, ‖w‖ / 2 ≤ dist w' z := by
    by_cases h : ‖w‖ / 2 ≤ dist w z
    · exact ⟨w, hwK, h⟩
    · refine ⟨0, h0, ?_⟩
      have := dist_triangle w z 0
      rw [dist_zero_right, dist_comm z] at this
      linarith [not_le.1 h]
  set s0 : ℝ := min (min (r0 / 4) δ) (min (‖w‖ / 3) (ε / 4)) with hs0
  have s0pos : 0 < s0 := by
    refine lt_min (lt_min ?_ hδ0) (lt_min ?_ ?_) <;> positivity
  have s0r : s0 ≤ r0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have s0δ : s0 ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have s0w : s0 ≤ ‖w‖ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have s0ε : s0 ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set C : ℝ := 60 * (4 * π ^ 2) * (2 * π) with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  set m : ℕ := n + 1 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hCm : C / m ≤ ε := by
    rw [div_le_iff₀ hm0]
    rw [div_lt_iff₀ hε] at hn
    have : (m : ℝ) = n + 1 := by simp [hm]
    rw [this]
    nlinarith
  let s : ℕ → ℝ := fun j => s0 * (1 / 4) ^ j
  have spos : ∀ j, 0 < s j := fun j => by positivity
  have sle : ∀ j, s j ≤ s0 := fun j =>
    mul_le_of_le_one_right s0pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  let y : ℕ → ℂ := fun j => z + ((s j / δ : ℝ) : ℂ) * (c0 - z)
  have hcz : ‖c0 - z‖ = δ := by rw [hδ, dist_eq_norm]
  have hyz : ∀ j, ‖y j - z‖ = s j := fun j => by
    have e : y j - z = ((s j / δ : ℝ) : ℂ) * (c0 - z) := by simp only [y]; ring
    rw [e, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (spos j).le hδ0.le), hcz]
    exact div_mul_cancel₀ _ hδ0.ne'
  have hcy : ∀ j, dist c0 (y j) = δ - s j := fun j => by
    have e : c0 - y j = ((1 - s j / δ : ℝ) : ℂ) * (c0 - z) := by
      simp only [y]
      push_cast
      ring
    have h1 : 0 ≤ 1 - s j / δ := by
      rw [sub_nonneg, div_le_one hδ0]
      exact (sle j).trans s0δ
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, hcz]
    field_simp
  have hyK : ∀ j, ∀ q ∈ K, s j ≤ dist (y j) q := fun j q hq => by
    have h1 : δ ≤ dist c0 q := by
      rw [← hz]
      exact infDist_le_dist_of_mem hq
    have h2 := dist_triangle c0 (y j) q
    rw [hcy] at h2
    linarith
  have hd : ∀ j, ∃ d : QDisc, ‖d.center - y j‖ < s j / 16 ∧ s j / 5 < d.radius ∧
      d.radius < s j / 4 := by
    intro j
    have hs := spos j
    obtain ⟨q1, a1, b1⟩ := exists_rat_btwn (show (y j).re - s j / 32 < (y j).re + s j / 32 by
      linarith)
    obtain ⟨q2, a2, b2⟩ := exists_rat_btwn (show (y j).im - s j / 32 < (y j).im + s j / 32 by
      linarith)
    obtain ⟨q3, a3, b3⟩ := exists_rat_btwn (show s j / 5 < s j / 4 by linarith)
    refine ⟨(q1, q2, q3), ?_, a3, b3⟩
    have hre : (QDisc.center (q1, q2, q3) - y j).re = q1 - (y j).re := by simp [QDisc.center]
    have him : (QDisc.center (q1, q2, q3) - y j).im = q2 - (y j).im := by simp [QDisc.center]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [hre, him]
    have h1 : |(q1 : ℝ) - (y j).re| < s j / 32 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 : |(q2 : ℝ) - (y j).im| < s j / 32 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  choose d hdc hdl hdu using hd
  have hup : ∀ j, ‖(d j).center - z‖ < 17 / 16 * s j := fun j => by
    have e : (d j).center - z = (y j - z) + ((d j).center - y j) := by ring
    have := norm_add_le (y j - z) ((d j).center - y j)
    rw [← e, hyz] at this
    linarith [hdc j]
  have hlo : ∀ j, 15 / 16 * s j < ‖(d j).center - z‖ := fun j => by
    have e : (d j).center - z - ((d j).center - y j) = y j - z := by ring
    have := norm_sub_le ((d j).center - z) ((d j).center - y j)
    rw [e, hyz] at this
    linarith [hdc j]
  have hgood : ∀ j, (d j).Good U := fun j => by
    refine ⟨lt_trans (by have := spos j; positivity) (hdl j), fun x hx => hball ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_eq_norm]
    have e : x - z = ((d j).center - z) + (x - (d j).center) := by ring
    have := norm_add_le ((d j).center - z) (x - (d j).center)
    rw [← e] at this
    have h1 := sle j
    have h2 := spos j
    linarith [hup j, hdu j]
  have hinf : ∀ j, 15 / 16 * s j < infDist (d j).center K ∧
      infDist (d j).center K < 17 / 16 * s j := by
    intro j
    constructor
    · have h1 : s j ≤ infDist (y j) K := (le_infDist ⟨0, h0⟩).2 fun q hq => hyK j q hq
      have h2 := infDist_le_infDist_add_dist (s := K) (x := y j) (y := (d j).center)
      rw [dist_comm, dist_eq_norm] at h2
      linarith [hdc j]
    · refine lt_of_le_of_lt (infDist_le_dist_of_mem hzK) ?_
      rw [dist_eq_norm]
      exact hup j
  let l : List QDisc := List.ofFn fun j : Fin m => d j
  have hlen : l.length = m := List.length_ofFn
  have hlne : l ≠ [] := fun h => by
    have := congrArg List.length h
    rw [hlen] at this
    simp [hm] at this
  refine ⟨l, hlne, fun e he => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
    have h1 := hinf j
    have h2 := spos (j : ℕ)
    refine ⟨hgood j, ?_, ?_⟩
    · linarith [hdu j, h1.1]
    · linarith [hdu j, h1.2, sle (j : ℕ)]
  obtain ⟨B, hBA, hB, hBne⟩ := hAn
  rw [← hBA]
  refine le_trans (b := C / m) ?_ hCm
  refine gc_le (A := B) hB hBne (φ := planeT (discTest U l)) (div_nonneg hC0.le hm0.le) fun f => ?_
  have hf : f.1 ∈ zeroSpace (B : Set ℂ) := f.2
  obtain ⟨hf1, hf2, hf3⟩ := hf
  have hfc : ContDiff ℝ 1 f.1 := hf1.of_le (by exact_mod_cast le_top)
  have hfK : ∀ q ∈ K, f.1 q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hf3 h
      rw [hBA] at this
      exact this.2 hq
  set Om : Fin m → Set ℂ := fun j =>
    {x : ℂ | s j / 2 < ‖x - z‖ ∧ ‖x - z‖ < 3 * s j / 2} with hOm
  have hOmm : ∀ j, MeasurableSet (Om j) := fun j => by
    have h1 : Continuous fun x : ℂ => ‖x - z‖ := by fun_prop
    exact ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)).measurableSet
  have hdis : Pairwise (Function.onFun Disjoint Om) := by
    have key : ∀ i j : Fin m, i < j → Disjoint (Om i) (Om j) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hi hj => ?_
      have h1 : s j ≤ s i / 4 := by
        have h2 : (1 / 4 : ℝ) ^ (j : ℕ) ≤ (1 / 4) ^ ((i : ℕ) + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Fin.lt_def.1 hij)
        have h3 := mul_le_mul_of_nonneg_left h2 s0pos.le
        rw [pow_succ] at h3
        simp only [s]
        linarith
      have h4 := spos (i : ℕ)
      linarith [hi.1, hj.2]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  set G2 : ℂ → ℝ := fun x => ‖fderiv ℝ f.1 x‖ ^ 2 with hG2
  have iG : Integrable G2 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hfc.continuous_fderiv one_ne_zero).norm).pow 2
    · exact (hf2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have hsumD : ∑ j : Fin m, ∫ x in Om j, G2 x ≤ ∫ x, G2 x := by
    rw [← integral_iUnion_fintype hOmm hdis fun j => iG.integrableOn]
    exact setIntegral_le_integral iG (Eventually.of_forall fun x => sq_nonneg _)
  have henergy : ∫ x, G2 x = 2 * π * En B f.1 := by
    rw [en_eq_grad f.2, gradEnergy, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  set a : Fin m → ℝ := fun j => ∫ x, f.1 x * discBump U (d j) x with ha
  have haj : ∀ j, a j ^ 2 ≤ 60 * (4 * π ^ 2 * ∫ x in Om j, G2 x) := by
    intro j
    have h1 := sq_disc_le (hgood j) (spos (j : ℕ)) (hup j) (hlo j) (hdl j) (hdu j)
      hfc.continuous
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h2 := spos (j : ℕ)
    refine QuantumZipper.K3.hardy_annulus hfc hf2 z (by positivity) (by linarith) fun t ht => ?_
    have h3 : t ≤ dist w' z := by
      linarith [ht.2, sle (j : ℕ), s0w, hw']
    have h4 := hKc.isPreconnected.intermediate_value hzK hw'K
      (f := fun q => dist q z) (by fun_prop)
    obtain ⟨q, hq, hqt⟩ := h4 ⟨by rw [dist_self]; linarith [ht.1], h3⟩
    exact ⟨q, by rw [← dist_eq_norm]; exact hqt, hfK q hq⟩
  have hint : ∫ x, f.1 x * (planeT (discTest U l)) x = (m : ℝ)⁻¹ * ∑ j, a j := by
    have e : ∀ x, f.1 x * (planeT (discTest U l)) x
        = (m : ℝ)⁻¹ * ∑ j : Fin m, f.1 x * discBump U (d j) x := fun x => by
      change f.1 x * discSum U l x = _
      have : (l.map fun e => discBump U e x).sum = ∑ j : Fin m, discBump U (d j) x := by
        simp only [l, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      rw [discSum, hlen, this, ← Finset.mul_sum]
      ring
    have ij : ∀ j : Fin m, Integrable fun x => f.1 x * discBump U (d j) x := fun j =>
      (hfc.continuous.mul (discBump_contDiff _).continuous).integrable_of_hasCompactSupport
        hf2.mul_right
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => ij j]
  rw [hint]
  have hcs : (∑ j, a j) ^ 2 ≤ (m : ℝ) * ∑ j, a j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := a)
    simpa using this
  have hsum : ∑ j, a j ^ 2 ≤ 60 * (4 * π ^ 2) * (2 * π * En B f.1) := by
    refine (Finset.sum_le_sum fun j _ => haj j).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← henergy, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hsumD (by positivity)
  calc ((m : ℝ)⁻¹ * ∑ j, a j) ^ 2 = (m : ℝ)⁻¹ ^ 2 * (∑ j, a j) ^ 2 := by ring
    _ ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * (60 * (4 * π ^ 2) * (2 * π * En B f.1))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsum hm0.le))
          (sq_nonneg _)
    _ = C / m * En B f.1 := by
        rw [hC]
        field_simp

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {J : Measure Ω} [IsProbabilityMeasure J]
  {h : Ω → Fld U} {M : ℤ → Ω → Fld U} {w : ℤ → Ω → ℝ} {A : Ω → Set ℂ}

/-- The tests can be chosen measurably in the continuum. -/
theorem exists_tests (H : Mixed J G h M w A) (K : Ω → Set ℂ)
    (hKm : ∀ c : ℂ, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂J, f x = infDist c (K x))
    (hK : ∀ᵐ x ∂J, IsCompact (K x) ∧ IsConnected (K x) ∧ (0 : ℂ) ∈ K x ∧ (∃ z ∈ K x, z ≠ 0) ∧
      K x ⊆ points U ∧ (points U \ K x).Nonempty)
    (hA : ∀ᵐ x ∂J, A x = points U \ K x) :
    ∃ (T : ℕ → Test U) (κ : ℕ → Ω → ℕ), (∀ k, Measurable[G] (κ k)) ∧ ∀ᵐ x ∂J,
      (∀ k, tsupport (T (κ k x)) ⊆ points U \ K x) ∧
      (∀ k : ℕ, ∀ y ∈ tsupport (T (κ k x)), infDist y (K x) < 1 / (k + 1)) ∧
      (∀ k, ∫ z, T (κ k x) z = 1) ∧
      Tendsto (fun k => greenCov (A x) (T (κ k x)) (T (κ k x))) atTop (𝓝 0) := by
  classical
  choose f hfm hf using hKm
  let T : ℕ → Test U := fun j => discTest U (Denumerable.ofNat (List QDisc) j)
  let V : ℕ → Ω → ℝ := fun j => (H.var_aesm (T j)).mk _
  have hVm : ∀ j, Measurable[G] (V j) := fun j => (H.var_aesm (T j)).stronglyMeasurable_mk.measurable
  have hV : ∀ j, ∀ᵐ x ∂J, greenCov (A x) (T j) (T j) = V j x := fun j => (H.var_aesm (T j)).ae_eq_mk
  let P : ℕ → Ω → ℕ → Prop := fun k x j =>
    Denumerable.ofNat (List QDisc) j ≠ [] ∧
    (∀ d ∈ Denumerable.ofNat (List QDisc) j, d.Good U ∧ d.radius < f d.center x ∧
      f d.center x + d.radius < 1 / (k + 1)) ∧
    V j x ≤ 1 / (k + 1)
  have hPm : ∀ k j, MeasurableSet[G] {x | P k x j} := by
    intro k j
    have h2 : MeasurableSet[G] {x | ∀ d ∈ Denumerable.ofNat (List QDisc) j, d.Good U ∧
        d.radius < f d.center x ∧ f d.center x + d.radius < 1 / (k + 1)} := by
      have e : {x | ∀ d ∈ Denumerable.ofNat (List QDisc) j, d.Good U ∧
          d.radius < f d.center x ∧ f d.center x + d.radius < 1 / (k + 1)}
          = ⋂ d ∈ {d : QDisc | d ∈ Denumerable.ofNat (List QDisc) j}, {x | d.Good U ∧
            d.radius < f d.center x ∧ f d.center x + d.radius < 1 / (k + 1)} := by
        ext x
        simp
      rw [e]
      refine Set.Finite.measurableSet_biInter (List.finite_toSet _) fun d _ => ?_
      exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const (hfm _)).inter
        (measurableSet_lt ((hfm _).add_const _) measurable_const))
    exact (MeasurableSet.const _).inter (h2.inter (measurableSet_le (hVm j) measurable_const))
  have hex : ∀ k x, ∃ j, P k x j ∨ ∀ i, ¬ P k x i := fun k x => by
    by_cases h : ∃ j, P k x j
    · exact h.imp fun j hj => Or.inl hj
    · exact ⟨0, Or.inr fun i hi => h ⟨i, hi⟩⟩
  let κ : ℕ → Ω → ℕ := fun k x => Nat.find (hex k x)
  have hκ : ∀ k, Measurable[G] (κ k) := by
    intro k
    refine @measurable_find Ω G (fun x j => P k x j ∨ ∀ i, ¬ P k x i) _ (hex k) fun j => ?_
    have e : {x | ∀ i, ¬ P k x i} = ⋂ i, {x | P k x i}ᶜ := by
      ext x
      simp
    refine (hPm k j).union ?_
    exact (congrArg (@MeasurableSet Ω G) e).mpr (MeasurableSet.iInter fun i => (hPm k i).compl)
  refine ⟨T, κ, hκ, ?_⟩
  have hfa : ∀ᵐ x ∂J, ∀ d : QDisc, f d.center x = infDist d.center (K x) :=
    ae_all_iff.2 fun d => hf d.center
  filter_upwards [hK, hA, hfa, ae_all_iff.2 hV, H.anch] with x ⟨k1, k2, k3, k4, k5, k6⟩ hAx hfx
    hVx hAn
  have hP : ∀ k, P k x (κ k x) := by
    intro k
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨l, hl, hd, hv⟩ := exists_discs k1 k2 k3 k4 k5 k6 hε
    obtain ⟨j, e⟩ : ∃ j, Denumerable.ofNat (List QDisc) j = l := ⟨_, Denumerable.ofNat_encode l⟩
    have h1 : P k x j := by
      refine ⟨by rwa [e], fun d hdm => ?_, ?_⟩
      · rw [e] at hdm
        rw [hfx d]
        exact hd d hdm
      · rw [← hVx]
        simp only [T, e, hAx]
        exact hv
    rcases Nat.find_spec (hex k x) with h2 | h2
    · exact h2
    · exact absurd h1 (h2 _)
  have hball : ∀ k, ∀ y ∈ tsupport (T (κ k x)),
      y ∈ points U ∧ y ∉ K x ∧ infDist y (K x) < 1 / (k + 1) := by
    intro k y hy
    have h1 : y ∈ discSet U (Denumerable.ofNat (List QDisc) (κ k x)) := discSum_tsupport _ hy
    obtain ⟨d, ⟨hdl, hdg⟩, hyd⟩ := mem_iUnion₂.1 h1
    obtain ⟨_, h2, h3⟩ := (hP k).2.1 d hdl
    rw [hfx d] at h2 h3
    rw [mem_closedBall] at hyd
    refine ⟨hdg.2 (mem_closedBall.2 hyd), fun hyK => ?_, ?_⟩
    · have := infDist_le_dist_of_mem (x := d.center) hyK
      rw [dist_comm] at this
      linarith
    · have := infDist_le_infDist_add_dist (s := K x) (x := y) (y := d.center)
      linarith
  refine ⟨fun k y hy => ⟨(hball k y hy).1, (hball k y hy).2.1⟩,
    fun k y hy => (hball k y hy).2.2, fun k => ?_, ?_⟩
  · exact integral_discSum (hP k).1 fun d hd => ((hP k).2.1 d hd).1
  · refine squeeze_zero (fun k => hAn.nonneg _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hVx]
    exact (hP k).2.2

end IGBlueprint.PrintedIV
