import IGBlueprint.Lib.N4_5F

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

/-! # The domain of a terminal excursion

A terminal excursion of a simple chord: from the real point `a` at time `u` to `pole` at time `1`,
with the unbounded real gap `{a + e t : t > 0}` off the trace (`e = ±1`, the side's sign). Through
`T = Tsph`, `z ↦ 1/(z + i)`, the excursion and the gap become two arcs `γT`, `σT` from `T a` to `0`
inside the closed disk `|w + i/2| ≤ 1/2`.

* `isJordanT`: `arc γT ∪ arc σT` is a Jordan curve;
* `inside_disk`: its inside lies in the open disk `T '' ℍ`;
* `comp_eq`: a component of `ℍ` minus the trace that reaches the gap is `S`, the image of the
  inside under `w ↦ 1/w - i`.
-/

namespace IGBlueprint.Lib.N4_5G

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B IGBlueprint.Lib.N4_5F
open IGBlueprint.Lib.N4_5D (Tsph Tsph_pt Tsph_pole add_I_ne continuousAt_Tsph Tsph_inj)
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "QH" => QuantumZipper.H

/-- A terminal excursion of `c` on side `s`. -/
structure Term (c : Curve) (u a : ℝ) (s : Side) : Prop where
  simple : c.Simple
  one : c.run 1 = pole
  zero : c.run 0 = pt 0
  inside : c.trace ⊆ closure half
  u0 : 0 ≤ u
  u1 : u < 1
  ru : c.run u = realPt a
  sa : 0 ≤ s.sign * a
  gap : ∀ t : ℝ, 0 < t → realPt (a + s.sign * t) ∉ c.trace

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

/-! ### The disk `T '' ℍ` -/

theorem norm_T {z : ℂ} (hz : z + Complex.I ≠ 0) :
    ‖(z + Complex.I)⁻¹ + Complex.I / 2‖ * (2 * ‖z + Complex.I‖) = ‖z - Complex.I‖ := by
  have he : (z + Complex.I)⁻¹ + Complex.I / 2 = (z - Complex.I) * Complex.I / (2 * (z + Complex.I)) := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one]
  have : ‖(2 : ℂ)‖ * ‖z + Complex.I‖ ≠ 0 := by simp [hz]
  field_simp
  simp

theorem sq_norm_sub_I (z : ℂ) : ‖z - Complex.I‖ ^ 2 = ‖z + Complex.I‖ ^ 2 - 4 * z.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

/-- The disk `|w + i/2| < 1/2`. -/
def Dk : Set ℂ := ball (-(Complex.I / 2)) (1 / 2)

theorem mem_Dk {w : ℂ} : w ∈ Dk ↔ ‖w + Complex.I / 2‖ < 1 / 2 := by
  rw [Dk, mem_ball, dist_eq_norm, sub_neg_eq_add]

theorem T_le {z : ℂ} (hz : 0 ≤ z.im) : ‖(z + Complex.I)⁻¹ + Complex.I / 2‖ ≤ 1 / 2 := by
  have h := norm_T (add_I_ne hz)
  have hp : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz)
  have hle : ‖z - Complex.I‖ ≤ ‖z + Complex.I‖ := by
    have := sq_norm_sub_I z
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  nlinarith

theorem T_lt {z : ℂ} (hz : 0 < z.im) : ‖(z + Complex.I)⁻¹ + Complex.I / 2‖ < 1 / 2 := by
  have h := norm_T (add_I_ne hz.le)
  have hp : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz.le)
  have hle : ‖z - Complex.I‖ < ‖z + Complex.I‖ := by
    have := sq_norm_sub_I z
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  nlinarith

theorem T_eq (x : ℝ) : ‖((x : ℂ) + Complex.I)⁻¹ + Complex.I / 2‖ = 1 / 2 := by
  have hz : (x : ℂ) + Complex.I ≠ 0 := add_I_ne (by simp)
  have h := norm_T hz
  have hp : 0 < ‖(x : ℂ) + Complex.I‖ := norm_pos_iff.2 hz
  have hle : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
    have := sq_norm_sub_I (x : ℂ)
    simp only [Complex.ofReal_im, mul_zero, sub_zero] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rw [hle] at h
  have : ‖((x : ℂ) + Complex.I)⁻¹ + Complex.I / 2‖ * 2 = 1 := by
    have := mul_right_cancel₀ hp.ne' (by linarith : ‖((x : ℂ) + Complex.I)⁻¹ + Complex.I / 2‖ * 2 *
      ‖(x : ℂ) + Complex.I‖ = 1 * ‖(x : ℂ) + Complex.I‖)
    exact this
  linarith

theorem Tsph_le {p : Sph} (hp : p ∈ closure half) : ‖Tsph p + Complex.I / 2‖ ≤ 1 / 2 := by
  induction p using OnePoint.rec with
  | infty =>
    change ‖Tsph pole + Complex.I / 2‖ ≤ 1 / 2
    rw [Tsph_pole]; simp
  | coe z => exact T_le (N1_1.mem_closure_half hp)

theorem Tsph_mem_Dk {z : ℂ} (hz : 0 < z.im) : Tsph (pt z) ∈ Dk := mem_Dk.2 (T_lt hz)

/-- Points of the disk come from `ℍ`. -/
theorem of_Dk {w : ℂ} (hw : w ∈ Dk) : 0 < (w⁻¹ - Complex.I).im ∧ w ≠ 0 ∧
    Tsph (pt (w⁻¹ - Complex.I)) = w := by
  rw [mem_Dk] at hw
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hT : Tsph (pt (w⁻¹ - Complex.I)) = w := by rw [Tsph_pt, sub_add_cancel, inv_inv]
  refine ⟨?_, hw0, hT⟩
  by_contra hle
  push Not at hle
  set z := w⁻¹ - Complex.I
  have hz : z + Complex.I ≠ 0 := by simp [z, hw0]
  have h := norm_T hz
  have hzw : (z + Complex.I)⁻¹ = w := by simp [z]
  rw [hzw] at h
  have hp : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 hz
  have hle' : ‖z + Complex.I‖ ≤ ‖z - Complex.I‖ := by
    have := sq_norm_sub_I z
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  nlinarith

/-! ### The exterior `|w + i/2| > 1/2` -/

def Ex : Set ℂ := {w | 1 / 2 < ‖w + Complex.I / 2‖}

theorem isPreconnected_Ex : IsPreconnected Ex := by
  have he : Ex = (fun x : ℝ × ℝ => -(Complex.I / 2) + (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) ''
      (Ioi (1 / 2) ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      refine ⟨(‖w + Complex.I / 2‖, Complex.arg (w + Complex.I / 2)), ⟨hw, mem_univ _⟩, ?_⟩
      simp only
      rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      show 1 / 2 < ‖-(Complex.I / 2) + (r : ℂ) * Complex.exp (θ * Complex.I) + Complex.I / 2‖
      rw [neg_add_cancel_comm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (lt_trans (by norm_num) hr)]
      exact hr
  rw [he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

theorem not_isBounded_Ex : ¬ IsBounded Ex := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hm : ((|R| + 2 : ℝ) : ℂ) ∈ Ex := by
    show 1 / 2 < ‖((|R| + 2 : ℝ) : ℂ) + Complex.I / 2‖
    have h1 := norm_sub_norm_le ((|R| + 2 : ℝ) : ℂ) (-(Complex.I / 2))
    rw [sub_neg_eq_add, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    push_cast at h1 ⊢
    norm_num at h1
    linarith [abs_nonneg R]
  have := mem_closedBall_zero_iff.1 (hR hm)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  linarith [le_abs_self R]

theorem circle_mem_closure {w : ℂ} (hw : ‖w + Complex.I / 2‖ = 1 / 2) : w ∈ closure Ex := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  refine ⟨w + (δ : ℂ) * (w + Complex.I / 2), ?_, ?_⟩
  · show 1 / 2 < ‖w + (δ : ℂ) * (w + Complex.I / 2) + Complex.I / 2‖
    have : w + (δ : ℂ) * (w + Complex.I / 2) + Complex.I / 2 = ((1 + δ : ℝ) : ℂ) * (w + Complex.I / 2) := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hw]
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ0, hw]
    have : δ ≤ ε := min_le_left _ _
    linarith

/-- For a Jordan curve in the closed disk, the exterior and the circle off the curve are outside,
and the inside lies in the open disk. -/
theorem out_of_disk {K : Set ℂ} (hK : IsJordanCurve K) (hsub : ∀ w ∈ K, ‖w + Complex.I / 2‖ ≤ 1 / 2)
    {w : ℂ} (hw : 1 / 2 ≤ ‖w + Complex.I / 2‖) (hwK : w ∉ K) : w ∈ jordanOut K := by
  have hEx : Ex ⊆ jordanOut K := by
    refine subset_jordanOut_of_not_isBounded isPreconnected_Ex ?_ not_isBounded_Ex
    intro z hz hzK
    have := hsub z hzK
    exact absurd hz (not_lt.2 this)
  rcases hw.lt_or_eq with hlt | heq
  · exact hEx hlt
  · have := closure_mono hEx (circle_mem_closure heq.symm)
    rw [closure_jordanOut hK] at this
    exact this.resolve_right hwK

theorem inside_disk {K : Set ℂ} (hK : IsJordanCurve K) (hsub : ∀ w ∈ K, ‖w + Complex.I / 2‖ ≤ 1 / 2) :
    jordanIn K ⊆ Dk := by
  intro w hw
  rw [mem_Dk]
  by_contra hle
  push Not at hle
  exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw
    (out_of_disk hK hsub hle hw.1)

/-! ### The two arcs -/

variable {c : Curve} {u a : ℝ} {s : Side}

/-- The excursion through `T`. -/
def γT (c : Curve) (u : ℝ) (r : ℝ) : ℂ := Tsph (c.run (u + (1 - u) * r))

def den (a e r : ℝ) : ℂ := ((1 - r : ℝ) : ℂ) * ((a : ℂ) + Complex.I) + ((e * r : ℝ) : ℂ)

/-- The gap `{a + e t : t ≥ 0} ∪ {pole}` through `T`. -/
def σT (a e r : ℝ) : ℂ := ((1 - r : ℝ) : ℂ) / den a e r

/-- The point of the gap at parameter `r`. -/
def gapPt (a e r : ℝ) : Sph := if r < 1 then realPt (a + e * (r / (1 - r))) else pole

def JT (c : Curve) (u a e : ℝ) : Set ℂ := arc (γT c u) ∪ arc (σT a e)

theorem den_ne {a e : ℝ} (he : e ≠ 0) (r : ℝ) : den a e r ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [den] at him
  have hr : r = 1 := by linarith
  subst hr
  have hre := congrArg Complex.re h
  simp [den] at hre
  exact he hre

theorem σT_gap {a e r : ℝ} (he : e ≠ 0) (hr : r ≤ 1) : σT a e r = Tsph (gapPt a e r) := by
  unfold gapPt
  split_ifs with h1
  · have h0 : (1 - r : ℝ) ≠ 0 := by linarith
    have h0' : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    have h0c : (1 : ℂ) - r ≠ 0 := by exact_mod_cast h0
    have hX : den a e r = ((1 - r : ℝ) : ℂ) * (((a + e * (r / (1 - r)) : ℝ) : ℂ) + Complex.I) := by
      unfold den; push_cast
      field_simp
      ring
    rw [σT, hX, div_mul_cancel_left₀ h0']
    rfl
  · have : r = 1 := le_antisymm hr (not_lt.1 h1)
    subst this
    simp [σT, Tsph_pole]

theorem σT_zero (a e : ℝ) : σT a e 0 = Tsph (realPt a) := by
  simp [σT, den, Tsph_pt, realPt]

theorem σT_one (a e : ℝ) : σT a e 1 = 0 := by simp [σT]

theorem gapPt_mem {a e r : ℝ} : gapPt a e r ∈ closure half \ half := by
  unfold gapPt
  split_ifs
  · exact realPt_mem_frontier _
  · exact ⟨N17_2Chart.pole_mem, fun h => by
      obtain ⟨z, -, hz⟩ := h
      exact OnePoint.coe_ne_infty z hz⟩

theorem isArc_σT {a e : ℝ} (he : e ≠ 0) : IsArcFrom (σT a e) (Tsph (realPt a)) 0 := by
  refine ⟨?_, fun r _ r' _ hrr => ?_, σT_zero a e, σT_one a e⟩
  · refine Continuous.continuousOn ?_
    unfold σT
    exact Continuous.div (by fun_prop) (by unfold den; fun_prop) (den_ne he)
  · unfold σT at hrr
    rw [div_eq_div_iff (den_ne he r) (den_ne he r')] at hrr
    unfold den at hrr
    have h2 : ((e * (r' - r) : ℝ) : ℂ) = 0 := by
      push_cast at hrr ⊢
      linear_combination hrr
    have h3 : e * (r' - r) = 0 := by exact_mod_cast h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h he
    · linarith

theorem aff_mem (h : Term c u a s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u + (1 - u) * r ∈ Icc u 1 := by
  have := h.u1
  constructor <;> nlinarith [hr.1, hr.2]

theorem aff_mem' (h : Term c u a s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u + (1 - u) * r ∈ Icc (0 : ℝ) 1 :=
  ⟨h.u0.trans (aff_mem h hr).1, (aff_mem h hr).2⟩

theorem run_mem (h : Term c u a s) (t : ℝ) : c.run t ∈ closure half :=
  h.inside (N9_8.run_mem_trace c t)

theorem isArc_γT (h : Term c u a s) : IsArcFrom (γT c u) (Tsph (realPt a)) 0 := by
  refine ⟨fun r _ => ?_, fun r hr r' hr' he => ?_, ?_, ?_⟩
  · have hc : Continuous fun r : ℝ => c.run (u + (1 - u) * r) :=
      (N17_2Window.continuous_run c).comp (by fun_prop)
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := Tsph)
      (continuousAt_Tsph (run_mem h _)) hc.continuousAt)
  · have h1 := Tsph_inj (run_mem h _) (run_mem h _) he
    have h2 := h.simple (aff_mem' h hr) (aff_mem' h hr') h1
    have hvu : 1 - u ≠ 0 := by linarith [h.u1]
    exact mul_left_cancel₀ hvu (add_left_cancel h2)
  · show Tsph (c.run (u + (1 - u) * 0)) = _
    rw [mul_zero, add_zero, h.ru]
  · show Tsph (c.run (u + (1 - u) * 1)) = _
    rw [mul_one, add_sub_cancel, h.one, Tsph_pole]

/-- A point of the trace at a time in `[0, 1]` equal to a gap point is the start of the gap. -/
theorem run_eq_gap (h : Term c u a s) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (he : c.run t = gapPt a s.sign r) : (t = u ∧ r = 0) ∨ (t = 1 ∧ r = 1) := by
  unfold gapPt at he
  split_ifs at he with h1
  · rcases hr.1.eq_or_lt with h0 | h0
    · subst h0
      left
      refine ⟨h.simple ht ⟨h.u0, h.u1.le⟩ ?_, rfl⟩
      rw [he, h.ru]; simp
    · exfalso
      refine h.gap (r / (1 - r)) (div_pos h0 (by linarith)) ?_
      rw [← he]; exact N9_8.run_mem_trace c t
  · right
    refine ⟨h.simple ht ⟨zero_le_one, le_rfl⟩ (he.trans h.one.symm), le_antisymm hr.2 (not_lt.1 h1)⟩

theorem inter_subT (h : Term c u a s) :
    arc (γT c u) ∩ arc (σT a s.sign) ⊆ {Tsph (realPt a), 0} := by
  rintro w ⟨hw, ⟨r, hr, rfl⟩⟩
  rcases (isArc_γT h).mem_arc hw with ⟨r', hr', he⟩ | he | he
  · exfalso
    rw [σT_gap (sign_ne s) hr.2] at he
    have := Tsph_inj (run_mem h _) gapPt_mem.1 he
    rcases run_eq_gap h (aff_mem' h (Ioo_subset_Icc_self hr')) hr this with ⟨h1, -⟩ | ⟨h1, -⟩
    · have : (1 - u) * r' = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · linarith [h.u1]
      · exact hr'.1.ne' h2
    · have : (1 - u) * r' = (1 - u) * 1 := by linarith
      have := mul_left_cancel₀ (by linarith [h.u1] : (1 - u) ≠ 0) this
      exact hr'.2.ne this
  · exact Or.inl he
  · exact Or.inr he

theorem isJordanT (h : Term c u a s) : IsJordanCurve (JT c u a s.sign) :=
  isJordanCurve_arc_union (isArc_γT h) (isArc_σT (sign_ne s)) (inter_subT h)

theorem JT_le (h : Term c u a s) : ∀ w ∈ JT c u a s.sign, ‖w + Complex.I / 2‖ ≤ 1 / 2 := by
  rintro w (⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact Tsph_le (run_mem h _)
  · rw [σT_gap (sign_ne s) hr.2]; exact Tsph_le gapPt_mem.1

theorem σT_eq (h : Term c u a s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖σT a s.sign r + Complex.I / 2‖ = 1 / 2 := by
  rw [σT_gap (sign_ne s) hr.2]
  unfold gapPt
  split_ifs
  · exact T_eq _
  · rw [Tsph_pole]; simp

/-- Points of `ℍ` off the trace are off the curve. -/
theorem notMem_JT (h : Term c u a s) {z : ℂ} (hz : z ∈ H \ c.finiteTrace) :
    Tsph (pt z) ∉ JT c u a s.sign := by
  have hzH : 0 < z.im := hz.1
  rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
  · have := Tsph_inj (run_mem h _) (subset_closure (pt_mem_half hzH)) he
    exact hz.2 (show pt z ∈ c.trace from this ▸ N9_8.run_mem_trace c _)
  · have := σT_eq h hr
    rw [he] at this
    exact (T_lt hzH).ne this

/-- The part before the excursion is outside. -/
theorem pre_out (h : Term c u a s) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) u) :
    Tsph (c.run t) ∈ jordanOut (JT c u a s.sign) := by
  have hJ := isJordanT h
  have hu0 : 0 < u := lt_of_le_of_lt ht.1 ht.2
  have hmem : ∀ t' ∈ Ico (0 : ℝ) u, t' ∈ Icc (0 : ℝ) 1 := fun t' ht' =>
    ⟨ht'.1, (ht'.2.trans h.u1).le⟩
  have hsub : (fun t' => Tsph (c.run t')) '' Ico 0 u ⊆ (JT c u a s.sign)ᶜ := by
    rintro _ ⟨t', ht', rfl⟩ (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · have h1 := Tsph_inj (run_mem h _) (run_mem h _) he
      have h2 := h.simple (aff_mem' h hr) (hmem t' ht') h1
      have := (aff_mem h hr).1
      linarith [ht'.2]
    · rw [σT_gap (sign_ne s) hr.2] at he
      have := Tsph_inj gapPt_mem.1 (run_mem h _) he
      rcases run_eq_gap h (hmem t' ht') hr this.symm with ⟨h1, -⟩ | ⟨h1, -⟩
      · linarith [ht'.2]
      · linarith [ht'.2, h.u1]
  have hpre : IsPreconnected ((fun t' => Tsph (c.run t')) '' Ico 0 u) :=
    isPreconnected_Ico.image _ fun t' _ => ((continuousAt_Tsph (run_mem h _)).comp
      (N17_2Window.continuous_run c).continuousAt).continuousWithinAt
  have h0 : Tsph (c.run 0) ∈ jordanOut (JT c u a s.sign) := by
    refine out_of_disk hJ (JT_le h) ?_ (hsub ⟨0, ⟨le_rfl, hu0⟩, rfl⟩)
    rw [h.zero]
    have := T_eq 0
    simp only [Complex.ofReal_zero] at this
    rw [Tsph_pt]; rw [this]
  rcases subset_jordanIn_or_subset_jordanOut hJ hpre hsub with hi | ho
  · exact absurd (hi ⟨0, ⟨le_rfl, hu0⟩, rfl⟩) (Set.disjoint_right.1
      (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) h0)
  · exact ho ⟨t, ht, rfl⟩

/-! ### The component -/

/-- The domain: the inside, moved back by `w ↦ 1/w - i`. -/
def S (c : Curve) (u a e : ℝ) : Set ℂ := (fun w => w⁻¹ - Complex.I) '' jordanIn (JT c u a e)

theorem S_sub (h : Term c u a s) : S c u a s.sign ⊆ H \ c.finiteTrace := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨him, -, hT⟩ := of_Dk (inside_disk (isJordanT h) (JT_le h) hw)
  refine ⟨him, fun hk => ?_⟩
  obtain ⟨t, ht, hte⟩ := hk
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  have hwT : Tsph (c.run t) = w := by rw [hte, hT]
  by_cases htu : t < u
  · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw
      (hwT ▸ pre_out h ⟨ht'.1, htu⟩)
  · have hr : (t - u) / (1 - u) ∈ Icc (0 : ℝ) 1 := by
      have hp : 0 < 1 - u := by linarith [h.u1]
      constructor
      · exact div_nonneg (by linarith [not_lt.1 htu]) hp.le
      · rw [div_le_one hp]; linarith [ht'.2]
    refine hw.1 (Or.inl ⟨_, hr, ?_⟩)
    rw [← hwT]
    unfold γT
    congr 2
    have : (1 - u) ≠ 0 := by linarith [h.u1]
    field_simp; ring

theorem S_pre (h : Term c u a s) : IsPreconnected (S c u a s.sign) := by
  refine (InteractingSLE.WangWu.isPreconnected_jordanIn (isJordanT h)).image _ ?_
  intro w hw
  have hw0 := (of_Dk (inside_disk (isJordanT h) (JT_le h) hw)).2.1
  exact ((continuousAt_inv₀ hw0).sub continuousAt_const).continuousWithinAt

/-- Points of `ℍ` just above an open gap point lie inside. -/
theorem near_gapT (h : Term c u a s) {x : ℝ} (hx : 0 < s.sign * (x - a)) :
    ∃ δ > 0, ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → Tsph (pt w) ∈ jordanIn (JT c u a s.sign) := by
  have hJ := isJordanT h
  set e := s.sign
  set τ := e * (x - a)
  set r0 := τ / (1 + τ)
  have hr0 : r0 ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hX : σT a e r0 = Tsph (realPt x) := by
    rw [σT_gap (sign_ne s) hr0.2.le]
    unfold gapPt
    rw [if_pos hr0.2]
    congr 2
    have h1 : 1 - r0 = 1 / (1 + τ) := by
      simp only [r0]; field_simp; ring
    have h2 : r0 / (1 - r0) = τ := by
      rw [h1]; simp only [r0]; field_simp
    rw [h2]
    simp only [τ]
    rw [← mul_assoc, sign_sq]; ring
  have hXi : Tsph (realPt x) ∈ arcInt (σT a e) := ⟨r0, hr0, hX⟩
  have hXγ : Tsph (realPt x) ∉ arc (γT c u) :=
    notMem_α (isArc_σT (sign_ne s)) (inter_subT h) hXi
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 (isArc_γT h).isCompact.isClosed.isOpen_compl _ hXγ
  set B : Set ℂ := ball (Tsph (realPt x)) ρ ∩ Dk
  have hBJ : B ⊆ (JT c u a e)ᶜ := by
    rintro w ⟨hw, hwD⟩ (hγ | ⟨r, hr, rfl⟩)
    · exact hball hw hγ
    · exact (mem_Dk.1 hwD).ne (σT_eq h hr)
  have hBpre : IsPreconnected B := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hin : B ⊆ jordanIn (JT c u a e) := by
    rcases subset_jordanIn_or_subset_jordanOut hJ hBpre hBJ with hi | ho
    · exact hi
    exfalso
    have hfr : frontier (jordanIn (JT c u a e)) = JT c u a e :=
      (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.2.1
    have hxJ : Tsph (realPt x) ∈ JT c u a e := Or.inr (arcInt_subset_arc hXi)
    rw [← hfr] at hxJ
    obtain ⟨w, hwi, hwd⟩ := Metric.mem_closure_iff.1 hxJ.1 ρ hρ
    have hwb : w ∈ ball (Tsph (realPt x)) ρ := by rw [mem_ball, dist_comm]; exact hwd
    exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hwi
      (ho ⟨hwb, inside_disk hJ (JT_le h) hwi⟩)
  have hcont : ContinuousAt (fun w : ℂ => (w + Complex.I)⁻¹) (x : ℂ) :=
    (continuous_id.add continuous_const).continuousAt.inv₀ (add_I_ne (by simp))
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hcont ρ hρ
  refine ⟨δ, hδ, fun w hw hwi => hin ⟨?_, Tsph_mem_Dk hwi⟩⟩
  exact hδb hw

/-- **The component reaching the gap** is `S`. -/
theorem comp_eq (h : Term c u a s) {x : ℝ} (hx : 0 < s.sign * (x - a)) {A : Set ℂ}
    (hA : IsComp (H \ c.finiteTrace) A) (hw : ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧ w ∈ A) :
    A = S c u a s.sign := by
  obtain ⟨z, hz, rfl⟩ := hA
  obtain ⟨δ, hδ, hin⟩ := near_gapT h hx
  obtain ⟨w₀, hw₀b, hw₀i, hw₀A⟩ := hw δ hδ
  have hw₀ := hin w₀ hw₀b hw₀i
  have hw₀S : w₀ ∈ S c u a s.sign := ⟨_, hw₀, by rw [Tsph_pt]; simp⟩
  rw [connectedComponentIn_eq hw₀A]
  refine Subset.antisymm ?_ ((S_pre h).subset_connectedComponentIn hw₀S (S_sub h))
  have hsub := connectedComponentIn_subset (H \ c.finiteTrace) w₀
  have hpre : IsPreconnected ((fun w : ℂ => Tsph (pt w)) '' connectedComponentIn (H \ c.finiteTrace) w₀) := by
    refine isPreconnected_connectedComponentIn.image _ fun w hw' => ?_
    have hwi : 0 < w.im := (hsub hw').1
    exact ((continuous_id.add continuous_const).continuousAt.inv₀
      (add_I_ne hwi.le)).continuousWithinAt
  have hJc : (fun w : ℂ => Tsph (pt w)) '' connectedComponentIn (H \ c.finiteTrace) w₀ ⊆
      (JT c u a s.sign)ᶜ := by
    rintro _ ⟨w, hw', rfl⟩
    exact notMem_JT h (hsub hw')
  rcases subset_jordanIn_or_subset_jordanOut (isJordanT h) hpre hJc with hi | ho
  · intro w hw'
    refine ⟨Tsph (pt w), hi ⟨w, hw', rfl⟩, ?_⟩
    rw [Tsph_pt]; simp
  · exact absurd (ho ⟨w₀, mem_connectedComponentIn (S_sub h hw₀S), rfl⟩)
      (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw₀)

end IGBlueprint.Lib.N4_5G
