import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N37_3Far

/-!
# Node 7.2: the flow on a shore that the path avoids

`Shore a s`: a simple generated stage with infinite lifetime whose path does not meet the shore `s`.
Every point of the shore is alive for all times, the incident pocket `p` of the shore runs from
`pt 0` to `pole` and its base is the whole shore, the renormalized flow `λ_t f_t + μ_t` converges to
the inverse chart of `p` on the shore, and its derivative converges to the derivative of the
inverse chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZH IGBlueprint.Lib.N4_5ZI
open IGBlueprint.Lib.N4_5ZJ IGBlueprint.Lib.N4_5ZK IGBlueprint.Lib.N4_5W
open QuantumZipper (IsForwardSol fwdMap fwdHull logDerivFwd)

local notation "QH" => QuantumZipper.H

/-- The driver on the real line. -/
abbrev drR (a : Stage) : ℝ → ℝ := fun r => a.W r.toNNReal

/-- A regular stage with infinite lifetime whose path avoids the shore `s`. -/
structure Shore (a : Stage) (s : Side) : Prop where
  cont : Continuous a.W
  gen : a.generated
  simple : N2_8.SimpleStage a
  zero : a.W 0 = 0
  top : a.life = ⊤
  avoid : Disjoint a.path.trace s.physicalRay

variable {a : Stage} {s : Side}

theorem Shore.cW (h : Shore a s) : Continuous (drR a) := h.cont.comp continuous_real_toNNReal

theorem Shore.lt (h : Shore a s) (t : ℝ≥0) : (t : ℝ≥0∞) < a.life := by
  rw [h.top]; exact ENNReal.coe_lt_top

theorem Shore.not_mem (h : Shore a s) {r : ℝ} (hr : r ∈ s.ray) (t : ℝ≥0) : a.η t ≠ r := by
  intro he
  have h1 : pt (a.η t) ∈ a.path.trace := N4_5Q.mem_finiteTrace h.gen t
  rw [he] at h1
  exact Set.disjoint_left.1 h.avoid h1 ⟨r, hr, rfl⟩

/-- **Every point of the shore stays alive.** -/
theorem Shore.alive (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) (t : ℝ≥0) :
    ∃ u, IsForwardSol (drR a) (x : ℂ) t u := by
  by_contra hn
  obtain ⟨s', -, r, hr, he⟩ := visit h.gen h.cW h.zero s hx (h.lt t) hn
  exact h.not_mem (lt_of_lt_of_le hx hr) s' he

theorem Shore.good (h : Shore a s) : N4_5I.Good a.path := N4_5I.path_good h.gen h.simple h.top

theorem Shore.sign_mem (s : Side) : s.sign ∈ s.ray := by
  show 0 < s.sign * s.sign
  rw [N4_5ZE.sign_sq]; exact one_pos

/-- The pocket of the shore. -/
def pk (c : Curve) (s : Side) : Pocket := incident c s.sign

theorem Shore.not_trace (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) : realPt x ∉ a.path.trace :=
  fun h1 => Set.disjoint_left.1 h.avoid h1 ⟨x, hx, rfl⟩

theorem Shore.spec (h : Shore a s) : N9_8.ispec a.path s.sign (pk a.path s) :=
  N9_8.incident_spec (N6_6Pocket.exists_ispec h.good.1 h.good.2.1 h.good.2.2.1 h.good.2.2.2.1
    (h.not_trace (Shore.sign_mem s)))

theorem Shore.of (h : Shore a s) : (pk a.path s).ofChord a.path := h.spec.1

theorem Shore.side (h : Shore a s) : (pk a.path s).side = s :=
  N6_6.side_eq_of_sign (N6_6.ispec_sign h.spec) (Shore.sign_mem s)

theorem Shore.mem (h : Shore a s) {y : ℝ} (hy : y ∈ s.ray) : y ∈ (pk a.path s).side.ray := by
  rw [h.side]; exact hy

theorem Shore.gd (h : Shore a s) : N4_5ZF.Good a (pk a.path s) := .inl (.inl h.top)

theorem Shore.mono (h : Shore a s) : StrictMonoOn (hR (pk a.path s)) s.ray := by
  have := hR_strictMonoOn h.of h.gen h.simple h.gd h.cW h.zero
  rwa [h.side] at this

/-- **The base of the pocket is the whole shore.** -/
theorem Shore.surj (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) :
    ∃ y ∈ s.ray, hR (pk a.path s) y = x := by
  have hsd := h.side
  have hp := h.of
  rcases cls_cases hp x 0 0 with ⟨y, hy, hyx, -⟩ | ⟨-, hst⟩ | ⟨-, hfar⟩
  · rw [hsd] at hy; exact ⟨y, hy, hyx⟩
  · exfalso
    rw [hsd] at hst
    have h0 : (0 : ℝ) ∉ (pk a.path s).side.ray := by simp [Side.ray]
    obtain ⟨t₀, -, te, -, he, hlim⟩ := entry_data hp h.gen h.gd h.simple h0
    refine h.not_mem (r := hR (pk a.path s) 0) ?_ te he
    have h1 : s.sign * x ≤ s.sign * hR (pk a.path s) 0 := by
      have := ray_neBot s
      refine ge_of_tendsto ((hlim.mono_left nhdsWithin_le_nhds).const_mul s.sign)
        (eventually_mem_nhdsWithin.mono fun y hy => (hst y hy).le)
    exact lt_of_lt_of_le hx h1
  · exfalso
    have hne := exit_ne_pole hp hfar
    obtain ⟨him, h0, hlim⟩ := exit_real hp hne
    rw [hsd] at h0 hlim hfar
    have hmem : ∀ y : ℝ, 0 < y → s.sign * y ∈ s.ray := fun y hy => mul_mem_ray s hy
    have hbase : ∀ y ∈ s.ray, hR (pk a.path s) y ∈ s.ray := fun y hy => by
      have := (base_pt hp (hsd.symm ▸ hy)).2
      rwa [hsd] at this
    have h1 : 0 < s.sign * (value (pk a.path s).exit).re := by
      refine lt_of_lt_of_le (hbase _ (hmem 1 one_pos)) ?_
      refine ge_of_tendsto (hlim.const_mul s.sign) ?_
      filter_upwards [eventually_gt_atTop 1] with y hy
      have := h.mono
      rcases s with _ | _
      · have := this (hmem y (by linarith)) (hmem 1 one_pos) (by simp [Side.sign]; linarith)
        simp only [Side.sign] at this ⊢
        linarith
      · have := this (hmem 1 one_pos) (hmem y (by linarith)) (by simp [Side.sign]; linarith)
        simp only [Side.sign] at this ⊢
        linarith
    refine h.not_trace h1 ?_
    have he : realPt (value (pk a.path s).exit).re = (pk a.path s).exit := by
      have : pt (value (pk a.path s).exit) = (pk a.path s).exit := by
        cases hq : (pk a.path s).exit using OnePoint.rec with
        | infty => exact absurd hq hne
        | coe z => rfl
      conv_rhs => rw [← this]
      show pt _ = pt _
      congr 1
      exact Complex.ext (by simp) (by simp [him])
    rw [he]
    exact exit_mem hp

theorem Shore.exit (h : Shore a s) : (pk a.path s).exit = pole := by
  by_contra hne
  obtain ⟨-, -, hlim⟩ := exit_real h.of hne
  rw [h.side] at hlim
  set e := (value (pk a.path s).exit).re
  have hx : s.sign * (|e| + 1) ∈ s.ray := mul_mem_ray s (by positivity)
  obtain ⟨y, hy, hyx⟩ := h.surj hx
  have h1 : s.sign * (s.sign * (|e| + 1)) ≤ s.sign * e := by
    refine ge_of_tendsto (hlim.const_mul s.sign) ?_
    filter_upwards [eventually_gt_atTop |y|, eventually_gt_atTop 0] with z hz hz0
    rw [← hyx]
    have := h.mono
    rcases s with _ | _
    · have := (this (mul_mem_ray _ hz0) hy (by simp [Side.sign]; linarith [neg_abs_le y])).le
      simp only [Side.sign] at this ⊢
      linarith
    · have := (this hy (mul_mem_ray _ hz0) (by simp [Side.sign]; linarith [le_abs_self y])).le
      simp only [Side.sign] at this ⊢
      linarith
  rw [← mul_assoc, N4_5ZE.sign_sq, one_mul] at h1
  linarith [le_abs_sign s e]

theorem Shore.le_lc (h : Shore a s) : (atTop : Filter ℝ≥0) ≤ lc a (pk a.path s) := by
  have h1 : closeTime a (pk a.path s) = ⊤ := by
    unfold closeTime; rw [ite_eq_left h.exit]
  rw [lc, h1]
  refine tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_coe_nhds_top.2 tendsto_id,
    Eventually.of_forall fun t => ENNReal.coe_lt_top⟩)

/-! ### The flow on the shore and its derivative -/

/-- The centred flow of a real point. -/
def Fl (a : Stage) (t x : ℝ) : ℝ := (fwdMap (drR a) t (x : ℂ)).re

theorem Shore.fwd (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) (t : ℝ≥0) :
    fwdMap (drR a) t (x : ℂ) = (Fl a t x : ℂ) := by
  obtain ⟨u, hu⟩ := h.alive hx t
  have h1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu (right_mem_Icc.2 t.coe_nonneg)
  have h2 := QuantumZipper.im_isForwardSol_real h.cW t.coe_nonneg hu t
    (right_mem_Icc.2 t.coe_nonneg)
  exact Complex.ext (by simp [Fl]) (by simp [h1, h2])

theorem fl_of_sol {x : ℝ} {t : ℝ≥0} {u : ℝ → ℂ} (hu : IsForwardSol (drR a) (x : ℂ) t u) :
    (u t).re = Fl a t x := by
  rw [Fl, QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu (right_mem_Icc.2 t.coe_nonneg)]

theorem Shore.fl_pos (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) (t : ℝ≥0) :
    0 < s.sign * Fl a t x := by
  obtain ⟨u, hu⟩ := h.alive hx t
  exact sign_fwd h.cW h.zero s hu hx

/-- The derivative of the flow at a real point. -/
def dFl (a : Stage) (t x : ℝ) : ℝ := Real.exp (-∫ r in (0 : ℝ)..t, 2 / Fl a r x ^ 2)

theorem Shore.hasDerivAt (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) (t : ℝ≥0) :
    HasDerivAt (Fl a t) (dFl a t x) x := by
  obtain ⟨u, hu⟩ := h.alive hx t
  obtain ⟨δ, hδ, hlow, hzz⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu t.2
  have hd : HasDerivAt (fwdMap (drR a) t) (Complex.exp (logDerivFwd (drR a) t x)) (x : ℂ) :=
    InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc h.cW hu hδ hlow hzz ⟨t.2, le_rfl⟩
  have e : Complex.exp (logDerivFwd (drR a) t x) = (dFl a t x : ℂ) := by
    rw [dFl, Complex.ofReal_exp, logDerivFwd, Complex.ofReal_neg,
      ← intervalIntegral.integral_ofReal]
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (show (0 : ℝ) ≤ t from t.2)] at hr
    have h1 : fwdMap (drR a) r (x : ℂ) = (Fl a r x : ℂ) := h.fwd hx ⟨r, hr.1⟩
    rw [h1]
    push_cast
    rfl
  rw [e] at hd
  exact hd.real_of_complex

theorem Shore.strictMono (h : Shore a s) (t : ℝ≥0) : StrictMonoOn (Fl a t) s.ray := by
  refine strictMonoOn_of_deriv_pos (convex_ray s)
    (fun x hx => (h.hasDerivAt hx t).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(h.hasDerivAt (interior_subset hx) t).deriv]
  exact Real.exp_pos _

theorem Shore.inv_of (h : Shore a s) {y : ℝ} (hy : y ∈ s.ray) :
    (pk a.path s).realInv (hR (pk a.path s) y) = y :=
  N6_6.realInv_of_chart h.of (base_pt h.of (h.mem hy)).1

/-- The inverse chart on the shore. -/
theorem Shore.inv (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) :
    (pk a.path s).realInv x ∈ s.ray ∧ hR (pk a.path s) ((pk a.path s).realInv x) = x := by
  obtain ⟨y, hy, rfl⟩ := h.surj hx
  rw [h.inv_of hy]
  exact ⟨hy, rfl⟩

/-- **The renormalized flow converges to the inverse chart.** -/
theorem Shore.val_lim (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) :
    Tendsto (fun t : ℝ≥0 => lamF a (pk a.path s) t * Fl a t x + muF a (pk a.path s) t) atTop
      (𝓝 ((pk a.path s).realInv x)) := by
  obtain ⟨hy, he⟩ := h.inv hx
  refine (((psi_lim h.of h.gen h.simple h.gd h.cW h.zero _).congr' ?_).mono_left h.le_lc)
  filter_upwards [bval_base h.of h.gen h.simple h.gd h.cW h.zero (h.mem hy)] with t ht
  obtain ⟨u, hu, hb⟩ := ht
  rw [hb, fl_of_sol hu, he]

theorem Shore.lam (h : Shore a s) : ∀ᶠ t : ℝ≥0 in atTop, 0 < lamF a (pk a.path s) t :=
  (lam_pos h.of h.gen h.simple h.gd h.cW h.zero).filter_mono h.le_lc

theorem Shore.mu (h : Shore a s) :
    Tendsto (fun t : ℝ≥0 => s.sign * muF a (pk a.path s) t) atTop atBot := by
  rcases s with _ | _
  · have := (lim_top h.of h.gen h.simple h.gd h.cW h.zero h.side (f := fun _ => 0)
      fun _ => le_rfl).mono_left h.le_lc
    simp only [mul_zero, zero_add] at this
    have h2 := EReal.tendsto_coe_nhds_top_iff.1 this
    simpa [Side.sign, Function.comp_def] using tendsto_neg_atTop_atBot.comp h2
  · have := (lim_bot h.of h.gen h.simple h.gd h.cW h.zero h.side (f := fun _ => 0)
      fun _ => le_rfl).mono_left h.le_lc
    simp only [mul_zero, zero_add] at this
    simpa [Side.sign] using EReal.tendsto_coe_nhds_bot_iff.1 this

/-- **The renormalized derivative converges to the derivative of the inverse chart.** -/
theorem Shore.deriv_lim (h : Shore a s) {x : ℝ} (hx : x ∈ s.ray) :
    0 < deriv (pk a.path s).realInv x ∧
    Tendsto (fun t : ℝ≥0 => lamF a (pk a.path s) t * dFl a t x) atTop
      (𝓝 (deriv (pk a.path s).realInv x)) := by
  set p := pk a.path s with hpdef
  obtain ⟨hy, he⟩ := h.inv hx
  set y := p.realInv x with hydef
  have hy' : y ∈ p.side.ray := h.mem hy
  obtain ⟨d, hd, hd1, hd2⟩ := N6_6.realDerivatives h.of hy' (y := x) (by
    rw [(base_pt h.of hy').1, he])
  rw [hd2.deriv]
  refine ⟨inv_pos.2 hd, ?_⟩
  obtain ⟨r, hr, hev⟩ := pre h.of h.gen h.simple h.gd h.cW h.zero
  have key : ∀ t : ℝ≥0, ∃ ψ : ℂ → ℂ, N4_5X.Univ ψ (r t) ∧
      (1 < r t → ((∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (drR a) (t : ℝ)) ∧
        ∀ x : ℝ, |x| < r t → ∃ v : ℝ, Tendsto (fun z =>
          fwdMap (drR a) (t : ℝ) (localCoord p.chart z)) (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) →
      ∀ y' ∈ s.ray, |y'| < r t → lamF a p t * Fl a t (hR p y') + muF a p t = (ψ y').re) := by
    intro t
    by_cases hc : 1 < r t ∧ ((∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (drR a) (t : ℝ)) ∧
        ∀ x : ℝ, |x| < r t → ∃ v : ℝ, Tendsto (fun z =>
          fwdMap (drR a) (t : ℝ) (localCoord p.chart z)) (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ)))
    · obtain ⟨ψ, -, heq, hU⟩ := flow_univ a p h.of h.cW t hc.1 hc.2.1 hc.2.2
      refine ⟨ψ, hU, fun _ _ y' hy' hr' => ?_⟩
      rw [← psi_re hc.2.2 heq hU hr']
      obtain ⟨u, hu, hb⟩ := bval_base_at h.of h.cW h.zero hc.2.1 (h.mem hy')
      rw [hb, fl_of_sol hu]
    · exact ⟨id, N4_5X.univ_id _, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose ψ hU hψ using key
  obtain ⟨G, hGd, hGE, -, hG1⟩ := N4_5X.exists_ext hr (fun t => (hU t).1) (fun t => (hU t).2.1)
    (fun t => (hU t).2.2.1) (fun t => (hU t).2.2.2.1) (fun t => (hU t).2.2.2.2.1)
    (fun t => (hU t).2.2.2.2.2.1) (fun t => (hU t).2.2.2.2.2.2) |y|
  have hlim : Tendsto (fun t => (deriv (G t) (y : ℂ)).re) (lc a p) (𝓝 1) := by
    have := hG1.tendsto_at (x := (y : ℂ)) (by simp)
    have h2 := (Complex.continuous_re.tendsto _).comp this
    rw [Complex.one_re] at h2
    exact h2
  have heq : ∀ᶠ t : ℝ≥0 in lc a p, lamF a p t * (dFl a t x * d) = (deriv (G t) (y : ℂ)).re := by
    filter_upwards [hr.eventually_gt_atTop 1, hr.eventually_gt_atTop |y|, hev] with t h1 h2 h3
    have hball : (y : ℂ) ∈ ball (0 : ℂ) (r t) := by simpa using h2
    have hG' : HasDerivAt (fun y' : ℝ => (G t y').re) (deriv (G t) (y : ℂ)).re y :=
      ((hGd t).differentiableAt (isOpen_ball.mem_nhds hball)).hasDerivAt.real_of_complex
    have hF : HasDerivAt (fun y' : ℝ => lamF a p t * Fl a t (hR p y') + muF a p t)
        (lamF a p t * (dFl a t x * d)) y := by
      have hx' : HasDerivAt (Fl a t) (dFl a t x) (hR p y) := by rw [he]; exact h.hasDerivAt hx t
      exact ((hx'.comp y hd1).const_mul _).add_const _
    refine hF.unique (hG'.congr_of_eventuallyEq ?_)
    have ho : IsOpen {y' : ℝ | 0 < s.sign * y' ∧ |y'| < r t} :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
        (isOpen_lt continuous_abs continuous_const)
    filter_upwards [ho.mem_nhds ⟨hy, h2⟩] with y' hy'
    rw [hψ t h1 h3 y' hy'.1 hy'.2, hGE t h1 ⟨?_, by simpa using hy'.2⟩]
    simp [QuantumZipper.Hbar]
  have := (hlim.congr' (heq.mono fun t ht => ht.symm)).mono_left h.le_lc
  have h2 := this.mul_const d⁻¹
  rw [one_mul] at h2
  refine h2.congr fun t => ?_
  field_simp

end IGBlueprint.Lib.N7_2Fin
