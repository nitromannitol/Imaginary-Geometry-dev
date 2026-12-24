import IGBlueprint.Lib.N78_MucTrn
import IGBlueprint.Lib.N78_MytSec
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 78.1: the turn from the secants on codes

`wn P N`: the sum of the principal arguments of the quotients of `P` along `N` equal steps of `[0,1]`; it tends to the increment of an argument of `P` (`mesh`,
27.1). So the argument of a secant of the extended line is a limit of Borel functions (`line_lim`), and the argument of a divided difference of the chart too
(`chart_lim`), with the turn at `i` as the value at the start. `StE`: the clause of `StF` on codes, at ONE pair of points of the positive side. `st_code`: this
is enough where some turn from the secants exists (`low_code`: for the chambers of a held path). `ste_meas`: it is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real
open QuantumZipper (H)
open IGBlueprint.E3 (HeldPath SecantTurn)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq foldK)
open IGBlueprint.Lib.N78_Mhg (real_meas)
open IGBlueprint.Lib.N27_1Fin (meshPt mesh)
open IGBlueprint.Lib.N79_1FedBev (run_meas)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### The increment of an argument along a path -/

/-- The sum of the principal arguments of the quotients along `N` equal steps. -/
def wn (P : ℝ → ℂ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, (P (meshPt 0 1 N (i + 1)) / P (meshPt 0 1 N i)).arg

theorem wn_lim {P : ℝ → ℂ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 1)) (h : ∀ r ∈ Icc (0 : ℝ) 1, ArgOf (θ r) (P r)) :
    Tendsto (wn P) atTop (𝓝 (θ 1 - θ 0)) := by
  have := mesh (a := 0) (l := 1) zero_le_one (θ := θ) (w := P) (by rwa [zero_add]) (by rwa [zero_add])
  rw [zero_add] at this
  exact this

/-- The path of secants of the extended line from `(-1, 0)` to `(s, t)`. -/
def Qq (B : Curve) (s t r : ℝ) : ℂ := N79_1Cross.ext B (r * t) - N79_1Cross.ext B (r * (s + 1) - 1)

theorem line_zero {B : Curve} (hP : ProperLine (N79_1Cross.ext B)) : logSecants univ (N79_1Cross.ext B) (-1) 0 = 0 := by
  obtain ⟨h1, h2⟩ := N29_1.logSecants_spec hP
  have pos : ∀ s < 0, N79_1Cross.ext B 0 - N79_1Cross.ext B s = ((-s : ℝ) : ℂ) := fun s hs => by
    have e0 : N79_1Cross.ext B 0 = value B.start := by simp [N79_1Cross.ext, Curve.start]
    have e1 : N79_1Cross.ext B s = value B.start + s := by simp [N79_1Cross.ext, hs]
    rw [e0, e1]; push_cast; ring
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Iio (0 : ℝ)) isPreconnected_Iio ⟨-1, by simp⟩ (f := fun s => logSecants univ (N79_1Cross.ext B) s 0)
    (g := fun _ => 0) (B := fun s => N79_1Cross.ext B 0 - N79_1Cross.ext B s)
    (h1.1.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) fun s hs => ⟨mem_univ _, mem_univ _, hs⟩) continuousOn_const
    (fun s hs => h1.2 (s, 0) ⟨mem_univ _, mem_univ _, hs⟩) fun s hs => by
      have hs' : (0 : ℝ) < -s := neg_pos.2 hs
      show ArgOf 0 (N79_1Cross.ext B 0 - N79_1Cross.ext B s)
      rw [pos s hs]
      refine ⟨Complex.ofReal_ne_zero.2 hs'.ne', ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hs'.le]; simp [cis]
  obtain ⟨s, h3, hs⟩ := ((h2 0).and (eventually_lt_atBot 0)).exists
  have h4 := hk s hs
  have hs' : (0 : ℝ) < -s := neg_pos.2 hs
  have h5 : logSecants univ (N79_1Cross.ext B) s 0 = 0 := by rw [h3, pos s hs, Complex.arg_ofReal_of_nonneg hs'.le]
  have h6 : fullTurn * (k : ℝ) = 0 := by
    have : logSecants univ (N79_1Cross.ext B) s 0 = 0 + fullTurn * k := h4
    linarith
  have h7 : logSecants univ (N79_1Cross.ext B) (-1) 0 = 0 + fullTurn * k := hk (-1) (by simp)
  rw [h7, h6, add_zero]

theorem line_lim {B : Curve} (hP : ProperLine (N79_1Cross.ext B)) {s t : ℝ} (hst : s < t) :
    Tendsto (wn (Qq B s t)) atTop (𝓝 (logSecants univ (N79_1Cross.ext B) s t)) := by
  obtain ⟨h1, -⟩ := N29_1.logSecants_spec hP
  have dom : ∀ r ∈ Icc (0 : ℝ) 1, (r * (s + 1) - 1, r * t) ∈ secantDomain (univ : Set ℝ) := fun r hr => by
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    show r * (s + 1) - 1 < r * t
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h (sub_pos.2 hst), hr.2]
  have := wn_lim (P := Qq B s t) (θ := fun r => logSecants univ (N79_1Cross.ext B) (r * (s + 1) - 1) (r * t))
    (h1.1.comp (f := fun r : ℝ => (r * (s + 1) - 1, r * t)) (by fun_prop) dom) fun r hr => h1.2 _ (dom r hr)
  simpa only [one_mul, add_sub_cancel_right, zero_mul, zero_sub, line_zero hP, sub_zero] using this

/-! ### The divided differences of the chart -/

/-- The way from `i` to the real point `x`. -/
def zt (x r : ℝ) : ℂ := Complex.I + r * (x - Complex.I)

theorem zt_im (x r : ℝ) : (zt x r).im = 1 - r := by simp [zt]; ring
theorem zt_zero (x : ℝ) : zt x 0 = Complex.I := by simp [zt]
theorem zt_one (x : ℝ) : zt x 1 = x := by simp [zt]
theorem zt_cont (x : ℝ) : Continuous (zt x) := by unfold zt; fun_prop
theorem zt_sub (x y r : ℝ) : zt y r - zt x r = ((r * (y - x) : ℝ) : ℂ) := by unfold zt; push_cast; ring

/-- The path of differences of the chart from the derivative at `i` (its direction only) to the pair `(x, y)`. -/
def Pq (f : Maps) (a x y r : ℝ) : ℂ := if r = 0 then cis a else localCoord (ext f) (zt y r) - localCoord (ext f) (zt x r)

theorem chart_lim {f : Maps} (fd : DifferentiableOn ℂ (localCoord (ext f)) H) (fi : InjOn (localCoord (ext f)) H) {T : ℂ → ℂ → ℝ} {σ : ℂ → ℝ}
    (hT : PairLift (closure H) (localCoord (ext f)) T) (hσ : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (σ z))) {x y : ℝ} (hxy : x < y) :
    Tendsto (wn (Pq f (σ Complex.I) x y)) atTop (𝓝 (T x y - σ Complex.I)) := by
  obtain ⟨S, hS, h1, h2⟩ := N78_Mue.dia_unique fd fi (N27_3Fin.pairLift_mono hT (subset_closure (s := H))) hσ
  have mem : ∀ u : ℝ, ∀ r < 1, zt u r ∈ H := fun u r hr => show 0 < (zt u r).im by rw [zt_im]; linarith
  have cl : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have mem' : ∀ u : ℝ, ∀ r ≤ 1, zt u r ∈ closure H := fun u r hr => by rw [cl]; show 0 ≤ (zt u r).im; rw [zt_im]; linarith
  have ne : ∀ r : ℝ, 0 < r → zt x r ≠ zt y r := fun r hr e => by
    have h3 := zt_sub x y r
    rw [e, sub_self] at h3
    exact (mul_pos hr (sub_pos.2 hxy)).ne' (Complex.ofReal_eq_zero.1 h3.symm)
  have := wn_lim (P := Pq f (σ Complex.I) x y) (θ := fun r => if r = 0 then σ Complex.I else T (zt x r) (zt y r)) (fun r hr => ?_) fun r hr => ?_
  · simpa only [one_ne_zero, ite_false, ite_true, zt_one] using this
  · rcases hr.2.lt_or_eq with h3 | rfl
    · have c1 : ContinuousAt (fun r => S (zt x r, zt y r)) r :=
        ContinuousAt.comp (g := S) (f := fun r => (zt x r, zt y r)) (hS.1.continuousAt ((H_isOpen.prod H_isOpen).mem_nhds ⟨mem x r h3, mem y r h3⟩))
          ((zt_cont x).prodMk (zt_cont y)).continuousAt
      have key : ∀ q : ℝ, 0 ≤ q → q < 1 → (if q = 0 then σ Complex.I else T (zt x q) (zt y q)) = S (zt x q, zt y q) := fun q h0 h4 => by
        rcases h0.eq_or_lt with rfl | h0
        · rw [ite_eq_left rfl, zt_zero, zt_zero, h2 _ i_mem]
        · rw [ite_eq_right h0.ne', h1 _ (mem x q h4) _ (mem y q h4) (ne q h0)]
      refine c1.continuousWithinAt.congr_of_eventuallyEq ?_ (key r hr.1 h3)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h3)] with q hq hq' using key q hq.1 hq'
    · have c1 := hT.1 (zt x 1, zt y 1) ⟨mem' x 1 le_rfl, mem' y 1 le_rfl, ne 1 one_pos⟩
      have c2 : ContinuousWithinAt (fun r => T (zt x r) (zt y r)) (Icc 0 1 ∩ Ioi 0) 1 :=
        c1.comp (f := fun r => (zt x r, zt y r)) ((zt_cont x).prodMk (zt_cont y)).continuousWithinAt fun r hr => ⟨mem' x r hr.1.2, mem' y r hr.1.2, ne r hr.2⟩
      have c3 : ContinuousWithinAt (fun r => T (zt x r) (zt y r)) (Icc 0 1) 1 := (continuousWithinAt_inter (Ioi_mem_nhds one_pos)).1 c2
      refine c3.congr_of_eventuallyEq ?_ (ite_eq_right one_ne_zero)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with q hq using ite_eq_right (ne_of_gt hq)
  · show ArgOf (if r = 0 then _ else _) (Pq f _ x y r)
    unfold Pq
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      exact ⟨Complex.exp_ne_zero _, by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]; simp⟩
    · rw [ite_eq_right h0, ite_eq_right h0]
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm h0)
      obtain ⟨⟨h3, h4⟩, -⟩ := hT.2 _ (mem' x r hr.2) _ (mem' y r hr.2) (ne r hr0)
      have hc : 0 < r * (y - x) := mul_pos hr0 (sub_pos.2 hxy)
      rw [zt_sub] at h3 h4
      have hc' : ((r * (y - x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      set v := localCoord (ext f) (zt y r) - localCoord (ext f) (zt x r) with hv
      refine ⟨fun e => h3 (by rw [e, zero_div]), ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_div, div_mul_eq_mul_div, div_left_inj' hc'] at h4
      exact h4

/-! ### The clause on codes -/

/-- The turn from the secants on codes, read at one pair of points. -/
def StE (B : Curve) (f : Maps) (G : Cf) (τ : Cr) (c : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  ((DifferentiableOn ℂ (fx G) H ∧ InjOn (fx G) H) ∧ Lift H (fx G) (fx τ)) ∧ (((0 < c.1.1 ∧ c.1.1 < c.1.2) ∧ (0 ≤ c.2.1 ∧ c.2.1 < c.2.2 ∧ c.2.2 ≤ 1)) ∧
    (ext f (realPt c.1.1) = B.run c.2.1 ∧ ext f (realPt c.1.2) = B.run c.2.2)) ∧
    Tendsto (fun N => wn (Qq B c.2.1 c.2.2) N - wn (Pq f (τ iO) c.1.1 c.1.2) N) atTop (𝓝 (τ iO))

variable {I : AnnularCut} {B : Curve} {f : Maps} {G : Cf} {τ : Cr}

theorem st_congr {h : SphereMap} {σ σ' : ℂ → ℝ} (e : EqOn σ σ' H) (hS : StF I B h σ) : StF I B h σ' := by
  obtain ⟨h1, T, h2, h3, h4⟩ := hS
  exact ⟨⟨h1.1.congr fun z hz => (e hz).symm, fun z hz => e hz ▸ h1.2 z hz⟩, T, h2, fun z hz => e hz ▸ h3 z hz, h4⟩

theorem cis_turn (a : ℝ) (k : ℤ) : cis (a + fullTurn * k) = cis a := by
  unfold cis fullTurn
  rw [show ((a + 2 * π * k : ℝ) : ℂ) * Complex.I = a * Complex.I + k * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The turn from the secants on codes**, where one exists. -/
theorem st_code (hG : Rp f G) (hd : DifferentiableOn ℂ (fx G) H) (hi : InjOn (fx G) H) (hP : ProperLine (N79_1Cross.ext B))
    (h0 : ∃ σ, StF I B (ext f) σ) (h2 : StP B (ext f)) : StF I B (ext f) (fx τ) ↔ ∃ c, StE B f G τ c := by
  have hcG : EqOn (localCoord (ext f)) (fx G) H := fun z hz => rp_lc hG hz
  have fd := hd.congr hcG
  have fi : InjOn (localCoord (ext f)) H := hi.congr hcG.symm
  have key : ∀ {σ : ℂ → ℝ}, StF I B (ext f) σ → ∀ {x y s t : ℝ}, 0 < x → x < y → 0 ≤ s → s < t → t ≤ 1 → ext f (realPt x) = B.run s →
      ext f (realPt y) = B.run t → Tendsto (fun N => wn (Qq B s t) N - wn (Pq f (σ Complex.I) x y) N) atTop (𝓝 (σ Complex.I)) := by
    rintro σ ⟨-, T, a1, a2, a3⟩ x y s t hx hxy hs hst ht e1 e2
    have h3 : logSecants univ (N79_1Cross.ext B) s t = T x y := a3 x y hx hxy s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩ e1 e2
    have h4 := (line_lim hP hst).sub (chart_lim fd fi a1 a2 hxy)
    rwa [h3, sub_sub_cancel] at h4
  have ti : fx τ Complex.I = τ iO := fx_mem τ i_mem
  constructor
  · intro h
    obtain ⟨x, y, hx, hxy, s, hs, t, ht, hst, e1, e2⟩ := h2
    have h3 := key h hx hxy hs.1 hst ht.2 e1 e2
    rw [ti] at h3
    exact ⟨((x, y), (s, t)), ⟨⟨hd, hi⟩, (lift_congr hcG).1 h.1⟩, ⟨⟨⟨hx, hxy⟩, hs.1, hst, ht.2⟩, e1, e2⟩, h3⟩
  · rintro ⟨⟨⟨x, y⟩, s, t⟩, ⟨-, hL⟩, ⟨⟨⟨hx, hxy⟩, hs, hst, ht⟩, e1, e2⟩, h3⟩
    obtain ⟨σ, hσ⟩ := h0
    have hL' := (lift_congr hcG).2 hL
    obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := H) (convex_halfSpace_im_gt 0).isPreconnected ⟨Complex.I, i_mem⟩ hL'.1 hσ.1.1 hL'.2 hσ.1.2
    have h4 := key hσ hx hxy hs hst ht e1 e2
    have h5 : τ iO = σ Complex.I + fullTurn * k := by rw [← ti]; exact hk _ i_mem
    have h6 : Pq f (τ iO) x y = Pq f (σ Complex.I) x y := by funext r; unfold Pq; rw [h5, cis_turn]
    dsimp only at h3
    rw [h6] at h3
    have h7 : fullTurn * (k : ℝ) = 0 := by linarith [tendsto_nhds_unique h3 h4]
    exact st_congr (fun z hz => by rw [hk z hz, h7, add_zero]) hσ

/-! ### Measurability -/

variable {Ω : Type} [MeasurableSpace Ω]

theorem line_meas {B : Ω → Curve} (hB : Measurable B) {s : Ω → ℝ} (hs : Measurable s) : Measurable fun ω => N79_1Cross.ext (B ω) (s ω) := by
  have hv : Measurable value := N1_1.measurable_value
  refine Measurable.ite (measurableSet_lt hs measurable_const) ?_ (.ite (measurableSet_le hs measurable_const) (hv.comp (run_meas hB hs)) ?_)
  · exact (hv.comp (run_meas hB measurable_const)).add (Complex.measurable_ofReal.comp hs)
  · exact (hv.comp (run_meas hB measurable_const)).add (Complex.measurable_ofReal.comp (hs.sub_const 1))

theorem map_meas {f : Ω → Maps} (hf : Measurable f) {z : Ω → ℂ} (hz : Measurable z) : Measurable fun ω => localCoord (ext (f ω)) (z ω) := by
  have h : Measurable fun z : Maps × ℂ => ext z.1 (pt z.2) := by
    refine Continuous.measurable ?_
    show Continuous fun z : Maps × ℂ => z.1 (foldK (pt z.2))
    exact ContinuousEval.continuous_eval.comp (continuous_fst.prodMk (N77_3Fin.foldK_cont.comp (OnePoint.continuous_coe.comp continuous_snd)))
  exact N1_1.measurable_value.comp (h.comp (hf.prodMk hz))

theorem wn_meas {P : Ω → ℝ → ℂ} (h : ∀ r, Measurable fun ω => P ω r) (N : ℕ) : Measurable fun ω => wn (P ω) N :=
  Finset.measurable_sum _ fun _ _ => Complex.measurable_arg.comp ((h _).div (h _))

theorem ste_meas {B : Ω → Curve} (hB : Measurable B) {f : Ω → Maps} (hf : Measurable f) {G : Ω → Cf} (hG : Measurable G) {τ : Ω → Cr} (hτ : Measurable τ)
    {c : Ω → (ℝ × ℝ) × (ℝ × ℝ)} (hc : Measurable c) : Measurable fun ω => StE (B ω) (f ω) (G ω) (τ ω) (c ω) := by
  have hx := hc.fst.fst
  have hy := hc.fst.snd
  have hs := hc.snd.fst
  have ht := hc.snd.snd
  have hv := cev hτ iO
  have ms : ∀ {S : Set Ω}, MeasurableSet S → Measurable fun ω => ω ∈ S := fun h => measurableSet_setOfPred.1 h
  refine (ms (lift_meas hG hτ)).and ((((ms (measurableSet_lt measurable_const hx)).and (ms (measurableSet_lt hx hy))).and
    ((ms (measurableSet_le measurable_const hs)).and ((ms (measurableSet_lt hs ht)).and (ms (measurableSet_le ht measurable_const)))) |>.and
      ((ms (measurableSet_eq_fun (real_meas hf hx) (run_meas hB hs))).and (ms (measurableSet_eq_fun (real_meas hf hy) (run_meas hB ht))))).and
        (ms (measurableSet_tendsto_fun (fun N => (wn_meas (fun r => ?_) N).sub (wn_meas (fun r => ?_) N)) hv)))
  · exact (line_meas hB (ht.const_mul r)).sub (line_meas hB (((hs.add_const 1).const_mul r).sub_const 1))
  · unfold Pq
    by_cases h0 : r = 0
    · simp only [h0, ite_true]; exact cis_cont.measurable.comp hv
    · simp only [h0, ite_false]
      have hz : ∀ {u : Ω → ℝ}, Measurable u → Measurable fun ω => zt (u ω) r := fun hu =>
        (((Complex.measurable_ofReal.comp hu).sub_const _).const_mul _).const_add _
      exact (map_meas hf (hz hy)).sub (map_meas hf (hz hx))

/-! ### The chambers of a held path -/

/-- The lower lift of a held path, extended, is a proper line. -/
theorem low_proper {I : AnnularCut} {A : Curve} {s : Bool} (hI : I.marked) (hA : HeldPath I A s) : ProperLine (N79_1Cross.ext (I.pieces A s).1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, S⟩ := N78_Mua.seat_of hI hA
  obtain ⟨B, o⟩ := hA
  obtain ⟨hs, hT, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  cases s
  · obtain ⟨φ, φ', s₀, s₀', X⟩ := N79_1RulWal.set_second hs P hT
    have Dt := N79_1RulWal.duet_of X.P
    have s1 := X.P.X.s1
    exact (N78_Mue.arm_low Dt.sF Dt.lF (by linarith) X.P.X.wide X.P.B S.simple X.start).proper
  · obtain ⟨φ, φ', X⟩ := N79_1RulWal.set_first hs P hT
    have Dt := N79_1RulWal.duet_of X.P
    have s1 := X.P.X.s1
    exact (N78_Mue.arm_low Dt.sF Dt.lF (by linarith) X.P.X.wide X.P.B S.simple X.start).proper

/-- What `st_code` needs, for a chamber of a held path. -/
theorem low_code {I : AnnularCut} {A : Curve} {s : Bool} {D : Chamber} (hI : I.marked) (hA : HeldPath I A s) (hD : D ∈ I.disks A s) :
    (∃ σ, StF I (I.pieces A s).1 D.chart σ) ∧ StP (I.pieces A s).1 D.chart := by
  obtain ⟨⟨τ, h, -⟩, h2⟩ := N78_Mue.secant_core hI hA hD
  exact ⟨⟨τ, st_iff.1 h⟩, h2⟩

end IGBlueprint.Lib.N78_Muc
