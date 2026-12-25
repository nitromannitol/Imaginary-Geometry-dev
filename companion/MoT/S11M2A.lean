import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# 11.M2, part A: Borel certificates for the two accesses of the root

For the reverse map `F_t = revMap V t`: `UC V t` (uniform continuity near the line, read at rational points) and `Lo V t s r` (`|F_t|` is
bounded below near `s (0,r)`). `Lo` holds for `r` below the access on the side `s` and fails above it. Both are Borel in the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (revMap revMapBdry zeroMinus zeroPlus)
open QuantumZipper.Blueprint (IsCaratheodoryRevExt)

local notation "ℍu" => QuantumZipper.H

namespace MoT.S11M2

/-- The point `x + i y`. -/
def pt2 (x y : ℝ) : ℂ := x + y * Complex.I

theorem pt2_im (x y : ℝ) : (pt2 x y).im = y := by simp [pt2]
theorem pt2_re (x y : ℝ) : (pt2 x y).re = x := by simp [pt2]
theorem pt2_mem {x y : ℝ} (h : 0 < y) : pt2 x y ∈ ℍu := by show 0 < (pt2 x y).im; rwa [pt2_im]
theorem pt2_eta (z : ℂ) : pt2 z.re z.im = z := Complex.re_add_im z
theorem cont_pt2 : Continuous fun p : ℝ × ℝ => pt2 p.1 p.2 := by unfold pt2; fun_prop

/-- Uniform continuity on bounded sets near the line, at rational points. -/
def UC (V : ℝ → ℝ) (t : ℝ) : Prop := ∀ M e : ℕ, ∃ d : ℕ, ∀ x y x' y' : ℚ,
  (|(x : ℝ)| < M ∧ |(x' : ℝ)| < M ∧ (0 : ℝ) < y ∧ (0 : ℝ) < y' ∧ (y : ℝ) < 1 ∧ (y' : ℝ) < 1 ∧
    |(x : ℝ) - x'| < 1 / ((d : ℝ) + 1) ∧ |(y : ℝ) - y'| < 1 / ((d : ℝ) + 1)) →
  ‖revMap V t (pt2 x y) - revMap V t (pt2 x' y')‖ ≤ 1 / ((e : ℝ) + 1)

/-- `|F_t|` is bounded below near the interval `s (0,r)`. -/
def Lo (V : ℝ → ℝ) (t s : ℝ) (r : ℚ) : Prop := ∃ n : ℕ, ∀ x y : ℚ,
  ((0 : ℝ) < x ∧ (x : ℝ) < r ∧ (0 : ℝ) < y ∧ (y : ℝ) < 1 / ((n : ℝ) + 1)) → 1 / ((n : ℝ) + 1) ≤ ‖revMap V t (pt2 (s * x) y)‖

/-- An inequality for a continuous function on an open set follows from a dense set. -/
theorem le_of_dense {X : Type*} [TopologicalSpace X] {O D : Set X} (hO : IsOpen O) (hD : Dense D) {f : X → ℝ}
    (hf : ContinuousOn f O) {c : ℝ} (h : ∀ p ∈ D, p ∈ O → f p ≤ c) {p : X} (hp : p ∈ O) : f p ≤ c := by
  by_contra hc
  have h1 : IsOpen (O ∩ f ⁻¹' Ioi c) := hf.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨q, hq, hqD⟩ := hD.inter_open_nonempty _ h1 ⟨p, hp, not_le.1 hc⟩
  exact absurd (h q hqD hq.1) (not_le.2 hq.2)

section det
variable {V : ℝ → ℝ} {t : ℝ}

theorem cont_rev (hV : Continuous V) (ht : 0 ≤ t) : ContinuousOn (revMap V t) ℍu :=
  (QuantumZipper.differentiableOn_revMap V hV ht).continuousOn

/-- `UC` at real points. -/
theorem UC.real (hV : Continuous V) (ht : 0 ≤ t) (h : UC V t) (M e : ℕ) : ∃ d : ℕ, ∀ x y x' y' : ℝ,
    (|x| < M ∧ |x'| < M ∧ 0 < y ∧ 0 < y' ∧ y < 1 ∧ y' < 1 ∧ |x - x'| < 1 / ((d : ℝ) + 1) ∧ |y - y'| < 1 / ((d : ℝ) + 1)) →
    ‖revMap V t (pt2 x y) - revMap V t (pt2 x' y')‖ ≤ 1 / ((e : ℝ) + 1) := by
  obtain ⟨d, hd⟩ := h M e
  refine ⟨d, fun x y x' y' hp => ?_⟩
  let O : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | |p.1.1| < M ∧ |p.2.1| < M ∧ 0 < p.1.2 ∧ 0 < p.2.2 ∧ p.1.2 < 1 ∧ p.2.2 < 1 ∧
    |p.1.1 - p.2.1| < 1 / ((d : ℝ) + 1) ∧ |p.1.2 - p.2.2| < 1 / ((d : ℝ) + 1)}
  have hO : IsOpen O := by
    refine IsOpen.and (isOpen_lt ?_ ?_) <| IsOpen.and (isOpen_lt ?_ ?_) <| IsOpen.and (isOpen_lt ?_ ?_) <|
      IsOpen.and (isOpen_lt ?_ ?_) <| IsOpen.and (isOpen_lt ?_ ?_) <| IsOpen.and (isOpen_lt ?_ ?_) <|
      IsOpen.and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)
    all_goals fun_prop
  have hr : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hD := (hr.prodMap hr).prodMap (hr.prodMap hr)
  have hc : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖revMap V t (pt2 p.1.1 p.1.2) - revMap V t (pt2 p.2.1 p.2.2)‖) O := by
    refine (ContinuousOn.sub ?_ ?_).norm
    · exact (cont_rev hV ht).comp (cont_pt2.comp continuous_fst).continuousOn fun p hp => pt2_mem hp.2.2.1
    · exact (cont_rev hV ht).comp (cont_pt2.comp continuous_snd).continuousOn fun p hp => pt2_mem hp.2.2.2.1
  refine le_of_dense hO hD hc ?_ (p := ((x, y), (x', y'))) hp
  rintro _ ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, rfl⟩ hq
  exact hd a b a' b' hq

/-- `Lo` at real points. -/
theorem Lo.real (hV : Continuous V) (ht : 0 ≤ t) {s : ℝ} {r : ℚ} (h : Lo V t s r) : ∃ n : ℕ, ∀ x y : ℝ,
    (0 < x ∧ x < r ∧ 0 < y ∧ y < 1 / ((n : ℝ) + 1)) → 1 / ((n : ℝ) + 1) ≤ ‖revMap V t (pt2 (s * x) y)‖ := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun x y hp => ?_⟩
  let O : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < r ∧ 0 < p.2 ∧ p.2 < 1 / ((n : ℝ) + 1)}
  have hO : IsOpen O := by
    refine IsOpen.and (isOpen_lt ?_ ?_) <| IsOpen.and (isOpen_lt ?_ ?_) <| IsOpen.and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)
    all_goals fun_prop
  have hr : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hc : ContinuousOn (fun p : ℝ × ℝ => -‖revMap V t (pt2 (s * p.1) p.2)‖) O := by
    refine (ContinuousOn.norm ?_).neg
    exact (cont_rev hV ht).comp (cont_pt2.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn
      fun p hp => pt2_mem hp.2.2.1
  have h1 := le_of_dense hO (hr.prodMap hr) hc (c := -(1 / ((n : ℝ) + 1))) ?_ (p := (x, y)) hp
  · exact neg_le_neg_iff.1 h1
  rintro _ ⟨⟨a, b⟩, rfl⟩ hq
  exact neg_le_neg (hn a b hq)

theorem one_div_lt_of (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε := exists_nat_one_div_lt hε

/-- Points of `ℍ` near a real point, in coordinates. -/
theorem near_real (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ z : ℂ in 𝓝[ℍu] (x : ℂ), |z.re - x| < δ ∧ 0 < z.im ∧ z.im < δ := by
  have h1 : ∀ᶠ z : ℂ in 𝓝[ℍu] (x : ℂ), ‖z - x‖ < δ :=
    nhdsWithin_le_nhds (mem_of_superset (Metric.ball_mem_nhds (x : ℂ) hδ) fun z hz => mem_ball_iff_norm.1 hz)
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzH
  refine ⟨?_, hzH, ?_⟩
  · have := (Complex.abs_re_le_norm (z - x)).trans_lt hz
    simpa using this
  · have := (Complex.abs_im_le_norm (z - x)).trans_lt hz
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    exact (le_abs_self _).trans_lt this

instance neBot_real (x : ℝ) : (𝓝[ℍu] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨pt2 x (ε / 2), pt2_mem (by positivity), ?_⟩)
  have : (x : ℂ) - pt2 x (ε / 2) = ((-(ε / 2) : ℝ) : ℂ) * Complex.I := by unfold pt2; push_cast; ring
  rw [dist_eq_norm, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity)]
  linarith

/-- The vertical approach to a real point. -/
theorem vert (x : ℝ) : Tendsto (fun y : ℝ => (x : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝[ℍu] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h3 : Continuous fun y : ℝ => (x : ℂ) + y * Complex.I := by fun_prop
    have := h3.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact pt2_mem hy

/-- Under `UC` the boundary values exist, as limits in the half-plane. -/
theorem UC.lim (hV : Continuous V) (ht : 0 ≤ t) (h : UC V t) (x : ℝ) :
    Tendsto (revMap V t) (𝓝[ℍu] (x : ℂ)) (𝓝 (revMapBdry V t x)) := by
  have h1 : ∃ L, Tendsto (revMap V t) (𝓝[ℍu] (x : ℂ)) (𝓝 L) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨e, he⟩ := one_div_lt_of ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (|x| + 1)
    obtain ⟨d, hd⟩ := h.real hV ht M e
    have hδ : 0 < 1 / ((d : ℝ) + 1) / 2 := by positivity
    have hδ1 : 1 / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [d.cast_nonneg (α := ℝ)]
    refine ⟨_, image_mem_map (near_real x hδ), ?_⟩
    rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩ _ ⟨z', ⟨hz1', hz2', hz3'⟩, rfl⟩
    rw [dist_eq_norm, ← pt2_eta z, ← pt2_eta z']
    refine (hd _ _ _ _ ⟨?_, ?_, hz2, hz2', by linarith, by linarith, ?_, ?_⟩).trans_lt he
    · have := abs_sub_abs_le_abs_sub z.re x; linarith
    · have := abs_sub_abs_le_abs_sub z'.re x; linarith
    · rw [abs_lt] at *; constructor <;> linarith [hz1.1, hz1.2, hz1'.1, hz1'.2]
    · rw [abs_lt]; constructor <;> linarith
  obtain ⟨L, hL⟩ := h1
  have h2 := vert x
  have h3 : revMapBdry V t x = L := (hL.comp h2).limUnder_eq
  rw [h3]; exact hL

/-- `Lo` for `r` excludes accesses below `r`. -/
theorem Lo.le (hV : Continuous V) (ht : 0 ≤ t) (hU : UC V t) {s : ℝ} {r : ℚ} (h : Lo V t s r) {z : ℝ} (hz : 0 < z)
    (h0 : revMapBdry V t (s * z) = 0) : (r : ℝ) ≤ z := by
  by_contra hlt
  obtain ⟨n, hn⟩ := h.real hV ht
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h1 := hU.lim hV ht (s * z)
  rw [h0] at h1
  have h2 : Tendsto (fun y : ℝ => pt2 (s * z) y) (𝓝[>] 0) (𝓝[ℍu] ((s * z : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun y : ℝ => pt2 (s * z) y := by unfold pt2; fun_prop
      have := h3.tendsto 0
      simp only [pt2, Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact pt2_mem hy
  have h3 := (h1.comp h2).norm
  rw [norm_zero] at h3
  have h4 : ∀ᶠ y : ℝ in 𝓝[>] 0, 1 / ((n : ℝ) + 1) ≤ ‖revMap V t (pt2 (s * z) y)‖ := by
    filter_upwards [Ioo_mem_nhdsGT hp] with y hy
    exact hn z y ⟨hz, not_le.1 hlt, hy.1, hy.2⟩
  exact absurd (ge_of_tendsto h3 h4) (not_le.2 hp)

/-- If `Lo` fails for `r`, and holds somewhere, then there is an access in `(0,r]`. -/
theorem exists_zero (hV : Continuous V) (ht : 0 ≤ t) (hU : UC V t) {s s' : ℝ} {r r' : ℚ} (h : ¬ Lo V t s r)
    (h' : Lo V t s' r') (hr' : 0 < r') : ∃ z : ℝ, 0 < z ∧ z ≤ r ∧ revMapBdry V t (s * z) = 0 := by
  have h1 : ∀ n : ℕ, ∃ p : ℝ × ℝ, 0 < p.1 ∧ p.1 < r ∧ 0 < p.2 ∧ p.2 < 1 / ((n : ℝ) + 1) ∧
      ‖revMap V t (pt2 (s * p.1) p.2)‖ < 1 / ((n : ℝ) + 1) := fun n => by
    by_contra hc
    exact h ⟨n, fun x y hp => not_lt.1 fun hlt => hc ⟨(x, y), hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hlt⟩⟩
  choose p p1 p2 p3 p4 p5 using h1
  obtain ⟨z, hz, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (p n).1) (s := Icc (0 : ℝ) r)
    fun n => ⟨(p1 n).le, (p2 n).le⟩
  have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (fun n => (p n).2) atTop (𝓝 0) := squeeze_zero (fun n => (p3 n).le) (fun n => (p4 n).le) hd
  have hF : Tendsto (fun n => revMap V t (pt2 (s * (p n).1) (p n).2)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (p5 n).le) hd
  have h2 : Tendsto (fun n => pt2 (s * (p (φ n)).1) (p (φ n)).2) atTop (𝓝[ℍu] ((s * z : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => pt2_mem (p3 _)⟩
    have h3 := (cont_pt2.tendsto (s * z, 0)).comp ((hl.const_mul s).prodMk_nhds (hy.comp hφ.tendsto_atTop))
    simpa [pt2, Function.comp_def] using h3
  have h0 : revMapBdry V t (s * z) = 0 :=
    tendsto_nhds_unique ((hU.lim hV ht (s * z)).comp h2) (hF.comp hφ.tendsto_atTop)
  refine ⟨z, lt_of_le_of_ne hz.1 fun h00 => ?_, hz.2, h0⟩
  rw [← h00, mul_zero] at h0
  obtain ⟨n, hn⟩ := h'.real hV ht
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h4 := hU.lim hV ht 0
  rw [h0] at h4
  have h5 : Tendsto (fun e : ℝ => pt2 (s' * e) e) (𝓝[>] 0) (𝓝[ℍu] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun y : ℝ => pt2 (s' * y) y := by unfold pt2; fun_prop
      have := h3.tendsto 0
      simp only [pt2, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact pt2_mem hy
  have h6 := (h4.comp h5).norm
  rw [norm_zero] at h6
  have hr : (0 : ℝ) < r' := by exact_mod_cast hr'
  have h7 : ∀ᶠ y : ℝ in 𝓝[>] 0, 1 / ((n : ℝ) + 1) ≤ ‖revMap V t (pt2 (s' * y) y)‖ := by
    filter_upwards [Ioo_mem_nhdsGT hp, Ioo_mem_nhdsGT hr] with y hy hy'
    exact hn y y ⟨hy.1, hy'.2, hy.1, hy.2⟩
  exact absurd (ge_of_tendsto h6 h7) (not_le.2 hp)

/-! ## The certificates hold for a simple hull -/

variable {F : ℂ → ℂ}

theorem uc_box (hF : ContinuousOn F QuantumZipper.Hbar) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ d : ℕ, ∀ x y x' y' : ℝ,
    |x| ≤ M → |x'| ≤ M → 0 ≤ y → 0 ≤ y' → y ≤ 1 → y' ≤ 1 → |x - x'| < 1 / ((d : ℝ) + 1) → |y - y'| < 1 / ((d : ℝ) + 1) →
    ‖F (pt2 x y) - F (pt2 x' y')‖ < ε := by
  have hK : IsCompact (Icc (-M) M ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => F (pt2 p.1 p.2)) (Icc (-M) M ×ˢ Icc (0 : ℝ) 1) :=
    hF.comp cont_pt2.continuousOn fun p hp => by show 0 ≤ (pt2 p.1 p.2).im; rw [pt2_im]; exact hp.2.1
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨d, hd⟩ := one_div_lt_of δ hδ
  refine ⟨d, fun x y x' y' h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  rw [← dist_eq_norm]
  refine h (x, y) ⟨abs_le.1 h1, h3, h5⟩ (x', y') ⟨abs_le.1 h2, h4, h6⟩ ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h7.trans hd, h8.trans hd⟩

theorem uc_of_car (hF : IsCaratheodoryRevExt V t F) : UC V t := fun M e => by
  obtain ⟨d, hd⟩ := uc_box hF.2.1 M (ε := 1 / ((e : ℝ) + 1)) (by positivity)
  refine ⟨d, fun x y x' y' h => ?_⟩
  rw [← hF.1 (pt2_mem h.2.2.1), ← hF.1 (pt2_mem h.2.2.2.1)]
  exact (hd _ _ _ _ h.1.le h.2.1.le h.2.2.1.le h.2.2.2.1.le h.2.2.2.2.1.le h.2.2.2.2.2.1.le h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2).le

/-- `Lo` holds for `r` if `F` has no zero on `s [0,r]`. -/
theorem lo_of_car (hF : IsCaratheodoryRevExt V t F) {s : ℝ} {r : ℚ} (hr : 0 < r) (h : ∀ x ∈ Icc (0 : ℝ) r, F ((s * x : ℝ) : ℂ) ≠ 0) :
    Lo V t s r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : ContinuousOn (fun x : ℝ => ‖F ((s * x : ℝ) : ℂ)‖) (Icc 0 r) :=
    ((QuantumZipper.Thm14WeldingData.continuous_car_real hF).comp (continuous_const.mul continuous_id)).norm.continuousOn
  obtain ⟨x₀, hx₀, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr'.le) hc
  set m := ‖F ((s * x₀ : ℝ) : ℂ)‖ with hmdef
  have hm0 : 0 < m := norm_pos_iff.2 (h x₀ hx₀)
  obtain ⟨d, hd⟩ := uc_box hF.2.1 (|s| * r) (ε := m / 2) (by positivity)
  obtain ⟨e, he⟩ := one_div_lt_of (m / 2) (by positivity)
  refine ⟨max d e, fun x y hp => ?_⟩
  have hdm : 1 / (((max d e : ℕ) : ℝ) + 1) ≤ 1 / ((d : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left _ _)
  have hem : 1 / (((max d e : ℕ) : ℝ) + 1) ≤ 1 / ((e : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right _ _)
  have hd1 : 1 / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [d.cast_nonneg (α := ℝ)]
  have hy : (y : ℝ) < 1 / ((d : ℝ) + 1) := hp.2.2.2.trans_le hdm
  have hsx : |s * (x : ℝ)| ≤ |s| * r := by
    rw [abs_mul, abs_of_pos hp.1]; exact mul_le_mul_of_nonneg_left hp.2.1.le (abs_nonneg _)
  have h1 := hd (s * x) y (s * x) 0 hsx hsx hp.2.2.1.le le_rfl (hy.le.trans hd1) zero_le_one (by simp; positivity)
    (by rw [sub_zero, abs_of_pos hp.2.2.1]; exact hy)
  have h2 : m ≤ ‖F (pt2 (s * x) 0)‖ := by
    have := hm (show (x : ℝ) ∈ Icc (0 : ℝ) r from ⟨hp.1.le, hp.2.1.le⟩)
    have e : pt2 (s * x) 0 = ((s * x : ℝ) : ℂ) := by simp [pt2]
    rw [e]; exact this
  rw [← hF.1 (pt2_mem hp.2.2.1)]
  have h3 := norm_sub_norm_le (F (pt2 (s * x) 0)) (F (pt2 (s * x) y))
  rw [norm_sub_rev] at h3
  linarith

end det

end MoT.S11M2
