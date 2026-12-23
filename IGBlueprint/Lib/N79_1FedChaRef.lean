import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.N79_1FedChaArg
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl

/-!
# `ChartStep`: reflection of a univalent map, and the argument of its derivative

`exists_ext`: a map which is univalent in a half disc, real on its diameter and into the half-plane continues to a chart `Cht`, with positive
derivative on the diameter; only points of the upper half go to the upper half. `exists_turn`: the argument of the derivative, 0 on the diameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv argDiv isOpen_H convex_H)

variable {ψ Υ : ℂ → ℂ} {x r : ℝ}

theorem real_mem {t : ℝ} : (t : ℂ) ∈ ball (x : ℂ) r ↔ |t - x| < r := by
  rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- A chart with its orientation. -/
structure Good (Υ : ℂ → ℂ) (x r : ℝ) : Prop where
  cht : Cht Υ x r
  low : ∀ z ∈ ball (x : ℂ) r, 0 < (Υ z).im → 0 < z.im
  der : ∀ t : ℝ, |t - x| < r → 0 < (deriv Υ t).re ∧ (deriv Υ t).im = 0

/-- **Reflection.** -/
theorem exists_ext (hr : 0 < r) (hd : DifferentiableOn ℂ ψ (H ∩ ball (x : ℂ) r)) (hinj : InjOn ψ (H ∩ ball (x : ℂ) r))
    (hc : ContinuousOn ψ ({z | 0 ≤ z.im} ∩ ball (x : ℂ) r)) (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (ψ z).im = 0)
    (hpos : ∀ z ∈ H ∩ ball (x : ℂ) r, 0 < (ψ z).im) :
    ∃ Υ : ℂ → ℂ, Good Υ x r ∧ ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → Υ z = ψ z := by
  have hxB : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  obtain ⟨G, g1, g2, g3, g4, -⟩ := QuantumZipper.FieldLawler.fl3Refl_real_pos hr hd hc hreal hpos
  -- the injective continuation
  have hm : ∀ u ∈ ball (0 : ℂ) r, u + x ∈ ball (x : ℂ) r := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    rwa [mem_ball_iff_norm, add_sub_cancel_right]
  have hmH : ∀ u ∈ H ∩ ball (0 : ℂ) r, u + x ∈ H ∩ ball (x : ℂ) r := fun u hu => by
    have h0 : 0 < u.im := hu.1
    exact ⟨show 0 < (u + x).im by simpa using h0, hm u hu.2⟩
  obtain ⟨G₁, k1, k2, k3⟩ := N4_5U.exists_univalent_reflection (R := r) (ψ := fun u => ψ (u + x))
    (hd.comp (by fun_prop) hmH) (fun u hu v hv e => add_right_cancel (hinj (hmH u hu) (hmH v hv) e)) (fun u hu => hpos _ (hmH u hu))
    (hc.comp (by fun_prop) fun u hu => ⟨show 0 ≤ (u + x).im by have : 0 ≤ u.im := hu.1; simpa using this, hm u hu.2⟩)
    (fun u hu h0 => hreal _ (hm u hu) (by simpa using h0))
  have hm' : ∀ z ∈ ball (x : ℂ) r, z - x ∈ ball (0 : ℂ) r := fun z hz => by
    rwa [mem_ball_zero_iff, ← mem_ball_iff_norm]
  have hG₁ : DifferentiableOn ℂ (fun z => G₁ (z - x)) (ball (x : ℂ) r) := k1.comp (by fun_prop) hm'
  have heq : EqOn G (fun z => G₁ (z - x)) (ball (x : ℂ) r) := by
    set b : ℂ := x + (r / 2 : ℝ) * Complex.I with hbd
    have hb : b ∈ H ∩ ball (x : ℂ) r := by
      refine ⟨show 0 < b.im by simp [hbd]; exact hr, ?_⟩
      rw [mem_ball_iff_norm, hbd, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    refine (g1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hG₁.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected hb.2 ?_
    filter_upwards [(isOpen_H.inter isOpen_ball).mem_nhds hb] with z hz
    have h0 : 0 < z.im := hz.1
    rw [g2 ⟨show 0 ≤ z.im from h0.le, hz.2⟩, k3 ⟨show 0 ≤ (z - x).im by simpa using h0.le, hm' z hz.2⟩]
    show _ = ψ (z - x + x)
    rw [sub_add_cancel]
  have hinjG : InjOn G (ball (x : ℂ) r) := fun a ha b hb e => by
    rw [heq ha, heq hb] at e
    exact sub_left_injective (k2 (hm' a ha) (hm' b hb) e)
  have hup : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (G z).im := fun z hz h0 => by
    rw [g2 ⟨show 0 ≤ z.im from h0.le, hz⟩]; exact hpos z ⟨h0, hz⟩
  have hre : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0 := fun z hz h0 => by
    rw [g2 ⟨show 0 ≤ z.im from h0.ge, hz⟩]; exact hreal z hz h0
  refine ⟨G, ⟨⟨hr, g1, hinjG, fun t ht => hre t (real_mem.2 ht) (by simp), hup⟩, fun z hz h => ?_, fun t ht => ⟨?_, g4 t (real_mem.2 ht)⟩⟩,
    fun z hz h0 => g2 ⟨h0, hz⟩⟩
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · have hcz : conj z ∈ ball (x : ℂ) r := by
        rw [mem_ball_iff_norm] at hz ⊢
        rwa [← Complex.conj_ofReal x, ← map_sub, Complex.norm_conj]
      have h2 := hup _ hcz (by rw [Complex.conj_im]; linarith)
      rw [g3 z hz, Complex.conj_im] at h2; linarith
    · rw [hre z hz h1] at h; exact lt_irrefl _ h
  · have htb := real_mem.2 ht
    have hne : deriv G t ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball g1 hinjG htb
    have hG := (g1.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt
    have hl : HasDerivAt (fun h : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) Complex.I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add (t : ℂ)
      simpa using this
    have hG' : HasDerivAt G (deriv G t) ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
      rw [show (t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = t by simp]; exact hG
    have h1 : HasDerivAt (fun h : ℝ => (G ((t : ℂ) + (h : ℂ) * Complex.I)).im) (deriv G t).re 0 := by
      have h2 := HasDerivAt.comp (h₂ := G) (h := fun h : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) (0 : ℝ) hG' hl
      have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      exact h3.congr_deriv (by simp)
    have hge : 0 ≤ (deriv G t).re := by
      have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono (0 : ℝ) (fun a (ha : 0 < a) => ha.ne') : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
      refine ge_of_tendsto h2 ?_
      have h3 : ∀ᶠ h : ℝ in 𝓝 0, (t : ℂ) + (h : ℂ) * Complex.I ∈ ball (x : ℂ) r :=
        (by fun_prop : Continuous fun h : ℝ => (t : ℂ) + (h : ℂ) * Complex.I).continuousAt.eventually (isOpen_ball.mem_nhds (by simpa using htb))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3] with h h0 hb
      have h0' : 0 < h := h0
      have h4 := hup _ hb (by simpa using h0')
      have h5 : (G ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0 := hre _ (by simpa using htb) (by simp)
      rw [slope_def_field, h5, sub_zero, sub_zero]
      exact (div_pos h4 h0').le
    refine lt_of_le_of_ne hge fun e => hne (Complex.ext e.symm (g4 t htb))

/-- **The argument of the derivative.** -/
theorem exists_turn (h : Good Υ x r) : ∃ A : ℂ → ℝ, ContinuousOn A (ball (x : ℂ) r) ∧ (∀ z ∈ ball (x : ℂ) r, ArgOf (A z) (deriv Υ z)) ∧
    ∀ t : ℝ, |t - x| < r → A t = 0 := by
  have hxB : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self h.cht.pos
  have hdd : ContinuousOn (deriv Υ) (ball (x : ℂ) r) := (h.cht.diff.deriv isOpen_ball).continuousOn
  obtain ⟨L, l1, l2⟩ := N29_5Fin.exists_log_convex (convex_ball (x : ℂ) r) isOpen_ball ⟨_, hxB⟩ hdd
    fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.cht.diff h.cht.inj hz
  have a1 : ∀ z ∈ ball (x : ℂ) r, ArgOf (L z).im (deriv Υ z) := fun z hz => N27_1Fin.argOf_im (l2 z hz)
  have hcL : ContinuousOn (fun z => (L z).im) (ball (x : ℂ) r) := Complex.continuous_im.comp_continuousOn l1
  have a0 : ∀ t : ℝ, |t - x| < r → ArgOf 0 (deriv Υ t) := fun t ht => by
    obtain ⟨d1, d2⟩ := h.der t ht
    have h1 := N27_1Fin.argOf_arg (w := deriv Υ t) fun e => by rw [e] at d1; exact lt_irrefl _ d1
    rwa [Complex.arg_eq_zero_iff.2 ⟨d1.le, d2⟩] at h1
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (a1 _ hxB) (a0 x (by simpa using h.cht.pos))
  refine ⟨fun z => (L z).im - n * fullTurn, hcL.sub continuousOn_const, fun z hz => ?_, fun t ht => ?_⟩
  · refine ⟨(a1 z hz).1, ?_⟩
    have e : cis ((L z).im - n * fullTurn) = cis (L z).im := by
      unfold fullTurn
      rw [show (L z).im - n * (2 * π) = (L z).im - 2 * π * n by ring, N21_1.cis_sub_int]
    rw [e]; exact (a1 z hz).2
  · have hI : IsPreconnected (Ioo (x - r) (x + r)) := isPreconnected_Ioo
    have hmI : ∀ t : ℝ, t ∈ Ioo (x - r) (x + r) ↔ |t - x| < r := fun t => by
      rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 := N29_1.connected_turn_constant hI (d := fun t : ℝ => (L t).im)
      (hcL.comp Complex.continuous_ofReal.continuousOn fun t ht => real_mem.2 ((hmI t).1 ht))
      (fun t ht => by
        obtain ⟨m, hm⟩ := N27_1Fin.argOf_diff (a1 t (real_mem.2 ((hmI t).1 ht))) (a0 t ((hmI t).1 ht))
        exact ⟨m, by simpa using hm⟩) ((hmI t).2 ht) ((hmI x).2 (by simpa using h.cht.pos))
    simp only at h1 ⊢
    rw [h1]; linarith

end IGBlueprint.Lib.N79_1Fed.Cha
