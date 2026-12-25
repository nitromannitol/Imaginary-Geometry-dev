import MoT.S03A1AA

/-!
# A1a, part B: the two-point estimates on the good event

On the good event `{V_t ≤ τ}` the product of two Wick exponentials has mean at most `big`; if the
covariances of the two exponents at `t` differ by at most `C δ`, the means differ by at most
`const · δ · big`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

/-- The bound for the second moment on the good event `V ≤ τ`; `q = l L`. -/
def big (c C q τ : ℝ) : ℝ := Real.exp (c * τ - c ^ 2 * q / 2 + 5 / 2 * c ^ 2 * C)

theorem big_pos (c C q τ : ℝ) : 0 < big c C q τ := Real.exp_pos _

/-- `|e^x - e^y| ≤ d e^d e^y` if `|x - y| ≤ d`. -/
theorem exp_diff {x y d : ℝ} (h : |x - y| ≤ d) : |Real.exp x - Real.exp y| ≤ d * Real.exp d * Real.exp y := by
  have e : Real.exp x - Real.exp y = (Real.exp (x - y) - 1) * Real.exp y := by
    rw [sub_mul, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos y)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  have h2 : Real.exp d - 1 ≤ d * Real.exp d := by
    have := Real.add_one_le_exp (-d)
    have h3 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos d]
  have h4 := abs_le.1 h
  rw [abs_le]
  constructor
  · have := Real.add_one_le_exp (x - y)
    have h5 : d ≤ d * Real.exp d := le_mul_of_one_le_right hd (Real.one_le_exp hd)
    linarith
  · have : Real.exp (x - y) ≤ Real.exp d := Real.exp_le_exp.2 h4.2
    linarith

variable {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : I → Ω → ℝ}

/-- The mean of `wick a · wick b` on `{V_v ≤ τ, V_w ≤ τ}`. -/
def phi (c τ : ℝ) (P : Measure Ω) (X : I → Ω → ℝ) (a b v w : I) : ℝ :=
  ∫ ω, {ω | X v ω ≤ τ ∧ X w ω ≤ τ}.indicator (fun ω => wick c P (X a) ω * wick c P (X b) ω) ω ∂P

variable (hX : IsGaussianProcess X P) (hm : ∀ i, Measurable (X i)) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
include hX hm h0

omit hX hm h0 in
/-- `e^{c² p} P(V_v ≤ y) ≤ big`. -/
theorem core_le {c C q τ p : ℝ} (a b v : I) (hp : p ≤ cov[X v, X b; P] + C)
    (hvv : cov[X v, X v; P] ≤ q + C) (hva : q - C ≤ cov[X v, X a; P]) :
    Real.exp (c ^ 2 * p) * Real.exp (c * (τ - c * (cov[X v, X a; P] + cov[X v, X b; P])) +
      c ^ 2 * cov[X v, X v; P] / 2) ≤ big c C q τ := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg c), mul_le_mul_of_nonneg_left hvv (sq_nonneg c),
    mul_le_mul_of_nonneg_left hva (sq_nonneg c)]

omit hX hm h0 in
theorem phi_nonneg (c τ : ℝ) (a b v w : I) : 0 ≤ phi c τ P X a b v w :=
  integral_nonneg fun ω => indicator_nonneg (fun _ _ => (mul_pos (wick_pos _ _ _) (wick_pos _ _ _)).le) ω

theorem phi_le {c C q τ : ℝ} (hc : 0 ≤ c) (a b v w : I)
    (hp : cov[X a, X b; P] ≤ cov[X v, X b; P] + C)
    (hvv : cov[X v, X v; P] ≤ q + C) (hva : q - C ≤ cov[X v, X a; P]) :
    phi c τ P X a b v w ≤ big c C q τ := by
  have := hX.isProbabilityMeasure
  rw [phi, two_point hX hm h0]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (core_le a b v hp hvv hva)
  exact (measureReal_mono fun ω h => h.1).trans (tail_le hX hm h0 v hc _)

/-- **The four-point cancellation, one half**: replacing `a` by `a'` changes little. -/
theorem phi_diff {c C q τ δ : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a a' b v w : I)
    (hp : cov[X a', X b; P] ≤ cov[X v, X b; P] + C) (hp' : cov[X a', X b; P] ≤ cov[X w, X a'; P] + C)
    (hvv : cov[X v, X v; P] ≤ q + C) (hww : cov[X w, X w; P] ≤ q + C) (h1 : 1 ≤ cov[X w, X w; P])
    (hva : q - C ≤ cov[X v, X a'; P]) (hwb : q - C ≤ cov[X w, X b; P])
    (he : cov[X v, X a; P] = cov[X v, X a'; P])
    (hd : |cov[X a, X b; P] - cov[X a', X b; P]| ≤ C * δ)
    (hd' : |cov[X w, X a; P] - cov[X w, X a'; P]| ≤ C * δ) :
    |phi c τ P X a b v w - phi c τ P X a' b v w| ≤
      (c ^ 2 + c) * C * Real.exp (c ^ 2 * C) * δ * big c C q τ := by
  have := hX.isProbabilityMeasure
  rw [phi, phi, two_point hX hm h0, two_point hX hm h0, he]
  set p := cov[X a, X b; P]
  set p' := cov[X a', X b; P]
  set y := τ - c * (cov[X v, X a'; P] + cov[X v, X b; P]) with hy
  set z := τ - c * (cov[X w, X a; P] + cov[X w, X b; P]) with hz
  set z' := τ - c * (cov[X w, X a'; P] + cov[X w, X b; P]) with hz'
  have hB := big_pos c C q τ
  have hCδ : C * δ ≤ C := mul_le_of_le_one_right hC hδ1
  have hCδ0 : 0 ≤ C * δ := mul_nonneg hC hδ0
  -- the exponent
  have k1 : |Real.exp (c ^ 2 * p) - Real.exp (c ^ 2 * p')| ≤
      c ^ 2 * (C * δ) * Real.exp (c ^ 2 * C) * Real.exp (c ^ 2 * p') := by
    have h2 : |c ^ 2 * p - c ^ 2 * p'| ≤ c ^ 2 * (C * δ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg c)]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg c)
    refine (exp_diff h2).trans ?_
    have h3 : Real.exp (c ^ 2 * (C * δ)) ≤ Real.exp (c ^ 2 * C) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hCδ (sq_nonneg c))
    gcongr
  have q1 : Real.exp (c ^ 2 * p') * P.real {ω | X v ω ≤ y ∧ X w ω ≤ z} ≤ big c C q τ :=
    le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono fun ω h => h.1).trans
      (tail_le hX hm h0 v hc _)) (Real.exp_pos _).le) (core_le a' b v hp hvv hva)
  -- the window
  have k2 : Real.exp (c ^ 2 * p') *
      |P.real {ω | X v ω ≤ y ∧ X w ω ≤ z} - P.real {ω | X v ω ≤ y ∧ X w ω ≤ z'}| ≤
      c * (C * δ) * Real.exp (c ^ 2 * C) * big c C q τ := by
    have hzz : |z - z'| ≤ c * (C * δ) := by
      have : z - z' = c * -(cov[X w, X a; P] - cov[X w, X a'; P]) := by rw [hz, hz']; ring
      rw [this, abs_mul, abs_of_nonneg hc, abs_neg]
      exact mul_le_mul_of_nonneg_left hd' hc
    have hzz' := abs_le.1 hzz
    have hmono : |P.real {ω | X v ω ≤ y ∧ X w ω ≤ z} - P.real {ω | X v ω ≤ y ∧ X w ω ≤ z'}| ≤
        P.real {ω | min z z' < X w ω ∧ X w ω ≤ max z z'} := by
      have hu : ∀ z₁ z₂ : ℝ, P.real {ω | X v ω ≤ y ∧ X w ω ≤ z₁} - P.real {ω | X v ω ≤ y ∧ X w ω ≤ z₂} ≤
          P.real {ω | min z₁ z₂ < X w ω ∧ X w ω ≤ max z₁ z₂} := by
        intro z₁ z₂
        rw [sub_le_iff_le_add]
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω h
        by_cases h2 : X w ω ≤ z₂
        · exact Or.inr ⟨h.1, h2⟩
        · exact Or.inl ⟨(min_le_right _ _).trans_lt (not_le.1 h2), h.2.trans (le_max_left _ _)⟩
      rw [abs_le]
      refine ⟨?_, hu z z'⟩
      have := hu z' z
      rw [min_comm, max_comm] at this
      linarith
    have hw := window_le hX hm h0 w h1 hc (min_le_max (a := z) (b := z'))
    have hlen : max z z' - min z z' ≤ c * (C * δ) := by
      rw [max_sub_min_eq_abs, abs_sub_comm]; exact hzz
    have hmax : max z z' ≤ z' + c * C := by
      refine max_le ?_ (by nlinarith)
      have := mul_le_mul_of_nonneg_left hCδ hc
      linarith [hzz'.2]
    have hE : Real.exp (c ^ 2 * p') * Real.exp (c * max z z' + c ^ 2 * cov[X w, X w; P] / 2) ≤
        Real.exp (c ^ 2 * C) * big c C q τ := by
      have h5 := core_le (c := c) (τ := τ) b a' w hp' hww hwb
      rw [add_comm (cov[X w, X b; P])] at h5
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hmax hc]
    calc _ ≤ Real.exp (c ^ 2 * p') * ((c * (C * δ)) *
            Real.exp (c * max z z' + c ^ 2 * cov[X w, X w; P] / 2)) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans (hw.trans ?_)) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le
      _ = (c * (C * δ)) * (Real.exp (c ^ 2 * p') *
            Real.exp (c * max z z' + c ^ 2 * cov[X w, X w; P] / 2)) := by ring
      _ ≤ (c * (C * δ)) * (Real.exp (c ^ 2 * C) * big c C q τ) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hc hCδ0)
      _ = _ := by ring
  set Q := P.real {ω | X v ω ≤ y ∧ X w ω ≤ z}
  set Q' := P.real {ω | X v ω ≤ y ∧ X w ω ≤ z'}
  have hQ : 0 ≤ Q := measureReal_nonneg
  calc |Real.exp (c ^ 2 * p) * Q - Real.exp (c ^ 2 * p') * Q'|
      = |(Real.exp (c ^ 2 * p) - Real.exp (c ^ 2 * p')) * Q + Real.exp (c ^ 2 * p') * (Q - Q')| := by
        congr 1; ring
    _ ≤ |Real.exp (c ^ 2 * p) - Real.exp (c ^ 2 * p')| * Q + Real.exp (c ^ 2 * p') * |Q - Q'| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hQ, abs_of_pos (Real.exp_pos _)]
    _ ≤ c ^ 2 * (C * δ) * Real.exp (c ^ 2 * C) * big c C q τ +
          c * (C * δ) * Real.exp (c ^ 2 * C) * big c C q τ := by
        refine add_le_add ((mul_le_mul_of_nonneg_right k1 hQ).trans ?_) k2
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left q1 (by positivity)
    _ = _ := by ring

end MoT.S03A1A
