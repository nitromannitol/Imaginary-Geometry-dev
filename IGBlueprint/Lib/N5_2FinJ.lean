import IGBlueprint.Lib.N5_2FinB
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.StrongMarkovConcat
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Node 5.2, final assembly, part J: the symmetric coordinate of a pocket at a base point

* `koe σ ρ z = 4 ρ z / (1 - σ z)²`: the Koebe map; `koe σ ρ z + σ ρ = σ ρ ((1 + σ z)/(1 - σ z))²`, so
  the upper half of the disc with its diameter goes onto the upper half plane with the open ray of
  the sign `σ`, read from `σ ρ` (`koe_surj`); `sym_koe`;
* `Sym.comp`;
* `pocket_sym`: the chart of a pocket in the Koebe coordinate at a base point is the restriction of
  a symmetric map of the unit disc;
* `exists_pair`: a member of the countable family, and the change of coordinate to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint

/-! ### The Koebe map -/

/-- The Koebe map with the slit on the side opposite to `σ`. -/
def koe (σ ρ : ℝ) (z : ℂ) : ℂ := 4 * ρ * z / (1 - σ * z) ^ 2

section Koebe

variable {σ ρ : ℝ} (hσ : σ * σ = 1)

include hσ in
theorem norm_sign_mul (z : ℂ) : ‖(σ : ℂ) * z‖ = ‖z‖ := by
  have h : |σ| = 1 := by
    have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h, one_mul]

include hσ in
theorem koe_den {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (1 - σ * z : ℂ) ≠ 0 := by
  intro h
  have h1 : (σ * z : ℂ) = 1 := (sub_eq_zero.1 h).symm
  have h2 := norm_sign_mul hσ z
  rw [h1, norm_one] at h2
  have := mem_ball_zero_iff.1 hz
  linarith

include hσ in
theorem koe_add {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    koe σ ρ z + ((σ * ρ : ℝ) : ℂ) = ((σ * ρ : ℝ) : ℂ) * ((1 + σ * z) / (1 - σ * z)) ^ 2 := by
  have h := koe_den hσ hz
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  unfold koe
  push_cast
  have h2 : (1 - σ * z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 h
  rw [div_pow, ← mul_div_assoc, div_add' _ _ _ h2, div_left_inj' h2]
  linear_combination (-4 * z * (ρ : ℂ)) * hσ'

/-- The Cayley map has positive real part on the disc. -/
theorem cayley_re {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((1 + w) / (1 - w)).re := by
  have h1 : (1 - w) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hw
    exact lt_irrefl _ hw
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h1
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  have h3 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  nlinarith

theorem cayley_im {w : ℂ} (hw : ‖w‖ < 1) : ∃ c > 0, ((1 + w) / (1 - w)).im = c * w.im := by
  have h1 : (1 - w) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hw
    exact lt_irrefl _ hw
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h1
  refine ⟨2 / Complex.normSq (1 - w), by positivity, ?_⟩
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  field_simp
  ring

include hσ in
theorem koe_im (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ c > 0, (koe σ ρ z).im = c * z.im := by
  have hw : ‖(σ : ℂ) * z‖ < 1 := by rw [norm_sign_mul hσ]; exact mem_ball_zero_iff.1 hz
  obtain ⟨c, hc, hci⟩ := cayley_im hw
  have hr := cayley_re hw
  refine ⟨2 * ρ * ((1 + σ * z) / (1 - σ * z)).re * c, by positivity, ?_⟩
  have h1 : (koe σ ρ z).im = (koe σ ρ z + ((σ * ρ : ℝ) : ℂ)).im := by simp
  rw [h1, koe_add hσ hz, Complex.im_ofReal_mul, sq, Complex.mul_im, hci, Complex.im_ofReal_mul]
  linear_combination (2 * ρ * ((1 + σ * z) / (1 - σ * z)).re * c * z.im) * hσ

include hσ in
theorem sym_koe (hρ : 0 < ρ) : Sym 1 (koe σ ρ) where
  pos := one_pos
  diff := by
    intro z hz
    have h : ((1 - σ * z) ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (koe_den hσ hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold koe
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) h
  inj := by
    intro z hz z' hz' he
    have h1 := koe_add (ρ := ρ) hσ hz
    have h2 := koe_add (ρ := ρ) hσ hz'
    have h0 : ((σ * ρ : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (mul_ne_zero (fun h => ?_) hρ.ne')
      rw [h, zero_mul] at hσ
      exact zero_ne_one hσ
    rw [he, h2] at h1
    have h3 := mul_left_cancel₀ h0 h1
    have hw : ‖(σ : ℂ) * z‖ < 1 := by rw [norm_sign_mul hσ]; exact mem_ball_zero_iff.1 hz
    have hw' : ‖(σ : ℂ) * z'‖ < 1 := by rw [norm_sign_mul hσ]; exact mem_ball_zero_iff.1 hz'
    have r1 := cayley_re hw
    have r2 := cayley_re hw'
    have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · rw [div_eq_div_iff (koe_den hσ hz') (koe_den hσ hz)] at h4
      have h5 : (σ : ℂ) * z = σ * z' := by linear_combination (-1 / 2) * h4
      calc z = σ * (σ * z) := by rw [← mul_assoc, hσ', one_mul]
        _ = σ * (σ * z') := by rw [h5]
        _ = z' := by rw [← mul_assoc, hσ', one_mul]
    · have := congrArg Complex.re h4
      rw [Complex.neg_re] at this
      linarith
  real := by
    intro x hx
    obtain ⟨c, -, h⟩ := koe_im hσ hρ (Sym.mem_ball_real.2 hx)
    rw [h, Complex.ofReal_im, mul_zero]
  up := by
    intro z hz hi
    obtain ⟨c, hc, h⟩ := koe_im hσ hρ hz
    rw [h]
    exact mul_pos hc hi
  zero := by simp [koe]

include hσ in
/-- **The Koebe map is onto** the half plane with the open ray of the sign `σ`. -/
theorem koe_surj (hρ : 0 < ρ) {ζ : ℂ} (hζ : 0 < ζ.im ∨ ζ.im = 0 ∧ 0 < σ * ζ.re) :
    ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ koe σ ρ z + ((σ * ρ : ℝ) : ℂ) = ζ := by
  have hσ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at hσ; exact zero_ne_one hσ
  have hx : σ * ρ ≠ 0 := mul_ne_zero hσ0 hρ.ne'
  have h0 : ((σ * ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = ζ / ((σ * ρ : ℝ) : ℂ) :=
    IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hs' : ((σ * ρ : ℝ) : ℂ) * s ^ 2 = ζ := by rw [hs]; field_simp
  -- the real part does not vanish
  have hre : s.re ≠ 0 := by
    intro h
    have e : s ^ 2 = ((-(s.im ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [sq, h]
      · simp [sq, h]
    rw [e, ← Complex.ofReal_mul] at hs'
    rcases hζ with h1 | ⟨-, h1⟩
    · rw [← hs', Complex.ofReal_im] at h1
      exact lt_irrefl _ h1
    · rw [← hs', Complex.ofReal_re] at h1
      have h2 : σ * (σ * ρ * -(s.im ^ 2)) = -(ρ * s.im ^ 2) := by
        linear_combination (-(ρ * s.im ^ 2)) * hσ
      rw [h2] at h1
      have : 0 ≤ ρ * s.im ^ 2 := by positivity
      linarith
  obtain ⟨t, ht, hts⟩ : ∃ t : ℂ, 0 < t.re ∧ t ^ 2 = s ^ 2 := by
    rcases lt_or_gt_of_ne hre with h | h
    · exact ⟨-s, by simpa using h, by ring⟩
    · exact ⟨s, h, rfl⟩
  have hd : (t + 1 : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  set z : ℂ := σ * ((t - 1) / (t + 1)) with hz
  have hσz : (σ : ℂ) * z = (t - 1) / (t + 1) := by rw [hz, ← mul_assoc, hσ', one_mul]
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz, norm_sign_mul hσ, norm_div, div_lt_one (norm_pos_iff.2 hd)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  have hk : koe σ ρ z + ((σ * ρ : ℝ) : ℂ) = ζ := by
    rw [koe_add hσ hzb, hσz]
    have e : (1 + (t - 1) / (t + 1)) / (1 - (t - 1) / (t + 1)) = t := by
      have h2 : (1 - (t - 1) / (t + 1) : ℂ) = 2 / (t + 1) := by field_simp; ring
      have h3 : (1 + (t - 1) / (t + 1) : ℂ) = 2 * t / (t + 1) := by field_simp; ring
      rw [h2, h3]
      field_simp
    rw [e, hts]
    exact hs'
  refine ⟨z, hzb, ?_, hk⟩
  obtain ⟨c, hc, hci⟩ := koe_im (ρ := ρ) hσ hρ hzb
  have h1 : (koe σ ρ z).im = ζ.im := by rw [← hk]; simp
  have h2 : 0 ≤ ζ.im := by rcases hζ with h | ⟨h, -⟩ <;> linarith
  rw [← h1, hci] at h2
  exact nonneg_of_mul_nonneg_right h2 hc

end Koebe

theorem Sym.comp {R : ℝ} {T K : ℂ → ℂ} (hK : Sym 1 K) (hT : Sym R T)
    (hm : ∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1) : Sym R (fun z => K (T z)) where
  pos := hT.pos
  diff := hK.diff.comp hT.diff hm
  inj := hK.inj.comp hT.inj hm
  real x hx := by
    have h := hm x (Sym.mem_ball_real.2 hx)
    rw [hT.real_eq hx] at h ⊢
    exact hK.real _ (Sym.mem_ball_real.1 h)
  up z hz hi := hK.up _ (hm z hz) (hT.up z hz hi)
  zero := by rw [hT.zero, hK.zero]

theorem Sym.nonneg {R : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R)
    (h : 0 ≤ z.im) : 0 ≤ (Q z).im := by
  rcases h.eq_or_lt with h | h
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [e] at hz ⊢
    exact (hQ.real _ (Sym.mem_ball_real.1 hz)).ge
  · exact (hQ.up z hz h).le

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-! ### The chart of a pocket -/

/-- The upper half plane with the open side ray. -/
def openSide (s : Side) : Set ℂ := {ζ | 0 < ζ.im ∨ ζ.im = 0 ∧ 0 < s.sign * ζ.re}

theorem openSide_closure {s : Side} {ζ : ℂ} (h : ζ ∈ openSide s) : pt ζ ∈ closure half := by
  have h0 : 0 ≤ ζ.im := by rcases h with h | ⟨h, -⟩ <;> linarith
  exact N6_1.pt_mem_closure_half' h0

theorem pocket_finite {p : Pocket} {c : Curve} (hp : p.ofChord c) {ζ : ℂ}
    (h : ζ ∈ openSide p.side) : p.chart (pt ζ) = pt (localCoord p.chart ζ) := by
  obtain ⟨-, -, hm, -, hS⟩ := N5_2L.pocket_chart hp
  rcases h with h | ⟨h, h'⟩
  · obtain ⟨w, -, hw⟩ := hm (show pt ζ ∈ half from ⟨ζ, h, rfl⟩)
    show p.chart (pt ζ) = pt (value (p.chart (pt ζ)))
    rw [← hw]
    rfl
  · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    have h1 := hS ζ.re h'
    show p.chart (pt ζ) = pt (value (p.chart (pt ζ)))
    rw [e]
    have h2 : p.chart (pt ((ζ.re : ℝ) : ℂ)) = realPt (p.atReal ζ.re) := h1
    rw [h2]
    rfl

theorem continuousOn_localCoord {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    ContinuousOn (localCoord p.chart) (openSide p.side) := by
  obtain ⟨hc, -, -, -, -⟩ := N5_2L.pocket_chart hp
  intro ζ hζ
  have h1 : ContinuousWithinAt (fun z : ℂ => p.chart (pt z)) (openSide p.side) ζ :=
    (hc (pt ζ) (openSide_closure hζ)).comp OnePoint.continuous_coe.continuousWithinAt
      fun z hz => openSide_closure hz
  have h2 : ContinuousWithinAt (fun z : ℂ => pt (localCoord p.chart z)) (openSide p.side) ζ :=
    h1.congr (fun z hz => (pocket_finite hp hz).symm) (pocket_finite hp hζ).symm
  exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff
    (f := localCoord p.chart)).2 h2

/-- The Koebe coordinate at a base point stays in the open side. -/
theorem koe_mem {s : Side} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hi : 0 ≤ z.im) :
    koe s.sign ρ z + ((s.sign * ρ : ℝ) : ℂ) ∈ openSide s := by
  have hσ := sign_sq s
  rcases hi.eq_or_lt with h | h
  · right
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    have h1 : (koe s.sign ρ z).im = 0 := by
      rw [e] at hz ⊢
      exact (sym_koe hσ hρ).real _ (Sym.mem_ball_real.1 hz)
    refine ⟨by simp [h1], ?_⟩
    rw [koe_add hσ hz, Complex.re_ofReal_mul]
    have hw : ‖(s.sign : ℂ) * z‖ < 1 := by rw [norm_sign_mul hσ]; exact mem_ball_zero_iff.1 hz
    obtain ⟨c, -, hci⟩ := cayley_im hw
    have hr := cayley_re hw
    have h2 : ((1 + s.sign * z) / (1 - s.sign * z)).im = 0 := by
      rw [hci, Complex.im_ofReal_mul, ← h, mul_zero, mul_zero]
    have h3 : s.sign * (s.sign * ρ) = ρ := by rw [← mul_assoc, hσ, one_mul]
    rw [sq, Complex.mul_re, h2, mul_zero, sub_zero, ← mul_assoc, h3]
    positivity
  · left
    have := (sym_koe hσ hρ).up z hz h
    simpa using this

/-- **The chart of a pocket in the Koebe coordinate at a base point.** -/
theorem pocket_sym {p : Pocket} {c : Curve} (hp : p.ofChord c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : ℂ → ℂ, Sym 1 F ∧ ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im →
      localCoord p.chart (koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ)) =
        F z + (p.atReal (p.side.sign * ρ) : ℂ) := by
  have hσ := sign_sq p.side
  set x₀ : ℝ := p.side.sign * ρ with hx₀
  set K := koe p.side.sign ρ with hK
  have hKs : Sym 1 K := sym_koe hσ hρ
  have hf := N4_5J.pocket_facts hp
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  set χ : ℂ → ℂ := fun z => localCoord p.chart (K z + (x₀ : ℂ)) - (p.atReal x₀ : ℂ) with hχ
  have hup : MapsTo (fun z => K z + (x₀ : ℂ)) (QuantumZipper.H ∩ ball 0 1) QuantumZipper.H := by
    intro z hz
    have h1 := hKs.up z hz.2 hz.1
    show (0 : ℝ) < (K z + (x₀ : ℂ)).im
    simpa using h1
  have hray : x₀ ∈ p.side.ray := by
    show 0 < p.side.sign * (p.side.sign * ρ)
    rw [← mul_assoc, hσ, one_mul]
    exact hρ
  have hreal : ∀ x ∈ p.side.ray, localCoord p.chart (x : ℂ) = (p.atReal x : ℂ) := by
    intro x hx
    have h1 : p.chart (pt (x : ℂ)) = realPt (p.atReal x) := hS x hx
    show value (p.chart (pt (x : ℂ))) = _
    rw [h1]
    rfl
  have hreal' : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 → (χ z).im = 0 := by
    intro z hz h
    rcases koe_mem (s := p.side) hρ hz h.ge with h1 | ⟨h1, h2⟩
    · exfalso
      have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [e] at hz h1
      have h3 := hKs.real _ (Sym.mem_ball_real.1 hz)
      rw [Complex.add_im, Complex.ofReal_im, add_zero] at h1
      exact h1.ne' h3
    · set ζ := koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ) with hζ
      have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
      show (localCoord p.chart ζ - (p.atReal x₀ : ℂ)).im = 0
      rw [e, hreal _ h2]
      simp
  obtain ⟨G, hGd, hGi, hGe⟩ := N4_5U.exists_univalent_reflection (ψ := χ) (R := 1)
    ((hf.1.comp ((hKs.diff.mono inter_subset_right).add_const _) hup).sub_const _)
    (fun z hz z' hz' he => hKs.inj hz.2 hz'.2
      (add_right_cancel (hf.2.2.1 (hup hz) (hup hz') (sub_left_injective he))))
    (fun z hz => by
      have h1 : (0 : ℝ) < (localCoord p.chart (K z + (x₀ : ℂ))).im := hf.2.1 (hup hz)
      show (0 : ℝ) < (χ z).im
      simpa [hχ] using h1)
    (((continuousOn_localCoord hp).comp ((hKs.diff.continuousOn.mono inter_subset_right).add
      continuousOn_const) fun z hz => koe_mem hρ hz.2 hz.1).sub continuousOn_const) hreal'
  refine ⟨G, ⟨one_pos, hGd, hGi, fun x hx => ?_, fun z hz hi => ?_, ?_⟩, fun z hz hi => ?_⟩
  · have hx' := Sym.mem_ball_real.2 hx
    rw [hGe ⟨(Complex.ofReal_im x).ge, hx'⟩]
    exact hreal' _ hx' (Complex.ofReal_im x)
  · rw [hGe ⟨hi.le, hz⟩]
    have h1 : (0 : ℝ) < (localCoord p.chart (K z + (x₀ : ℂ))).im := hf.2.1 (hup ⟨hi, hz⟩)
    simpa [hχ] using h1
  · rw [hGe ⟨show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl, mem_ball_self one_pos⟩]
    show localCoord p.chart (K 0 + (x₀ : ℂ)) - (p.atReal x₀ : ℂ) = 0
    rw [hKs.zero, zero_add, hreal _ hray, sub_self]
  · rw [hGe ⟨hi, hz⟩]
    show _ = localCoord p.chart (K z + (x₀ : ℂ)) - (p.atReal x₀ : ℂ) + (p.atReal x₀ : ℂ)
    rw [sub_add_cancel]

/-- **A member of a countable dense family and the change of coordinate to it.** -/
theorem exists_pair {q : ℕ → ℂ → ℂ} {r₃ : ℝ} (hq : ∀ n, Sym 1 (q n))
    (hd : ∀ F : ℂ → ℂ, Sym 1 F → ∀ ε > 0, ∃ n, ∀ z ∈ closedBall (0 : ℂ) r₃, ‖q n z - F z‖ < ε)
    {F : ℂ → ℂ} (hF : Sym 1 F) {ρ r₁ : ℝ} (h0 : 0 < ρ) (h1 : ρ < r₁) (h3 : r₁ < r₃) (hr : r₃ < 1) :
    ∃ n T R, r₃ < R ∧ R ≤ 1 ∧ Sym R T ∧
      (∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = q n z) ∧
      ∀ w ∈ closedBall (0 : ℂ) ρ, ∃ z ∈ ball (0 : ℂ) r₁, T z = w := by
  obtain ⟨ε, hε, hsq⟩ := squeeze hF h0 h1 h3 hr
  obtain ⟨n, hn⟩ := hd F hF ε hε
  obtain ⟨s1, s2⟩ := hsq (q n) (hq n) hn
  obtain ⟨T, R, hR, hR1, hT, hTF⟩ := exists_transition hF (hq n) ((h0.trans h1).trans h3) hr s2
  refine ⟨n, T, R, hR, hR1, hT, hTF, fun w hw => ?_⟩
  obtain ⟨z, hz, he⟩ := s1 (mem_image_of_mem F hw)
  have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball (h3.trans hR).le hz
  refine ⟨z, hz, hF.inj (hTF z hzR).1 (closedBall_subset_ball ((h1.trans h3).trans hr) hw) ?_⟩
  rw [(hTF z hzR).2, he]

end IGBlueprint.Lib.N5_2Fin
