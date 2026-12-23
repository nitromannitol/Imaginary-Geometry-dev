import IGBlueprint.Lib.N67_1FinSlt

/-!
# Node 67.1: the coordinate change between two walks with exchanged targets

`Tip.mob`: the chart at a real tip after a change of the point at infinity. `exists_cross`: `fA`, `fB` are charts of slit domains with tips `x` and `-1/x`, and
the slits agree under `ζ ↦ -1/ζ` in the disc of radius `ρ` around `y`. Then close to the tip there is a coordinate change `P` with `fB ∘ P = -1/fA`. The point which is
at infinity for one of the two targets may lie anywhere on the boundary of the other domain; so both domains are first moved to a plane in which a point `q` just ahead
of the tip is at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

variable {c d q p r : ℝ} {T T' : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

/-- The point `p` of the free ray which goes to a free point ahead of the tip. -/
theorem Tip.exists_pre {σ : Side} {y : ℝ} (h : Tip r σ T y f θ) (hq : 0 < σ.sign * (q - y)) :
    ∃ p : ℝ, p ∈ σ.ray ∧ f p = q ∧ (q : ℂ) ∉ T ∧ 0 < p * (q - r) ∧ p ≠ 0 := by
  obtain ⟨s, hs, h1⟩ := h.pos_surj hq
  have hp := ray_of σ hs
  have h2 : (f ((σ.sign * s : ℝ) : ℂ)).re = q := by
    have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
    have := mul_left_cancel₀ hσ h1; linarith
  have h3 : f ((σ.sign * s : ℝ) : ℂ) = q := by rw [real_of (h.im_ray hp), h2]
  have h4 := h.side
  have h5 : 0 < σ.sign * (q - r) := by linarith
  refine ⟨σ.sign * s, hp, h3, h3 ▸ h.free _ hp, ?_, fun h6 => ?_⟩
  · have : σ.sign * s * (q - r) = s * (σ.sign * (q - r)) := by ring
    rw [this]; exact mul_pos hs h5
  · rw [h6] at hp; exact absurd (show (0 : ℝ) < σ.sign * 0 from hp) (by simp)

theorem Tip.mob {σ : Side} {y : ℝ} (h : Tip r σ T y f θ) (hy : 0 < σ.sign * (q - y)) (hp : p ∈ σ.ray) (hq : f p = q) (hd : 0 < d)
    (hT' : IsClosed T') (hTT : ∀ ζ : ℂ, ζ ≠ q → (jp c d q ζ ∈ T' ↔ ζ ∈ T)) :
    Tip (c - d / (r - q)) σ T' (c - d / (y - q)) (mf c d q p f) (ma q p f θ) := by
  have hp0 : p ≠ 0 := fun h6 => by rw [h6] at hp; exact absurd (show (0 : ℝ) < σ.sign * 0 from hp) (by simp)
  have hp' : 0 < σ.sign * p := hp
  have h4 := h.side
  have h5 : 0 < σ.sign * (q - r) := by linarith
  have hr : 0 < p * (q - r) := by have := mul_pos hp' h5; have h6 : σ.sign * p * (σ.sign * (q - r)) = p * (q - r) := by
                                    linear_combination (p * (q - r)) * sign_sq σ
                                  rwa [h6] at this
  have hqT : (q : ℂ) ∉ T := hq ▸ h.free p hp
  have h1 := Slit.mob (c := c) h.toSlit hq hqT hp0 hd hr hT' hTT
  rw [jp_real] at h1
  have hyq : y - q ≠ 0 := fun h6 => by rw [show q - y = 0 by linarith, mul_zero] at hy; exact lt_irrefl _ hy
  have hrq : r - q ≠ 0 := fun h6 => by rw [show q - r = 0 by linarith, mul_zero] at h5; exact lt_irrefl _ h5
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · have h6 : σ.sign * (c - d / (y - q) - (c - d / (r - q))) =
        d * (σ.sign * (y - r)) * ((σ.sign * (q - y)) * (σ.sign * (q - r))) / ((y - q) ^ 2 * (r - q) ^ 2) := by
      cases σ <;> simp only [Side.sign] <;> field_simp <;> ring
    rw [h6]
    have h7 : 0 < (y - q) ^ 2 * (r - q) ^ 2 := by positivity
    exact div_pos (mul_pos (mul_pos hd h4) (mul_pos hy h5)) h7
  · have hx' : 0 < σ.sign * x := hx
    have hxp : 0 < σ.sign * (x + p) := by linarith
    have hne : x + p ≠ 0 := fun h6 => by rw [h6, mul_zero] at hxp; exact lt_irrefl _ hxp
    have hxC : (x : ℂ) ≠ ((-p : ℝ) : ℂ) := fun h1 => hne (by have := Complex.ofReal_injective h1; linarith)
    rw [mf_of hxC, hTT _ (out_ne h.toSlit hq hqT hp0 (real_mem x) hxC), np_real]
    refine h.free _ ?_
    show 0 < σ.sign * (p * x / (x + p))
    have h6 : σ.sign * (p * x / (x + p)) = (σ.sign * p) * (σ.sign * x) / (σ.sign * (x + p)) := by
      have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
      field_simp
    rw [h6]; positivity

theorem jp_side {σ : Side} {y : ℝ} (hd : 0 < d) (hy : 0 < σ.sign * (q - y)) (hr : 0 < σ.sign * (y - r)) :
    0 < σ.sign * (c - d / (y - q) - (c - d / (r - q))) := by
  have h5 : 0 < σ.sign * (q - r) := by linarith
  have hyq : y - q ≠ 0 := fun h6 => by rw [show q - y = 0 by linarith, mul_zero] at hy; exact lt_irrefl _ hy
  have hrq : r - q ≠ 0 := fun h6 => by rw [show q - r = 0 by linarith, mul_zero] at h5; exact lt_irrefl _ h5
  have h6 : σ.sign * (c - d / (y - q) - (c - d / (r - q))) =
      d * (σ.sign * (y - r)) * ((σ.sign * (q - y)) * (σ.sign * (q - r))) / ((y - q) ^ 2 * (r - q) ^ 2) := by
    cases σ <;> simp only [Side.sign] <;> field_simp <;> ring
  rw [h6]
  have h7 : 0 < (y - q) ^ 2 * (r - q) ^ 2 := by positivity
  exact div_pos (mul_pos (mul_pos hd hr) (mul_pos hy h5)) h7

/-- The slit in the new plane, with the new image of infinity. -/
def newSet (c d q : ℝ) (T : Set ℂ) : Set ℂ := {z | z = c ∨ (q : ℂ) - d / (z - c) ∈ T}

theorem newSet_closed (hT : IsClosed T) : IsClosed (newSet c d q T) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have h1 : z ≠ c := fun h => hz (Or.inl h)
  have h2 : (q : ℂ) - d / (z - c) ∉ T := fun h => hz (Or.inr h)
  have h3 : ContinuousAt (fun z : ℂ => (q : ℂ) - d / (z - c)) z := by
    have := sub_ne_zero.2 h1
    fun_prop (disch := assumption)
  filter_upwards [isOpen_ne.mem_nhds h1, h3.eventually (hT.isOpen_compl.mem_nhds h2)] with w hw hw'
  exact fun h => h.elim hw hw'

theorem jp_back (hd : d ≠ 0) {ζ : ℂ} (h : ζ ≠ q) : jp c d q ζ ≠ c ∧ (q : ℂ) - d / (jp c d q ζ - c) = ζ := by
  have h1 := sub_ne_zero.2 h
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have h2 : jp c d q ζ - c = -(d / (ζ - q)) := by unfold jp; ring
  refine ⟨fun h3 => ?_, ?_⟩
  · rw [h3, sub_self] at h2
    exact div_ne_zero hd' h1 (by linear_combination h2)
  · rw [h2]; field_simp; ring

theorem newSet_iff (hd : d ≠ 0) (ζ : ℂ) (h : ζ ≠ q) : jp c d q ζ ∈ newSet c d q T ↔ ζ ∈ T := by
  obtain ⟨h1, h2⟩ := jp_back (c := c) hd h
  show (jp c d q ζ = c ∨ (q : ℂ) - d / (jp c d q ζ - c) ∈ T) ↔ _
  rw [h2]; exact or_iff_right h1

/-! ### Discs -/

/-- The image of a disc under `jp 0 1 q` is a disc. -/
theorem jp_ball {y ρ : ℝ} (hρ : 0 < ρ) (hD : ρ < |q - y|) {ζ : ℂ} (h : ζ ≠ q) :
    jp 0 1 q ζ ∈ ball (((q - y) / ((q - y) ^ 2 - ρ ^ 2) : ℝ) : ℂ) (ρ / ((q - y) ^ 2 - ρ ^ 2)) ↔ ζ ∈ ball (y : ℂ) ρ := by
  set D := q - y with hD'
  have hE : 0 < D ^ 2 - ρ ^ 2 := by
    have := sq_lt_sq.2 (show |ρ| < |D| by rwa [abs_of_pos hρ]); linarith
  set u := ζ - y with hu
  have hn : (D : ℂ) - u ≠ 0 := by
    rw [hu, hD']; push_cast; intro h1; exact h (by linear_combination -h1)
  have hEC : ((D ^ 2 - ρ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
  have h1 : jp 0 1 q ζ - ((D / (D ^ 2 - ρ ^ 2) : ℝ) : ℂ) = ((D : ℂ) * u - ρ ^ 2) / ((D - u) * ((D ^ 2 - ρ ^ 2 : ℝ) : ℂ)) := by
    have h2 : ζ - q = -((D : ℂ) - u) := by rw [hu, hD']; push_cast; ring
    unfold jp
    rw [h2, eq_div_iff (mul_ne_zero hn hEC)]
    push_cast at hEC ⊢
    field_simp; ring
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, h1, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le,
    div_lt_div_iff₀ (mul_pos (norm_pos_iff.2 hn) hE) hE]
  have h3 : ‖(D : ℂ) * u - ρ ^ 2‖ * (D ^ 2 - ρ ^ 2) < ρ * (‖(D : ℂ) - u‖ * (D ^ 2 - ρ ^ 2)) ↔ ‖(D : ℂ) * u - ρ ^ 2‖ < ρ * ‖(D : ℂ) - u‖ := by
    rw [← mul_assoc]; exact mul_lt_mul_iff_of_pos_right hE
  rw [h3, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), ← sq_lt_sq₀ (norm_nonneg _) hρ.le, mul_pow]
  have h4 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h4, h4, h4]
  have e1 : ((D : ℂ) * u - ρ ^ 2).re = D * u.re - ρ ^ 2 := by simp [← Complex.ofReal_pow]
  have e2 : ((D : ℂ) * u - ρ ^ 2).im = D * u.im := by simp [← Complex.ofReal_pow]
  have e3 : ((D : ℂ) - u).re = D - u.re := by simp
  have e4 : ((D : ℂ) - u).im = -u.im := by simp
  rw [e1, e2, e3, e4]
  have h5 : (D * u.re - ρ ^ 2) ^ 2 + (D * u.im) ^ 2 - ρ ^ 2 * ((D - u.re) ^ 2 + (-u.im) ^ 2) = (D ^ 2 - ρ ^ 2) * (u.re ^ 2 + u.im ^ 2 - ρ ^ 2) := by ring
  constructor <;> intro h6
  · by_contra h7
    have := mul_nonneg hE.le (sub_nonneg.2 (not_lt.1 h7)); linarith
  · have := mul_neg_of_pos_of_neg hE (sub_neg.2 h6); linarith

end IGBlueprint.Lib.N67_1Fin
