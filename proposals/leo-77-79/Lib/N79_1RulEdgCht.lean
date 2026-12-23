import IGBlueprint.S25Bank
import IGBlueprint.Lib.N79_2CutMaps
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 79.1, `EdgeStep`: half discs at the two edges of the ring

`edgeMap M b c σ`: the half disc at the height `c` of the edge `re = b` of the strip `0 < re < M`, read on the ring. For the inner edge
`(b,σ) = (0,1)`, for the outer edge `(b,σ) = (M,-1)`. `half_covered`: a chart which has a straight piece of the wall on the real axis covers a
half disc there (Schwarz reflection and open mapping).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N79_1Rul.Edg

open IGBlueprint
open IGBlueprint.Lib.N79_2 (ringSet exp_mem_ringSet)

/-- The edge `re = b` of the strip of width `M`, with the strip on the side `σ`. -/
def IsEdge (M b σ : ℝ) : Prop := (b = 0 ∧ σ = 1) ∨ (b = M ∧ σ = -1)

/-- The half disc at the height `c` of the edge, in the strip. -/
def flat (b c σ : ℝ) (w : ℂ) : ℂ := b + c * Complex.I - σ * Complex.I * w

/-- The same on the ring. -/
def edgeMap (M b c σ : ℝ) (w : ℂ) : ℂ := Complex.exp (flat b c σ w - M)

theorem flat_re (b c σ : ℝ) (w : ℂ) : (flat b c σ w).re = b + σ * w.im := by simp [flat]

theorem flat_im (b c σ : ℝ) (w : ℂ) : (flat b c σ w).im = c - σ * w.re := by simp [flat]

theorem edge_sq {M b σ : ℝ} (h : IsEdge M b σ) : σ * σ = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

theorem edge_re {M b σ : ℝ} (h : IsEdge M b σ) {t : ℝ} (h0 : 0 < t) (hM : t < M) : b + σ * t ∈ Ioo 0 M := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

theorem edge_im {M b σ : ℝ} (h : IsEdge M b σ) {x : ℝ} (hx : x ∈ Ioo 0 M) : 0 < σ * (x - b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]

theorem edgeMap_cont (M b c σ : ℝ) : Differentiable ℂ (edgeMap M b c σ) := by
  unfold edgeMap flat; fun_prop

/-- **The half disc at an edge is a bank chart of the ring.** -/
theorem edge_chart {M b c σ r : ℝ} (h : IsEdge M b σ) (hr : 0 < r) (hrπ : r < π) (hrM : r < M) :
    bankChart (ringSet M) r (edgeMap M b c σ) := by
  have hσ := edge_sq h
  have hn : ∀ w ∈ halfDisk r, 0 < w.im ∧ |w.re| < r ∧ w.im < r := fun w hw => by
    have h1 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    exact ⟨hw.1, (Complex.abs_re_le_norm w).trans_lt h1, (le_abs_self _).trans_lt ((Complex.abs_im_le_norm w).trans_lt h1)⟩
  refine ⟨hr, (edgeMap_cont M b c σ).differentiableOn, fun w hw w' hw' he => ?_, fun w hw => ?_, fun x hx L hL hLc => ?_⟩
  · obtain ⟨n, h1⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    simp only [Complex.sub_re, Complex.sub_im, flat_re, flat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, sub_self] at e1 e2
    have e3 : w'.re - w.re = σ * (n * (2 * π)) := by linear_combination σ * e2 + (w.re - w'.re) * hσ
    have b1 := abs_lt.1 (hn w hw).2.1
    have b2 := abs_lt.1 (hn w' hw').2.1
    have hσ1 : |σ| = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    have b3 : |(n : ℝ)| * (2 * π) < 2 * π := by
      have : |w'.re - w.re| = |(n : ℝ)| * (2 * π) := by
        rw [e3, abs_mul, hσ1, one_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      rw [← this, abs_lt]
      constructor <;> linarith
    have b4 : |(n : ℝ)| < 1 := by
      by_contra hc
      nlinarith [Real.pi_pos, not_lt.1 hc]
    have b5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast b4)
    rw [b5] at e3
    have e4 : w.im = w'.im := by linear_combination σ * e1 - (w.im - w'.im) * hσ
    refine Complex.ext ?_ e4
    simp at e3; linarith
  · obtain ⟨h1, -, h2⟩ := hn w hw
    refine exp_mem_ringSet ?_
    show (flat b c σ w).re ∈ Ioo 0 M
    rw [flat_re]
    exact edge_re h h1 (h2.trans hrM)
  · have h1 : edgeMap M b c σ (x : ℂ) ∉ L := fun h2 => by
      have h3 := hL h2
      have h4 : ‖edgeMap M b c σ (x : ℂ)‖ = Real.exp (b - M) := by
        rw [edgeMap, Complex.norm_exp, Complex.sub_re, flat_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, add_zero]
      have h5 : Real.exp (-M) < ‖edgeMap M b c σ (x : ℂ)‖ := h3.1
      have h6 : ‖edgeMap M b c σ (x : ℂ)‖ < 1 := h3.2
      rw [h4] at h5 h6
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [zero_sub] at h5; exact lt_irrefl _ h5
      · rw [sub_self, Real.exp_zero] at h6; exact lt_irrefl _ h6
    exact nhdsWithin_le_nhds ((edgeMap_cont M b c σ).continuous.continuousAt.eventually (hLc.isClosed.isOpen_compl.mem_nhds h1))

/-- **A straight piece of the wall has a half disc in the image.** -/
theorem half_covered {g : ℂ → ℂ} {x ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ g (H ∩ ball (x : ℂ) ρ))
    (hc : ContinuousOn g (QuantumZipper.Hbar ∩ ball (x : ℂ) ρ)) (hreal : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (g z).im = 0)
    (hpos : ∀ z ∈ H ∩ ball (x : ℂ) ρ, 0 < (g z).im) :
    ∃ ε > 0, ∀ w : ℂ, 0 < w.im → ‖w - g x‖ < ε → ∃ z ∈ H, g z = w := by
  obtain ⟨G, h1, h2, h3⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
  have hxb : (x : ℂ) ∈ ball (x : ℂ) ρ := mem_ball_self hρ
  have hxG : G x = g x := h2 ⟨by show 0 ≤ (x : ℂ).im; simp, hxb⟩
  have han : AnalyticAt ℂ G x := h1.analyticAt (isOpen_ball.mem_nhds hxb)
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h4 : ∀ᶠ z in 𝓝[H] (x : ℂ), G z = G x := nhdsWithin_le_nhds h
    have h5 : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ H ∩ ball (x : ℂ) ρ := (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxb))
    have hne : (𝓝[H] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
        rw [Complex.closure_setOfPred_lt_im]; simp
      exact this
    obtain ⟨z, h6, h7⟩ := (h4.and h5).exists
    have h8 := hpos z h7
    rw [← h2 ⟨(show 0 < z.im from h7.1).le, h7.2⟩, h6, hxG, hreal x hxb (Complex.ofReal_im x)] at h8
    exact lt_irrefl _ h8
  · have h4 : G '' ball (x : ℂ) ρ ∈ 𝓝 (G x) := h (image_mem_map (isOpen_ball.mem_nhds hxb))
    obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 h4
    refine ⟨ε, hε, fun w hw hwε => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h5 (show w ∈ ball (G x) ε by rw [mem_ball, dist_eq_norm, hxG]; exact hwε)
    rcases lt_trichotomy z.im 0 with h6 | h6 | h6
    · exfalso
      have h7 : conj z ∈ ball (x : ℂ) ρ := QuantumZipper.CA.conj_mem_ball_ofReal hz
      have h8 : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
      have h9 := hpos _ ⟨h8, h7⟩
      rw [← h2 ⟨h8.le, h7⟩, h3 z hz, Complex.conj_im] at h9
      linarith
    · exfalso
      have h7 := hreal z hz h6
      rw [← h2 ⟨h6.ge, hz⟩] at h7
      linarith
    · exact ⟨z, h6, (h2 ⟨h6.le, hz⟩).symm⟩

end IGBlueprint.Lib.N79_1Rul.Edg
