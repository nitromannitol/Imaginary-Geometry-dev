import IGBlueprint.Lib.N66_1FinRSec
import IGBlueprint.Lib.N66_1FinRFlk
import IGBlueprint.Lib.N66_1FinRInj
import IGBlueprint.Lib.N66_1FinRWin
import IGBlueprint.Lib.N62_8FinDetLft

/-!
# Node 66.1, `ReadStep`: the chart at a landing, read in the cover

`f` is a half-plane chart with the tip `y` at the image of the real point `v₀ = J.run b` of the cover. One side `σ` of it is free, the other side is the bank `J` just
before the time `b`. `land_chart`: the chart `Ψ` of the cover with `cov ∘ Ψ = f`, its lifts, and the clock `ω` on the bank side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N65_3Fin (Cht seg seg_base)
open QuantumZipper (Hbar)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {σ : Side} {m : ℕ} {t₀ b v₀ y : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

/-- What is known of the chart at a landing. -/
structure LandAt (u : ℂ) (J : Curve) (a : ℝ → ℝ → ℝ) (σ : Side) (m : ℕ) (t₀ b v₀ y : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  hu : u ∈ H
  bnk : Bnk u J a
  t0 : 0 ≤ t₀
  tb : t₀ < b
  b1 : b < 1
  up : ∀ r ∈ Ioo t₀ b, coverOut u (J.run r) ∈ half
  at_ : J.run b = pt v₀
  lap : InLap σ m v₀
  plate : Plate f θ
  img : coverOut u (pt v₀) = realPt y
  tip : f 0 = y
  free : ∃ δ > 0, ∀ x : ℝ, 0 < σ.sign * x → |x| < δ → (f x).im = 0 ∧ Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 0)
  bank : ∀ c < b, ∃ δ > 0, ∀ x : ℝ, σ.sign * x < 0 → |x| < δ → ∃ r ∈ Ioc c b, pt (f x) = coverOut u (J.run r)
  off : ∀ z ∈ H, ∀ r ∈ Icc t₀ b, pt (f z) ≠ coverOut u (J.run r)

/-- The whole number of turns on the free side. -/
def lapInt (σ : Side) (m : ℕ) : ℤ := σ.select (-m) m

theorem lapInt_cast : ((lapInt σ m : ℤ) : ℝ) = σ.sign * m := by cases σ <;> simp [lapInt, Side.select, Side.sign]

/-- **The chart at a landing, read in the cover.** -/
structure LandCht (u : ℂ) (J : Curve) (a : ℝ → ℝ → ℝ) (σ : Side) (m : ℕ) (t₀ b v₀ : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (V : Set ℂ) (r : ℝ) (Ψ : ℂ → ℂ) (L : ℂ → ℂ → ℝ)
    (α : ℂ → ℝ) (ω : ℝ → ℝ) : Prop where
  opn : IsOpen V
  sub : V ⊆ H
  diff : DifferentiableOn ℂ (cov u) V
  inj : InjOn (cov u) V
  maps : MapsTo (cov u) V H
  cht : Cht (win V) r Ψ L α
  lift : Lift (halfDisk r) Ψ α
  fac : ∀ z ∈ base r, cov u (Ψ z) = f z
  zero : Ψ 0 = v₀
  im : ∀ z ∈ base r, 0 ≤ (Ψ z).im
  arg : ∀ z ∈ halfDisk r, α z = θ z - coverArgument (Ψ z)
  real : ∀ x ∈ Ioo 0 r, (Ψ ((σ.sign * x : ℝ) : ℂ)).im = 0
  lim : ∀ x ∈ Ioo 0 r, Tendsto α (𝓝[H] ((σ.sign * x : ℝ) : ℂ)) (𝓝 (lapInt σ m * (2 * π)))
  clk0 : ω 0 = b
  clk : ∀ x ∈ seg σ.opp r, ω x ∈ Ioc t₀ b ∧ Ψ (x : ℝ) = (cp J a).pos (ω x)
  ccont : ContinuousOn ω (seg σ.opp r)
  cmono : StrictMonoOn (fun x => σ.sign * ω x) (seg σ.opp r)

theorem ac_norm {x x' R s : ℝ} (hx : |x| < R) (hx' : |x'| < R) (hR : R ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) : ‖N64_8Fin.ac x x' s‖ < 2 * R := by
  obtain ⟨a1, a2⟩ := abs_lt.1 hx
  obtain ⟨b1, b2⟩ := abs_lt.1 hx'
  have hre : |x + s * (x' - x)| < R := by
    have h2 := convex_Ioo (-R) R (show x ∈ Ioo (-R) R from ⟨a1, a2⟩) (show x' ∈ Ioo (-R) R from ⟨b1, b2⟩) (sub_nonneg.2 hs.2) hs.1 (by ring)
    rw [smul_eq_mul, smul_eq_mul, show (1 - s) * x + s * x' = x + s * (x' - x) by ring] at h2
    exact abs_lt.2 h2
  have him : |(x + s * (x' - x) - x) * (x' - (x + s * (x' - x)))| ≤ R := by
    have e : (x + s * (x' - x) - x) * (x' - (x + s * (x' - x))) = s * (1 - s) * (x' - x) ^ 2 := by ring
    have h3 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
    have h4 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * s - 1)]
    have h5 : (x' - x) ^ 2 ≤ (2 * R) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [e, abs_of_nonneg (mul_nonneg h3 (sq_nonneg _))]
    have h6 : s * (1 - s) * (x' - x) ^ 2 ≤ 1 / 4 * (2 * R) ^ 2 := mul_le_mul h4 h5 (sq_nonneg _) (by norm_num)
    have h7 : 0 < R := (abs_nonneg x).trans_lt hx
    nlinarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  show |x + s * (x' - x)| + |(x + s * (x' - x) - x) * (x' - (x + s * (x' - x)))| < _
  linarith

/-- **A clock which ends at its last time is monotone.** -/
theorem clock_mono {ω : ℝ → ℝ} {r : ℝ} (hc : ContinuousOn ω (seg σ.opp r)) (hi : InjOn ω (seg σ.opp r)) (hle : ∀ x ∈ seg σ.opp r, ω x ≤ ω 0) :
    StrictMonoOn (fun x => σ.sign * ω x) (seg σ.opp r) := by
  intro x hx x' hx' hxx
  cases σ
  · have h1 : 1 * x ∈ Ico 0 r := hx
    have h2 : 1 * x' ∈ Ico 0 r := hx'
    have hs : Icc 0 x' ⊆ seg Side.left.opp r := fun z hz => by show 1 * z ∈ Ico 0 r; exact ⟨by linarith [hz.1], by linarith [hz.2, h2.2]⟩
    have h3 : StrictMonoOn (fun z => -ω z) (Icc 0 x') := by
      refine ContinuousOn.strictMonoOn_of_injOn_Icc (by linarith [h1.1]) (by show -ω 0 ≤ -ω x'; linarith [hle _ hx']) (hc.mono hs).neg fun z hz w hw e => hi (hs hz) (hs hw) (neg_injective e)
    have h4 := h3 (show x ∈ Icc 0 x' from ⟨by linarith [h1.1], hxx.le⟩) ⟨by linarith [h2.1], le_rfl⟩ hxx
    show -1 * ω x < -1 * ω x'
    dsimp only at h4; linarith
  · have h1 : -1 * x ∈ Ico 0 r := hx
    have h2 : -1 * x' ∈ Ico 0 r := hx'
    have hs : Icc x 0 ⊆ seg Side.right.opp r := fun z hz => by show -1 * z ∈ Ico 0 r; exact ⟨by linarith [hz.2], by linarith [hz.1, h1.2]⟩
    have h3 : StrictMonoOn ω (Icc x 0) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc (by linarith [h1.1]) (hle _ hx) (hc.mono hs) (hi.mono hs)
    have h4 := h3 (show x ∈ Icc x 0 from ⟨le_rfl, by linarith [h1.1]⟩) ⟨hxx.le, by linarith [h2.1]⟩ hxx
    show 1 * ω x < 1 * ω x'
    linarith

end IGBlueprint.Lib.N66_1Fin
