import IGBlueprint.Lib.N79_1FedRwfPts
import IGBlueprint.Lib.N79_1FedConFld
import IGBlueprint.Lib.N11_1FinGeo

/-!
# `LinePart` of node 79.1: the chart `Φ` and its inverse

`Inner.cht`: `Φ` is a chart. `up_of`, `real_of`: `Φ` keeps the real line and the two sides of it. `sees`: the image is a neighbourhood. `fits`: about each real
point of the half disc there is a small half disc with rational data on which the inverse of `Φ` is a chart in the sense of `ContactStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedRwl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1FedRwf (Inner)
open IGBlueprint.AnnularCut (halfDisc)

variable {Φ : ℂ → ℂ} {a : ℂ → ℝ} {c ε : ℝ}

theorem disc_eq (c r : ℝ) : {ζ : ℂ | ‖ζ + c‖ < r} = ball (((-c : ℝ) : ℂ)) r := by
  ext ζ
  rw [mem_ball, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add]; rfl

theorem cht (I : Inner Φ a c ε) : Cht Φ (-c) (2 * ε) where
  pos := by have := I.pos; linarith
  diff := disc_eq c (2 * ε) ▸ I.diff
  inj := disc_eq c (2 * ε) ▸ I.inj
  real x hx := I.real x (by rwa [sub_neg_eq_add] at hx)
  up z hz h := I.up z (by rw [← disc_eq] at hz; exact hz) h

theorem mem_big {ζ : ℂ} {r : ℝ} (h : ‖ζ + c‖ < r) : ζ ∈ ball (((-c : ℝ) : ℂ)) r := by rw [← disc_eq]; exact h

theorem of_big {ζ : ℂ} {r : ℝ} (h : ζ ∈ ball (((-c : ℝ) : ℂ)) r) : ‖ζ + c‖ < r := by rw [← disc_eq] at h; exact h

theorem real_big {x r : ℝ} (h : |x + c| < r) : ‖(x : ℂ) + c‖ < r := by rwa [← Complex.ofReal_add, Complex.norm_real]

theorem pt_real {x : ℝ} (I : Inner Φ a c ε) (h : |x + c| < 2 * ε) : Φ x = ((Φ x).re : ℂ) := Complex.ext rfl (by simp [I.real x h])

theorem real_of (I : Inner Φ a c ε) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) (h : (Φ ζ).im = 0) : ζ.im = 0 := by
  rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
  · exact absurd h (N79_1FedCon.low (cht I) (mem_big hζ) h1).ne
  · exact h1
  · exact absurd h (I.up ζ hζ h1).ne'

theorem up_of (I : Inner Φ a c ε) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) (h : 0 < (Φ ζ).im) : 0 < ζ.im := by
  rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
  · exact absurd h (not_lt.2 (N79_1FedCon.low (cht I) (mem_big hζ) h1).le)
  · have e : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [h1])
    have h2 := I.real ζ.re (by rw [e, ← Complex.ofReal_add, Complex.norm_real] at hζ; exact hζ)
    rw [← e] at h2; exact absurd h2 h.ne'
  · exact h1

theorem nonneg_of (I : Inner Φ a c ε) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) (h : 0 ≤ (Φ ζ).im) : 0 ≤ ζ.im := by
  rcases h.eq_or_lt with h1 | h1
  · exact (real_of I hζ h1.symm).ge
  · exact (up_of I hζ h1).le

/-- The image is a neighbourhood of each of its points. -/
theorem sees (I : Inner Φ a c ε) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) : ∃ ρ > 0, ball (Φ ζ) ρ ⊆ Φ '' ball (((-c : ℝ) : ℂ)) (2 * ε) := by
  have hC := cht I
  have ho : IsOpen (Φ '' ball (((-c : ℝ) : ℂ)) (2 * ε)) :=
    (QuantumZipper.CA.univalentOPH isOpen_ball hC.diff hC.inj).open_target
  exact Metric.isOpen_iff.1 ho _ (mem_image_of_mem _ (mem_big hζ))

/-- The inverse of the chart. -/
def back (Φ : ℂ → ℂ) (c ε : ℝ) : ℂ → ℂ := invFunOn Φ (ball (((-c : ℝ) : ℂ)) (2 * ε))

theorem back_left (I : Inner Φ a c ε) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) : back Φ c ε (Φ ζ) = ζ :=
  (cht I).inj.leftInvOn_invFunOn (mem_big hζ)

/-- A small half disc with its chart. -/
structure Fit (Φ : ℂ → ℂ) (a : ℂ → ℝ) (c ε c₁ ε₁ x₀ δ : ℝ) : Prop where
  small : |c₁ - c| + ε₁ ≤ ε
  cht : Cht (back Φ c ε) x₀ δ
  bck : Back (back Φ c ε) Φ a x₀ δ c₁ ε₁
  sub : ball (x₀ : ℂ) δ ⊆ Φ '' ball (((-c : ℝ) : ℂ)) (2 * ε)

theorem Fit.pre {c₁ ε₁ x₀ δ : ℝ} (h : Fit Φ a c ε c₁ ε₁ x₀ δ) {z : ℂ} (hz : z ∈ ball (x₀ : ℂ) δ) :
    ‖back Φ c ε z + c‖ < 2 * ε ∧ Φ (back Φ c ε z) = z := by
  exact ⟨of_big (invFunOn_mem (h.sub hz)), h.bck.left z hz⟩

theorem fits (I : Inner Φ a c ε) {x₁ : ℝ} (hx : |x₁ + c| < ε) : ∃ c₁ ε₁ : ℚ, |x₁ + c₁| < ε₁ ∧ ∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ := by
  have hε := I.pos
  have hC := cht I
  have hx2 : |x₁ + c| < 2 * ε := by linarith
  obtain ⟨ρ, hρ, hs⟩ := sees I (real_big hx2)
  have hcont : ContinuousAt Φ (x₁ : ℂ) := (hC.diff.differentiableAt (isOpen_ball.mem_nhds (mem_big (real_big hx2)))).continuousAt
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hcont (ρ / 4) (by linarith)
  obtain ⟨ε₁, e1, e2⟩ := exists_rat_btwn (show (0:ℝ) < min (η / 4) ((ε - |x₁ + c|) / 3) from lt_min (by linarith) (by linarith))
  obtain ⟨c₁, c1, c2⟩ := exists_rat_btwn (show -x₁ - (ε₁ : ℝ) < -x₁ + ε₁ by linarith)
  have g1 := e2.trans_le (min_le_left _ _)
  have g2 := e2.trans_le (min_le_right _ _)
  have g3 : |x₁ + c₁| < ε₁ := abs_lt.2 ⟨by linarith, by linarith⟩
  have g4 : |(c₁ : ℝ) - c| + ε₁ ≤ ε := by
    have h1 : |(c₁ : ℝ) - c| ≤ |x₁ + c₁| + |x₁ + c| := by
      rw [show (c₁ : ℝ) - c = (x₁ + c₁) - (x₁ + c) by ring]; exact abs_sub _ _
    linarith
  have hsub : ∀ ζ : ℂ, ‖ζ + ((c₁ : ℝ) : ℂ)‖ < 2 * ε₁ → ‖ζ + c‖ < 2 * ε := fun ζ hζ => by
    have h1 : ‖ζ + c‖ ≤ ‖ζ + ((c₁ : ℝ) : ℂ)‖ + ‖(((c₁ : ℝ) - c : ℝ) : ℂ)‖ := by
      rw [show ζ + (c : ℂ) = (ζ + ((c₁ : ℝ) : ℂ)) - (((c₁ : ℝ) - c : ℝ) : ℂ) by push_cast; ring]; exact norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have := abs_nonneg ((c₁ : ℝ) - c)
    linarith
  have himg : ∀ ζ : ℂ, ‖ζ + ((c₁ : ℝ) : ℂ)‖ < 2 * ε₁ → dist (Φ ζ) (Φ x₁) < ρ / 4 := fun ζ hζ => hη' (by
    rw [dist_eq_norm]
    have h1 : ‖ζ - x₁‖ ≤ ‖ζ + ((c₁ : ℝ) : ℂ)‖ + ‖((x₁ + c₁ : ℝ) : ℂ)‖ := by
      rw [show ζ - (x₁ : ℂ) = (ζ + ((c₁ : ℝ) : ℂ)) - ((x₁ + c₁ : ℝ) : ℂ) by push_cast; ring]; exact norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith)
  have hm : ‖(((-(c₁ : ℝ) : ℝ)) : ℂ) + ((c₁ : ℝ) : ℂ)‖ < 2 * ε₁ := by
    rw [← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, norm_zero]; linarith
  have hm' : |(-(c₁ : ℝ)) + c| < 2 * ε := by
    have := hsub _ hm
    rwa [← Complex.ofReal_add, Complex.norm_real] at this
  set x₀ : ℝ := (Φ ((-(c₁ : ℝ) : ℝ) : ℂ)).re with hx₀
  have e0 : Φ ((-(c₁ : ℝ) : ℝ) : ℂ) = (x₀ : ℂ) := pt_real I hm'
  have hd0 : dist (x₀ : ℂ) (Φ x₁) < ρ / 4 := e0 ▸ himg _ hm
  have hball : ball (x₀ : ℂ) (ρ / 2) ⊆ Φ '' ball (((-c : ℝ) : ℂ)) (2 * ε) := fun z hz => hs (by
    rw [mem_ball] at hz ⊢
    have := dist_triangle z x₀ (Φ x₁); linarith)
  have hpre : ∀ z ∈ ball (x₀ : ℂ) (ρ / 2), ‖back Φ c ε z + c‖ < 2 * ε ∧ Φ (back Φ c ε z) = z := fun z hz => by
    exact ⟨of_big (invFunOn_mem (hball hz)), invFunOn_eq (hball hz)⟩
  have hw : points (halfDisc c₁ (2 * ε₁)) ⊆ points (halfDisc c (2 * ε)) := fun z hz => by
    rw [N79_1FedCon.mem_disc] at hz ⊢
    exact ⟨hz.1, hsub z hz.2⟩
  refine ⟨c₁, ε₁, g3, x₀, ρ / 2, g4, ⟨by linarith, (N11_1FinGeo.inv_diff isOpen_ball hC.diff hC.inj).mono hball, fun u hu v hv h => ?_,
    fun x hxx => ?_, fun z hz h => ?_⟩, ⟨e1, fun ζ hζ => ⟨Φ ζ, ?_, back_left I (hsub ζ hζ)⟩, fun z hz => (hpre z hz).2,
      ⟨I.lift.1.mono hw, fun z hz => I.lift.2 z (hw hz)⟩, fun x hxx => (I.zero x ?_).mono_left (nhdsWithin_mono _ hw)⟩, hball⟩
  · rw [← (hpre u hu).2, ← (hpre v hv).2, h]
  · have hz : (x : ℂ) ∈ ball (x₀ : ℂ) (ρ / 2) := by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    exact real_of I (hpre _ hz).1 (by rw [(hpre _ hz).2]; exact Complex.ofReal_im x)
  · exact up_of I (hpre _ hz).1 (by rwa [(hpre _ hz).2])
  · have h1 := himg ζ hζ
    rw [mem_ball]
    have := dist_triangle_right (Φ ζ) (x₀ : ℂ) (Φ x₁); linarith
  · have := hsub x (real_big hxx)
    rwa [← Complex.ofReal_add, Complex.norm_real] at this

end IGBlueprint.Lib.N79_1FedRwl
