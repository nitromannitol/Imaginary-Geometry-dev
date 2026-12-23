import IGBlueprint.Lib.N79_1FedChaRef

/-!
# `ChartStep`: the inverse of a chart on the half discs of the edge

`exists_back`: `Back` for the inverse of a chart, with the argument `-A ∘ Φ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N47_2FinLaw (argInv)

variable {Υ : ℂ → ℂ} {x r c ε : ℝ} {A : ℂ → ℝ}

theorem mem_hd {ζ : ℂ} {ρ : ℝ} : ζ ∈ points (halfDisc c ρ) ↔ 0 < ζ.im ∧ ‖ζ + c‖ < ρ := by
  have ho : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ρ} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (f := fun ζ : ℂ => ‖ζ + c‖) (g := fun _ => ρ) (by fun_prop) continuous_const)
  show ζ ∈ interior _ ↔ _
  rw [ho.interior_eq]; rfl

/-- The inverse of the chart. -/
def bk (Υ : ℂ → ℂ) (x r : ℝ) : ℂ → ℂ := Function.invFunOn Υ (ball (x : ℂ) r)

theorem bk_left (h : Good Υ x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) r) : bk Υ x r (Υ z) = z := h.cht.inj.leftInvOn_invFunOn hz

theorem bk_spec (h : Good Υ x r) (hc : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x : ℂ) r) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) :
    bk Υ x r ζ ∈ ball (x : ℂ) r ∧ Υ (bk Υ x r ζ) = ζ ∧ HasDerivAt (bk Υ x r) (deriv Υ (bk Υ x r ζ))⁻¹ ζ := by
  obtain ⟨z, hz, rfl⟩ := hc ζ hζ
  have e := bk_left h hz
  rw [e]
  refine ⟨hz, rfl, ?_⟩
  have h1 := SmallGammaGeodesics.CC.hasDerivAt_leftInv isOpen_ball h.cht.diff h.cht.inj (fun z hz => bk_left h hz) ⟨z, hz, rfl⟩
  rwa [e] at h1

theorem exists_back (h : Good Υ x r) (a1 : ContinuousOn A (ball (x : ℂ) r)) (a2 : ∀ z ∈ ball (x : ℂ) r, ArgOf (A z) (deriv Υ z))
    (a3 : ∀ t : ℝ, |t - x| < r → A t = 0) (hε : 0 < ε) (hc : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x : ℂ) r) :
    Back Υ (bk Υ x r) (fun ζ => -A (bk Υ x r ζ)) x r c ε := by
  have hcA : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ContinuousAt (fun ζ => -A (bk Υ x r ζ)) ζ := fun ζ hζ => by
    obtain ⟨h1, -, h3⟩ := bk_spec h hc hζ
    exact (ContinuousAt.comp (g := A) (a1.continuousAt (isOpen_ball.mem_nhds h1)) h3.continuousAt).neg
  refine ⟨hε, hc, fun z hz => bk_left h hz, ⟨fun ζ hζ => (hcA ζ (mem_hd.1 hζ).2).continuousWithinAt, fun ζ hζ => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h1, -, h3⟩ := bk_spec h hc (mem_hd.1 hζ).2
    rw [h3.deriv]
    exact argInv (a2 _ h1)
  · have ht' : ‖(t : ℂ) + c‖ < 2 * ε := by rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h1, h2, -⟩ := bk_spec h hc ht'
    set z := bk Υ x r t with hzd
    have hz0 : z.im = 0 := by
      rcases lt_trichotomy z.im 0 with h3 | h3 | h3
      · -- the points below the real line go below: the image is open, so points above it near `t` come from points below
        exfalso
        have ho := SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
          (h.cht.diff.mono (inter_subset_left (t := {z : ℂ | z.im < 0}))) (h.cht.inj.mono inter_subset_left)
        obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 ho (t : ℂ) ⟨z, ⟨h1, h3⟩, h2⟩
        obtain ⟨u, ⟨hu, hu0⟩, e⟩ := hb (show (t : ℂ) + (η / 2 : ℝ) * Complex.I ∈ ball (t : ℂ) η by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          linarith)
        have h4 := h.low u hu (by rw [e]; simp; exact hη)
        have h5 : u.im < 0 := hu0
        linarith
      · exact h3
      · exfalso
        have h4 := h.cht.up z h1 h3
        rw [h2] at h4; simp at h4
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz0])
    have h6 : A z = 0 := by rw [e] at h1 ⊢; exact a3 _ (real_mem.1 h1)
    have h7 := (hcA t ht').tendsto
    simp only [← hzd, h6, neg_zero] at h7
    exact h7.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N79_1Fed.Cha
