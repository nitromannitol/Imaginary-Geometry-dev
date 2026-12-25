import IGBlueprint.Lib.N40_4FinRsd
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N76_1FinRefl
import MoT.Sk08Def
import MoT.S08AB
import MoT.Anc7Def
import MoT.S08CA

/-!
# Pieces 8k1 and 8k3 ( (a))

* `curves_null` (8k1): the ray, its image under `1/z` and the chord have Lebesgue area zero.
* `bounded_domains` (8k3): for `w < k/2` the ray closes loops around the origin at arbitrarily early times, so the physical
  chart `Φ_t : 𝔻 → Ω_t` has bounded image for every `t`.

Text: `paper/parts/11-geometry.tex`, lines 416 to 419 and 434 to 442.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S08K

open Anc7 Anc8 Sk08

/-- `1/z` keeps null sets which do not contain zero. -/
theorem null_inv {A : Set ℂ} (h0 : (0 : ℂ) ∉ A) (hA : volume A = 0) : volume ((fun z : ℂ => z⁻¹) '' A) = 0 := by
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun z hz => ?_) hA
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
  exact ((differentiableAt_inv hz0 (𝕜 := ℂ)).restrictScalars ℝ).differentiableWithinAt

theorem inTrace_eq (a : PlaneRay) : inTrace a = (fun z : ℂ => z⁻¹) '' range a.η := by
  unfold inTrace; rw [← range_comp]; rfl

/-- **8k1, the curves have area zero.** -/
theorem curves_null {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    (∀ᵐ a ∂wpLaw k (w - 2) 0, volume (range a.η) = 0 ∧ volume (inTrace a) = 0) ∧
    ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), volume (range a.η) = 0 := by
  constructor
  · have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
    have hlaw : (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 := by simp [Seed.rayLaw, Seed.μ]
    have h1 := N28_4Fin.ae_dimH_range hp hk
    have h2 := S08C.ae_ln hp hk
    rw [hlaw] at h1 h2
    filter_upwards [h1, h2] with a h1 h2
    have h3 : volume (range a.η) = 0 := by
      refine N28_4Fin.volume_zero_of_dimH ?_ h1
      show 1 + k / 8 < 2
      linarith
    refine ⟨h3, ?_⟩
    rw [inTrace_eq]
    refine null_inv ?_ h3
    rintro ⟨t, ht⟩
    exact Complex.exp_ne_zero _ ((h2.fine.exp t).trans ht)
  · have hl : (Word.one .right 0 (w - 2)).legal := N23_1.legal_one_of_side (mem_insert _ _) (by linarith)
    have h1 := N35_4FinCho.ae_volume_chordal hk0 (by linarith) hl.1
    have hm : AEMeasurable Stage.path (stageLaw k (.one .right 0 (w - 2))) :=
      PathMeasurable.aemeasurable_path hk0 hl.1
    filter_upwards [ae_of_ae_map hm h1, S08A.ae_chord hk0 hk hw] with a h1 h2
    obtain ⟨τ, hτ⟩ := h2.exists_clock
    rwa [show range a.η = a.path.finiteTrace from Set.ext fun z => (hτ.mem_trace h2).symm]

/-- **8k3, the target domains are bounded** in the colliding case, "by earlier enclosing loops". -/
theorem bounded_domains {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) (hw' : w < k / 2) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ t : ℝ, Bornology.IsBounded (rayChart a t '' D) := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have hlaw : (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 := by simp [Seed.rayLaw, Seed.μ]
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := n28_1 _ hp hk (show w - 2 < k / 2 - 2 by linarith)
  have h2 := S08C.ae_ln hp hk
  rw [hlaw] at hZ h2
  filter_upwards [hZ, h2] with a h h2 t
  obtain ⟨n, hn⟩ := (h.2.eventually_lt_atBot (-t)).exists
  obtain ⟨s, u, -, hu, -⟩ := h.1 n
  obtain ⟨hlt, -, -, h0, hz, hdom⟩ := hu
  set C := a.η '' Icc u (Z n a) with hC
  have hgen := h2.fine.gen
  have hCc : IsClosed C := by
    have hη : Continuous a.η := by
      rw [show a.η = fun t => Complex.exp (a.tipLog t) from funext fun t => (h2.fine.exp t).symm]
      exact Complex.continuous_exp.comp h2.fine.cont
    exact (isCompact_Icc.image hη).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl 0 h0
  -- the ball does not meet the outer component
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) ε, pt z ∉ unboundedComp C := by
    intro z hz1 hz2
    have h3 : IsPreconnected (pt '' Metric.ball (0 : ℂ) ε) :=
      (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have h4 : pt '' Metric.ball (0 : ℂ) ε ⊆ (pt '' C)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hb hx (OnePoint.coe_injective hyx ▸ hy)
    have h5 := h3.subset_connectedComponentIn (mem_image_of_mem pt hz1) h4
    have h6 : unboundedComp C = connectedComponentIn (pt '' C)ᶜ (pt z) := connectedComponentIn_eq hz2
    exact hz (h6 ▸ h5 (mem_image_of_mem pt (Metric.mem_ball_self hε)))
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  have hr := (N24_5Ray.atTip_of_generated hgen (-t)).1
  have h7 := N24_5Ray.mem_of_mem_D hr hq
  have h8 : a.inv (-t) (pt q) ∈ unboundedComp C := by
    rw [← hdom]; exact N29_7Fin.domain_anti a hn.le h7
  have h9 : rayChart a t q = (value (a.inv (-t) (pt q)))⁻¹ := N24_5Ray.recip_apply _ _
  rw [mem_closedBall_zero_iff, h9, norm_inv]
  induction hy : a.inv (-t) (pt q) using OnePoint.rec with
  | infty => simp [value, hε.le]
  | coe x =>
    rw [hy] at h8
    have h10 : x ∉ Metric.ball (0 : ℂ) ε := fun hx => hball x hx h8
    rw [mem_ball_zero_iff, not_lt] at h10
    exact inv_anti₀ hε h10

end MoT.S08K
