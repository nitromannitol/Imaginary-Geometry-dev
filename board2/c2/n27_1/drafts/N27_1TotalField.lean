import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N4_6PullCongr

/-! Node 27.1 (board draft, igc-c2): pulling back a field plus a regular function.

A conformal pull-back of `h + regular U g` is the pull-back of `h` with `g ∘ f` moved into the
additive term (`pullAdd_add_regular`). This is how the ray read (pull-back through
`F = chart ∘ o.f` with the term `−A·θ − b·log‖F‖ − σ·φ + c`) becomes the pure flow-line read of
the total field `h + (−A·arg − b·log|·|)`. Here `θ` is a lift of `arg F`: on the slit window the
term `−A·θ − b·log‖F‖` is `g ∘ F` for the total-field correction `g` (continuous branch). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TotalField

theorem integrable_mul_test' {V : Window} {c : ℂ → ℝ} (hc : ContinuousOn c (points V))
    (φ : Test V) : Integrable fun x => c x * φ x := by
  have hI : IntegrableOn (fun x => c x * φ x) (tsupport φ) :=
    ((hc.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hI
  by_contra hns
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport hns, mul_zero])

/-- **Pulling back `h + regular U g` moves `g ∘ f` into the additive term.** -/
theorem pullAdd_add_regular {U V : Window} {f : ℂ → ℂ} {b g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (hgc : ContinuousOn (fun z => g (f z)) (points V)) (hgU : LocallyIntegrableOn g (points U))
    (h : Fld U) :
    pullAdd V f b (h + regular U g) = pullAdd V f (fun z => b z + g (f z)) h := by
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQe, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm (hb.add hgc)
  have hd0 (z : ℂ) (hz : z ∈ points V) : deriv f z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  refine ContinuousLinearMap.ext fun φ => ?_
  have hPQ : P φ = Q φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hPj φ z hz).trans (hQj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs φ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hQs φ h'))]
  have hi1 := integrable_mul_test' hb φ
  have hi2 := integrable_mul_test' hgc φ
  calc pullAdd V f b (h + regular U g) φ
      = (h + regular U g) (P φ) + ∫ z, b z * φ z := hPe _ φ
    _ = h (P φ) + (∫ z, g (f z) * φ z) + ∫ z, b z * φ z := by
        rw [show (h + regular U g) (P φ) = h (P φ) + regular U g (P φ) from rfl,
          N25_2.regular_apply hgU, hPi g φ]
    _ = h (Q φ) + ∫ z, (b z + g (f z)) * φ z := by
        rw [hPQ, add_assoc, add_comm (∫ z, g (f z) * φ z), ← integral_add hi1 hi2]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    _ = _ := (hQe h φ).symm

/-- **The ray read is the pure read of the total field.** If the additive term of a pull-back
through `F` is `g ∘ F + t` on the source window, then it reads `h + regular U g` with the term
`t` alone. -/
theorem pullAdd_total {U V : Window} {F : ℂ → ℂ} {t g : ℂ → ℝ} {T : ℂ → ℝ}
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (ht : ContinuousOn t (points V))
    (hgc : ContinuousOn (fun z => g (F z)) (points V)) (hgU : LocallyIntegrableOn g (points U))
    (hT : EqOn T (fun z => t z + g (F z)) (points V)) (h : Fld U) :
    pullAdd V F T h = pullAdd V F t (h + regular U g) := by
  rw [pullAdd_add_regular hd hi hm ht hgc hgU h]
  exact N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) hT

end TotalField

end IGBlueprint.Lib.N27_1
