import IGBlueprint.Lib.MathlibAll

/-!
# Node 14.1, uniqueness: the domination step on one side of a Hahn set

IG.tex 6880-6893. Two families of records are compared through the two sampling orders
(the forward bounds against `E ⊗ B`, `A ⊗ B` and the backward bounds against `D ⊗ C'`). On the
part `Fᶜ` of a Hahn decomposition where `D^ν ≤ D^π`, the longer left records of `ν` are dominated
by the shorter left records of `π`, weighted by the reference output `B(X, Fᶜ)`.

* **`hahn_step`**: `E^ν(dX) B(X,Fᶜ) ≤ (C/c)² A^π(dX) B(X,Fᶜ)`.
* **`restrict_le_of_withDensity_le`**: cancelling the common positive weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **The domination step** (display after (bichordback) in IG.tex). -/
theorem hahn_step {Eν Aπ : Measure X} {Dν Dπ : Measure Y} {Pν Pπ : Measure (X × Y)}
    [SFinite Eν] [SFinite Aπ] [SFinite Dν] [SFinite Dπ]
    (B : Kernel X Y) [IsSFiniteKernel B] (C' : Kernel Y X) [IsSFiniteKernel C']
    {c C : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h1 : c • (Eν ⊗ₘ B) ≤ Pν) (h2 : Pν ≤ C • (Dν ⊗ₘ C').map Prod.swap)
    (h3 : c • (Dπ ⊗ₘ C').map Prod.swap ≤ Pπ) (h4 : Pπ ≤ C • (Aπ ⊗ₘ B))
    {F : Set Y} (hF : MeasurableSet F) (hD : Dν.restrict Fᶜ ≤ Dπ.restrict Fᶜ) :
    Eν.withDensity (fun x => B x Fᶜ) ≤ (C / c) ^ 2 • Aπ.withDensity (fun x => B x Fᶜ) := by
  refine Measure.le_iff.2 fun U hU => ?_
  have hFc := hF.compl
  rw [Measure.smul_apply, withDensity_apply _ hU, withDensity_apply _ hU, smul_eq_mul]
  have hUF : MeasurableSet (U ×ˢ Fᶜ) := hU.prod hFc
  have hsw : Prod.swap ⁻¹' (U ×ˢ Fᶜ) = Fᶜ ×ˢ U := preimage_swap_prod _ _
  have e1 := h1 (U ×ˢ Fᶜ)
  have e2 := h2 (U ×ˢ Fᶜ)
  have e3 := h3 (U ×ˢ Fᶜ)
  have e4 := h4 (U ×ˢ Fᶜ)
  simp only [Measure.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  rw [Measure.compProd_apply_prod hU hFc] at e1 e4
  rw [Measure.map_apply measurable_swap hUF, hsw, Measure.compProd_apply_prod hFc hU] at e2 e3
  have hmid : ∫⁻ y in Fᶜ, C' y U ∂Dν ≤ ∫⁻ y in Fᶜ, C' y U ∂Dπ := lintegral_mono' hD le_rfl
  set I := ∫⁻ x in U, B x Fᶜ ∂Eν
  set J := ∫⁻ x in U, B x Fᶜ ∂Aπ
  have key : c * I ≤ C * (c⁻¹ * (C * J)) := by
    have hπ : ∫⁻ y in Fᶜ, C' y U ∂Dπ ≤ c⁻¹ * (C * J) :=
      calc ∫⁻ y in Fᶜ, C' y U ∂Dπ = c⁻¹ * (c * ∫⁻ y in Fᶜ, C' y U ∂Dπ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]
        _ ≤ c⁻¹ * (C * J) := mul_le_mul' le_rfl (e3.trans e4)
    refine e1.trans (e2.trans ?_)
    gcongr
    exact hmid.trans hπ
  calc I = c⁻¹ * (c * I) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]
    _ ≤ c⁻¹ * (C * (c⁻¹ * (C * J))) := by gcongr
    _ = (C / c) ^ 2 * J := by rw [div_eq_mul_inv]; ring

/-- **Cancelling a common finite positive weight.** -/
theorem restrict_le_of_withDensity_le {μ μ' : Measure X} {g : X → ℝ≥0∞} (hg : Measurable g)
    (hgt : ∀ x, g x ≠ ∞) {a : ℝ≥0∞} (hle : μ.withDensity g ≤ a • μ'.withDensity g) :
    μ.restrict {x | 0 < g x} ≤ a • μ'.restrict {x | 0 < g x} := by
  set S := {x | 0 < g x} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hg
  set h : X → ℝ≥0∞ := S.indicator fun x => (g x)⁻¹ with hh
  have hhm : Measurable h := (hg.inv).indicator hSm
  have hgh : g * h = S.indicator 1 := by
    funext x
    by_cases hx : x ∈ S
    · simp only [Pi.mul_apply, hh, indicator_of_mem hx, Pi.one_apply]
      exact ENNReal.mul_inv_cancel (ne_of_gt hx) (hgt x)
    · simp only [Pi.mul_apply, hh, indicator_of_notMem hx, mul_zero]
  have hmu : ∀ ν : Measure X, ν.restrict S = (ν.withDensity g).withDensity h := fun ν => by
    rw [← withDensity_mul _ hg hhm, hgh, withDensity_indicator hSm, withDensity_one]
  rw [hmu μ, hmu μ', ← withDensity_smul_measure]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl hle) le_rfl

end IGBlueprint.Lib.N14_1
