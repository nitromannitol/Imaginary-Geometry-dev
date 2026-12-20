import IGBlueprint.Lib.N10_1Augment

/-! The first low-width time. We cap this time at the terminal stop.
When the cap comes first the interval for the drift estimate is empty
up to a singleton. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1


open ProbabilityTheory InteractingSLE.Zhan

variable {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (c : ℝ) (N : ℝ≥0) (σ : Ω → ℝ≥0)

def widthStop (ω : Ω) : ℝ≥0 := min (hittingBtwn H (Iic c) 0 N ω) (σ ω)

theorem widthStop_le (ω : Ω) : widthStop H c N σ ω ≤ σ ω := min_le_right _ _

variable {H c N σ}

theorem stopping_widthStop {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hm : ∀ t, Measurable[𝓖 t] (H t)) (hc : ∀ ω, Continuous (H · ω))
    (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (widthStop H c N σ ω : WithTop ℝ≥0) := by
  simp only [widthStop,WithTop.coe_min]
  exact (QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed
    (𝓕 := 𝓖) (U := H) hm hc isClosed_Iic N).min hσ

theorem widthStop_early {ω : Ω} (hc : Continuous (H · ω)) (h0 : c < H 0 ω) :
    c ≤ H (widthStop H c N σ ω) ω := by
  have h := mem_closure_compl_of_le_hittingBtwn (F := Iic c) (N := N)
    (X := H) hc (not_le.mpr h0) (show widthStop H c N σ ω ≤ _ from min_le_left _ _)
  exact (closure_minimal (show (Iic c)ᶜ ⊆ Ici c from fun y ht =>
    (not_le.mp (show ¬ y ≤ c from ht)).le) isClosed_Ici) h

theorem widthStop_late {ω : Ω} (hc : Continuous (H · ω)) (hN : σ ω ≤ N)
    (hmono : AntitoneOn (H · ω) (Icc 0 (σ ω))) {t : ℝ≥0}
    (ht : widthStop H c N σ ω < t) (htσ : t ≤ σ ω) : H t ω ≤ c := by
  have hs : hittingBtwn H (Iic c) 0 N ω < t :=
    (min_lt_iff.mp ht).resolve_right (not_lt.mpr htσ)
  have hex : ∃ j ∈ Icc (0 : ℝ≥0) N, H j ω ∈ Iic c := by
    by_contra hn
    have he : hittingBtwn H (Iic c) 0 N ω = N := by simp only [hittingBtwn,hn,↓reduceIte]
    rw [he] at hs
    exact hs.not_ge (htσ.trans hN)
  exact (hmono ⟨bot_le,hs.le.trans htσ⟩ ⟨bot_le,htσ⟩ hs.le).trans
    (mem_of_hittingBtwn hc isClosed_Iic hex)

theorem ae_widthStop_late {ω : Ω} (hc : Continuous (H · ω)) (hN : σ ω ≤ N)
    (hmono : AntitoneOn (H · ω) (Icc 0 (σ ω))) :
    ∀ᵐ s ∂(volume.restrict (Icc ((widthStop H c N σ ω : ℝ≥0) : ℝ) (σ ω))),
      H s.toNNReal ω ≤ c := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h0 := (NNReal.coe_nonneg _).trans hs.1.le
  refine widthStop_late hc hN hmono ?_ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ h0]
  exact hs.1

end IGBlueprint.Lib.N10_1
