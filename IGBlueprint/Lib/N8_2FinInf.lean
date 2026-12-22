import IGBlueprint.Lib.MathlibAll

/-!
# Node 8.2: lower semicontinuous functions as limits of Lipschitz functions

`exists_lip`: a bounded lower semicontinuous function with values in `[0,∞]` on a metric space is the
increasing limit of bounded Lipschitz functions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Fin

variable {X : Type*} [PseudoMetricSpace X]

/-- The largest `K`-Lipschitz function below `f`. -/
def infc (f : X → ℝ) (K : ℕ) (x : X) : ℝ := ⨅ y, f y + K * dist x y

variable {f : X → ℝ}

theorem infc_bdd (h0 : ∀ x, 0 ≤ f x) (K : ℕ) (x : X) : BddBelow (range fun y => f y + K * dist x y) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; have := h0 y; positivity⟩

theorem infc_nonneg (h0 : ∀ x, 0 ≤ f x) (K : ℕ) (x : X) : 0 ≤ infc f K x := by
  haveI : Nonempty X := ⟨x⟩
  exact le_ciInf fun y => by have := h0 y; positivity

theorem infc_le (h0 : ∀ x, 0 ≤ f x) (K : ℕ) (x : X) : infc f K x ≤ f x := by
  refine (ciInf_le (infc_bdd h0 K x) x).trans ?_
  simp

theorem infc_mono (h0 : ∀ x, 0 ≤ f x) (x : X) : Monotone fun K => infc f K x := fun K K' h => by
  haveI : Nonempty X := ⟨x⟩
  refine ciInf_mono (infc_bdd h0 K x) fun y => ?_
  gcongr

theorem infc_lip (h0 : ∀ x, 0 ≤ f x) (K : ℕ) (x x' : X) : |infc f K x - infc f K x'| ≤ K * dist x x' := by
  have key : ∀ x x', infc f K x ≤ infc f K x' + K * dist x x' := fun x x' => by
    haveI : Nonempty X := ⟨x⟩
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y => ?_
    have h1 := ciInf_le (infc_bdd h0 K x) y
    have h2 : (K : ℝ) * dist x y ≤ K * dist x x' + K * dist x' y := by
      rw [← mul_add]; gcongr; exact dist_triangle _ _ _
    show infc f K x - _ ≤ _
    unfold infc
    linarith
  have h1 := key x x'
  have h2 := key x' x
  rw [dist_comm x' x] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem infc_tendsto (h0 : ∀ x, 0 ≤ f x) {x : X} (hf : LowerSemicontinuousAt f x) :
    Tendsto (fun K => infc f K x) atTop (𝓝 (f x)) := by
  haveI : Nonempty X := ⟨x⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun K => (infc_le h0 K x).trans_lt ha⟩
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hf b hb)
  obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
  filter_upwards [eventually_ge_atTop N] with K hK
  refine hab.trans_le (le_ciInf fun y => ?_)
  by_cases hy : dist x y < δ
  · have h2 := h1 (y := y) (by rwa [dist_comm])
    have : 0 ≤ (K : ℝ) * dist x y := by positivity
    linarith
  · have h2 : b < K * dist x y := by
      calc b = b / δ * δ := by field_simp
        _ < N * δ := by gcongr
        _ ≤ K * dist x y := by gcongr; exact not_lt.1 hy
    linarith [h0 y]

/-- **Lower semicontinuous functions are increasing limits of Lipschitz functions.** -/
theorem exists_lip {F : X → ℝ≥0∞} (hF : LowerSemicontinuous F) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ x, F x ≤ M) : ∃ G : ℕ → X → ℝ, (∀ K x, 0 ≤ G K x) ∧ (∀ K x, G K x ≤ M.toReal) ∧
      (∀ K x x', |G K x - G K x'| ≤ K * dist x x') ∧ (∀ x, Monotone fun K => G K x) ∧
      (∀ K x, ENNReal.ofReal (G K x) ≤ F x) ∧ ∀ x, ⨆ K, ENNReal.ofReal (G K x) = F x := by
  have hfin : ∀ x, F x ≠ ⊤ := fun x => ne_top_of_le_ne_top hM (hb x)
  set f : X → ℝ := fun x => (F x).toReal with hf
  have h0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hle : ∀ K x, ENNReal.ofReal (infc f K x) ≤ F x := fun K x => by
    rw [← ENNReal.ofReal_toReal (hfin x)]
    exact ENNReal.ofReal_le_ofReal (infc_le h0 K x)
  have hlsc : LowerSemicontinuous f := fun x a ha => by
    rcases lt_or_ge a 0 with h | h
    · exact .of_forall fun y => h.trans_le (h0 y)
    · have h1 : ENNReal.ofReal a < F x := (ENNReal.ofReal_lt_iff_lt_toReal h (hfin x)).2 ha
      filter_upwards [hF x _ h1] with y hy
      exact (ENNReal.ofReal_lt_iff_lt_toReal h (hfin y)).1 hy
  refine ⟨infc f, infc_nonneg h0, fun K x => (infc_le h0 K x).trans
    (ENNReal.toReal_mono hM (hb x)), infc_lip h0, infc_mono h0, hle, fun x => ?_⟩
  have h1 : Monotone fun K => ENNReal.ofReal (infc f K x) := fun K K' h =>
    ENNReal.ofReal_le_ofReal (infc_mono h0 x h)
  refine tendsto_nhds_unique (tendsto_atTop_iSup h1) ?_
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (infc_tendsto h0 (hlsc x))
  rwa [show ENNReal.ofReal (f x) = F x from ENNReal.ofReal_toReal (hfin x)] at h2

end IGBlueprint.Lib.N8_2Fin
