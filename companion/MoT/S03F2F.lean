import MoT.S03F2B
import MoT.S03F2D

/-!
# F2, part F: symmetric pins, reflected cells, even tests
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (IsZeroBoundaryGFF restrictTo)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

/-! ## The symmetric pin -/

/-- `(σ + σ ∘ conj)/2` -/
def symPin (σ : Measure ℂ) : Measure ℂ := (2 : ℝ≥0∞)⁻¹ • (σ + σ.map star)

section Sym
variable {σ : Measure ℂ}

theorem meas_star : Measurable (star : ℂ → ℂ) := continuous_star.measurable

theorem emb_star : MeasurableEmbedding (star : ℂ → ℂ) :=
  (Homeomorph.mk (Equiv.mk star star star_star star_star) continuous_star continuous_star).measurableEmbedding

theorem integral_symPin {f : ℂ → ℝ} (h1 : Integrable f σ) (h2 : Integrable (fun z => f (star z)) σ) :
    Integrable f (symPin σ) ∧
      ∫ z, f z ∂(symPin σ) = 2⁻¹ * (∫ z, f z ∂σ + ∫ z, f (star z) ∂σ) := by
  have h3 : Integrable f (σ.map star) := (emb_star.integrable_map_iff).2 h2
  refine ⟨(h1.add_measure h3).smul_measure (by simp), ?_⟩
  rw [symPin, integral_smul_measure, integral_add_measure h1 h3, emb_star.integral_map]
  simp

theorem int_star (hσ : IsPin hWin σ) (z : ℂ) : Integrable (fun w => kerC z (star w)) σ := by
  simpa only [← kerC_star] using hσ.int (star z)

theorem pot_sym (hσ : IsPin hWin σ) (z : ℂ) :
    pot kerC (symPin σ) z = 2⁻¹ * (pot kerC σ z + pot kerC σ (star z)) := by
  have h := (integral_symPin (hσ.int z) (int_star hσ z)).2
  simp only [← kerC_star] at h
  exact h

theorem symPin_pin (hσ : IsPin hWin σ) : IsPin ⊤ (symPin σ) := by
  have := hσ.prob
  have hp : IsProbabilityMeasure (σ.map star) := inferInstance
  obtain ⟨R, hR⟩ := hσ.bdd
  refine ⟨⟨?_⟩, ⟨R, ?_⟩, ?_, fun z => (integral_symPin (hσ.int z) (int_star hσ z)).1, ?_⟩
  · simp only [symPin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by simp) (by simp)]
  · refine Measure.ae_smul_measure ?_ _
    refine ae_add_measure_iff.2 ⟨hR, ?_⟩
    refine (ae_map_iff meas_star.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 ?_
    filter_upwards [hR] with w hw
    rwa [norm_star]
  · refine Eventually.of_forall fun w => subset_closure ?_
    exact mem_univ w
  · rw [funext (pot_sym hσ)]
    exact continuous_const.mul (hσ.cont.add (hσ.cont.comp continuous_star))

theorem pot_sym_star (hσ : IsPin hWin σ) (z : ℂ) :
    pot kerC (symPin σ) (star z) = pot kerC (symPin σ) z := by
  rw [pot_sym hσ, pot_sym hσ, star_star, add_comm]

theorem pinKer_sym_star (hσ : IsPin hWin σ) (z w : ℂ) :
    pinKer kerC (symPin σ) (star z) (star w) = pinKer kerC (symPin σ) z w := by
  unfold pinKer
  rw [pot_sym_star hσ, pot_sym_star hσ, kerC_star, star_star]

/-- The even part of the plane field pinned at the symmetric pin is the half-plane field pinned at `σ`. -/
theorem pinKer_sym (hσ : IsPin hWin σ) :
    (fun z w => pinKer kerC (symPin σ) z w + pinKer kerC (symPin σ) z (star w)) = pinKer kerH σ := by
  have := hσ.prob
  have hs := symPin_pin hσ
  have hG := good_pin hs
  obtain ⟨R, hR⟩ := hσ.bdd
  have hi : Integrable (pot kerC (symPin σ)) σ := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hs.cont.continuousOn
    refine Integrable.of_bound hs.cont.aestronglyMeasurable C ?_
    filter_upwards [hR] with w hw
    exact hC w (by simpa using hw)
  have hq : ∀ z, pot kerH σ z = 2 * pot kerC (symPin σ) z := fun z => by
    rw [pot_kerH hσ.int, pot_sym hσ]; ring
  have h1 := (integral_symPin hi (by simpa only [pot_sym_star hσ] using hi)).2
  simp only [pot_sym_star hσ] at h1
  funext z w
  unfold pinKer
  rw [hq z, hq w, pot_sym_star hσ, funext hq, integral_const_mul, h1, kerH_eq]
  ring

end Sym

/-! ## Reflected cells -/

/-- the union of the cell and its reflection; for a half-disk its double -/
def Cell.dbl (C : Cell) : Window :=
  ⟨{z | z ∈ C.full ∨ star z ∈ C.full}, C.full.isOpen.union (C.full.isOpen.preimage continuous_star)⟩

theorem mem_dbl {C : Cell} {z : ℂ} : z ∈ C.dbl ↔ z ∈ C.full ∨ star z ∈ C.full := Iff.rfl

theorem dbl_star {C : Cell} {z : ℂ} (h : z ∈ C.dbl) : star z ∈ C.dbl := by
  rcases h with h | h
  · exact Or.inr (by rwa [star_star])
  · exact Or.inl h

theorem ball_star {x r : ℝ} {z : ℂ} (h : z ∈ ballWin (x : ℂ) r) : star z ∈ ballWin (x : ℂ) r := by
  change star z ∈ Metric.ball (x : ℂ) r
  have h' : z ∈ Metric.ball (x : ℂ) r := h
  rw [mem_ball_iff_norm] at h' ⊢
  have e : star z - (x : ℂ) = star (z - x) := by simp
  rwa [e, norm_star]

theorem dbl_half (x r : ℝ) : (Cell.half x r).dbl = ballWin (x : ℂ) r := by
  refine TopologicalSpace.Opens.ext (Set.ext fun z => ⟨fun h => ?_, fun h => Or.inl h⟩)
  rcases h with h | h
  · exact h
  · rw [← star_star z]; exact ball_star h

theorem dbl_bdd (C : Cell) : Bornology.IsBounded (C.dbl : Set ℂ) := by
  have h1 : Bornology.IsBounded (C.full : Set ℂ) := by cases C <;> exact ball_bdd _ _
  obtain ⟨R, hR⟩ := h1.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz => ?_
  rcases hz with h | h
  · exact hR h
  · have := hR h
    rwa [mem_closedBall_zero_iff, norm_star, ← mem_closedBall_zero_iff] at this

theorem dom_le_full (C : Cell) : C.dom ≤ C.full := by
  cases C
  · exact le_rfl
  · exact inf_le_left

theorem dom_le_dbl (C : Cell) : C.dom ≤ C.dbl := fun _ hz => Or.inl (dom_le_full C hz)

variable {C : Cell}

theorem dom_le_half (hC : C.Fits hWin) : C.dom ≤ hWin := by
  cases C
  · exact hC
  · exact inf_le_right

/-- the part of the double in `ℍ` is the cell -/
theorem mem_dom (hC : C.Fits hWin) {z : ℂ} (hz : 0 < z.im) (h : z ∈ C.dbl) : z ∈ C.dom := by
  cases C with
  | disk c r =>
    rcases h with h | h
    · exact h
    · have h1 : 0 < (star z).im := hC h
      simp at h1; linarith
  | half x r => rw [dbl_half] at h; exact ⟨h, hz⟩

theorem dbl_disjoint {C C' : Cell} (hC : C.Fits hWin) (hC' : C'.Fits hWin)
    (h : Disjoint (points C.dom) (points C'.dom)) : Disjoint (C.dbl : Set ℂ) (C'.dbl) := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  have key : ∀ w : ℂ, 0 < w.im → w ∈ C.dbl → w ∈ C'.dbl → False := fun w hw h1 h2 =>
    Set.disjoint_left.1 h (mem_dom hC hw h1) (mem_dom hC' hw h2)
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · exact key (star z) (by simpa using h1) (dbl_star hz) (dbl_star hz')
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (C.dbl ⊓ C'.dbl).isOpen z ⟨hz, hz'⟩
    have h2 : z + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z ε := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h3 := hb h2
    refine key _ ?_ h3.1 h3.2
    simp [h1]; exact hε
  · exact key z h1 hz hz'

theorem dbl_null {σ : Measure ℂ} (hσ : IsPin hWin σ) (hC : C.Fits hWin) (h0 : σ (points C.full) = 0) :
    symPin σ (C.dbl : Set ℂ) = 0 := by
  have h1 : σ (C.dbl : Set ℂ) = 0 := by
    have hu : (C.dbl : Set ℂ) = (C.full : Set ℂ) ∪ star ⁻¹' (C.full : Set ℂ) := rfl
    rw [hu, measure_union_null_iff]
    refine ⟨h0, ?_⟩
    cases C with
    | disk c r =>
      have h2 : ∀ᵐ w ∂σ, w ∉ star ⁻¹' ((Cell.disk c r).full : Set ℂ) := by
        filter_upwards [hσ.mem] with w hw hw'
        have h3 : 0 < (star w).im := hC hw'
        have h4 : w ∈ {z : ℂ | 0 ≤ z.im} :=
          closure_minimal (fun (z : ℂ) (hz : 0 < z.im) => hz.le)
            (isClosed_le continuous_const Complex.continuous_im) hw
        have h5 : 0 ≤ w.im := h4
        simp at h3; linarith
      exact compl_mem_ae_iff.1 h2
    | half x r =>
      refine measure_mono_null (fun z hz => ?_) h0
      rw [← star_star z]; exact ball_star hz
  have h2 : (star : ℂ → ℂ) ⁻¹' (C.dbl : Set ℂ) = C.dbl :=
    Set.ext fun z => ⟨fun h => by rw [← star_star z]; exact dbl_star h, fun h => dbl_star h⟩
  simp only [symPin, Measure.smul_apply, Measure.add_apply]
  rw [Measure.map_apply meas_star C.dbl.isOpen.measurableSet, h2, h1]; simp

theorem closure_dbl (hC : C.Fits hWin) {z : ℂ} (hz : 0 < z.im) (h : z ∈ closure (C.dbl : Set ℂ)) :
    z ∈ closure (points C.dom) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine closure_mono ?_ (ho.inter_closure ⟨hz, h⟩)
  exact fun w hw => mem_dom hC hw.1 hw.2

end MoT.S03F2
