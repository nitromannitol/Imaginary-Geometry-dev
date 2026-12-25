import MoTWeld.Defs
import MoT.S03F3M
import MoT.S10BrA
import IGBlueprint.Lib.N76_1InwardRead
import IGBlueprint.Lib.N76_1FinTransport

/-!
# The lengths of a strip field do not see a translation of the strip

For every field `g`, whether the limits exist or not, the length `stripLengthLimit γ (tr m g)` of the translated field is the image of
`stripLengthLimit γ g` under `y ↦ y - m`. So the centering does not change the two total lengths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.Weld.JumpLaw

open MoT.Anc

/-- The field read after the translation by `m`. -/
def tr (m : ℝ) (g : Fld quantumStrip) : Fld quantumStrip := pullAdd quantumStrip (fun z => z + m) (fun _ => 0) g

theorem conf_tr (m : ℝ) : Conf (fun z => z + (m : ℂ)) quantumStrip quantumStrip where
  diff := by fun_prop
  inj z _ w _ h := by simpa using h
  maps z hz := by
    rw [mem_strip] at hz ⊢
    simpa using hz

theorem corr_tr (γ m : ℝ) : corr γ (fun z : ℂ => z + (m : ℂ)) = fun _ => 0 := by
  funext z
  have : deriv (fun z : ℂ => z + (m : ℂ)) z = 1 := by simp
  simp [corr, this]

theorem tr_chg (γ m : ℝ) (g : Fld quantumStrip) : tr m g = chg γ quantumStrip (fun z => z + (m : ℂ)) g := by
  unfold tr chg; rw [corr_tr]

theorem tr_shore (m : ℝ) (g : Fld quantumStrip) (s : Side) : stripShore (tr m g) s = tr (s.sign * m) (stripShore g s) := by
  cases s
  · rw [stripShore_left 1, stripShore_left 1, tr_chg 1, tr_chg 1, chg_comp 1 (conf_tr m) conf_turn, chg_comp 1 conf_turn (conf_tr _)]
    congr 1
    funext z; simp only [Function.comp_apply, Side.sign]; push_cast; ring
  · rw [stripShore_right, stripShore_right]; simp [Side.sign]

/-! ## Reading at a translated test -/

/-- The value of a translated field at a test. -/
theorem tr_eval (m : ℝ) (g : Fld quantumStrip) (φ ψ : Test quantumStrip) (h : ∀ z, ψ (z + m) = φ z) : tr m g φ = g ψ := by
  obtain ⟨χ, hχ, he⟩ := S03F3.push_eval (conf_tr m) φ
  have h1 : tr m g φ = g χ := he g
  have e : χ = ψ := by
    ext z
    have h2 := h (z - m)
    rw [sub_add_cancel] at h2
    rw [h2]
    by_cases hz : z - m ∈ points quantumStrip
    · have h3 := hχ.val (z - m) hz
      have hd : deriv (fun z : ℂ => z + (m : ℂ)) (z - m) = 1 := by simp
      rw [hd, sub_add_cancel] at h3
      simpa using h3
    · rw [S03F1.test_off φ hz]
      refine hχ.off z ?_
      rintro ⟨w, hw, rfl⟩
      exact hz (by simpa using hw)
  rw [h1, e]

/-- The cut test of `inwardTerm`. -/
def cut (y ε : ℝ) (n j : ℕ) (w : ℂ) : ℝ := Real.smoothTransition ((j:ℝ)*w.im-1) * circleTest (U := ⊤) (y:ℂ) ε n w

open Lib.N76_1CircleRead in
theorem cut_eq (y ε : ℝ) (n j : ℕ) (w : ℂ) :
    cut y ε n j w = Real.smoothTransition ((j:ℝ)*w.im-1) * circleKernel ((n:ℝ)+1)⁻¹ ((y : ℂ), ε) w := by
  have hd : (0 : ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  unfold cut
  exact congrArg _ (Lib.N76_1InwardRead.circleTest_plane_apply hd ((y : ℂ), ε) w)

open Lib.N76_1CircleRead in
theorem kernel_tr (δ : ℝ) (y m ε : ℝ) (w : ℂ) :
    circleKernel δ (((y + m : ℝ) : ℂ), ε) (w + m) = circleKernel δ ((y : ℂ), ε) w := by
  have h : ∀ θ : ℝ, w + (m : ℂ) - circleMap ((y + m : ℝ) : ℂ) ε θ = w - circleMap (y : ℂ) ε θ := fun θ => by
    simp only [circleMap]; push_cast; ring
  unfold circleKernel Real.circleAverage
  simp only [h]

theorem cut_tr (y m ε : ℝ) (n j : ℕ) (w : ℂ) : cut (y + m) ε n j (w + m) = cut y ε n j w := by
  rw [cut_eq, cut_eq, kernel_tr]; simp

theorem cut_test {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (y : ℝ) (n j : ℕ) (z : ℂ) : asTest quantumStrip (cut y ε n j) z = cut y ε n j z := by
  have h := Lib.N76_1InwardRead.inward_test_good n j (p := (y, ε)) hε
  have e : cut y ε n j = fun w => Real.smoothTransition ((j:ℝ)*w.im-1) *
      Lib.N76_1CircleRead.circleKernel ((n:ℝ)+1)⁻¹ ((y : ℂ), ε) w := funext (cut_eq y ε n j)
  refine MoT.S10.asTest_coe ?_ ?_ ?_ z
  · rw [e]; exact h.1
  · rw [e]; exact h.2.1
  · rw [e, points_strip]; exact h.2.2

/-! ## The regularized lengths -/

theorem term_tr (m : ℝ) (g : Fld quantumStrip) (y ε : ℝ) (n : ℕ) : inwardTerm (tr m g) y ε n = inwardTerm g (y + m) ε n := by
  funext j
  unfold inwardTerm
  split_ifs with hε
  · congr 1
    exact tr_eval m g (asTest quantumStrip (cut y ε n j)) (asTest quantumStrip (cut (y + m) ε n j)) fun z => by
      rw [cut_test hε, cut_test hε, cut_tr]
  · rfl

theorem average_tr (m : ℝ) (g : Fld quantumStrip) (y ε : ℝ) : inwardAverage (tr m g) y ε = inwardAverage g (y + m) ε := by
  have h : inwardInner (tr m g) y ε = inwardInner g (y + m) ε := by
    funext n; unfold inwardInner; rw [term_tr]
  unfold inwardAverage; rw [h]

/-- The translation of the line. -/
def mv (m : ℝ) : ℝ ≃ₜ ℝ := (Homeomorph.addRight m).symm

theorem approx_tr (γ m : ℝ) (g : Fld quantumStrip) (ε : ℝ) : stripLengthApprox γ (tr m g) ε = (stripLengthApprox γ g ε).map (mv m) := by
  unfold stripLengthApprox
  split_ifs with hε
  · simp only [average_tr]
    ext B hB
    have hm : Measurable (mv m) := (mv m).continuous.measurable
    unfold weight
    rw [Measure.map_apply hm hB, withDensity_apply _ hB, withDensity_apply _ (hm hB)]
    have h := (measurePreserving_add_right (volume : Measure ℝ) m).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight m).measurableEmbedding
      (fun y => ENNReal.ofReal (ε ^ (γ^2/4)*Real.exp (γ*inwardAverage g y ε/2))) (mv m ⁻¹' B)
    rw [← h]
    congr 2
    ext x
    show x ∈ B ↔ (mv m) (x + m) ∈ B
    rw [show (mv m) (x + m) = x from (Homeomorph.addRight m).symm_apply_apply x]
  · rw [Measure.map_zero]

/-! ## The limit -/

theorem dyadic_map (T : ℝ ≃ₜ ℝ) {a : ℝ → Measure ℝ} {μ : Measure ℝ} (h : dyadicVague univ a μ) :
    dyadicVague univ (fun ε => (a ε).map T) (μ.map T) := by
  have hm : Measurable T := T.continuous.measurable
  have hK : ∀ B : Set ℝ, IsCompact B → IsCompact (T ⁻¹' B) := fun B hB => T.isCompact_preimage.2 hB
  refine ⟨by simp, fun B _ hB => ?_, fun B _ hB => ?_, fun f hf hfc _ => ?_⟩
  · rw [Measure.map_apply hm hB.measurableSet]; exact h.2.1 _ (subset_univ _) (hK B hB)
  · filter_upwards [h.2.2.1 _ (subset_univ _) (hK B hB)] with n hn
    rwa [Measure.map_apply hm hB.measurableSet]
  · have h1 := h.2.2.2 (f ∘ T) (hf.comp T.continuous) (hfc.comp_homeomorph T) (subset_univ _)
    simp only [T.measurableEmbedding.integral_map]
    exact h1

theorem dyadicMeasure_map (T : ℝ ≃ₜ ℝ) (a : ℝ → Measure ℝ) :
    dyadicMeasure univ (fun ε => (a ε).map T) = (dyadicMeasure univ a).map T := by
  by_cases H : ∃ μ, dyadicVague univ a μ
  · obtain ⟨μ, hμ⟩ := H
    rw [Lib.N76_1Fin.dyadicMeasure_eq isOpen_univ hμ, Lib.N76_1Fin.dyadicMeasure_eq isOpen_univ (dyadic_map T hμ)]
  · have H' : ¬∃ μ, dyadicVague univ (fun ε => (a ε).map T) μ := by
      rintro ⟨μ, hμ⟩
      have h := dyadic_map T.symm hμ
      have e : (fun ε => ((a ε).map T).map T.symm) = a := by
        funext ε
        rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable]
        simp
      rw [e] at h
      exact H ⟨_, h⟩
    unfold dyadicMeasure
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

/-- **The length of a translated strip field.** -/
theorem limit_tr (γ m : ℝ) (g : Fld quantumStrip) : stripLengthLimit γ (tr m g) = (stripLengthLimit γ g).map (mv m) := by
  unfold stripLengthLimit
  rw [← dyadicMeasure_map]
  congr 1
  funext ε; exact approx_tr γ m g ε

theorem total_tr (γ m : ℝ) (g : Fld quantumStrip) (s : Side) :
    stripLengthLimit γ (stripShore (tr m g) s) univ = stripLengthLimit γ (stripShore g s) univ := by
  rw [tr_shore, limit_tr, Measure.map_apply (mv _).continuous.measurable MeasurableSet.univ, preimage_univ]

/-- Centering does not change the two lengths. -/
theorem lens_center (γ : ℝ) (k : Fld quantumStrip) : lens γ (centerDiskAtMedian γ k) = lens γ k := by
  unfold lens centerDiskAtMedian
  exact Prod.ext (congrArg ENNReal.toReal (total_tr γ _ k .left)) (congrArg ENNReal.toReal (total_tr γ _ k .right))

end MoT.Weld.JumpLaw
