import MoTWeld.InwardFold
import MoTWeld.TranslatedArea
import MoT.S16C3BE

/-!
# A real translation of the strip: the inward averages along all radii

If a shore of a strip field has inward averages and a length along all radii, so has the shore of the translated field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PlaneShores

open Labelled

theorem kernel_move (τ y ε t : ℝ) (w : ℂ) :
    Lib.N76_1CircleRead.circleKernel t ((y : ℂ), ε) (w - τ) = Lib.N76_1CircleRead.circleKernel t (((y + τ : ℝ) : ℂ), ε) w := by
  unfold Lib.N76_1CircleRead.circleKernel
  unfold Real.circleAverage
  congr 2
  funext θ
  have : w - τ - circleMap (y : ℂ) ε θ = w - circleMap ((y + τ : ℝ) : ℂ) ε θ := by simp only [circleMap]; push_cast; ring
  exact congrArg (Lib.N76_1CircleRead.scaledBump t) this

theorem inwardTerm_trans (τ : ℝ) (g : Fld quantumStrip) (y ε : ℝ) (n j : ℕ) :
    inwardTerm (tr τ g) y ε n j = inwardTerm g (y + τ) ε n j := by
  by_cases hε : ε ∈ Ioo (0 : ℝ) 1
  · obtain ⟨φ, h1, h2⟩ := StripSum.term_test (y := y) hε n j
    obtain ⟨φ', h1', h2'⟩ := StripSum.term_test (y := y + τ) hε n j
    obtain ⟨ψ, h3, h4⟩ := tr_apply τ g φ
    rw [h2, h2', h4]
    congr 2
    ext w
    rw [h3, h1, h1', kernel_move]
    congr 1
    unfold StripSum.cut; simp
  · unfold inwardTerm; rw [ite_eq_right hε, ite_eq_right hε]

theorem inwardInner_trans (τ : ℝ) (g : Fld quantumStrip) (y ε : ℝ) (n : ℕ) : inwardInner (tr τ g) y ε n = inwardInner g (y + τ) ε n := by
  unfold inwardInner; congr 1; funext j; exact inwardTerm_trans τ g y ε n j

theorem inwardAverage_trans (τ : ℝ) (g : Fld quantumStrip) (y ε : ℝ) : inwardAverage (tr τ g) y ε = inwardAverage g (y + τ) ε := by
  unfold inwardAverage; congr 1; funext n; exact inwardInner_trans τ g y ε n

theorem converges_trans (τ : ℝ) {g : Fld quantumStrip} {y ε : ℝ} (H : InwardConverges g (y + τ) ε) : InwardConverges (tr τ g) y ε := by
  have e1 : ∀ n, inwardTerm (tr τ g) y ε n = inwardTerm g (y + τ) ε n := fun n => funext fun j => inwardTerm_trans τ g y ε n j
  have e2 : inwardInner (tr τ g) y ε = inwardInner g (y + τ) ε := funext fun n => inwardInner_trans τ g y ε n
  unfold InwardConverges
  simp only [e1, e2, inwardAverage_trans]
  exact H

theorem patch_trans (τ : ℝ) {g : Fld quantumStrip} (H : InwardPatch g) : InwardPatch (tr τ g) := fun K hK => by
  have hc : Continuous fun y : ℝ => y + τ := by fun_prop
  obtain ⟨δ, hδ, h1, h2⟩ := H _ (hK.image hc)
  refine ⟨δ, hδ, ?_, fun y hy ε hε => converges_trans τ (h2 _ (mem_image_of_mem _ hy) ε hε)⟩
  have h3 : ContinuousOn (fun p : ℝ × ℝ => (p.1 + τ, p.2)) (K ×ˢ Ioo 0 δ) := by fun_prop
  refine (h1.comp h3 fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2⟩).congr fun p _ => ?_
  exact inwardAverage_trans τ g p.1 p.2

/-- `y ↦ y - τ`. -/
def backR (τ : ℝ) : ℝ ≃ₜ ℝ := Homeomorph.subRight τ

theorem approx_trans (γ τ : ℝ) (g : Fld quantumStrip) (ε : ℝ) :
    stripLengthApprox γ (tr τ g) ε = (stripLengthApprox γ g ε).map (backR τ) := by
  have hm : Measurable (backR τ) := (backR τ).continuous.measurable
  have hp : MeasurePreserving (backR τ) (volume : Measure ℝ) volume := measurePreserving_sub_right volume τ
  unfold stripLengthApprox
  by_cases hε : ε ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left hε, ite_eq_left hε]
    ext S hS
    rw [Measure.map_apply hm hS]
    unfold weight
    rw [withDensity_apply _ hS, withDensity_apply _ (hm hS), ← hp.setLIntegral_comp_preimage_emb (backR τ).measurableEmbedding]
    refine lintegral_congr fun y => ?_
    show ENNReal.ofReal (ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage (tr τ g) (backR τ y) ε / 2)) = _
    rw [inwardAverage_trans, show backR τ y + τ = y from sub_add_cancel y _]
  · rw [ite_eq_right hε, ite_eq_right hε, Measure.map_zero]

theorem length_trans {γ : ℝ} (τ : ℝ) {g : Fld quantumStrip} {ν : Measure ℝ} (H : StripLengthLimit γ g ν) :
    StripLengthLimit γ (tr τ g) (ν.map (backR τ)) := by
  have h := vague_homeo (backR τ) preimage_univ H
  unfold StripLengthLimit
  rwa [show stripLengthApprox γ (tr τ g) = fun ε => (stripLengthApprox γ g ε).map (backR τ) from funext (approx_trans γ τ g)]

theorem circle_trans (τ : ℝ) {g : Fld quantumStrip} (H : CirclePatch g (points quantumStrip)) : CirclePatch (tr τ g) (points quantumStrip) :=
  fun K hKU hK => by
  have hc : Continuous fun z : ℂ => z + τ := by fun_prop
  have hs : (fun z : ℂ => z + τ) '' K ⊆ points quantumStrip := by rintro _ ⟨z, hz, rfl⟩; exact (trans_strip τ).2 (hKU hz)
  obtain ⟨δ, hδ, h1, h2⟩ := H _ hs (hK.image hc)
  have h3 : ContinuousOn (fun p : ℂ × ℝ => (p.1 + (τ : ℂ), p.2)) (K ×ˢ Ioo 0 δ) := by fun_prop
  refine ⟨δ, hδ, (h1.comp h3 fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2⟩).congr fun p _ => quantumCircle_trans τ g p.1 p.2, fun z hz r hr => ?_⟩
  obtain ⟨h4, h5⟩ := h2 _ (mem_image_of_mem _ hz) r hr
  have h6 := (ball_trans τ).1 h4
  refine ⟨h6, ?_⟩
  -- for large `n` the pairings are the terms
  have ev : ∀ {w : ℂ}, Metric.closedBall w r ⊆ points quantumStrip →
      ∀ᶠ n : ℕ in atTop, Metric.closedBall w (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip := fun {w} hw => by
    obtain ⟨d, hd, hd'⟩ := (isCompact_closedBall w r).exists_cthickening_subset_open quantumStrip.isOpen hw
    have h7 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h7.eventually (gt_mem_nhds hd)] with n hn
    refine Subset.trans ?_ hd'
    rw [cthickening_closedBall hd.le hr.1.le]
    exact Metric.closedBall_subset_closedBall (by linarith)
  rw [quantumCircle_trans]
  refine h5.congr' ?_
  filter_upwards [ev h4, ev h6] with n a b
  have e1 : circleTerm (tr τ g) z r n = tr τ g (circleTest (U := quantumStrip) z r n) := ite_eq_left ⟨hr.1, b⟩
  have e2 : circleTerm g (z + τ) r n = g (circleTest (U := quantumStrip) (z + τ) r n) := ite_eq_left ⟨hr.1, a⟩
  rw [← e1, ← e2, circleTerm_trans]

/-- The two shores of a translated strip. -/
theorem shore_trans (τ : ℝ) (g : Fld quantumStrip) (s : Side) : stripShore (tr τ g) s = tr (s.sign * τ) (stripShore g s) := by
  cases s
  · rw [stripShore_left 1, stripShore_left 1, tr_eq 1, tr_eq 1, chg_comp 1 (Disk.conf_trans τ) conf_turn,
      chg_comp 1 conf_turn (Disk.conf_trans _)]
    congr 1
    funext z
    simp only [Function.comp_apply, Side.sign]; push_cast; ring
  · rw [stripShore_right, stripShore_right]; simp [Side.sign]

/-! ## A limit along all radii is the chosen one -/

theorem approx_fin {γ : ℝ} {g : Fld quantumStrip} (H : InwardPatch g) {B : Set ℝ} (hB : IsCompact B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), stripLengthApprox γ g ε B < ⊤ := by
  obtain ⟨δ, hδ, h1, -⟩ := H B hB
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
  have h2 : ContinuousOn (fun y : ℝ => inwardAverage g y ε) B :=
    h1.comp (f := fun y : ℝ => (y, ε)) (by fun_prop) fun y hy => ⟨hy, hε⟩
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (f := fun y => ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage g y ε / 2)) (by fun_prop)
  unfold stripLengthApprox weight
  rw [ite_eq_left hε1, withDensity_apply _ hB.measurableSet]
  refine (setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC y hy))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.measure_lt_top

theorem tendsto_dyadic₀ : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem stripLimit_eq {γ : ℝ} {g : Fld quantumStrip} (hp : InwardPatch g) {ν : Measure ℝ} (H : StripLengthLimit γ g ν) :
    stripLengthLimit γ g = ν :=
  Lib.N76_1Fin.dyadicMeasure_eq isOpen_univ ⟨H.1, H.2.1, fun _ _ hBc => tendsto_dyadic₀.eventually (approx_fin hp hBc),
    fun f h1 h2 h3 => (H.2.2 f h1 h2 h3).comp tendsto_dyadic₀⟩

end MoT.Weld.PlaneShores
