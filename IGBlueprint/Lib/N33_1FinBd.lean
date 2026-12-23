import IGBlueprint.Lib.N33_1FinBdField
import IGBlueprint.Lib.N33_1FinBdPair
import IGBlueprint.Lib.N19_1CorRet
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N5_2FinC

/-!
# Node 33.1, the real targets

`boundaryStep : BoundaryStep`: for a filling word, `K ≥ 8` and a real `e ≠ 0`, the retargeted word is legal, and the chord
stopped at its first visit of `e`, read in the chart of the target `e`, together with the field read in this chart, has the
coupled law of the retargeted word.

The chord and its field are the counterflow of a flow field `g` with the returned field of `g` (`counterflow_pair`). The chord up
to its visit of `e` is, in the chart, the counterflow of the recentred field `g(· - 1/e)` (theorem of IG I, as in node 16.1), whose
returned field is the field seen from the target (`field_move`). Its word has the heights of the retargeted word (`moved_heights`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1FinBd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin
open IGBlueprint.Lib.N16_1Fin (retarget_path Nice counterflow_path continuous_mob mob)
open IGBlueprint.Lib.N19_1Cor (outS outS_valid ret_outS pastS pastS_valid pastW retS retS_valid outW visit_filling)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ} {w : Word} {e : ℝ}

theorem filling_branching (hK : 4 < K) (hw : w.filling K) : w.branching K := by
  refine ⟨hw.1, fun s r hr => (hw.2 s r hr).trans_lt ?_⟩
  unfold crit
  linarith

/-- The heights of the word of step data are the data, off a finite set. -/
theorem word_heights (hK : 0 < K) {b : Steps} (hb : b.valid) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (b.word K 0 0).heights K y = b.value y := by
  refine ⟨insert 0 b.changes, (Finset.finite_toSet _).insert _, fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  have h := N5_2Fin.heights_value hK hb 0 0 hy.1 (by rw [add_zero]; exact hy.2)
  rwa [add_zero, zero_mul, add_zero] at h

/-- **The word of the recentred field has the heights of the retargeted word.** -/
theorem moved_heights (hK : 4 < K) (hw : w.filling K) (he : e ≠ 0) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (pastW K w (-e)).heights K y = (w.retarget K e).heights K y := by
  have hK0 : 0 < K := by linarith
  have ho : e < 0 → (w.swap.positiveTarget K (-e)).ordered := fun h =>
    N35_3.positive_ordered (N15_3.ordered_swap hw.1.1) K (neg_pos.2 h)
  obtain ⟨S₁, h1, k1⟩ := word_heights hK0 (retS_valid (K := K) (pastS_valid (K := K) (w := w) (x := -e)))
  obtain ⟨S₂, h2, k2⟩ := heights_retarget hw.1.1 hK0 he ho
  refine ⟨insert 0 (insert (-e) (S₁ ∪ S₂)), ((h1.union h2).insert _).insert _, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨hy0, hye, hy1, hy2⟩ := hy
  refine (k1 y hy1).trans (Eq.trans ?_ (k2 y hy2).symm)
  have hs : e + y ≠ 0 := fun h => hye (by linarith)
  have hu : -(-y⁻¹ + (-e)⁻¹)⁻¹ = e * y / (e + y) := by
    rw [show -y⁻¹ + (-e)⁻¹ = -((e + y) / (e * y)) by field_simp; ring, inv_neg, neg_neg, inv_div]
  have hun : -y⁻¹ + (-e)⁻¹ < 0 ↔ 0 < (e + y) / (e * y) := by
    rw [show -y⁻¹ + (-e)⁻¹ = -((e + y) / (e * y)) by field_simp; ring, neg_lt_zero]
  show -(-w.heights K (-(-y⁻¹ + (-e)⁻¹)⁻¹) + -(Real.pi * chiC (dual K)) +
      -chiC (dual K) * liftBoundary (-y⁻¹ + (-e)⁻¹)) + Real.pi * chiC (dual K) +
      chiC (dual K) * liftBoundary y = _
  rw [hu, chi_neg hK0]
  unfold liftBoundary turnAt
  rw [if_congr hun rfl rfl]
  rcases lt_or_gt_of_ne he with h | h <;> rcases lt_or_gt_of_ne hy0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hs with h3 | h3
  · rw [ite_eq_right (not_lt.2 (div_neg_of_neg_of_pos h3 (mul_pos_of_neg_of_neg h h0)).le), ite_eq_left h0,
      ite_eq_left (by linarith), ite_eq_left h]; ring
  · linarith
  · rw [ite_eq_left (div_pos_of_neg_of_neg h3 (mul_neg_of_neg_of_pos h h0)), ite_eq_right (not_lt.2 h0.le),
      ite_eq_left (by linarith), ite_eq_left h]; ring
  · rw [ite_eq_right (not_lt.2 (div_neg_of_pos_of_neg h3 (mul_neg_of_neg_of_pos h h0)).le),
      ite_eq_right (not_lt.2 h0.le), ite_eq_right (by linarith), ite_eq_left h]; ring
  · rw [ite_eq_left (div_pos_of_neg_of_neg h3 (mul_neg_of_pos_of_neg h h0)), ite_eq_left h0,
      ite_eq_left (by linarith), ite_eq_right (not_lt.2 h.le)]; ring
  · rw [ite_eq_right (not_lt.2 (div_neg_of_pos_of_neg h3 (mul_neg_of_pos_of_neg h h0)).le), ite_eq_left h0,
      ite_eq_right (by linarith), ite_eq_right (not_lt.2 h.le)]; ring
  · linarith
  · rw [ite_eq_left (div_pos h3 (mul_pos h h0)), ite_eq_right (not_lt.2 h0.le),
      ite_eq_right (by linarith), ite_eq_right (not_lt.2 h.le)]; ring

theorem pair_out (hK : 0 < K) (hw : w.ordered) : paired K (outW K w) = paired K w := by
  obtain ⟨S, hS, h⟩ := word_heights hK (retS_valid (K := K) (outS_valid (K := K) (w := w)))
  refine paired_eq_of_heights hK (N5_2.word_ordered _ _ _ _) hw (hS.insert 0) fun y hy => ?_
  rw [mem_insert_iff, not_or] at hy
  exact (h y hy.2).trans (ret_outS hy.1)

theorem real_step (hK : 4 < K) (hw : w.filling K) (he : e ≠ 0) :
    HasLawOn (paired K w) (fun x => ((x.1.through {realPt e}).map (targetMap (-e)), targetField K e x.2))
      (paired K (w.retarget K e)) := by
  have hK0 : 0 < K := by linarith
  have hk := N15_1.dual_pos hK
  have hk4 := N15_1.dual_lt_four hK
  have hleg : (w.retarget K e).legal := N35_3.sums35 K w hK (filling_branching hK hw) e he
  obtain ⟨S, hS, hh⟩ := moved_heights hK hw he
  have hpo : (pastW K w (-e)).ordered := N5_2.word_ordered _ _ _ _
  have hpast : (pastW K w (-e)).legal := ⟨hpo, fun s r hr => by
    rw [N8_4Fin.cum_of_heights hK0 hpo hleg.1 hS hh s r hr]; exact hleg.2 s r hr⟩
  obtain ⟨o1, o2⟩ := N19_1Cor.outW_facts hK0 hw.1.1
  have hol : (outW K w).legal :=
    ⟨o1, fun s r hr => by rw [N19_1Cor.outW_cum hK0 hw.1.1 s hr]; exact hw.1.2 s r hr⟩
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK (b := outS K w) outS_valid hol rfl
  have hv : -e⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero he)
  have hlaw : P.map (fun ω => (X ω).path) = chordal K w := F.law.trans o2
  have hv1 := ae_of_ae_map F.meas (p := fun c => realPt e ∈ c.trace) (by
    rw [hlaw]; exact visit_filling hK hw he)
  have hvis : ∀ᵐ ω ∂P, ((-e⁻¹ : ℝ) : ℂ) ∈ infinitySourceChart.tipSet (fun t => (X ω).W t) ⊤ := by
    filter_upwards [F.live, hv1] with ω hs h2
    rw [hs.mem_trace] at h2
    obtain ⟨t, ht⟩ := h2.resolve_left (OnePoint.coe_ne_infty _)
    refine ⟨t, le_top, ?_⟩
    show infinitySourceChart.tipAt (X ω).W t _
    rw [Theorem14.BR4aPath.tipAt_inf_iff hs.trace hs.2.2.1 hs.2.2.2,
      show (X ω).η t = ((e : ℝ) : ℂ) from OnePoint.coe_injective ht]
    push_cast
    have : (e : ℂ) ≠ 0 := by exact_mod_cast he
    field_simp
  have hBR := Theorem14.BR4aIn.br4aStatement_of_thm12_thm13 InteractingSLE.Wire.T14Asm7.h12
    InteractingSLE.Wire.T14Asm7.h13 InteractingSLE.Wire.T14Asm7.h12₀ InteractingSLE.Wire.T14Asm7.h13₀
  obtain ⟨hf, Wv, ζv, ℓ, htr, hcv, -, hae⟩ := hBR (dual K) hk hk4 _ _ outS_valid P h F.gff
    _ _ F.flow (F.live.mono fun ω h => h.2.1) (-e⁻¹) hv hvis
  have hfe : hf = fun ω => Exist.flowField (-e⁻¹) 0 (h ω) := funext fun ω =>
    Theorem14.GW2aPiece.eq_flowField_of_isChartTransport (htr ω)
  have hgv : IsGFFWithBoundaryData P hf (pastS K w (-e)).value (pastS K w (-e)).changes := by
    have h1 := Supp9.IsGFFWithBoundaryData.recenter outS_valid (-e⁻¹) F.gff
    rw [hfe]
    unfold pastS
    rw [inv_neg]
    exact h1
  -- the chord with its field, and the counterflow of the recentred field with its field
  have p1 := counterflow_pair hk (dual_dual hK0) outS_valid F.gff F.flow hol rfl
  have p2 := counterflow_pair hk (dual_dual hK0) pastS_valid hgv hcv hpast rfl
  rw [pair_out hK0 hw.1.1] at p1
  rw [paired_eq_of_heights hK0 hpo hleg.1 hS hh] at p2
  obtain ⟨-, -, q3⟩ := counterflow_path hk (dual_dual hK0) pastS_valid hgv hcv hpast rfl
  set Φ : Curve × HField → Curve × HField :=
    fun x => ((x.1.through {realPt e}).map (targetMap (-e)), targetField K e x.2) with hΦ
  have hΦm : Measurable Φ :=
    (((N61_1.measurable_cmap (N33_1Fin.continuous_targetMap (neg_ne_zero.2 he))).comp
      (N37_3.measurable_through isClosed_singleton)).comp measurable_fst).prodMk
      ((measurable_targetField he).comp measurable_snd)
  have hae2 : (fun ω => (drvPath (fun t => Wv t ω) (ζv ω), returnField (Real.pi * chiC (dual K)) (chiC (dual K)) (hf ω)))
      =ᵐ[P] Φ ∘ fun ω => (drvPath (fun t => (X ω).W t) (X ω).life,
        returnField (Real.pi * chiC (dual K)) (chiC (dual K)) (h ω)) := by
    filter_upwards [F.live, q3, hae, hvis] with ω hs h2 h3 h4
    obtain ⟨-, s', hs', hsW', hsp'⟩ := h2
    obtain ⟨-, -, hm, hr, ht⟩ := h3
    refine Prod.ext ?_ ?_
    · show drvPath _ _ = ((drvPath (X ω).W (X ω).life).through {realPt e}).map (targetMap (-e))
      rw [hsp', hs.2.1, hs.drvPath]
      have h5 := retarget_path hs hs' hv hm hr (by rw [hsW']; exact ht) h4
      rw [h5, N33_1Fin.targetMap_eq (neg_ne_zero.2 he), inv_neg, inv_neg, inv_inv, neg_neg]
    · show returnField _ _ (hf ω) = targetField K e _
      rw [hfe]
      exact field_move hK0 he _ _
  refine ⟨hΦm.aemeasurable, ?_⟩
  rw [← p1.2, AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable p1.1, ← p2.2]
  exact (Measure.map_congr hae2).symm

end IGBlueprint.Lib.N33_1FinBd

namespace IGBlueprint.Lib.N33_1Fin

/-- **Step 2 of node 33.1: the target change at a real point, jointly with the field.** -/
theorem boundaryStep : BoundaryStep := fun {K w} hK hw e he =>
  have hK4 : 4 < K := by linarith
  ⟨N35_3.sums35 K w hK4 (N33_1FinBd.filling_branching hK4 hw) e he, N33_1FinBd.real_step hK4 hw he⟩

end IGBlueprint.Lib.N33_1Fin
