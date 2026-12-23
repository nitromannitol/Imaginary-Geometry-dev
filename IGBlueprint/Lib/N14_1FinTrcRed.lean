import IGBlueprint.Lib.N14_1FinTrcStkB
import IGBlueprint.Lib.N14_1FinTrcKer
import IGBlueprint.Lib.N14_1FinTrcMea
import IGBlueprint.Lib.N10_7FinAwl
import IGBlueprint.Lib.N10_9CpFin
import IGBlueprint.Lib.N7_4FinC

/-!
# Node 11.4 for models without returns: from strokes to the comparison of two laws

* `Linked`: the measure `μ` is below the image of a stroke, `μ'` is above the image of a second stroke, the two strokes
  have the same reference, the second one has room.
* `linked_le`: then `μ ≤ M • μ'`, and `M` depends on the numbers only.
* `Crs E`: the simple crossings of the box `E` near its axis, a measurable set; `exhaust`: it is enough to compare the laws
  for compact families of crossings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N11_3Fin (seg Cut exists_cut seg_ends seg_cont seg_trace mid_mem run_cont I0 I1 through_idem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- Two strokes with the same reference, one above `μ` and one below `μ'`. -/
def Linked (k δ B H : ℝ) (N m : ℕ) (r r₂ : Side → ℝ) (μ μ' : Measure Curve) : Prop :=
  ∃ F G : BoxData, F.valid N H ∧ G.valid N H ∧ F.fixed.launch ∉ F.box.w ∧
    ∃ T T' : Stroke m, T.Valid F G k r r₂ N B δ H ∧ T'.Valid F G k r r₂ N B δ H ∧ T.R = T'.R ∧
      ∃ (Z : Set (Curve × Curve)) (J : Curve × Curve → Curve), MeasurableSet Z ∧ Z ⊆ T'.room F r δ ∧ Measurable J ∧
        μ ≤ ((T.law F k).restrict Z).map J ∧ ((T'.law F k).restrict Z).map J ≤ μ'

/-- **Linked laws are comparable**, with a constant which depends on the numbers only. -/
theorem linked_le (k δ B : ℝ) {H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N m : ℕ) (r r₂ : Side → ℝ)
    (hr : ∀ s, -2 < r s) (hr₂ : ∀ s, -2 < r₂ s) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ μ μ', Linked k δ B H N m r r₂ μ μ' → μ ≤ M • μ' := by
  obtain ⟨M, hM, h⟩ := two_strokes_uni (H := H) k δ B hk hd hB N m r r₂ hr hr₂
  refine ⟨M, hM, fun μ μ' ⟨F, G, hF, hG, hq, T, T', hT, hT', e, Z, J, hZ, hZr, hJ, h1, h2⟩ => ?_⟩
  refine h1.trans ((Measure.map_mono (h F G hF hG hq T T' hT hT' e Z hZ hZr) hJ).trans ?_)
  rw [Measure.map_smul (hf := hJ.aemeasurable)]
  exact Measure.le_iff.2 fun S _ => by
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_right (Measure.le_iff'.1 h2 S) _

/-! ### The crossings -/

/-- The simple crossings of the box near its axis. -/
structure Crs (E : EndBox) (c : Curve) : Prop where
  simple : c.Simple
  self : E.crossing c = c
  start : c.start ∈ E.v
  finish : c.finish ∈ E.w
  near : c.trace ⊆ E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}

variable {E : EndBox}

theorem Crs.across (hE : E.valid) {c : Curve} (h : Crs E c) : E.across c := by
  have hc := run_cont c
  obtain ⟨T, σ, C, -, -⟩ := exists_cut hE c
  have hT := C.T_mem
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans hT.2⟩
  have e := h.self
  rw [C.cross] at e
  have e1 := (seg_ends hc hσ hT).1
  have e2 := (seg_ends hc hσ hT).2
  rw [e] at e1 e2
  have h0 : σ = 0 := (h.simple I0 hσ e1).symm
  have h1 : T = 1 := (h.simple I1 hT e2).symm
  refine ⟨h.simple, h.start, h.finish, h.near.trans (image_mono ?_), ?_⟩
  · rintro z ⟨z1, z2, z3⟩
    exact ⟨⟨z1, z2.trans_lt (by norm_num)⟩, z3⟩
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ (hv | hw)
    · exact C.v_off t ⟨ht.1.le, ht.2.le⟩ (h0 ▸ ht.1) (h1 ▸ ht.2.le) hv
    · exact C.w_off t ⟨ht.1.le, ht.2.le⟩ (h1 ▸ ht.2) hw

theorem measurableSet_crs (hE : E.valid) : MeasurableSet {c : Curve | Crs E c} := by
  have hc : IsClosed (E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}) := by
    have fc : IsClosed EndBox.frame := N11_3Fin.frame_compact.isClosed
    have h1 : IsClosed {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} :=
      fc.inter ((isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
        (isClosed_Icc.preimage Complex.continuous_re))
    exact ((N11_3Fin.frame_compact.of_isClosed_subset h1 fun z hz => hz.1).image_of_continuousOn
      (hE.1.mono fun z hz => hz.1)).isClosed
  convert N4_5I.measurableSet_simple.inter ((measurableSet_eq_fun (N11_3Fin.meas_crossing hE) measurable_id).inter
    ((N11_3Fin.meas_start (N11_3Fin.v_closed hE)).inter ((N11_3Fin.meas_finish (N11_3Fin.w_closed hE)).inter
      (N17_2Chart.isClosed_traceIn hc).measurableSet))) using 1
  ext c
  constructor
  · intro h; have h : Crs E c := h; exact ⟨h.simple, h.self, h.start, h.finish, h.near⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- **The crossing of a simple curve which passes the box.** -/
theorem Pass.crs (hE : E.valid) {U : Region} {X : Curve} (h : Pass E U X) (hs : X.Simple) : Crs E (E.crossing X) := by
  have hc := run_cont X
  obtain ⟨T, σ, C, -, -⟩ := exists_cut hE X
  have hT := C.T_mem
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans hT.2⟩
  have hv : X.run σ ∈ E.v := by
    have := h.ext.1
    rwa [C.toV, (seg_ends hc I0 hσ).2] at this
  have hw : X.run T ∈ E.w := by
    have := h.inn.1
    rwa [C.fromW, (seg_ends hc hT I1).1] at this
  have hlt : σ < T := lt_of_le_of_ne C.σ_mem.2 fun e => by
    rw [e] at hv
    exact disjoint_left.1 (N11_3Fin.vw_disjoint hE) hv hw
  have hS : (E.crossing X).Simple := by
    rw [C.cross]
    refine N11_3Fin.simple_ofFun (seg_cont hc hσ hT) fun s hs' t ht e => ?_
    have := hs (mid_mem hσ hT hs') (mid_mem hσ hT ht) e
    have h0 : (T - σ) ≠ 0 := (sub_pos.2 hlt).ne'
    exact mul_left_cancel₀ h0 (add_left_cancel this)
  refine ⟨hS, ?_, ?_, ?_, h.mid⟩
  · have e1 : E.toW (E.crossing X) = E.crossing X := by
      unfold EndBox.toW
      rw [C.cross]
      have := N11_3Fin.seg_through_eq hc hσ hT (N11_3Fin.w_closed hE) (x := 1) I1 (fun y hy hy1 => ?_)
        (by rwa [mul_one, add_sub_cancel])
      · rwa [mul_one, add_sub_cancel] at this
      · exact C.w_off _ (mid_mem hσ hT hy) (by nlinarith [hy.1])
    have e2 : E.crossing (E.crossing X) = ((E.crossing X).rev.through E.v).rev := by
      conv_lhs => unfold EndBox.crossing
      rw [show E.toW (((E.toW X).rev.through E.v).rev) = E.crossing X from e1]
    rw [e2]
    have e3 : (E.crossing X).rev = (E.toW X).rev.through E.v := by
      show (((E.toW X).rev.through E.v).rev).rev = _
      exact N6_5Fin.rev_rev _
    rw [e3, through_idem (N11_3Fin.v_closed hE)]
    rfl
  · rw [C.cross, (seg_ends hc hσ hT).1]; exact hv
  · rw [C.cross, (seg_ends hc hσ hT).2]; exact hw

/-! ### Compact families of crossings are enough -/

/-- **Exhaustion.** Let `cr x ∈ S` for almost all `x` in the test `A`. If the law of the record on `A` satisfies the bound for
every compact family of values of `cr` in `S`, then it satisfies the bound. -/
theorem exhaust {μ ν : Measure Curve} [IsFiniteMeasure μ] {A S : Set Curve} (hS : MeasurableSet S)
    {cr L : Curve → Curve} (hcr : Measurable cr) (hL : Measurable L) (h : ∀ᵐ x ∂μ, x ∈ A → cr x ∈ S) {M : ℝ≥0∞}
    (hK : ∀ K : Set Curve, compactCurves K → K ⊆ S → (μ.restrict (A ∩ cr ⁻¹' K)).map L ≤ M • ν) :
    (μ.restrict A).map L ≤ M • ν := by
  refine Measure.le_iff.2 fun Q hQ => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set η := (μ.restrict A).map cr with hη
  obtain ⟨K, hKS, hKc, hKε⟩ := hS.exists_isCompact_sdiff_lt (measure_ne_top η S) (ENNReal.coe_pos.2 hε).ne'
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have h1 := Measure.le_iff'.1 (hK K (N10_9Fin.compact_curves hKc) hKS) Q
  rw [Measure.map_apply hL hQ, Measure.restrict_apply (hL hQ)] at h1 ⊢
  have h2 : η (S \ K) = μ (cr ⁻¹' (S \ K) ∩ A) := by
    rw [hη, Measure.map_apply hcr (hS.diff hKm), Measure.restrict_apply (hcr (hS.diff hKm))]
  have h3 : μ (L ⁻¹' Q ∩ A) ≤ μ ((L ⁻¹' Q ∩ (A ∩ cr ⁻¹' K)) ∪ (cr ⁻¹' (S \ K) ∩ A)) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with x hx
    rintro ⟨hx1, hx2⟩
    by_cases hc : cr x ∈ K
    · exact Or.inl ⟨hx1, hx2, hc⟩
    · exact Or.inr ⟨⟨hx hx2, hc⟩, hx2⟩
  refine h3.trans ((measure_union_le _ _).trans (add_le_add h1 ?_))
  rw [← h2]; exact hKε.le

end IGBlueprint.Lib.N14_1FinTrc
