import IGBlueprint.Lib.N19_1CorField
import IGBlueprint.Lib.N17_1FinRet
import IGBlueprint.Lib.N17_1FinFrame

/-!
# Node 19.1, corrected: the law of the past

`ret_law`: the initial part of a filling chord up to the visit of `-x`, read through `z ↦ z/(1+z/x)`, is the chord of
the word `pastW`. `exists_past`: a field with this counterflow and its boundary walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin
open IGBlueprint.Lib.N16_1Fin (counterflow_path retarget_path continuous_mob mob Nice)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ} {w : Word} {x : ℝ}

/-- **The law of the past.** -/
theorem ret_law (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) :
    (chordal K w).map (fun c => (c.through {realPt (-x)}).map (mob x⁻¹)) = chordal K (pastW K w x) := by
  have hK0 : 0 < K := by linarith
  have hk := N15_1.dual_pos hK
  have hk4 := N15_1.dual_lt_four hK
  obtain ⟨o1, o2⟩ := outW_facts hK0 hw.1.1
  have hol : (outW K w).legal := ⟨o1, fun s r hr => by rw [outW_cum hK0 hw.1.1 s hr]; exact hw.1.2 s r hr⟩
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK (b := outS K w) outS_valid hol rfl
  have hx' : x⁻¹ ≠ 0 := (inv_pos.2 hx).ne'
  have hlaw : P.map (fun ω => (X ω).path) = chordal K w := F.law.trans o2
  have hv1 := ae_of_ae_map F.meas (p := fun c => realPt (-x) ∈ c.trace) (by
    rw [hlaw]; exact visit_filling hK hw (neg_ne_zero.2 hx.ne'))
  have hvis : ∀ᵐ ω ∂P, ((x⁻¹ : ℝ) : ℂ) ∈ infinitySourceChart.tipSet (fun t => (X ω).W t) ⊤ := by
    filter_upwards [F.live, hv1] with ω hs h2
    rw [hs.mem_trace] at h2
    obtain ⟨t, ht⟩ := h2.resolve_left (OnePoint.coe_ne_infty _)
    refine ⟨t, le_top, ?_⟩
    show infinitySourceChart.tipAt (X ω).W t _
    rw [Theorem14.BR4aPath.tipAt_inf_iff hs.trace hs.2.2.1 hs.2.2.2,
      show (X ω).η t = ((-x : ℝ) : ℂ) from OnePoint.coe_injective ht]
    push_cast
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  have hBR := Theorem14.BR4aIn.br4aStatement_of_thm12_thm13 InteractingSLE.Wire.T14Asm7.h12
    InteractingSLE.Wire.T14Asm7.h13 InteractingSLE.Wire.T14Asm7.h12₀ InteractingSLE.Wire.T14Asm7.h13₀
  obtain ⟨hv, Wv, ζv, ℓ, htr, hcv, -, hae⟩ := hBR (dual K) hk hk4 _ _ outS_valid P h F.gff
    _ _ F.flow (F.live.mono fun ω h => h.2.1) x⁻¹ hx' hvis
  have hgv : IsGFFWithBoundaryData P hv (pastS K w x).value (pastS K w x).changes := by
    have h1 := Supp9.IsGFFWithBoundaryData.recenter outS_valid x⁻¹ F.gff
    have h2 : hv = fun ω => Exist.flowField x⁻¹ 0 (h ω) := funext fun ω =>
      Theorem14.GW2aPiece.eq_flowField_of_isChartTransport (htr ω)
    rw [h2]
    exact h1
  obtain ⟨q1, q2, q3⟩ := counterflow_path hk (dual_dual hK0) pastS_valid hgv hcv (past_legal hK hx hw) rfl
  have e : ∀ᵐ ω ∂P, ((X ω).path.through {realPt (-x)}).map (mob x⁻¹) = drvPath (fun t => Wv t ω) (ζv ω) := by
    filter_upwards [F.live, q3, hae, hvis] with ω hs h2 h3 h4
    obtain ⟨-, s', hs', hsW', hsp'⟩ := h2
    obtain ⟨-, -, hm, hr, ht⟩ := h3
    rw [hsp']
    have h5 := retarget_path hs hs' hx' hm hr (by rw [hsW']; exact ht) h4
    rw [h5, inv_inv]
  have hmth : Measurable fun c : Curve => (c.through {realPt (-x)}).map (mob x⁻¹) :=
    (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hmth.aemeasurable F.meas]
  exact (Measure.map_congr e).trans q2

/-- **The field of the past**, with its counterflow and its boundary walks. -/
theorem exists_past (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (h : Ω → HField) (X : Ω → Stage) (E : History Ω),
      N17_1Fin.Frame K (pastS K w x) (pastW K w x) P h X E :=
  exists_frame hK pastS_valid (past_legal hK hx hw) rfl

end IGBlueprint.Lib.N19_1Cor
