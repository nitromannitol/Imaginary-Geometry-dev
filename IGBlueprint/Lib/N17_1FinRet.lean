import IGBlueprint.Lib.N17_1FinWord

/-!
# Node 17.1: the law of the past

`ret_law_le`: the initial part of an adjacent chord up to the visit of `-x`, for left weight at most `K/2-4`
(the computation of node 16.1 at the critical weight included). `past_law`: the critical case.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

/-- The initial part up to the visit of `-x`, as the counterflow of a recentred field. -/
theorem ret_space_le {K b a x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b ≤ crit K) (ha : -2 < a)
    (hx : 0 < x) {w : Word} (hl : w.legal)
    (hw : flowWord K (returnData (Real.pi * chiC (16 / K)) (chiC (16 / K)) (shiftData K b a x))
      (returnExcept (shiftJumps K b a x)) 0 = w) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (c : Ω → Curve) (h : Ω → LQGMetric.DistOn upperHalfPlaneOpens)
      (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      AEMeasurable c P ∧ P.map c = adjLaw K b a ∧
      IsGFFWithBoundaryData P h (shiftData K b a x) (shiftJumps K b a x) ∧
      IsCenteredCounterflowDriver (16 / K) P h W ζ ∧
      P.map (fun ω => ((c ω).through {realPt (-x)}).map (mob x⁻¹)) = chordal K w ∧
      ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ ∃ s : Stage, Nice s ∧ (s.W = fun t => W t ω) ∧
        ((c ω).through {realPt (-x)}).map (mob x⁻¹) = s.path := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk : 0 < 16 / K := by positivity
  have hk4 : 16 / K < 4 := by rw [div_lt_iff₀ hK0]; linarith [hK.1]
  have hKk : 16 / (16 / K) = K := by field_simp
  set k := 16 / K with hkdef
  set P := (adjWord K b a).gffLaw
  have hs := adjWord_isSorted K b a
  have hcf := isCenteredCounterflowDriver_canon hk hs
  have hgff : IsGFFWithBoundaryData P (canonField k) (adjData k K b a) (returnExcept (adjWord K b a).jumps) :=
    isGFF_canonField k hs
  have : IsProbabilityMeasure P := inferInstance
  have hret : flowWord K (returnData (Real.pi * chiC k) (chiC k) (adjData k K b a))
      (returnExcept (returnExcept (adjWord K b a).jumps)) 0 = Word.adjacent b a := unshift_word hK0
  obtain ⟨p1, p2, p3⟩ := counterflow_path hk hKk (isPC_adjData K b a) hgff hcf (N7_1.legal_adj hb ha) hret
  set W' := fun (t : ℝ≥0) g => (canonDrv hk (adjWord K b a) g).1 t
  set ζ' := fun g => (canonDrv hk (adjWord K b a) g).2
  have hx' : x⁻¹ ≠ 0 := (inv_pos.2 hx).ne'
  -- the visit of `-x`
  have hv0 : ∀ᵐ c ∂adjLaw K b a, realPt (-x) ∈ c.trace := by
    filter_upwards [(N15_2Fill.n15_2 K b a hK hb ha .left).1 hb'] with c hc
    exact hc ⟨-x, by simpa [Side.ray, Side.sign] using hx, rfl⟩
  have hv1 := ae_of_ae_map p1 (p := fun c => realPt (-x) ∈ c.trace) (by rw [p2]; exact hv0)
  have hvis : ∀ᵐ ω ∂P, ((x⁻¹ : ℝ) : ℂ) ∈ infinitySourceChart.tipSet (fun t => W' t ω) ⊤ := by
    filter_upwards [p3, hv1] with ω h1 h2
    obtain ⟨-, s, hs, hsW, hsp⟩ := h1
    rw [hsp, hs.mem_trace] at h2
    obtain ⟨t, ht⟩ := h2.resolve_left (OnePoint.coe_ne_infty _)
    refine ⟨t, le_top, ?_⟩
    show infinitySourceChart.tipAt (fun t => W' t ω) t _
    rw [← hsW, Theorem14.BR4aPath.tipAt_inf_iff hs.trace hs.2.2.1 hs.2.2.2,
      show s.η t = ((-x : ℝ) : ℂ) from OnePoint.coe_injective ht]
    push_cast
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  have hBR := Theorem14.BR4aIn.br4aStatement_of_thm12_thm13 InteractingSLE.Wire.T14Asm7.h12
    InteractingSLE.Wire.T14Asm7.h13 InteractingSLE.Wire.T14Asm7.h12₀ InteractingSLE.Wire.T14Asm7.h13₀
  obtain ⟨hv, Wv, ζv, ℓ, htr, hcv, -, hae⟩ := hBR k hk hk4 _ _ (isPC_adjData K b a) P (canonField k) hgff
    W' ζ' hcf (p3.mono fun ω h => h.1) x⁻¹ hx' hvis
  have hgv : IsGFFWithBoundaryData P hv (shiftData K b a x) (shiftJumps K b a x) := by
    have h1 := Supp9.IsGFFWithBoundaryData.recenter (isPC_adjData K b a) x⁻¹ hgff
    have h2 : hv = fun ω => Exist.flowField x⁻¹ 0 (canonField k ω) := funext fun ω =>
      Theorem14.GW2aPiece.eq_flowField_of_isChartTransport (htr ω)
    rw [h2]
    exact h1
  obtain ⟨q1, q2, q3⟩ := counterflow_path hk hKk (isPC_shiftData K b a x) hgv hcv hl hw
  have e : ∀ᵐ ω ∂P, ((drvPath (fun t => W' t ω) (ζ' ω)).through {realPt (-x)}).map (mob x⁻¹) =
      drvPath (fun t => Wv t ω) (ζv ω) := by
    filter_upwards [p3, q3, hae, hvis] with ω h1 h2 h3 h4
    obtain ⟨-, s, hs, hsW, hsp⟩ := h1
    obtain ⟨-, s', hs', hsW', hsp'⟩ := h2
    obtain ⟨-, -, hm, hr, ht⟩ := h3
    rw [hsp', hsp]
    have h5 := retarget_path hs hs' hx' hm (by rw [hsW]; exact hr) (by rw [hsW, hsW']; exact ht)
      (by rw [hsW]; exact h4)
    rw [h5, inv_inv]
  refine ⟨_, _, inferInstance, P, inferInstance, fun ω => drvPath (fun t => W' t ω) (ζ' ω), hv, Wv, ζv,
    p1, p2, hgv, hcv, (Measure.map_congr e).trans q2, ?_⟩
  filter_upwards [q3, e] with ω h1 h2
  obtain ⟨h3, s, hs, hsW, hsp⟩ := h1
  exact ⟨h3, s, hs, hsW, h2.trans hsp⟩

/-- **The initial part up to the visit of `-x`.** -/
theorem ret_law_le {K b a x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b ≤ crit K) (ha : -2 < a)
    (hx : 0 < x) {w : Word} (hl : w.legal)
    (hw : flowWord K (returnData (Real.pi * chiC (16 / K)) (chiC (16 / K)) (shiftData K b a x))
      (returnExcept (shiftJumps K b a x)) 0 = w) :
    (adjLaw K b a).map (fun c => (c.through {realPt (-x)}).map (mob x⁻¹)) = chordal K w := by
  obtain ⟨Ω, _, -, P, _, c, -, -, -, h1, h2, -, -, h3, -⟩ := ret_space_le hK hb hb' ha hx hl hw
  have hmth : Measurable fun c : Curve => (c.through {realPt (-x)}).map (mob x⁻¹) :=
    (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  rw [← h2, AEMeasurable.map_map_of_aemeasurable hmth.aemeasurable h1]
  exact h3

/-- **The law of the past**, read from its end. -/
theorem past_law {K : ℝ} (hK : narrow K) :
    (adjLaw K (crit K) (crit K)).map (fun c => (c.through {realPt (-1)}).map (mob 1)) =
      chordal K (pastWord K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have e : K - 6 - crit K - crit K = 2 := by unfold crit; ring
  have h := ret_law_le hK (crit_gt hK) le_rfl (crit_gt hK) one_pos (past_legal hK)
    ((shift_word hK0 one_pos (by rw [e]; norm_num)).trans (by rw [N16_1Fin.retWord, e, pastWord]))
  rwa [inv_one] at h

end IGBlueprint.Lib.N17_1Fin
