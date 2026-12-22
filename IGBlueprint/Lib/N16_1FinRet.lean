import IGBlueprint.Lib.N16_1FinClock
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N6_3Open
import InteractingSLE.Spec.Wire.T14Asm7
import InteractingSLE.Spec.Wire.T14Asm4
import InteractingSLE.Spec.Supplement.PocketMirrorAssembly
import InteractingSLE.Spec.Supplement.W5CommonSeedShift
import InteractingSLE.Spec.Restart.Datum

/-!
# Node 16.1: the initial part of a boundary-filling chord, read in the chart sending its end to `∞`

`ret_law`: for an adjacent word with left weight `b ≤ K/2 - 4`, the initial part up to the visit of `-x`,
read through `z ↦ z/(1+z/x)`, is the chord with left weight `b` and right marks `(0,a)`, `(x,K-6-a-b)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The path of a centred counterflow**, read with the data of its field. -/
theorem counterflow_path {k K : ℝ} (hk : 0 < k) (hKk : 16 / k = K) {g : ℝ → ℝ} {J : Finset ℝ}
    (hg : IsPiecewiseConstantBoundaryData g J) {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hh : IsGFFWithBoundaryData P h g J) {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hW : IsCenteredCounterflowDriver k P h W ζ) {w : Word} (hl : w.legal)
    (hw : flowWord K (returnData (Real.pi * chiC k) (chiC k) g) (returnExcept J) 0 = w) :
    AEMeasurable (fun ω => drvPath (fun t => W t ω) (ζ ω)) P ∧
      P.map (fun ω => drvPath (fun t => W t ω) (ζ ω)) = chordal K w ∧
      ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ ∃ a : Stage, Nice a ∧ (a.W = fun t => W t ω) ∧
        drvPath (fun t => W t ω) (ζ ω) = a.path := by
  subst hKk
  obtain ⟨b', J', h', hb', htr, hF⟩ := hW
  have e : h' = fun ω => returnField (Real.pi * chiC k) (chiC k) (h ω) :=
    funext fun ω => Supp8.GB6.eq_returnField_of_isChartTransport_R hk (htr ω)
  subst e
  have h2 := isGFFWithBoundaryData_returnField (Real.pi * chiC k) (chiC k)
    ⟨_, (PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hg).choose_spec.1⟩ hh
  have hD := isPiecewiseConstant_returnData (Real.pi * chiC k) (chiC k) hg
  obtain ⟨c, hcJ, hc⟩ := Restart.BoundaryWord.exists_fn_eq hD
  have h1 : IsGFFWithBoundaryData P (fun ω => returnField (Real.pi * chiC k) (chiC k) (h ω)) c.fn c.jumps :=
    isGFFWithBoundaryData_of_subset (by rw [hcJ]) (fun x hx => (hc x hx).symm) h2
  have h3 := flowWord_eq_of_isGFF (κ := 16 / k) (θ := 0) c.isPiecewiseConstantBoundaryData hD h1 h2
  rw [h3] at hw
  subst hw
  exact driver_path (by positivity) (Exist.StagedLaw.isFlowLineDriver_word (by positivity) h1 hb' hF) hl

end

/-- The three-mark word of the initial part. -/
def retWord (K b a x : ℝ) : Word := ⟨[(0, b)], [(0, a), (x, K - 6 - a - b)]⟩

theorem legal_retWord {K b a x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    (hx : 0 < x) : (retWord K b a x).legal := by
  have hc : crit K = K / 2 - 4 := rfl
  have h4 := hK.1
  refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩, fun s r hr => ?_⟩
  · have hi := Fin.fin_one_eq_zero i
    have hj := Fin.fin_one_eq_zero j
    subst hi; subst hj; exact le_rfl
  · have hi := Fin.fin_one_eq_zero i
    subst hi; exact le_rfl
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xR, retWord, hx.le]
  · fin_cases i <;> simp [Word.xR, retWord, hx.le]
  · cases s
    · have : (retWord K b a x).cum .left r = b := by
        show (∑ i : Fin 1, if |([(0, b)].get i).1| ≤ r then ([(0, b)].get i).2 else 0) = b
        simp [hr]
      rw [this]; exact hb
    · have : (retWord K b a x).cum .right r = a + if x ≤ r then K - 6 - a - b else 0 := by
        show (∑ i : Fin 2, if |([(0, a), (x, K - 6 - a - b)].get i).1| ≤ r then
          ([(0, a), (x, K - 6 - a - b)].get i).2 else 0) = _
        rw [Fin.sum_univ_two]
        simp [hr, abs_of_pos hx]
      rw [this]
      split_ifs <;> linarith

theorem adjData_nonneg {k q l r x : ℝ} (hx : 0 ≤ x) :
    adjData k q l r x = sleLambda q * (1 + l) - Real.pi * chiC k := by
  have h : ¬ 0 < -x⁻¹ := not_lt.2 (neg_nonpos.2 (inv_nonneg.2 hx))
  simp only [adjData, returnData, liftBoundary, fn_adjWord, h, not_lt.2 hx, ↓reduceIte]
  ring

/-- The data of the counterflow field recentred at `1/x`. -/
def shiftData (K b a x : ℝ) (y : ℝ) : ℝ := adjData (16 / K) K b a (y + x⁻¹)

/-- Its jumps. -/
def shiftJumps (K b a x : ℝ) : Finset ℝ := (returnExcept (adjWord K b a).jumps).image (· - x⁻¹)

theorem shift_word {K b a x : ℝ} (hK : 0 < K) (hx : 0 < x) (hne : K - 6 - a - b ≠ 0) :
    flowWord K (returnData (Real.pi * chiC (16 / K)) (chiC (16 / K)) (shiftData K b a x))
      (returnExcept (shiftJumps K b a x)) 0 = retWord K b a x := by
  have hk : 0 < 16 / K := by positivity
  have hl : 0 < sleLambda K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK)
  have e1 : sleLambda K = 16 / K / 4 * sleLambda (16 / K) := lam_dual hk (by field_simp)
  have e2 := pi_chi hk
  have hl' : 0 < sleLambda (16 / K) := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have key : 2 * (Real.pi * chiC (16 / K)) = (K - 4) * sleLambda K := by
    rw [e2, e1]; field_simp; ring
  rw [flowWord_three (y := x) (A := -(sleLambda K * (1 + b))) (B := sleLambda K * (1 + a))
    (C := 2 * (Real.pi * chiC (16 / K)) - sleLambda K * (1 + b)) hx ?_ ?_ ?_ ?_ ?_]
  · have h1 : -(-(sleLambda K * (1 + b)) + 0 * chiC K) / sleLambda K - 1 = b := by field_simp; ring
    have h2 : (sleLambda K * (1 + a) + 0 * chiC K) / sleLambda K - 1 = a := by field_simp; ring
    have h3 : (2 * (Real.pi * chiC (16 / K)) - sleLambda K * (1 + b) - sleLambda K * (1 + a)) /
        sleLambda K = K - 6 - a - b := by rw [key]; field_simp; ring
    rw [h1, h2, h3, retWord]
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-x⁻¹, ?_, by rw [inv_neg, inv_inv, neg_neg]⟩)
    exact Finset.mem_image.2 ⟨0, Finset.mem_insert_self _ _, by simp⟩
  · rw [key]
    intro h
    apply hne
    have : sleLambda K * (K - 6 - a - b) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  · intro y hy
    have h : 0 < -y⁻¹ + x⁻¹ := by
      have := inv_lt_zero.2 hy
      have := inv_pos.2 hx
      linarith
    simp only [returnData, shiftData, adjData_pos h, liftBoundary, hy, ite_true]
    ring
  · intro y hy
    have h : -y⁻¹ + x⁻¹ < 0 := by
      have := inv_strictAnti₀ hy.1 hy.2
      linarith
    simp only [returnData, shiftData, adjData_neg h, liftBoundary, not_lt.2 hy.1.le, ite_false]
    ring
  · intro y hy
    have h : 0 < -y⁻¹ + x⁻¹ := by
      have := inv_strictAnti₀ hx hy
      linarith
    simp only [returnData, shiftData, adjData_pos h, liftBoundary, not_lt.2 (hx.trans hy).le, ite_false]
    ring

theorem shift_word_crit {K b a x : ℝ} (hK : 0 < K) (hx : 0 < x) (hne : K - 6 - a - b = 0) :
    flowWord K (returnData (Real.pi * chiC (16 / K)) (chiC (16 / K)) (shiftData K b a x))
      (returnExcept (shiftJumps K b a x)) 0 = Word.adjacent b a := by
  have hk : 0 < 16 / K := by positivity
  have hl : 0 < sleLambda K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK)
  have e1 : sleLambda K = 16 / K / 4 * sleLambda (16 / K) := lam_dual hk (by field_simp)
  have e2 := pi_chi hk
  have hl' : 0 < sleLambda (16 / K) := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have key : 2 * (Real.pi * chiC (16 / K)) = (K - 4) * sleLambda K := by
    rw [e2, e1]; field_simp; ring
  have hC : 2 * (Real.pi * chiC (16 / K)) - sleLambda K * (1 + b) = sleLambda K * (1 + a) := by
    rw [key]
    have : sleLambda K * (K - 6 - a - b) = 0 := by rw [hne, mul_zero]
    linarith
  rw [flowWord_two (A := -(sleLambda K * (1 + b))) (B := sleLambda K * (1 + a)) ?_ ?_]
  · have h1 : -(-(sleLambda K * (1 + b)) + 0 * chiC K) / sleLambda K - 1 = b := by field_simp; ring
    have h2 : (sleLambda K * (1 + a) + 0 * chiC K) / sleLambda K - 1 = a := by field_simp; ring
    rw [h1, h2]
  · intro y hy
    have h : 0 < -y⁻¹ + x⁻¹ := by
      have := inv_lt_zero.2 hy
      have := inv_pos.2 hx
      linarith
    simp only [returnData, shiftData, adjData_pos h, liftBoundary, hy, ite_true]
    ring
  · intro y hy
    rcases lt_or_ge y x with h' | h'
    · have h : -y⁻¹ + x⁻¹ < 0 := by
        have := inv_strictAnti₀ hy h'
        linarith
      simp only [returnData, shiftData, adjData_neg h, liftBoundary, not_lt.2 (le_of_lt hy), ite_false]
      ring
    · have h : 0 ≤ -y⁻¹ + x⁻¹ := by
        have := inv_anti₀ hx h'
        linarith
      simp only [returnData, shiftData, adjData_nonneg h, liftBoundary, not_lt.2 (le_of_lt hy), ite_false]
      linarith

/-- The data itself returns to the adjacent word. -/
theorem unshift_word {K b a : ℝ} (hK : 0 < K) :
    flowWord K (returnData (Real.pi * chiC (16 / K)) (chiC (16 / K)) (adjData (16 / K) K b a))
      (returnExcept (returnExcept (adjWord K b a).jumps)) 0 = Word.adjacent b a := by
  have hl : 0 < sleLambda K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK)
  rw [flowWord_two (A := -(sleLambda K * (1 + b))) (B := sleLambda K * (1 + a)) ?_ ?_]
  · have h1 : -(-(sleLambda K * (1 + b)) + 0 * chiC K) / sleLambda K - 1 = b := by field_simp; ring
    have h2 : (sleLambda K * (1 + a) + 0 * chiC K) / sleLambda K - 1 = a := by field_simp; ring
    rw [h1, h2]
  · intro y hy
    have h : 0 < -y⁻¹ := neg_pos.2 (inv_lt_zero.2 hy)
    simp only [returnData, adjData_pos h, liftBoundary, hy, ite_true]
    ring
  · intro y (hy : 0 < y)
    have h : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hy)
    simp only [returnData, adjData_neg h, liftBoundary, not_lt.2 hy.le, ite_false]
    ring

theorem isPC_adjData (K b a : ℝ) :
    IsPiecewiseConstantBoundaryData (adjData (16 / K) K b a) (returnExcept (adjWord K b a).jumps) :=
  isPiecewiseConstant_returnData _ _ (adjWord K b a).isPiecewiseConstantBoundaryData

theorem isPC_shiftData (K b a x : ℝ) :
    IsPiecewiseConstantBoundaryData (shiftData K b a x) (shiftJumps K b a x) := by
  intro y hy
  have h1 : y + x⁻¹ ∉ returnExcept (adjWord K b a).jumps := fun h =>
    hy (Finset.mem_image.2 ⟨_, h, by ring⟩)
  have h2 := isPC_adjData K b a _ h1
  have h3 : Tendsto (fun z : ℝ => z + x⁻¹) (𝓝 y) (𝓝 (y + x⁻¹)) :=
    (continuous_id.add continuous_const).tendsto y
  exact h3.eventually h2

/-- **The initial part up to the visit of `-x`, on the space of the field.** -/
theorem ret_space {K b a x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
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
    filter_upwards [(N15_2Fill.n15_2 K b a hK hb ha .left).1 hb'.le] with c hc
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
theorem ret_law_aux {K b a x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    (hx : 0 < x) {w : Word} (hl : w.legal)
    (hw : flowWord K (returnData (Real.pi * chiC (16 / K)) (chiC (16 / K)) (shiftData K b a x))
      (returnExcept (shiftJumps K b a x)) 0 = w) :
    (adjLaw K b a).map (fun c => (c.through {realPt (-x)}).map (mob x⁻¹)) = chordal K w := by
  obtain ⟨Ω, _, -, P, _, c, -, -, -, h1, h2, -, -, h3, -⟩ := ret_space hK hb hb' ha hx hl hw
  have hmth : Measurable fun c : Curve => (c.through {realPt (-x)}).map (mob x⁻¹) :=
    (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  rw [← h2, AEMeasurable.map_map_of_aemeasurable hmth.aemeasurable h1]
  exact h3

theorem ret_law {K b a x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    (hx : 0 < x) (hne : K - 6 - a - b ≠ 0) :
    (adjLaw K b a).map (fun c => (c.through {realPt (-x)}).map (mob x⁻¹)) = chordal K (retWord K b a x) :=
  ret_law_aux hK hb hb' ha hx (legal_retWord hK hb hb' ha hx) (shift_word (by linarith [hK.1]) hx hne)

/-- **At the critical total weight the chord is target invariant.** -/
theorem ret_law_crit {K b x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (hx : 0 < x) :
    (adjLaw K b (K - 6 - b)).map (fun c => (c.through {realPt (-x)}).map (mob x⁻¹)) =
      adjLaw K b (K - 6 - b) := by
  have hc : crit K = K / 2 - 4 := rfl
  have h4 := hK.1
  have ha : -2 < K - 6 - b := by linarith
  exact ret_law_aux hK hb hb' ha hx (N7_1.legal_adj hb ha) (shift_word_crit (by linarith) hx (by ring))

end IGBlueprint.Lib.N16_1Fin
