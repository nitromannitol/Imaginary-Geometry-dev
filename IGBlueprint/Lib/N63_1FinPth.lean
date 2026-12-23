import IGBlueprint.Lib.N63_1FinDrv
import IGBlueprint.Lib.N27_4FinFacts
import IGBlueprint.Lib.N77_3FinFirstGap
import IGBlueprint.Lib.N42_1FinStep
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 63.1: words of step data, and the path of a flow-line driver

`cum_of`, `legal_of`: the partial sums of the word of step data, and its legality, read off the data.
`miss_from`: a chord misses the part of a ray where the partial sum is a constant of at least `avoid k`.
`nice_of_driver`: the path of a flow-line driver is a simple chord which meets the real points of each ray in order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice driver_path)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open IGBlueprint (jointGraph)
open QuantumZipper (chiC)

variable {k x θ : ℝ} {b : Steps}

/-- **The partial sums of the word of step data.** -/
theorem cum_of (hk : 0 < k) (hb : b.valid) {s : Side} {t t' A : ℝ} {F : Set ℝ} (hF : F.Finite) (h0 : 0 ≤ t) (ht : t < t')
    (h : ∀ y, s.sign * y ∈ Ioo t t' → y ∉ F → s.sign * (b.value (y + x) + θ * chi k) = A) :
    (b.word k x θ).cum s t = A / lam k - 1 := by
  have ho := N5_2.word_ordered b k x θ
  have hlk : 0 < lam k := N17_1Fin.lam_pos hk
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (F ∪ (b.word k x θ).marks ∪ (fun y : ℝ => y + x) ⁻¹' b.changes)).Finite := by
    refine ((hF.union ?_).union ?_).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    · rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
    · exact (Finset.finite_toSet _).preimage fun a _ c _ e => add_right_cancel e
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.cum_right_cont ho s t).and ((N8_2Fin.ne_of_finite hfin t).and
    (Ioo_mem_nhdsGT ht))).exists
  have hz : 0 < z := h0.trans_lt h3
  have hss : s.sign * (s.sign * z) = z := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hray : s.sign * z ∈ s.ray := by show 0 < s.sign * (s.sign * z); rw [hss]; exact hz
  have hn1 : s.sign * z ∉ F := fun h => h2 (Or.inl (Or.inl h))
  have hn2 : s.sign * z ∉ (b.word k x θ).marks := fun h => h2 (Or.inl (Or.inr h))
  have hn3 : s.sign * z + x ∉ b.changes := fun h => h2 (Or.inr h)
  have e1 := N42_1Fin.heights_cum (k := k) ho hray hn2
  have hab : |s.sign * z| = z := by cases s <;> simp [Side.sign, abs_of_pos hz]
  rw [hab, h1, N5_2Fin.heights_value hk hb x θ (N42_1Fin.ray_ne hray) hn3] at e1
  have e2 := h (s.sign * z) (by rw [hss]; exact ⟨h3, h4⟩) hn1
  rw [e1, mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul] at e2
  rw [← e2]; field_simp; ring

/-- **The word of step data is legal** when the data are flowable on both rays. -/
theorem legal_of (hk : 0 < k) (hb : b.valid) {F : Set ℝ} (hF : F.Finite)
    (h : ∀ s : Side, ∀ y, 0 < s.sign * y → y ∉ F → -lam k < s.sign * (b.value (y + x) + θ * chi k)) : (b.word k x θ).legal := by
  have ho := N5_2.word_ordered b k x θ
  have hlk : 0 < lam k := N17_1Fin.lam_pos hk
  refine ⟨ho, fun s t h0 => ?_⟩
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (F ∪ (b.word k x θ).marks ∪ (fun y : ℝ => y + x) ⁻¹' b.changes)).Finite := by
    refine ((hF.union ?_).union ?_).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    · rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
    · exact (Finset.finite_toSet _).preimage fun a _ c _ e => add_right_cancel e
  obtain ⟨z, h1, h2, h3⟩ := ((N7_3Fin.cum_right_cont ho s t).and ((N8_2Fin.ne_of_finite hfin t).and
    self_mem_nhdsWithin)).exists
  have hz : 0 < z := h0.trans_lt h3
  have hss : s.sign * (s.sign * z) = z := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hray : s.sign * z ∈ s.ray := by show 0 < s.sign * (s.sign * z); rw [hss]; exact hz
  have hn1 : s.sign * z ∉ F := fun h => h2 (Or.inl (Or.inl h))
  have hn2 : s.sign * z ∉ (b.word k x θ).marks := fun h => h2 (Or.inl (Or.inr h))
  have hn3 : s.sign * z + x ∉ b.changes := fun h => h2 (Or.inr h)
  have e1 := N42_1Fin.heights_cum (k := k) ho hray hn2
  have hab : |s.sign * z| = z := by cases s <;> simp [Side.sign, abs_of_pos hz]
  rw [hab, h1, N5_2Fin.heights_value hk hb x θ (N42_1Fin.ray_ne hray) hn3] at e1
  have e2 := h s (s.sign * z) (by rw [hss]; exact hz) hn1
  rw [e1, mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul] at e2
  by_contra hn
  push Not at hn
  nlinarith

/-- **A chord misses the part of a ray where the partial sum is a constant of at least `avoid k`.** -/
theorem miss_from (hk : ordinary k) {w : Word} (hw : w.legal) {e : Side} {a c : ℝ} (ha : 0 < a) (hc : avoid k ≤ c)
    (h : ∀ r, a ≤ r → w.cum e r = c) :
    ∀ᵐ d ∂chordal k w, ∀ y, a ≤ e.sign * y → realPt y ∉ d.trace := by
  have hσ : e.sign * e.sign = 1 := N7_3Fin.sign_sq _
  have hab : ∀ y, a < e.sign * y → |y| = e.sign * y := fun y hy => by
    cases e
    · have : 0 < (-1 : ℝ) * y := ha.trans hy
      show |y| = (-1 : ℝ) * y; rw [abs_of_neg (by linarith)]; ring
    · have : 0 < (1 : ℝ) * y := ha.trans hy
      show |y| = (1 : ℝ) * y; rw [abs_of_pos (by linarith)]; ring
  have h1 := N14_2.ordinary_polar hk hw (x := e.sign * a) (mul_ne_zero (N7_3Fin.sign_ne _) ha.ne')
  have hJ : OpenReading w e {y | a < e.sign * y} c := by
    refine ⟨isOpen_lt continuous_const (continuous_const.mul continuous_id), ?_, fun y hy => ?_, fun y hy => ?_⟩
    · have e1 : {y | a < e.sign * y} = (fun x => e.sign * x) '' Ioi a := by
        ext y
        constructor
        · intro hy; exact ⟨e.sign * y, hy, by simp only; rw [← mul_assoc, hσ, one_mul]⟩
        · rintro ⟨x, hx, rfl⟩
          show a < e.sign * (e.sign * x)
          rw [← mul_assoc, hσ, one_mul]; exact hx
      rw [e1]
      exact isConnected_Ioi.image _ (continuous_const.mul continuous_id).continuousOn
    · exact ha.trans hy
    · have hy' : a < e.sign * y := hy
      exact h _ (by rw [hab y hy']; exact hy'.le)
  have h2 := Lib.N5_1Full.n5_1_full k w e _ c hk (N5_2.ready_of_legal hw) hJ hc
  filter_upwards [h1, h2] with d h3 h4 y hy hyc
  rcases hy.eq_or_lt with h5 | h5
  · refine h3 ?_
    show realPt (e.sign * a) ∈ d.trace
    rw [h5, ← mul_assoc, hσ, one_mul]; exact hyc
  · exact disjoint_left.1 h4 (show realPt y ∈ d.trace from hyc) h5

/-- **Real points of each ray are met in order.** -/
theorem inc_nice {a : Stage} (h : Nice a) (hi : Function.Injective a.η) : N42_1Fin.Inc a.path.run := by
  have hF := N4_3Start.fromTime_continuousOn h.1
  have he : a.path = Curve.ofRaw (N1_1.rawOf hF) := N1_1.ofFun_eq_rawOf hF
  have key : ∀ {s' u' : ℝ≥0}, s' ≤ u' → ∀ {e : Side} {x y : ℝ}, x ∈ e.ray → y ∈ e.ray → a.η s' = x → a.η u' = y → |x| ≤ |y| := by
    intro s' u' hle e x y hx hy h1 h2
    rcases hle.eq_or_lt with h3 | h3
    · rw [h3, h2] at h1
      rw [Complex.ofReal_injective h1]
    · obtain ⟨r, -, h5, h6⟩ := N2_8.exists_record h.1.1 h.2.2.1 h.2.2.2 hi.injOn (bot_le.trans_lt h3) (by rw [h.2.1]; exact le_top)
        (by rw [h2, Complex.ofReal_im])
      have h7 := h6 s' h3 (by rw [h1, Complex.ofReal_im])
      rw [h2, Complex.ofReal_re] at h5 h7
      rw [h1, Complex.ofReal_re, N42_1Fin.side_unique h5 hy] at h7
      rw [N42_1Fin.abs_ray hx, N42_1Fin.abs_ray hy]
      exact h7.le
  rw [he]
  refine N42_1Fin.inc_ofRaw (F := a.fromTime) (fun u => rfl) ?_
  intro e s hs u hu hsu x hx y hy h1 h2
  unfold Stage.fromTime at h1 h2
  split_ifs at h1 with h3
  · split_ifs at h2 with h4
    · refine key ?_ hx hy (OnePoint.coe_injective h1) (OnePoint.coe_injective h2)
      refine Real.toNNReal_le_toNNReal ?_
      exact div_le_div₀ hu.1 hsu (by linarith) (by linarith)
    · unfold Stage.endPoint at h2
      rw [ite_eq_left h.2.1] at h2
      exact absurd h2.symm (N42_1Fin.realPt_ne_pole y)
  · unfold Stage.endPoint at h1
    rw [ite_eq_left h.2.1] at h1
    exact absurd h1.symm (N42_1Fin.realPt_ne_pole x)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The path of a flow-line driver of legal data.** -/
theorem nice_of_driver {J : Finset ℝ} {β : ℝ → ℝ} (hk : flowing k) (hb : (Steps.mk β J).valid) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h β J) {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLineDriver k β J θ P h W ζ) (hl : ((Steps.mk β J).word k 0 θ).legal) :
    ∀ᵐ ω ∂P, N5_3Fin.Good (drvPath (fun t => W t ω) (ζ ω)) ∧ N42_1Fin.Inc (drvPath (fun t => W t ω) (ζ ω)).run := by
  have hγ := Theorem14.GW2aSingle.ae_chosenTrace InteractingSLE.Wire.T14Asm7.h13 hk.1 hF
  have hline : IsFlowLine k (Steps.mk β J).value (Steps.mk β J).changes 0 θ P h (Theorem14.GW2aSingle.chosenTrace W ζ) ζ := by
    obtain ⟨h₁, 𝓕, VL, VR, B, h2, hC⟩ := hF
    refine ⟨h₁, 𝓕, W, VL, VR, B, h2, hC, ?_⟩
    filter_upwards [hγ] with ω hω
    simpa using hω.1
  filter_upwards [hγ, (driver_path hk.1 hF hl).2.2, N27_4Fin.ae_full hk hb hh hl hline] with ω h1 h2 h3
  obtain ⟨h4, a, ha, haW, hap⟩ := h2
  have e : Theorem14.GW2aSingle.chosenTrace W ζ ω = a.η := by
    funext t
    refine tendsto_nhds_unique ?_ (ha.tip t)
    have h5 := h1.1
    rw [h4, ← haW] at h5
    exact h5.tendsto_fwdMapInv_mul_I ha.2.2.1.continuousOn ha.2.2.2 ENNReal.coe_lt_top
  have hg := h3.2.2
  have h6 : a.path = completedTrace (fun t => Theorem14.GW2aSingle.chosenTrace W ζ ω t - ((0 : ℝ) : ℂ)) (ζ ω) := by
    rw [e, h4]; simp only [Complex.ofReal_zero, sub_zero]
    exact (N33_1FinBd.path_of_trace ha ha.trace).symm
  rw [hap]
  exact ⟨by rw [h6]; exact hg, inc_nice ha (e ▸ h3.2.1.2.1)⟩

variable [StandardBorelSpace Ω]

/-- **The second piece of a boundary walk**: it is read off the field, it is a simple chord which meets real points in order, its law is
chordal, and it belongs to the walk together with the interval to the mark. -/
theorem Go.piece {y : ℝ} {r : Bool} (hk : flowing k) (hb : b.valid) {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} (hG : Go k b.value b.changes θ r y)
    (hE : IsStagedHistory k b.value b.changes P h (boundaryWalkSpec b.value b.changes θ r) E) (hl : ((b.moved y).word k 0 θ).legal)
    {p : Curve → Prop} (hp : ∀ᵐ c ∂chordal k ((b.moved y).word k 0 θ), p c) :
    ∀ᵐ ω ∂P, ∃ A : Curve, A = jointGraph ((k, (b.moved y).word k 0 θ), moveField hWin y 0 (shift (h ω) (θ * chi k))) ∧
      N5_3Fin.Good A ∧ N42_1Fin.Inc A.run ∧ p A ∧
      ((↑) : ℝ → ℂ) '' (if r then Icc 0 y else Icc y 0) ∪ (· + (y : ℂ)) '' A.finiteTrace ⊆
        ExplState.physSet k b.value b.changes (boundaryWalkSpec b.value b.changes θ r) (fun i => E i ω) := by
  have hF := hG.flow hk.1 hb hh hE
  obtain ⟨h', ht, hq⟩ := driver_pair' hk.1 hF hl
  have hg := (N47_2Fin.Wal.jointGraph_spec.2 k _ hk.1 hl.1).2
  rw [show (Steps.mk (fun x => b.value (x + y)) (b.changes.image (· - y))).word k 0 θ = (b.moved y).word k 0 θ from rfl] at hq
  rw [← hq.2] at hg
  have hlaw := (driver_path hk.1 hF hl).2.1
  have hm := (driver_path hk.1 hF hl).1
  have hp' : ∀ᵐ c ∂chordal k (flowWord k (fun x => b.value (x + y)) (b.changes.image (· - y)) θ), p c := hp
  rw [← hlaw] at hp'
  filter_upwards [ae_of_ae_map hq.1 hg, (driver_path hk.1 hF hl).2.2, N17_1Fin.first_dead hk.1 hb hh hE hG.dead,
    nice_of_driver hk (Exist.isPiecewiseConstant_comp_add hb y) (Supp9.IsGFFWithBoundaryData.recenter hb y hh) hF hl,
    ae_of_ae_map hm hp'] with ω h1 h4 h0 h2 h3
  refine ⟨drvPath (fun t => (E 2 ω).1 t) (E 2 ω).2, ?_, h2.1, h2.2, h3, ?_⟩
  · rw [← field_eq (ht ω)]; exact h1.symm
  · obtain ⟨h6, a, ha, haW, haP⟩ := h4
    refine Subset.trans (union_subset_union subset_rfl ?_) (hG.sub (D := fun j => E j ω) h0.1 h6)
    rintro _ ⟨z, hz, rfl⟩
    rw [haP, ha.finiteTrace] at hz
    have h7 := ha.tipSet
    have h8 := N17_1Fin.markChart_tips h0.2 y (W := a.W) ha.2.2.1 ha.2.2.2 (z := z) (by
      rw [show Chart.id.tipSet a.W ⊤ = range a.η from h7]; exact hz)
    rw [haW] at h8
    exact h8

end IGBlueprint.Lib.N63_1Fin
