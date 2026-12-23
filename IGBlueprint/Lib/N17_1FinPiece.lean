import IGBlueprint.Lib.N17_1FinWalk
import IGBlueprint.Lib.N17_1FinTriv
import InteractingSLE.Spec.Supplement.GW2aPiece
import InteractingSLE.Spec.Supplement.BW1TermZero
import InteractingSLE.Spec.Sec5.CrossCondStagedMean

/-!
# Node 17.1: the piece of a boundary walk after a dead first piece

If the first piece of a left walk has lifetime zero and the walk continues along the boundary to the mark
`y`, then the piece launched at `y` is the flow line of the field recentred at `y`, without any conditioning.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint InteractingSLE PiecewiseConstantBoundaryData
open QuantumZipper (chiC)

section Chart

variable {d : (ℝ≥0 → ℝ) × ℝ≥0∞}

theorem still_const (h : d.1 0 = 0) : still d = fun _ => 0 := by
  funext r; rw [still_eq]; exact h

theorem markChart_fwd (h : d.1 0 = 0) (y : ℝ) (z : ℂ) : (markChart d y).1 z = z - y := by
  simp only [markChart, rootChart, Chart.recenter, Chart.loewner, Chart.id, still_const h]
  rw [Exist.StagedLaw.fwdMap_zero_time rfl, Exist.StagedLaw.fwdMap_zero_time rfl]
  simp

theorem markChart_inv (h : d.1 0 = 0) (y : ℝ) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    (markChart d y).2.1 z = z + y := by
  have e : ((rootChart d).1 y).re = y := by
    simp only [rootChart, Chart.recenter, Chart.loewner, Chart.id, still_const h]
    rw [Exist.StagedLaw.fwdMap_zero_time rfl]
    simp
  have hz' : z + (y : ℂ) ∈ QuantumZipper.H := by
    show 0 < (z + (y : ℂ)).im
    simpa using (show 0 < z.im from hz)
  show (rootChart d).2.1 (z + ((rootChart d).1 y).re) = _
  rw [e]
  simp only [rootChart, Chart.recenter, Chart.loewner, Chart.id, still_const h]
  rw [fwdMapInv_zero_time continuous_const rfl hz']
  simp

theorem markChart_lift (h : d.1 0 = 0) (y : ℝ) (z : ℂ) : (markChart d y).2.2 z = 0 := by
  simp only [markChart, rootChart, Chart.recenter, Chart.loewner, Chart.id, still_const h,
    Coupling.MartMeans2.logDerivFwd_zero, Complex.zero_im, add_zero]

/-- The chart of the mark transports fields by a translation. -/
theorem markChart_transport (h : d.1 0 = 0) (y k : ℝ) {g g' : LQGMetric.DistOn upperHalfPlaneOpens}
    (ht : IsChartTransport (markChart d y) 1 0 k g g') :
    IsChartTransport (Chart.id.recenter y) 1 0 k g g' := by
  have himg : (markChart d y).2.1 '' QuantumZipper.H = QuantumZipper.H := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [markChart_inv h y hw]
      show 0 < (w + (y : ℂ)).im
      simpa using (show 0 < w.im from hw)
    · intro hz
      have hw : z - (y : ℂ) ∈ QuantumZipper.H := by
        show 0 < (z - (y : ℂ)).im
        simpa using (show 0 < z.im from hz)
      exact ⟨z - y, hw, by rw [markChart_inv h y hw, sub_add_cancel]⟩
  refine Sec5.CrossCond.Staged.isChartTransport_congr_dom (by rw [himg]; exact QuantumZipper.isOpen_H)
    (fun z hz => ?_) (fun z _ => ?_) (fun z _ => ?_) ht
  · rw [markChart_inv h y hz]; rfl
  · rw [markChart_fwd h y]; rfl
  · rw [markChart_lift h y]; rfl

/-- The tips of a piece in the chart of the mark. -/
theorem markChart_tips (h : d.1 0 = 0) (y : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {z : ℂ}
    (hz : z ∈ Chart.id.tipSet W ⊤) : z + y ∈ (markChart d y).tipSet W ⊤ := by
  obtain ⟨t, ht, hl⟩ := hz
  refine ⟨t, ht, ?_⟩
  refine (hl.add_const (y : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hU : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  have hm : QuantumZipper.fwdMapInv (fun r : ℝ => W r.toNNReal) t (u * Complex.I) ∈ QuantumZipper.H :=
    QuantumZipper.RS.fwdMapInv_mem_H hU (by simpa using hW0) (NNReal.coe_nonneg t)
      (show 0 < ((u : ℂ) * Complex.I).im by simpa using hu)
  rw [markChart_inv h y hm]
  rfl

end Chart

variable {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}

/-- **A first piece at the threshold has lifetime zero.** -/
theorem first_dead (hκ : 0 < κ) (hb : IsPiecewiseConstantBoundaryData b J)
    (hh : IsGFFWithBoundaryData P h b J) {r : Bool} {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}
    (hE : IsStagedHistory κ b J P h (boundaryWalkSpec b J θ r) E)
    (ht : ¬ ExplState.IsAdmissibleSeed κ (leftLim b 0) (rightLim b 0) θ) :
    ∀ᵐ ω ∂P, (E 0 ω).2 = 0 ∧ (E 0 ω).1 0 = 0 := by
  have hF : IsFlowLineDriver κ b J θ P h (fun t ω => (E 0 ω).1 t) (fun ω => (E 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hκ hb hh hE rfl (t := ⊤)
      (rest := ((boundaryWalkSpec b J θ r).2.2).tail) ?_
    simp [boundaryWalkSpec, List.replicate_succ]
  filter_upwards [Theorem14.SB.Retain.ae_lifetime_eq_zero_iff_seed hF,
    Supp8.GB6.ae_driver_zero_continuousOn hF] with ω h1 h2
  exact ⟨h1.2 ((Theorem14.GW1.thresholdCondition_flowLine_zero_iff hκ b J θ).2 ht), h2.1⟩

/-- **The piece launched at the mark is the flow line of the recentred field.** -/
theorem second_flow (hκ : 0 < κ) (hb : IsPiecewiseConstantBoundaryData b J)
    (hh : IsGFFWithBoundaryData P h b J) {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}
    (hE : IsStagedHistory κ b J P h (boundaryWalkSpec b J θ false) E) {y : ℝ} (hy : y ∈ jumpSet b J)
    (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = {y})
    (h4 : -sleLambda κ < rightLim b y + θ * chiC κ) :
    IsFlowLineDriver κ (fun x => b (x + y)) (J.image (· - y)) θ P
      (fun ω => Exist.flowField y 0 (h ω)) (fun t ω => (E 2 ω).1 t) (fun ω => (E 2 ω).2) := by
  have hdead := first_dead hκ hb hh hE fun h => absurd h.1 (not_lt.2 h2)
  have htriv : ∀ᵐ ω ∂P, condExpKernel P (pastSigma κ b J (boundaryWalkSpec b J θ false) E 2) ω = P := by
    refine kernel_trivial (hE.2.1 2) fun s hs => ?_
    refine trivial_of_const
      (x := fun i : Fin 2 => if (i : ℕ) = 0 then ((fun _ : ℚ => (0 : ℝ)), (0 : ℝ≥0∞), true)
        else ((fun _ : ℚ => (0 : ℝ)), (0 : ℝ≥0∞), false)) ?_ s hs
    filter_upwards [hdead] with ω h0
    obtain ⟨rR, rL, r2, -⟩ := left_run (D := fun j => E j ω) h0.1 hy h1 h2 h3 h4
    funext i
    simp only [r2, ExplState.moveAlong, stateOne]
    fin_cases i
    · simp [still_const h0.2]
    · simp
  obtain ⟨ω₀, hω₀, h0, ht⟩ := ((hE.2.2.2 2).and (hdead.and htriv)).exists
  obtain ⟨rR, rL, -, r3⟩ := left_run (D := fun j => E j ω₀) h0.1 hy h1 h2 h3 h4
  obtain ⟨b', J', h', hb', hT, hF⟩ := hω₀ (markChart (E 0 ω₀) y) θ (by rw [r3]; exact launch_two)
  rw [ht] at hF
  have hhh : h' = fun ω => Exist.flowField y 0 (h ω) :=
    funext fun ω => Theorem14.GW2aPiece.eq_flowField_of_isChartTransport (markChart_transport h0.2 y _ (hT ω))
  subst hhh
  obtain ⟨h'', 𝓕, VL, VR, B, htr, hC⟩ := hF
  have hshift : ∀ ω φ, h'' ω φ = Exist.flowField y 0 (h ω) φ + θ * QuantumZipper.chiC κ * ∫ z, φ z :=
    fun ω φ => htr ω φ φ (fun z => by rw [Complex.ofReal_zero, add_zero])
  have hbx := Exist.isPiecewiseConstant_comp_add hb y
  have hhx := Supp9.IsGFFWithBoundaryData.recenter hb y hh
  have hoff := Theorem14.GW1.eq_off_of_isGFF hκ hbx hb' θ hhx hshift hC.2.2.1
  have hlims := Theorem14.GW1.lims_eq_of_eq_off_finset
    (insert 0 (Exist.flowExcept b' J' 0 ∪ J.image (· - y)))
    (fun x hx => hoff x (fun h0 => hx (Finset.mem_insert.2 (Or.inl h0)))
      fun hm => hx (Finset.mem_insert_of_mem hm))
  have hL : leftLim b' = leftLim (fun x => b (x + y)) := funext fun x => (hlims x).1
  have hR : rightLim b' = rightLim (fun x => b (x + y)) := funext fun x => (hlims x).2
  exact Theorem14.GW1.isFlowLineDriver_congr (Theorem14.GW1.jumpSet_eq_of_lims hb' hbx hL hR) hL hR
    ⟨h'', 𝓕, VL, VR, B, htr, hC⟩

end IGBlueprint.Lib.N17_1Fin
