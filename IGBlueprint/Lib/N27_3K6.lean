import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N27_3K6Stops

/-!
# Node 27.3, piece K6: no late arrival at a gap of at least `π`

`lateGap`: let `η₁` start to the right of `η₂` and have an angle larger by at least `π`. When `η₁` comes to a point
`η₂ t` which it could reach only from the right side of `η₂` (`im < 0` in a flattening), and has met no earlier or
slightly later point of `η₂` before, the arrival is impossible.

The proof works in the reflected picture. Rational stops before the contact give a disjoint pair of prefixes
(`exists_stops`). Given the stopped prefixes, the continuation is the flow line of the chart field from `0`
(`exists_kernel`), and the side in question carries so low a weight that this line never comes to it
(`ae_flow_avoid_low`, `ae_right_visit`). So the contact is seen on the other side of the tip in the chart, hence on
the other side of the receiver in the plane (`not_left`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Restart
open InteractingSLE.LP (reflectC)

section Inputs

theorem canonicalCode : CanonicalFlowCodeStatement := by
  have h12 : Exist.Theorem12Statement.{0} := Sec5.Aux61Cpt.theorem12Statement_of_cptCover
  have h13 : Exist.Theorem13Statement.{0} := Sec5.Aux61Cpt.theorem13Statement_of_cptCover
  exact canonicalFlowCodeStatement_of_param (Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13) h13

theorem lemma75 : Theorem15.Lemma75Statement.{0} :=
  Restart.FCPlumb.lemma75Statement_of_thm12_thm13 Sec5.Aux61Cpt.theorem12Statement_of_cptCover
    Sec5.Aux61Cpt.theorem13Statement_of_cptCover

theorem retMatch : Wire.RetStoppedTypeDeterminationStatement :=
  Wire.RetMatchExplicit.retStoppedTypeDeterminationStatement Sec5.Aux61Cpt.theorem13Statement_of_cptCover

end Inputs

/-- **No arrival from the left at a gap of at least `π`**, for the second line in the reflected picture. -/
theorem ae_no_left {κ : ℝ} (hk : flowing κ) {b : ℝ → ℝ} {J : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J)
    {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₂ < x₁) (hθ : θ₂ + π ≤ θ₁) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} (hh : IsGFFWithBoundaryData P h b J)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞} (hη₁ : IsFlowLine κ b J x₁ θ₁ P h η₁ ζ₁)
    (hη₂ : IsFlowLine κ b J x₂ θ₂ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, ∀ e u : ℝ≥0, IsInteriorAvailableContact (η₂ ω) (ζ₂ ω) (η₁ ω) (ζ₁ ω) e u →
      (∃ T > u, ∀ s < e, ∀ t ≤ T, η₂ ω s ≠ η₁ ω t) →
      ∀ (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ) (d : ℝ), PairLift univ F L → Straight F (realTime (η₁ ω)) u d →
        ¬ ∀ᶠ v in 𝓝[<] (e : ℝ), 0 < (F (realTime (η₂ ω) v)).im := by
  have hq : ∀ q : ℚ × ℚ, _ := fun q =>
    ae_right_visit canonicalCode lemma75 retMatch hk hb hx hθ hh hη₁ hη₂ (q.1 : ℝ).toNNReal (q.2 : ℝ).toNNReal
  filter_upwards [ae_all_iff.2 hq, ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hη₁,
    ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hη₂] with ω hω hp₁ hp₂ e u hc hT F L d hF hS hev
  obtain ⟨he, hu, heu, hH⟩ := hc
  obtain ⟨T, hT, hfree⟩ := hT
  have hH₁ : 0 < (η₁ ω u).im := heu ▸ hH
  have hu0 : 0 < u := pos_of_ne_zero fun h => by
    rw [h] at hH₁; exact absurd hp₁.seed (ne_of_gt hH₁)
  have he0 : 0 < e := pos_of_ne_zero fun h => by
    rw [h] at hH; exact absurd hp₂.seed (ne_of_gt hH)
  obtain ⟨q₁, q₂, hq₁, hq₂, hpair, hpath⟩ := exists_stops hp₁ hp₂ hu he hH₁ heu hT hfree
  obtain ⟨φ, ψ, lift, hs, hvis⟩ := hω (q₁, q₂) hpair
  obtain ⟨y, M, hM, hy, hMy, hN⟩ := hvis e u hq₂ he.le hq₁ heu hH₁ hpath
  have hnl := not_left hs hM hu0 hq₁ hF hS
  rw [← heu] at hnl
  obtain ⟨s₁, s₂, hs₁, hs₂, hnear⟩ := good_near hp₂ he0 he hnl
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < e from he0)).1 hev
  have hV : {w : ℂ | M < w.re} ∈ 𝓝 (y : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hMy)
  have hle : l.toNNReal < e := by
    have h3 := (Real.toNNReal_lt_toNNReal_iff (show (0 : ℝ) < e from he0)).2 hl
    rwa [Real.toNNReal_coe] at h3
  obtain ⟨t, ht, w, hwM, hwH, htw⟩ := hN _ hV (max s₁ l.toNNReal) (max_lt hs₁ hle)
  have h1 := (hnear t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans hs₂⟩).2 w hwH hwM htw.symm
  have h2 : 0 < (F (realTime (η₂ ω) t)).im :=
    hsub ⟨(Real.le_coe_toNNReal l).trans_lt (NNReal.coe_lt_coe.2 ((le_max_right _ _).trans_lt ht.1)),
      NNReal.coe_lt_coe.2 ht.2⟩
  rw [realTime_coe] at h2
  exact absurd h1 (not_le.2 h2)

/-- A straightening of a path, reflected. -/
theorem straight_refl {F : ℂ ≃ₜ ℂ} {η : ℝ≥0 → ℂ} {u d : ℝ} (h : Straight F (realTime η) u d) :
    Straight (reflH F) (realTime fun t => reflectC (η t)) u d := by
  have e : ∀ v, reflH F (realTime (fun t => reflectC (η t)) v) = star (F (realTime η v)) := fun v => by
    rw [reflH_apply]
    show star (F (reflectC (reflectC (realTime η v)))) = _
    rw [LP.reflectC_reflectC]
  refine ⟨h.pos, by rw [e, h.zero, star_zero], fun v hv w hw hvw => ?_, fun v hv => ?_⟩
  · simp only [e, Complex.star_def, Complex.conj_re]
    exact h.mono hv hw hvw
  · rw [e, Complex.star_def, Complex.conj_im, h.real v hv, neg_zero]

/-- **No late arrival at a gap of at least `π`.** -/
theorem lateGap {k : ℝ} (hk : flowing k) : LateGap k := by
  intro b J hb x₁ x₂ θ₁ θ₂ hx hθ Ω _ P _ h hh η₁ η₂ ζ₁ ζ₂ hη₁ hη₂
  have key := ae_no_left hk (Sec7.FlowReflect.isPiecewiseConstantBoundaryData_reflData hb)
    (x₁ := -x₂) (x₂ := -x₁) (θ₁ := -θ₂) (θ₂ := -θ₁) (by linarith) (by linarith)
    (Sec7.FlowReflect.IsGFFWithBoundaryData.reflect hh) (Sec7.FlowReflect.IsFlowLine.reflect hb hη₂)
    (Sec7.FlowReflect.IsFlowLine.reflect hb hη₁)
  filter_upwards [key] with ω hω s t hc hT f d hP hS hev
  obtain ⟨T, hT, hfree⟩ := hT
  obtain ⟨L', hL⟩ := pairLift_reflH hP
  refine hω s t ⟨hc.1, hc.2.1, congrArg reflectC hc.2.2.1, LP.reflectC_mem_H_iff.2 hc.2.2.2⟩
    ⟨T, hT, fun s' hs' t' ht' he => hfree s' hs' t' ht' (reflectC_inj he)⟩ (reflH f.F) L' d hL
    (straight_refl hS) (hev.mono fun v hv => ?_)
  rw [reflH_apply]
  show 0 < (star (f.F (reflectC (reflectC (realTime (η₁ ω) v))))).im
  rw [LP.reflectC_reflectC, Complex.star_def, Complex.conj_im]
  linarith

end IGBlueprint.Lib.N27_3K6
