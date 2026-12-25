import IGBlueprint.Lib.N76_5Conf
import IGBlueprint.Lib.N76_5Readings
import IGBlueprint.Lib.N76_5Start
import IGBlueprint.Lib.N76_5TailPremises

/-! `TailAgreement` without its field clause: the set of good samples and the map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (pt_closure_half value_pt)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- What a sample is asked to satisfy. -/
structure Good (γ : ℝ) (D : BeadSequence) (A : Curve) (h : PlaneField) : Prop where
  chain : Chain γ D A
  res : ∀ n, (D n).2.resolve γ A h
  read : ∀ n, StripReadings γ (D n).2.field
  shadow : SeamShadow (pt ⁻¹' A.trace)
  null : SeamFieldNull (pt ⁻¹' A.trace)
  sob : NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h)

theorem ae_good {γ W : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 2) (hW : W ∈ Ioo 0 (γ^2/2))
    {P : Measure (C(ℝ, ℝ) × PlaneField)} (hP : thinCone γ W P)
    {D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence}
    (hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P))
    (hweld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1)
    (hres : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2)
    (hwedge : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D))
    (hS : ConeSeamPremise γ W) (hd : DiskReadings γ W) :
    ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, Good γ (D x) x.1 x.2.2 := by
  obtain ⟨B, X, G, hB, hX, -, hsob, hmap, -⟩ := hP
  have hfin : IsFiniteMeasure P := by
    refine ⟨?_⟩
    have h1 : P univ = (P.map Prod.fst) univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [h1, hmap]
    haveI : IsProbabilityMeasure B := hB.isGaussianProcess.isProbabilityMeasure
    haveI : IsProbabilityMeasure X := hX.1
    by_cases hm : AEMeasurable (fun b : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
        coneAxis b.1 b.2 (W/(2*γ))) (B.prod X)
    · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ]
      exact measure_lt_top _ _
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero _)]
      exact measure_lt_top _ _
  have hA : ∀ {p : Curve → Prop}, (∀ᵐ A ∂zipperOrientedLaw γ W, p A) →
      ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, p x.1 := fun h =>
    Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ {p : C(ℝ, ℝ) × PlaneField → Prop}, (∀ᵐ a ∂P, p a) →
      ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, p x.2 := fun h =>
    Measure.quasiMeasurePreserving_snd.ae h
  have htimes : ∀ᵐ d ∂((zipperOrientedLaw γ W).prod P).map D,
      Injective (fun n => (d n).1) ∧ ∀ n, 0 < (d n).1 := by
    obtain ⟨-, N, -, h, -⟩ := hwedge
    exact h
  filter_upwards [hweld, hres, ae_of_ae_map hD htimes,
    ae_of_ae_map hD (readings_of_wedge hd hwedge), hA (zipper_start hγ hW.1), hA hS,
    h2 hsob] with x w r t rd st s sb
  exact ⟨⟨w, t.1, t.2, fun n => (r n).1.1, st⟩, r, rd, s.1, s.2, sb⟩

/-- The start of the seam is not on the side of the pole. -/
theorem zero_off_side {γ : ℝ} {D : BeadSequence} {A : Curve} {n₀ : ℕ} {x₀ : ℝ} {xs : Side → ℝ}
    (S : Side₀ γ D A n₀ x₀ xs) : pt 0 ∉ S.side := by
  have h0 : A.run 0 = pt 0 := S.C.start
  rintro (⟨τ, hτ, e⟩ | h)
  · exact S.no_cross hτ ⟨le_rfl, S.t_mem.1.le⟩ (e.trans h0.symm)
  · obtain ⟨n, -, h⟩ := mem_iUnion₂.1 h
    have h1 := famI_image (n₀ := n₀) (xs := xs) S.M n h
    obtain ⟨z, -, e⟩ := S.M.comp n
    rw [e] at h1
    exact connectedComponentIn_subset _ _ h1 ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩

/-- The map between the two sides, with its values on the later beads. -/
theorem core {γ : ℝ} (hγ : γ ≠ 0) {D D' : BeadSequence} {A A' : Curve} {h h' : PlaneField}
    (G : Good γ D A h) (G' : Good γ D' A' h') {lam : ℝ} (hlam : 0 < lam) {n₀ n₀' : ℕ} {σ : ℕ → ℕ}
    (bij : BijOn σ {n | (D n₀).1 ≤ (D n).1} {n | (D' n₀').1 ≤ (D' n).1}) (base : σ n₀ = n₀')
    (mono : ∀ n k, (D n₀).1 ≤ (D n).1 → (D n).1 < (D k).1 → (D' (σ n)).1 < (D' (σ k)).1)
    (field : ∀ n, (D n₀).1 ≤ (D n).1 → (D' (σ n)).2.field =
      (D n).2.field + regular quantumStrip (fun _ => 2/γ*Real.log lam))
    (hbeads : (beadTotals γ D' (Ioo 0 (D' n₀').1)).1 - (beadTotals γ D' (Ioo 0 (D' n₀').1)).2 =
      lam * ((beadTotals γ D (Ioo 0 (D n₀).1)).1 - (beadTotals γ D (Ioo 0 (D n₀).1)).2))
    {x₀ yL yR : ℝ} (hov : OverlapAt γ D n₀ x₀ yL yR) :
    ∃ f : SphereMap,
      IsUniformization f (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole)
        (connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole) ∧ f pole = pole ∧
      pole ∈ connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole ∧
      pt 0 ∉ connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole ∧
      (∀ n, (D n₀).1 ≤ (D n).1 → ∀ z ∈ closure stripArea,
        (D n).2.strip (pt z) ∈ closure (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole) →
          f ((D n).2.strip (pt z)) = (D' (σ n)).2.strip (pt z)) ∧
      (∀ τ ∈ Ico (0:ℝ) 1, x₀ ≤ clk γ D τ → ∃ τ' ∈ Ico (0:ℝ) 1,
        clk γ D' τ' = lam * clk γ D τ + ((beadTotals γ D' (Ioo 0 (D' n₀').1)).1 -
          lam * (beadTotals γ D (Ioo 0 (D n₀).1)).1) ∧ f (A.run τ) = A'.run τ') := by
  have C := G.chain
  have C' := G'.chain
  obtain ⟨M⟩ := maps_exist C
  obtain ⟨M'⟩ := maps_exist C'
  have meet := meet_of_overlap C M hov
  have corr := Corr.of_field hγ hlam bij base mono field G.read
  have hL : (beadTotals γ D (Ioo 0 (D n₀).1)) =
      ((before γ D n₀ .left).toReal, (before γ D n₀ .right).toReal) := by
    unfold beadTotals
    rw [sideMass_Ioo C, sideMass_Ioo C]
  have hL' : (beadTotals γ D' (Ioo 0 (D' n₀').1)) =
      ((before γ D' n₀' .left).toReal, (before γ D' n₀' .right).toReal) := by
    unfold beadTotals
    rw [sideMass_Ioo C', sideMass_Ioo C']
  rw [hL, hL'] at hbeads
  dsimp only at hbeads
  have hshift : ∀ s, shiftBy γ lam D D' n₀ n₀' s = shiftBy γ lam D D' n₀ n₀' .left := by
    intro s
    cases s with
    | left => rfl
    | right =>
      unfold shiftBy
      linear_combination -hbeads
  let P : Pair γ lam (shiftBy γ lam D D' n₀ n₀' .left) D D' A A' n₀ n₀' σ x₀ (ends yL yR) :=
    ⟨C, M, C', M', meet, hlam, corr, hshift⟩
  obtain ⟨f, hf, hpole, hfam, hrun⟩ := P.exists_conformal G.shadow.locRem
  have hV : connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole = P.side₀.side := by
    rw [overlapLoop_eq M]
    exact P.side₀.component_eq
  have hV' : connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole = P.side₀'.side := by
    rw [overlapLoop_eq M']
    exact P.side₀'.component_eq
  rw [hV, hV']
  have curve : ∀ τ ∈ Ico (0:ℝ) 1, x₀ ≤ clk γ D τ → ∃ τ' ∈ Ico (0:ℝ) 1,
      clk γ D' τ' = lam * clk γ D τ + ((beadTotals γ D' (Ioo 0 (D' n₀').1)).1 -
        lam * (beadTotals γ D (Ioo 0 (D n₀).1)).1) ∧ f (A.run τ) = A'.run τ' := by
    intro τ hτ hx
    have h1 : P.t₀ ≤ τ := by
      refine le_of_not_gt fun h => ?_
      have h2 := clk_mono C hτ ⟨P.t_mem.1.le, P.t_mem.2⟩ h
      rw [P.clk_t] at h2
      exact absurd hx (not_le.2 h2)
    obtain ⟨g1, g2⟩ := P.g_spec ⟨h1, hτ.2⟩
    refine ⟨P.g τ, g1, ?_, hrun τ ⟨h1, hτ.2.le⟩⟩
    rw [g2, hL, hL']
    rfl
  refine ⟨f, hf, hpole, Or.inl P.side₀.pole_side, zero_off_side P.side₀',
    fun n hn z hz hcl => ?_, curve⟩
  have him : 0 ≤ z.im ∧ z.im ≤ π := by
    have hc : IsClosed {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} :=
      (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)
    exact closure_minimal (t := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π})
      (fun w (hw : 0 < w.im ∧ w.im < π) => ⟨hw.1.le, hw.2.le⟩) hc hz
  set w := Complex.exp z with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero z
  have hwim : 0 ≤ w.im := by
    rw [hw, Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi him.1 him.2)
  have hwc : pt w ∈ closure half := pt_closure_half hwim
  rw [M.strip n z hz, M'.strip (σ n) z hz, ← hw]
  by_cases hmn : n = n₀
  swap
  · have := hfam n hn (pt w) (by unfold famH; rw [if_neg hmn]; exact hwc)
    have hσ : σ n ≠ n₀' := fun c =>
      hmn (bij.injOn hn (le_refl (D n₀).1) (c.trans base.symm))
    have eG : famG P.M n₀ (ends yL yR) n = N76_4Rigid.disc (M.F n) := if_neg hmn
    have eG' : famG P.M' n₀' (ends yL yR) (σ n) = N76_4Rigid.disc (M'.F (σ n)) := if_neg hσ
    rwa [eG, eG'] at this
  subst n
  rw [M.strip n₀ z hz, ← hw] at hcl
  have hout := P.side₀.outer_of_closure hw0 hwim hcl
  set v : ℂ := (Real.exp (-line (ends yL yR) (angle w)) : ℂ) * w with hv
  have ea : angle v = angle w := angle_smul (Real.exp_pos _) _
  have es : stretch (ends yL yR) v = w := by
    rw [stretch, ea, hv, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hvim : 0 ≤ v.im := by
    rw [hv, Complex.im_ofReal_mul]
    exact mul_nonneg (Real.exp_pos _).le hwim
  have hv1 : 1 ≤ ‖v‖ := by
    rw [hv, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_eq_div, one_le_div (Real.exp_pos _)]
    exact hout
  have hvH : pt v ∈ famH n₀ n₀ := by
    unfold famH
    rw [if_pos rfl]
    refine ⟨pt_closure_half hvim, fun hc => ?_⟩
    obtain ⟨u, hu, e⟩ := hc
    rw [pt_injective e] at hu
    exact absurd hv1 (not_le.2 hu)
  have := hfam n₀ hn (pt v) hvH
  have eG : famG P.M n₀ (ends yL yR) n₀ =
      fun q => N76_4Rigid.disc (M.F n₀) (stretchS (ends yL yR) q) := if_pos rfl
  have eG' : famG P.M' n₀' (ends yL yR) (σ n₀) =
      fun q => N76_4Rigid.disc (M'.F n₀') (stretchS (ends yL yR) q) := if_pos base
  rw [eG, eG'] at this
  dsimp only at this
  rw [stretchS_pt, es] at this
  rw [base]
  exact this

end IGBlueprint.Lib.N76_5Tail
