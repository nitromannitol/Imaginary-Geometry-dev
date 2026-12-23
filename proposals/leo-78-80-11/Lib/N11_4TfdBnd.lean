import IGBlueprint.Lib.N11_4TfdTop
import IGBlueprint.Lib.S2_N11_4NormalChart

/-! # Node 11.4, the Borel choice of the third gate (3): the bound of the derivative

For which lengths `α` the gate `f ∘ γ` is conformal on `8α : 1` depends on `γ` only, because the chart `f` has a holomorphic inverse. So the clause
`bound` of `Test` is a condition on the number `‖φ' w‖ / ‖φ w‖`, with `φ` the chart in coordinates and `w` the centre of `γ`, and this condition is
upward closed. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The coordinates of the half plane. -/
def HH : Set ℂ := {z | 0 < z.im}

theorem HH_open : IsOpen HH := isOpen_lt continuous_const Complex.continuous_im

theorem pt_value {p : Sph} (h : p ∈ half) : pt (value p) = p ∧ value p ∈ HH := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨rfl, hz⟩

/-- A chart of a part of the half plane, in coordinates. -/
structure Hol (f : SphereMap) : Prop where
  diff : DifferentiableOn ℂ (localCoord f) HH
  inj : InjOn (localCoord f) HH

theorem hol_of {f : SphereMap} {U : Set Sph} (h : Extended f half U) (hU : U ⊆ half) : Hol f := by
  have hm : ∀ z ∈ HH, f (pt z) ∈ half := fun z hz => hU (h.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  refine ⟨fun z hz => (h.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => N1_1.pole_not_mem_half (e ▸ hm z hz)).differentiableWithinAt, fun z hz w hw e => ?_⟩
  have h1 : f (pt z) = f (pt w) := by
    rw [← (pt_value (hm z hz)).1, ← (pt_value (hm w hw)).1]
    exact congrArg pt e
  exact OnePoint.coe_injective (h.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

/-- The number which the bound sees. -/
def rat (f : SphereMap) (w : ℂ) : ℝ := ‖deriv (localCoord f) w‖ / ‖localCoord f w‖

theorem rat_congr {f f' : SphereMap} (h : EqOn f' f half) {w : ℂ} (hw : w ∈ HH) : rat f' w = rat f w := by
  have e : EqOn (localCoord f') (localCoord f) HH := fun z hz => congrArg value (h ⟨z, hz, rfl⟩)
  unfold rat
  rw [(e.eventuallyEq_of_mem (HH_open.mem_nhds hw)).deriv_eq, e hw]

/-- The numbers which are good for `γ`. -/
def Up (γ : Gate) (δ : ℝ) : Set ℝ :=
  {x | ∃ α ∈ Icc δ 1, DifferentiableOn ℂ (value ∘ γ ∘ stretch α) (rectA α) ∧ δ ≤ x * ‖deriv (value ∘ γ ∘ stretch α) rCenter‖}

theorem up_meas (γ : Gate) (δ : ℝ) : MeasurableSet (Up γ δ) := by
  have h : IsUpperSet (Up γ δ) := fun x y hxy ⟨α, h1, h2, h3⟩ => ⟨α, h1, h2, h3.trans (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))⟩
  exact h.ordConnected.measurableSet

theorem str_c (α : ℝ) : stretch α rCenter = rCenter := by
  apply Complex.ext <;> simp [stretch, rCenter]

theorem bound_iff {f : SphereMap} (hf : Hol f) {γ : Gate} (hγ : MapsTo γ rect half) {δ : ℝ} (hδ : 0 < δ) :
    (∃ α ∈ Icc δ 1, DifferentiableOn ℂ (value ∘ (f ∘ γ) ∘ stretch α) (rectA α) ∧
      δ ≤ ‖deriv (value ∘ (f ∘ γ) ∘ stretch α) rCenter‖ / ‖(value ∘ (f ∘ γ) ∘ stretch α) rCenter‖) ↔ rat f (value (γ rCenter)) ∈ Up γ δ := by
  refine exists_congr fun α => and_congr_right fun hα => ?_
  have hα0 : 0 < α := hδ.trans_le hα.1
  set φ := localCoord f with hφ
  set v := value ∘ γ ∘ stretch α with hv
  set F := value ∘ (f ∘ γ) ∘ stretch α with hF
  have hin : ∀ z ∈ rectA α, γ (stretch α z) ∈ half := fun z hz => hγ (stretch_rectA hα0 hz)
  have hvH : MapsTo v (rectA α) HH := fun z hz => (pt_value (hin z hz)).2
  have e : EqOn F (φ ∘ v) (rectA α) := fun z hz => by
    show value (f (γ (stretch α z))) = value (f (pt (value (γ (stretch α z)))))
    rw [(pt_value (hin z hz)).1]
  have hd : DifferentiableOn ℂ F (rectA α) ↔ DifferentiableOn ℂ v (rectA α) := by
    constructor
    · intro h
      have h1 := N11_4BorelChart.differentiableOn_invFunOn HH_open hf.diff hf.inj
      have h2 : DifferentiableOn ℂ (Function.invFunOn φ HH ∘ F) (rectA α) :=
        h1.comp h fun z hz => ⟨v z, hvH hz, (e hz).symm⟩
      refine h2.congr fun z hz => ?_
      show v z = Function.invFunOn φ HH (F z)
      rw [e hz]
      exact (hf.inj.leftInvOn_invFunOn (hvH hz)).symm
    · exact fun h => (hf.diff.comp h hvH).congr e
  rw [hd]
  refine and_congr_right fun h => ?_
  have hc : rCenter ∈ rectA α := rCenter_rectA hα0
  have hm : rectA α ∈ 𝓝 rCenter := (isOpen_rectA α).mem_nhds hc
  have hw : v rCenter = value (γ rCenter) := by
    show value (γ (stretch α rCenter)) = _
    rw [str_c]
  have h1 : DifferentiableAt ℂ φ (v rCenter) := hf.diff.differentiableAt (HH_open.mem_nhds (hvH hc))
  have h2 : deriv F rCenter = deriv φ (v rCenter) * deriv v rCenter := by
    rw [(e.eventuallyEq_of_mem hm).deriv_eq]
    exact deriv_comp _ h1 (h.differentiableAt hm)
  rw [h2, e hc, norm_mul]
  show δ ≤ _ / ‖φ (v rCenter)‖ ↔ _
  rw [hw, mul_div_right_comm]
  rfl

theorem bound_triv {f : SphereMap} {γ : Gate} {δ : ℝ} (hδ : δ ≤ 0) : ∃ α ∈ Icc δ 1, DifferentiableOn ℂ (value ∘ (f ∘ γ) ∘ stretch α) (rectA α) ∧
    δ ≤ ‖deriv (value ∘ (f ∘ γ) ∘ stretch α) rCenter‖ / ‖(value ∘ (f ∘ γ) ∘ stretch α) rCenter‖ := by
  refine ⟨0, ⟨hδ, zero_le_one⟩, fun z hz => ?_, hδ.trans (by positivity)⟩
  have : |z.re| < 4 * 0 := hz.1
  rw [mul_zero] at this
  exact absurd (abs_nonneg _) (not_le.2 this)

variable {α : Type} [MeasurableSpace α]

theorem rat_meas {F : α → SphereMap} (hm : ∀ x, Measurable fun a => F a x) (hh : ∀ a, Hol (F a)) {w : ℂ} (hw : w ∈ HH) :
    Measurable fun a => rat (F a) w := by
  have hv : ∀ z : ℂ, Measurable fun a => localCoord (F a) z := fun z => N1_1.measurable_value.comp (hm _)
  have hd : Measurable fun a => deriv (localCoord (F a)) w := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) a => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))⁻¹ • (localCoord (F a) (w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) - localCoord (F a) w))
      (fun n => by simp only [smul_eq_mul]; exact ((hv _).sub (hv _)).const_mul _) (tendsto_pi_nhds.2 fun a => ?_)
    have h1 := (((hh a).diff.differentiableAt (HH_open.mem_nhds hw)).hasDerivAt).tendsto_slope_zero
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [Complex.ofReal_zero] at this
    · exact Complex.ofReal_ne_zero.2 (by positivity)
  exact hd.norm.div (hv w).norm

/-- **The clause `bound` is measurable.** -/
theorem bound_meas {F : α → SphereMap} (hm : ∀ x, Measurable fun a => F a x) (hh : ∀ a, Hol (F a)) {γ : Gate} (hγ : MapsTo γ rect half) (δ : ℝ) :
    MeasurableSet {a | ∃ β ∈ Icc δ 1, DifferentiableOn ℂ (value ∘ (F a ∘ γ) ∘ stretch β) (rectA β) ∧
      δ ≤ ‖deriv (value ∘ (F a ∘ γ) ∘ stretch β) rCenter‖ / ‖(value ∘ (F a ∘ γ) ∘ stretch β) rCenter‖} := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp only [bound_triv hδ, ofPred_true]
    exact .univ
  · simp only [fun a => bound_iff (hh a) hγ hδ]
    exact rat_meas hm hh (pt_value (hγ center_rect)).2 (up_meas γ δ)

end IGBlueprint.Lib.N11_4Tfd
