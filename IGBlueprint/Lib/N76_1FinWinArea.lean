import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinFreeLaw
import IGBlueprint.Lib.N76_1FinTransfer
import IGBlueprint.Lib.N76_1FinSteps

/-!
# Node 76.1: the window property of the Dirichlet field (area)

`area_window`: from the free field on the half-plane, moved over the window, to the Dirichlet field. Both
fields have concentric increments of the same law; the coarse circle average is subtracted and added back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1FreeWindowCore N76_1FreeTransferArea N76_1FreeTransferLength N76_1CirclePatch
  N76_1ProcessLaw QuantumZipper.E6 QuantumZipper.SWCore

/-- The circle averages of almost every sample exist on all available circles and are continuous. -/
def CircleGood {U : Window} (h : Fld U) : Prop :=
  RawGood h ∧ ContinuousOn (fun p : ℂ × ℝ => quantumCircle h p.1 p.2) (circleDomain U)

section clamp
variable {X : Type} [MetricSpace X]

theorem continuousOn_clamp {D : Set X} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {Y : X → ℝ → ℝ}
    (hY : ContinuousOn (fun p : X × ℝ => Y p.1 p.2) (safeDomain D)) :
    ContinuousOn (fun p : X × ℝ => Y p.1 (min p.2 (coarseRad D p.1))) (D ×ˢ Ioi 0) ∧
      ContinuousOn (fun x => Y x (coarseRad D x)) D := by
  refine ⟨continuousOn_clampProcess hD hDc hY, ?_⟩
  exact hY.comp (continuous_id.prodMk (continuous_coarseRad D)).continuousOn
    fun x hx => ⟨hx, coarseRad_pos hD hDc hx, le_rfl⟩

theorem continuousOn_inc {D : Set X} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {Y : X → ℝ → ℝ}
    (hY : ContinuousOn (fun p : X × ℝ => Y p.1 p.2) (safeDomain D)) :
    ContinuousOn (fun p : X × ℝ => Y p.1 (min p.2 (coarseRad D p.1)) - Y p.1 (coarseRad D p.1))
      (D ×ˢ Ioi 0) := by
  obtain ⟨h1, h2⟩ := continuousOn_clamp hD hDc hY
  exact h1.sub (h2.comp continuousOn_fst fun p hp => hp.1)

variable [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Subtracting the coarse value. -/
theorem window_inc {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X} (hD : IsOpen D)
    (hDc : Dᶜ.Nonempty) {a b : ℝ} {c c' : ℕ → ℝ} {Y : X → ℝ → ℝ} {μ : Measure X}
    (h : HasWindowProperty vol D a b c c' Y μ) :
    ∃ ν, HasWindowProperty vol D a b c c'
      (fun x r => Y x (min r (coarseRad D x)) - Y x (coarseRad D x)) ν := by
  have hY : ContinuousOn (fun p : X × ℝ => Y p.1 p.2) (safeDomain D) :=
    h.1.mono fun p hp => ⟨hp.1, hp.2.1⟩
  exact ⟨_, hasWindowProperty_of_add_continuous hD h (continuousOn_inc hD hDc hY)
    (continuousOn_clamp hD hDc hY).2.neg (continuous_coarseRad D).continuousOn
    (fun x hx => coarseRad_pos hD hDc hx) fun x _ r _ hrR => by
      rw [min_eq_left hrR, Pi.neg_apply, sub_eq_add_neg]⟩

/-- Adding the coarse value back. -/
theorem window_clamp {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X} (hD : IsOpen D)
    (hDc : Dᶜ.Nonempty) {a b : ℝ} {c c' : ℕ → ℝ} {Y : X → ℝ → ℝ} {μ : Measure X}
    (hY : ContinuousOn (fun p : X × ℝ => Y p.1 p.2) (safeDomain D))
    (h : HasWindowProperty vol D a b c c'
      (fun x r => Y x (min r (coarseRad D x)) - Y x (coarseRad D x)) μ) :
    ∃ ν, HasWindowProperty vol D a b c c' (fun x r => Y x (min r (coarseRad D x))) ν :=
  ⟨_, hasWindowProperty_of_add_continuous hD h (continuousOn_clamp hD hDc hY).1
    (continuousOn_clamp hD hDc hY).2 (continuous_coarseRad D).continuousOn
    (fun x hx => coarseRad_pos hD hDc hx) fun x _ r _ _ => by ring⟩

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A dense sequence of parameters. -/
theorem exists_params {D : Set X} (hD : D.Nonempty) : ∃ e : ℕ → X × ℝ,
    (∀ n, e n ∈ D ×ˢ Ioi (0 : ℝ)) ∧ D ×ˢ Ioi (0 : ℝ) ⊆ closure (range e) := by
  obtain ⟨x, hx⟩ := hD
  have : Nonempty ↥(D ×ˢ Ioi (0 : ℝ)) := ⟨⟨(x, 1), hx, show (0 : ℝ) < 1 from one_pos⟩⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq ↥(D ×ˢ Ioi (0 : ℝ)) n).1, fun n => Subtype.property _,
    fun p hp => ?_⟩
  have h1 := (TopologicalSpace.denseRange_denseSeq ↥(D ×ˢ Ioi (0 : ℝ))) ⟨p, hp⟩
  have h2 := image_closure_subset_closure_image (f := Subtype.val) continuous_subtype_val
    (mem_image_of_mem _ h1)
  rwa [← range_comp] at h2

omit [ProperSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem window_empty {vol : Measure X} (a b : ℝ) (c c' : ℕ → ℝ) (Z : X → ℝ → ℝ) :
    HasWindowProperty vol ∅ a b c c' Z 0 := by
  have h0 : ∀ f : X → ℝ, tsupport f ⊆ ∅ → ∀ x, f x = 0 := fun f hf x =>
    image_eq_zero_of_notMem_tsupport fun h => hf h
  refine ⟨by simp, ⟨by simp, by simp, fun K hK _ => ?_, fun f _ _ hf => ?_⟩, ⟨by simp, ?_⟩, ?_⟩
  · rw [subset_empty_iff.1 hK]; simp
  · simp [h0 f hf]
  · intro B hB _ hBn
    rw [subset_empty_iff.1 hB] at hBn
    exact absurd hBn not_nonempty_empty
  · intro N _ f _ _ hf _
    simp [h0 f hf]

end clamp

theorem safe_circle {U : Window} (hc : (points U)ᶜ.Nonempty) {p : ℂ × ℝ}
    (hp : p ∈ safeDomain (points U)) : p ∈ circleDomain U :=
  ⟨hp.2.1, (closedBall_subset_closedBall hp.2.2).trans
    (closedBall_coarseRad_subset U.isOpen hc hp.1)⟩

theorem compl_nonempty_of_isBounded {s : Set ℂ} (hs : Bornology.IsBounded s) : sᶜ.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  exact NoncompactSpace.noncompact_univ (X := ℂ) (h ▸ Metric.isCompact_of_isClosed_isBounded
    (h ▸ isClosed_univ) hs)

/-- The free field moved over a bounded window. -/
theorem free_over {U : Set ℂ} (hU : IsOpen U) {T : ℝ} (hT : ∀ z ∈ U, 1 ≤ z.im + T) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → FieldSample}
    (hX : IsFreeGFFModConstH X P) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun z r => evalReg (X ω) (foldedCircle (z + T * Complex.I) r)) μ := by
  filter_upwards [ae_free_area hX hγ hγ2] with ω h
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (T * Complex.I)
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume _
  have h1 := hasWindow_homeo isOpen_H e he h
  refine ⟨_, hasWindow_restrict (isOpen_H.preimage e.continuous) hU (fun z hz => ?_) h1⟩
  show 0 < (z + T * Complex.I).im
  have := hT z hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re]
  linarith

/-- **Step 4** from the good circles. -/
theorem area_window (hgood : ∀ U : Window, Bornology.IsBounded (points U) →
    ∀ᵐ h ∂gffLaw U 0, CircleGood h) : StepAreaWindow := by
  rintro γ ⟨hγ, hγ2⟩
  refine ⟨swC γ, swC' γ, tendsto_swC γ, tendsto_swC' γ, fun U hU => ?_⟩
  rcases (points U).eq_empty_or_nonempty with h0 | hne
  · exact Eventually.of_forall fun h => ⟨0, by rw [h0]; exact window_empty _ _ _ _ _⟩
  have hUo : IsOpen (points U) := U.isOpen
  have hUc := compl_nonempty_of_isBounded hU
  have hadm : ZBAdmissible U := zbAdmissible_of_isBounded hU
  have hprob : IsProbabilityMeasure (gffLaw U 0) :=
    N25_2.isProbabilityMeasure_gffLaw hadm locallyIntegrableOn_zero
  obtain ⟨ρ, hρ⟩ := hU.subset_closedBall 0
  have hT : ∀ z ∈ points U, 1 ≤ z.im + (ρ + 1) := fun z hz => by
    have h1 := Complex.abs_im_le_norm z
    have h2 : ‖z‖ ≤ ρ := by simpa using hρ hz
    linarith [neg_abs_le z.im]
  obtain ⟨Ω, _, P, X, hP, hX⟩ := exists_freeGFF
  obtain ⟨e, heS, hd⟩ := exists_params hne
  let R : ℂ → ℝ := coarseRad (points U)
  let x : ℕ → ℂ := fun t => (e t).1
  let s : ℕ → ℝ := fun t => min (e t).2 (R (e t).1)
  let S : ℕ → ℝ := fun t => R (e t).1
  let c : ℂ := ((ρ + 1 : ℝ) : ℂ) * Complex.I
  have hS : ∀ t, 0 < S t := fun t => coarseRad_pos hUo hUc (heS t).1
  have hs : ∀ t, 0 < s t := fun t => lt_min (heS t).2 (hS t)
  have hsS : ∀ t, s t ≤ S t := fun t => min_le_right _ _
  have hS1 : ∀ t, S t ≤ 1 := fun t => (coarseRad_le_half _ _).trans (by norm_num)
  have him : ∀ t, 1 ≤ (x t + c).im := fun t => by
    have := hT _ (heS t).1
    simpa [x, c] using this
  obtain ⟨a1, a2, a3, a4⟩ := free_law hX (x := fun t => x t + c)
    (fun t => show 0 ≤ (x t + c).im from zero_le_one.trans (him t)) hs hS
  obtain ⟨b1, b2, b3, b4⟩ := dir_law hadm ((hgood U hU).mono fun h hh => hh.1) (x := x) hs hsS
    fun t => closedBall_coarseRad_subset hUo hUc (heS t).1
  have hlaw := path_law_eq a2 b2 a1 b1 a3 b3 fun t t' => by
    rw [a4, integral_cc_high (hs t) (hsS t') ((hsS t).trans ((hS1 t).trans (him t)))
      ((hS1 t').trans (him t')), integral_cc_high (hS t) (hsS t') ((hS1 t).trans (him t))
      ((hS1 t').trans (him t')), covariance_comm, b4]
    exact jj_translate _ _ _ _ _ _ _ (hs t') (hS t')
  have hfree : ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume (points U) γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun z r => evalReg (X ω) (foldedCircle (z + c) (min r (R z))) -
        evalReg (X ω) (foldedCircle (z + c) (R z))) μ := by
    filter_upwards [free_over hUo hT hX hγ hγ2] with ω ⟨μ, hμ⟩
    exact window_inc hUo hUc hμ
  have hcont : ∀ᵐ h ∂gffLaw U 0, ContinuousOn (fun p : ℂ × ℝ => quantumCircle h p.1 p.2)
      (safeDomain (points U)) :=
    (hgood U hU).mono fun h hh => hh.2.mono fun p hp => safe_circle hUc hp
  have h := window_transfer (vol := volume) hUo (a := γ) (b := γ ^ 2 / 2) (c := swC γ)
    (c' := swC' γ) heS hd (P := P) (Q := gffLaw U 0)
    (A := fun ω z r => evalReg (X ω) (foldedCircle (z + c) (min r (R z))) -
        evalReg (X ω) (foldedCircle (z + c) (R z)))
    (B := fun h z r => quantumCircle h z (min r (R z)) - quantumCircle h z (R z))
    (measurable_pi_iff.2 a1).aemeasurable (measurable_pi_iff.2 b1).aemeasurable hlaw
    (hcont.mono fun h hh => continuousOn_inc hUo hUc hh) hfree
  filter_upwards [h, hcont] with h ⟨μ, hμ⟩ hh
  exact window_clamp hUo hUc hh hμ

end IGBlueprint.Lib.N76_1Fin
