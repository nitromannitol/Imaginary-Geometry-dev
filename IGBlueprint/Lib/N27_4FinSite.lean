import IGBlueprint.Lib.N27_4FinObs
import IGBlueprint.Lib.N27_4FinTwo

/-!
# Node 27.4: the caps of one window

`Site`: the scenes of one window under the law of the given field. `Reading`: a pocket reading at the
seed or at a landing. `Site.piece`: for every reading, every size and every place, a measurable event
with recorded caps whose readings have the local law, and which contains all samples that satisfy
the conditions at this place.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE
open QuantumZipper (Hbar)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The scenes of one window, for the law of the given field. -/
structure Site (μ : Measure Ω) (k : ℝ) (e : Side) (m θ xb : ℝ) (V : Set ℂ) (T : HField) (h : Ω → HField)
    (f g : Ω → Passage) (Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ) (τ σ : Ω → ℝ → ℝ≥0) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ)
    (s₀ t₀ : Ω → ℝ≥0) (a : Ω → Stage) (ρ : Ω → ℝ≥0 → ℝ≥0) : Prop where
  op : IsOpen V
  van : ∀ φ : HTest, tsupport φ ⊆ V → T φ = 0
  mΓ : ∀ t, AEMeasurable (fun ω => Γ ω t) μ
  mΔ : ∀ t, AEMeasurable (fun ω => Δ ω t) μ
  cΓ : ∀ᵐ ω ∂μ, Continuous (Γ ω)
  cΔ : ∀ᵐ ω ∂μ, Continuous (Δ ω)
  farΔ : ∀ᵐ ω ∂μ, Tendsto (fun t => ‖Δ ω t‖) atTop atTop
  ms : AEMeasurable s₀ μ
  mt : AEMeasurable t₀ μ
  coord : ∀ z ∈ QuantumZipper.H, AEMeasurable (fun ω => W ω z) μ
  first : ∀ᵐ ω ∂μ, ∀ s t, Γ ω s = Δ ω t → s₀ ω ≤ s ∧ t₀ ω ≤ t
  plate : ∀ᵐ ω ∂μ, Plate (W ω) (α ω)
  rideΓ : ∀ᵐ ω ∂μ, ∃ ζ, Rides (f ω) (Γ' ω) ζ (τ ω) ∧ ∀ S : ℝ≥0, (∀ s ≤ S, Γ ω s ∈ V) →
    (S : ℝ≥0∞) < ζ ∧ ∀ s ≤ S, Γ' ω s = Γ ω s
  rideΔ : ∀ᵐ ω ∂μ, ∃ ζ, Rides (g ω) (Δ' ω) ζ (σ ω) ∧ ∀ S : ℝ≥0, (∀ s ≤ S, Δ ω s ∈ V) →
    (S : ℝ≥0∞) < ζ ∧ ∀ s ≤ S, Δ' ω s = Δ ω s
  pair : AEMeasurable (fun ω =>
    (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω + T) (θ * chi k)))) μ
  full : ∀ p : Stage × HField → Prop, (∀ᵐ x ∂coupled k (Word.one e.opp 0 m), p x) →
    ∀ᵐ ω ∂μ, p (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω + T) (θ * chi k)))
  scene : ∀ᵐ ω ∂μ, (∀ s ∈ Ioc 0 (s₀ ω), 0 < (Γ ω s).im) → (∀ t ∈ Ioc 0 (t₀ ω), 0 < (Δ ω t).im) →
    Scene e (Γ ω) (Δ ω) xb (W ω) (α ω) (s₀ ω) (t₀ ω) (Word.one e.opp 0 m) (a ω) (ρ ω)

/-- A reading of the pocket. -/
structure Reading (μ : Measure Ω) (k : ℝ) (e : Side) (m θ xb : ℝ) (T : HField) (h : Ω → HField)
    (Γ Δ : Ω → ℝ≥0 → ℂ) (s₀ t₀ : Ω → ℝ≥0) (G : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ)
    (X : Ω → Curve × HField) (β : Ω → Stage) (κ : Ω → ℝ≥0 → ℝ≥0) : Prop where
  mG : NullMeasurableSet G μ
  mW : ∀ z ∈ QuantumZipper.H, AEMeasurable (fun ω => W ω z) μ
  mX : AEMeasurable (fun ω => (X ω).2) μ
  plate : ∀ᵐ ω ∂μ, ω ∈ G → Plate (W ω) (α ω)
  avoid : ∀ c > 0, ∀ S, localReference k (Word.one e.opp 0 m) S = 0 → ∀ᵐ ω ∂μ, ω ∈ G → capRead c (X ω) ∉ S
  field : ∀ᵐ ω ∂μ, ω ∈ G → (X ω).2 = coordField hWin (W ω) (α ω) (chi k) (shift (h ω + T) (θ * chi k))
  view : ∀ᵐ ω ∂μ, ω ∈ G → (∀ s ∈ Ioc 0 (s₀ ω), 0 < (Γ ω s).im) → (∀ t ∈ Ioc 0 (t₀ ω), 0 < (Δ ω t).im) →
    (β ω).generated ∧ (β ω).path = (X ω).1 ∧
      ∃ s₁ t₁, View e (Γ ω) (Δ ω) xb (W ω) (α ω) (β ω).η s₁ t₁ (κ ω)

/-- The reading of a recorded cap. -/
def capObs (k θ : ℝ) (h : HField) (g : Passage) (C : RecordCap) : Curve × Fld (hCap 2) :=
  (C.segment g, C.field k θ h)

theorem Site.piece {μ : Measure Ω} {k : ℝ} {e : Side} {m θ xb : ℝ} {V : Set ℂ} {T : HField} {h : Ω → HField}
    {f g : Ω → Passage} {Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ} {τ σ : Ω → ℝ → ℝ≥0} {W : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ}
    {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} {ρ : Ω → ℝ≥0 → ℝ≥0}
    (H : Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k) (hm : -2 < m)
    {G : Set Ω} {Wr : Ω → ℂ → ℂ} {αr : Ω → ℂ → ℝ} {X : Ω → Curve × HField} {β : Ω → Stage}
    {κ : Ω → ℝ≥0 → ℝ≥0} (R : Reading μ k e m θ xb T h Γ Δ s₀ t₀ G Wr αr X β κ)
    (S S' : ℝ≥0) {c ε : ℝ} (hc : 0 < c) {p : ℂ} (hε : 0 < ε) (hp : Metric.closedBall p ε ⊆ V ∩ QuantumZipper.H) :
    ∃ (B : Set Ω) (C : Ω → RecordCap), MeasurableSet B ∧
      AEMeasurable (fun ω => capObs k θ (h ω) (g ω) (C ω)) (μ.restrict B) ∧
      (μ.restrict B).map (fun ω => capObs k θ (h ω) (g ω) (C ω)) ≪ localReference k (Word.one e.opp 0 m) ∧
      (∀ᵐ ω ∂μ, ω ∈ B → (C ω).valid e (f ω) (g ω)) ∧
      ∀ᵐ ω ∂μ, ω ∈ G → Spot V S S' c ε p (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (Wr ω) → ω ∈ B ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
          (∃ r, σ ω t = κ ω r ∧ ∀ r' ≤ r, ‖(β ω).η r'‖ < c) → (C ω).covers (f ω) (g ω) s t := by
  classical
  set G' : Set Ω := G ∩ {ω | Spot V S S' c ε p (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (Wr ω)}
  have hG' : NullMeasurableSet G' μ := null_spot H.op H.mΓ H.mΔ H.cΓ H.cΔ H.ms H.mt R.mW R.mG
    (R.plate.mono fun ω h1 h2 => (h1 h2).hol.continuousOn) S S' c ε p
  -- the cap of a good sample
  have key : ∀ᵐ ω ∂μ, ω ∈ G' → ∃ C : RecordCap, C.valid e (f ω) (g ω) ∧
      capObs k θ (h ω) (g ω) C = capRead c (X ω) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
        (∃ r, σ ω t = κ ω r ∧ ∀ r' ≤ r, ‖(β ω).η r'‖ < c) → C.covers (f ω) (g ω) s t := by
    filter_upwards [H.scene, H.rideΓ, H.rideΔ, R.plate, R.field, R.view] with ω h1 h2 h3 h4 h5 h6 ⟨hg, hs⟩
    have up : ∀ s ∈ Ioc 0 (s₀ ω), 0 < (Γ ω s).im := fun s hs' => hs.upΓ s ⟨hs'.1, hs'.2.trans hs.hs.le⟩
    have up' : ∀ t ∈ Ioc 0 (t₀ ω), 0 < (Δ ω t).im := fun t ht => hs.upΔ t ⟨ht.1, ht.2.trans hs.ht.le⟩
    have hsc := h1 up up'
    obtain ⟨g1, g2, s₁, t₁, hV⟩ := h6 hg up up'
    obtain ⟨ζ, r1, r2⟩ := h2
    obtain ⟨ξ, r3, r4⟩ := h3
    obtain ⟨q1, q2⟩ := r2 S fun s hs' => hs.inΓ s ⟨bot_le, hs'⟩
    obtain ⟨q3, q4⟩ := r4 S' fun s hs' => hs.inΔ s ⟨bot_le, hs'⟩
    have hP := h4 hg
    have hball := hs.closed hc hP.cont
    have hxb : ε < dist (xb : ℂ) p := by
      by_contra h7
      have h8 := (hp (Metric.mem_closedBall.2 (not_lt.1 h7))).2
      have h9 : 0 < ((xb : ℝ) : ℂ).im := h8
      rw [Complex.ofReal_im] at h9
      exact lt_irrefl _ h9
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := cap_of_view hV g1 hsc.Δ0 hsc.Γi hsc.Δi hsc.Γu hsc.Δu r1 r3 q1 q3 q2 q4 hc
      hball hxb (fun s hs' => by have : 2 * ε ≤ _ := hs.offΓ s hs'; linarith)
      (fun t ht => by have : 2 * ε ≤ _ := hs.offΔ t ht; linarith)
    refine ⟨C, c3, ?_, c5⟩
    refine Prod.ext ?_ ?_
    · show C.segment (g ω) = _
      rw [c4, g2]; rfl
    · show C.field k θ (h ω) = restrictField (hCap 2) (pullAdd hWin _ _ (X ω).2)
      rw [h5 hg]
      show coordField (hCap 2) C.chart.f C.arg (chi k) _ = _
      rw [c1, c2]
      exact read_field hP hc H.van fun z hz hn => (hp (hball z (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz).le) hn)).1
  let C₀ : RecordCap := ⟨⟨0, fun z => z, fun _ _ => 0⟩, fun _ => 0, 0, 0, 0⟩
  let C : Ω → RecordCap := fun ω => if hω : _ then Classical.choose (p := fun C : RecordCap =>
    C.valid e (f ω) (g ω) ∧ capObs k θ (h ω) (g ω) C = capRead c (X ω) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
        (∃ r, σ ω t = κ ω r ∧ ∀ r' ≤ r, ‖(β ω).η r'‖ < c) → C.covers (f ω) (g ω) s t) hω else C₀
  have hC : ∀ᵐ ω ∂μ, ω ∈ G' → (C ω).valid e (f ω) (g ω) ∧ capObs k θ (h ω) (g ω) (C ω) = capRead c (X ω) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
        (∃ r, σ ω t = κ ω r ∧ ∀ r' ≤ r, ‖(β ω).η r'‖ < c) → (C ω).covers (f ω) (g ω) s t := by
    filter_upwards [key] with ω h1 h2
    have h3 := h1 h2
    have h4 : C ω = Classical.choose h3 := dite_eq_left h3
    rw [h4]
    exact Classical.choose_spec h3
  obtain ⟨B, hBG, hB, hBe, o1, o2⟩ := obs_piece hk.1 (N4_6.ready_one e.opp hm) hc hG' R.mX
    (fun S hS => (R.avoid c hc S hS).mono fun ω h1 h2 => h1 h2.1) (hC.mono fun ω h1 h2 => (h1 h2).2.1)
  refine ⟨B, C, hB, o1, o2, hC.mono fun ω h1 h2 => (h1 (hBG h2)).1, ?_⟩
  filter_upwards [hC, hBe] with ω h1 h2 hg hs
  have h3 : ω ∈ G' := ⟨hg, hs⟩
  exact ⟨h2.symm ▸ h3, (h1 h3).2.2⟩

end IGBlueprint.Lib.N27_4Fin
