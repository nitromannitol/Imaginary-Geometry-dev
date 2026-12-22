import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.N6_3Nest

/-! Measurable versions of the two charts of a fiber, and the matching clause of a normalized cap
(Node 27.4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (H Hbar)

/-- An injective analytic map of the half plane has a measurable left inverse that is analytic on the
image. -/
theorem exists_measurable_leftInv {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) :
    ∃ g : ℂ → ℂ, Measurable g ∧ (∀ z ∈ H, g (f z) = z) ∧ DifferentiableOn ℂ g (f '' H) := by
  have ho : IsOpen (f '' H) :=
    QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hd hi
  have h1 : ∀ z ∈ H, Function.invFunOn f H (f z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have h2 : DifferentiableOn ℂ (Function.invFunOn f H) (f '' H) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hd hi h1
  refine ⟨(f '' H).piecewise (Function.invFunOn f H) fun _ => 0,
    h2.continuousOn.measurable_piecewise continuousOn_const ho.measurableSet, fun z hz => ?_, ?_⟩
  · rw [Set.piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hz)]
    exact h1 z hz
  · exact h2.congr fun z hz => Set.piecewise_eq_of_mem _ _ _ hz

/-- The data read on a fiber: `Φ_q` inverts the pocket chart `P`, `Φm` is `P` with its boundary values,
`f₁` is the corridor chart, `g₁` inverts it, and `V` is the open set that `P` sends into the corridor. -/
theorem exists_fixed_read {P f : ℂ → ℂ} (hPc : ContinuousOn P Hbar) (hPd : DifferentiableOn ℂ P H)
    (hPi : InjOn P H) (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H) :
    ∃ (Φ_q Φm f₁ g₁ : ℂ → ℂ) (V : Set ℂ), Measurable Φ_q ∧ Measurable Φm ∧ Measurable f₁ ∧
      Measurable g₁ ∧ IsOpen V ∧ ContinuousOn (g₁ ∘ Φm) V ∧ (∀ z ∈ H, Φ_q (P z) = z) ∧
      DifferentiableOn ℂ Φ_q (P '' H) ∧ (∀ z ∈ Hbar, Φm z = P z) ∧ (∀ z ∈ H, f₁ z = f z) ∧
      (∀ z ∈ H, g₁ (f z) = z) ∧ ∀ z ∈ Hbar, z ∈ V ↔ P z ∈ f '' H := by
  obtain ⟨Φ_q, hq1, hq2, hq3⟩ := exists_measurable_leftInv hPd hPi
  obtain ⟨g₁, hg1, hg2, hg3⟩ := exists_measurable_leftInv hfd hfi
  have hfo : IsOpen (f '' H) :=
    QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hfd hfi
  let fold : ℂ → ℂ := fun z => (z.re : ℂ) + (|z.im| : ℝ) * I
  have hfold_c : Continuous fold := by
    unfold fold
    fun_prop
  have hfold_m : ∀ z, fold z ∈ Hbar := fun z => by
    change 0 ≤ ((z.re : ℂ) + (|z.im| : ℝ) * I).im
    simp
  have hfold_e : ∀ z ∈ Hbar, fold z = z := fun z hz => by
    have h0 : 0 ≤ z.im := hz
    change (z.re : ℂ) + (|z.im| : ℝ) * I = z
    rw [abs_of_nonneg h0]
    exact Complex.re_add_im z
  have hΦc : Continuous (P ∘ fold) := hPc.comp_continuous hfold_c hfold_m
  refine ⟨Φ_q, P ∘ fold, H.piecewise f fun _ => 0, g₁, (P ∘ fold) ⁻¹' (f '' H), hq1, hΦc.measurable,
    hfd.continuousOn.measurable_piecewise continuousOn_const QuantumZipper.isOpen_H.measurableSet,
    hg1, hfo.preimage hΦc, hg3.continuousOn.comp hΦc.continuousOn (mapsTo_preimage _ _), hq2, hq3,
    fun z hz => congrArg P (hfold_e z hz), fun z hz => Set.piecewise_eq_of_mem _ _ _ hz, hg2,
    fun z hz => ?_⟩
  change P (fold z) ∈ f '' H ↔ _
  rw [hfold_e z hz]

/-- The heights of the word with one mark at the origin depend only on the side. -/
theorem word_one_heights_of_sign (s : Side) (k m : ℝ) {x y : ℝ} (hx : x ≠ 0)
    (h : 0 < x ↔ 0 < y) (hy : y ≠ 0) :
    (Word.one s 0 m).heights k x = (Word.one s 0 m).heights k y := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  rcases lt_or_gt_of_ne hx with h1 | h1
  · have h2 : y < 0 := lt_of_le_of_ne (not_lt.1 fun h3 => (h.2 h3).not_gt h1) hy
    rw [if_pos h1, if_pos h2]
    cases s <;> simp [Word.one, Side.select, Word.ρL, Word.xL, h1, h2]
    exact Or.inl (Finset.sum_congr (Finset.ext fun i => i.elim0) fun i _ => i.elim0)
  · have h2 : 0 < y := h.1 h1
    rw [if_neg h1.not_gt, if_neg h2.not_gt]
    cases s <;> simp [Word.one, Side.select, Word.ρR, Word.xR, h1.le, h2.le]
    exact Or.inl (Finset.sum_congr (Finset.ext fun i => i.elim0) fun i _ => i.elim0)

/-- A valid launch with the word at the origin, wall fixing `0` and boundary angle `0` matches the
identity launch. -/
theorem matchesOn_id_of_normal {s : Side} {k m : ℝ} {N : Nest} (hN : N.valid) {L : Launch}
    (hw : L.word = Word.one s 0 m) (hL : L.valid N) (h0 : L.wall 0 = 0)
    (harg : ∀ x ∈ Ioo N.outer.l N.outer.r,
      Tendsto L.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) :
    (Launch.mk (Word.one s 0 m) id (fun _ => 0)).matchesOn N k L := by
  intro x hx
  have hwx : (Launch.mk (Word.one s 0 m) id (fun _ => 0)).wall x = x := rfl
  have hmono : StrictMonoOn L.wall N.outer.flat := hL.2.2.2.2.2.2.2.2.1
  have hxI : x ∈ N.outer.flat := ⟨hx.1.le, hx.2.le⟩
  have h0I : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hpos : 0 < x ↔ 0 < L.wall x := by
    have h1 := (hmono.lt_iff_lt h0I hxI).symm
    rwa [h0] at h1
  have hzero : x = 0 ↔ L.wall x = 0 := by
    constructor
    · rintro rfl
      exact h0
    · intro h
      exact hmono.injOn hxI h0I (h.trans h0.symm)
  refine ⟨?_, ⟨0, tendsto_const_nhds, harg x hx⟩, fun hm => ?_⟩
  · change x ∈ (Word.one s 0 m).marks ↔ L.wall x ∈ L.word.marks
    rw [hw, word_one_mem_marks, word_one_mem_marks, or_self_iff, or_self_iff]
    exact hzero
  · change x ∉ (Word.one s 0 m).marks at hm
    change (Word.one s 0 m).heights k x = L.word.heights k (L.wall x)
    rw [word_one_mem_marks, or_self_iff] at hm
    rw [hw]
    exact word_one_heights_of_sign s k m hm hpos fun h => hm (hzero.2 h)

end IGBlueprint.Lib.N27_4
