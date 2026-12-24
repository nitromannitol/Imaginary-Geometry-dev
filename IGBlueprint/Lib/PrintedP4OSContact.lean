import IGBlueprint.Lib.PrintedR6
import IGBlueprint.Lib.PrintedP4LinePair1
import IGBlueprint.Lib.PrintedP4OSAssembly
import IGBlueprint.Lib.N15_4FinFollow
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_1_LocalFlatten
import InteractingSLE.Spec.Restart.ClockTrace

/-!
# The contacts of two boundary lines

A contact point at which no flattening of the second line shows the first on one side is a crossing, and two
boundary lines with a narrow angle gap cross at most once (`two_boundary_lines_near`).  Together with the finiteness
of the shared stretches this is `LinePairFinite`, and the one-sided finiteness rests on `CoverShared` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.OneSidedContact

open IGBlueprint IGBlueprint.Lib.N30_1Fin IGBlueprint.Lib.PrintedR6
open IGBlueprint.Lib.N5_2 (Regular ctFun)

/-- A flow line from the real line stays in the closed half plane, up to its lifetime. -/
theorem ae_im_nonneg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} → 0 < ζ ω →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im := by
  obtain ⟨h', 𝓕, W, VL, VR, B, -, hcpl, hgen⟩ := hF
  filter_upwards [hcpl.1.2.2.2.2, hgen] with ω hpath hg hco hpos t ht
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → 0 ≤ (η ω s).im := by
    intro s hs
    have h1 := Restart.IsGeneratingTrace.mem_closure_self hg hpath.2.2.2.1 hpath.1 hs
    have h2 := closure_mono sdiff_subset h1
    rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from
      Complex.closure_setOfPred_lt_im 0] at h2
    simpa using h2
  rcases ht.lt_or_eq with ht' | ht'
  · exact hlt t ht'
  have h0t : 0 < t := by
    rw [← ENNReal.coe_pos, ht']
    exact hpos
  have : (𝓝[Iio t] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0t⟩
  have hsub : Iio t ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ ω} := fun s hs =>
    (ENNReal.coe_le_coe.2 (le_of_lt hs)).trans ht
  have hlim : Tendsto (fun s => (η ω s).im) (𝓝[Iio t] t) (𝓝 (η ω t).im) :=
    (Complex.continuous_im.tendsto _).comp ((hco t ht).mono hsub)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hlt s (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) ht)

/-- The passage of a line from the real line is constant inside `(0, 1)`, or a local arc at every interior time. -/
theorem const_or_localArc (k θ x : ℝ) {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hi : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}) (h0 : η 0 = x)
    (him : 0 < ζ → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (η t).im) :
    (∃ c : ℂ, ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (completedTrace η ζ)).pos s = c) ∨
      ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (completedTrace η ζ)).localArc s := by
  have hx : ∀ t : ℝ≥0, clip ζ t = 0 → η (clip ζ t) = x := fun t ht => by rw [ht, h0]
  have hzero : clip ζ 0 = 0 := le_antisymm (clip_le ζ 0) zero_le
  rcases clocked_or_const k θ hr with hc | ⟨⟨C⟩⟩
  · exact Or.inl ⟨_, fun s _ => hc s 0⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ ζ) with hz | hz
  · refine Or.inl ⟨x, fun s hs => ?_⟩
    obtain ⟨t, ht⟩ := C.surj s hs.1.le hs.2
    rw [← ht, C.pos]
    refine hx t (le_antisymm ?_ zero_le)
    rw [← ENNReal.coe_le_coe, coe_clip, ← hz]
    exact min_le_left _ _
  right
  have hL := IGBlueprint.Lib.N5_2.ct_capacity_positive hr hi hz
  have hsimp := IGBlueprint.Lib.N5_2.ct_simple hr hi hL
  have hpos0 : (boundaryPassage k θ (completedTrace η ζ)).pos 0 = x := by
    rw [← C.zero, C.pos]
    exact hx 0 hzero
  refine (IGBlueprint.Lib.N27_4.boundaryPassage_spec (k := k) (θ := θ)
    (fun t ht => IGBlueprint.Lib.N15_4Fin.run_ne_pole hr hL ht)
    (hsimp.mono Ico_subset_Icc_self) ?_ ?_).2.2
  · show ((boundaryPassage k θ (completedTrace η ζ)).pos 0).im = 0
    rw [hpos0, Complex.ofReal_im]
  · intro s hs
    obtain ⟨t, ht⟩ := C.surj s hs.1.le hs.2
    show 0 ≤ ((boundaryPassage k θ (completedTrace η ζ)).pos s).im
    rw [← ht, C.pos]
    exact him hz _ (clip_le_life ζ t)

/-- A contact at which no flattening of the second passage shows the first on one side is a crossing. -/
theorem mem_crossPairs {A B : Passage} {s t : ℝ} (hA : A.localArc s) (hB : B.localArc t)
    (he : A.pos s = B.pos t)
    (hn : ¬∃ F : ℂ ≃ₜ ℂ, Flat F B.pos t ∧ NoSwitch (fun r => (F (A.pos r)).im) s) :
    (t, s) ∈ B.crossPairs A := by
  obtain ⟨f, hf⟩ := IGBlueprint.Lib.N27_1.exists_flattening hB
  have hflat : Flat f.F B.pos t := by
    obtain ⟨-, h0, N, hN, -, him⟩ := hf
    exact ⟨h0, eventually_of_mem hN him⟩
  have hsw : ¬ NoSwitch (fun r => (f.F (A.pos r)).im) s := fun h => hn ⟨f.F, hflat, h⟩
  have key : ∃ e : Side, f.switched e A s := by
    unfold NoSwitch at hsw
    rw [not_and_or, not_not, not_not] at hsw
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨Side.left, ?_, ?_⟩
      · refine h1.mono fun u hu => ?_
        simpa [Flattening.height, Side.sign] using hu
      · refine h2.mono fun u hu => ?_
        simpa [Flattening.height, Side.sign, Side.opp] using hu
    · refine ⟨Side.right, ?_, ?_⟩
      · refine h1.mono fun u hu => ?_
        simpa [Flattening.height, Side.sign] using hu
      · refine h2.mono fun u hu => ?_
        simpa [Flattening.height, Side.sign, Side.opp] using hu
  obtain ⟨e, hsw'⟩ := key
  exact ⟨e, ⟨hB, hA, he.symm⟩, f, hf, hsw'⟩

/-- **Two boundary lines with a narrow angle gap share finitely many stretches and cross finitely often.** -/
theorem linePairFinite : LinePairFinite := by
  intro k x y θ φ b hk hb hgap Ω _ P _ h hh X Y hX hY
  have h1 := linePair_finite_stretches k x y θ φ b hk hb hgap Ω P h hh X Y hX hY
  have h2 := two_boundary_lines_near k hk P b hb x y θ φ hgap h hh X Y hX hY
  obtain ⟨-, η₁, ζ₁, hF₁, hX₁⟩ := hX
  obtain ⟨-, η₂, ζ₂, hF₂, hY₂⟩ := hY
  have hreg : ∀ (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      IsFlowLine k b.value b.changes x θ P h η ζ →
      ∀ᵐ ω ∂P, Regular (η ω) (ζ ω) ∧ InjOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} ∧ η ω 0 = x ∧
        (0 < ζ ω → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im) := by
    intro x θ η ζ hF
    have h0 : ∀ᵐ ω ∂P, η ω 0 = x := by
      obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := hF
      filter_upwards [hg] with ω hω
      exact sub_eq_zero.1 hω.1
    filter_upwards [IGBlueprint.Lib.N5_2.ae_continuousOn hF,
      IGBlueprint.Lib.N5_2.transient_all hk.1 b θ P h x η ζ hF,
      Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 hF, h0,
      ae_im_nonneg hF] with ω a c d e f using ⟨⟨a, c⟩, d, e, f a⟩
  filter_upwards [h1, h2, hX₁, hY₂, hreg x θ η₁ ζ₁ hF₁, hreg y φ η₂ ζ₂ hF₂]
    with ω e1 e2 eX eY ⟨r₁, i₁, z₁, m₁⟩ ⟨r₂, i₂, z₂, m₂⟩
  refine ⟨e1, ?_⟩
  have hu : (∃ c : ℂ, ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (X ω)).pos s = c) ∨
      ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (X ω)).localArc s := by
    rw [eX]; exact const_or_localArc k θ x r₁ i₁ z₁ m₁
  have hv : (∃ c : ℂ, ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k φ (Y ω)).pos s = c) ∨
      ∀ s ∈ Ioo (0 : ℝ) 1, (boundaryPassage k φ (Y ω)).localArc s := by
    rw [eY]; exact const_or_localArc k φ y r₂ i₂ z₂ m₂
  rcases hu with ⟨c, hc⟩ | hu
  · refine (finite_singleton c).subset ?_
    rintro p ⟨s, hs, t, -, hp, -⟩
    rw [mem_singleton_iff, ← hp]
    exact hc s hs
  rcases hv with ⟨c, hc⟩ | hv
  · refine (finite_singleton c).subset ?_
    rintro p ⟨s, -, t, ht, -, hp, -⟩
    rw [mem_singleton_iff, ← hp]
    exact hc t ht
  refine Set.Subsingleton.finite ?_
  rintro p ⟨s, hs, t, ht, hps, hpt, hn⟩ q ⟨s', hs', t', ht', hqs, hqt, hn'⟩
  have m1 := mem_crossPairs (hu s hs) (hv t ht) (hps.trans hpt.symm) hn
  have m2 := mem_crossPairs (hu s' hs') (hv t' ht') (hqs.trans hqt.symm) hn'
  have := Set.encard_le_one_iff.1 e2.2.1 _ _ m1 m2
  rw [← hpt, ← hqt]
  exact congrArg _ (congrArg Prod.fst this)

/-- The one-sided finiteness for several lines, from the covering of a shared stretch alone. -/
theorem one_sided_ends_many_of_cover (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (hgap : ∀ i i', NarrowGap (x i) (x i') (φ i) (φ i')) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)) :
    ∀ᵐ ω ∂P, ∀ s : Fin p → ℝ≥0∞, (∀ i, s i ≤ ζ i ω) → ∀ t : Fin q → ℝ,
      let A := fun j => Passage.ray hWin (z j) (γ j ω) k (θ j)
      let B := fun i => boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
      let U := (⋃ i, closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i})) ∪
        ⋃ j, closure ((A j).pos '' ((A j).I ∩ Iic (t j)))
      ∀ z₀ ∈ H \ U,
        let V := connectedComponentIn (H \ U) z₀
        ∀ a ∈ closure V ∩ (U ∪ range Complex.ofReal),
          CollarOneSided A (fun j => (A j).I ∩ Iio (t j)) B
            (fun i => {r ∈ (B i).I | (B i).pos r ∈ η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}}) U b.changes V
            (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z₀) :=
  OneSidedAssembly.one_sided_ends_many_of hcov linePairFinite
    P k hk b hb h hh hlaw x φ hgap z θ η ζ γ hη hγ

end IGBlueprint.PrintedIV.OneSidedContact
