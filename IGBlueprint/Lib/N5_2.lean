import IGBlueprint.Boundary
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N1_2Axis
import InteractingSLE.Frozen.Spec.IsFlowLine_merges_of_contact

/-!
# Node 5.2: first meeting at equal angle (the IG I step)

The printed proof (IG.tex 1987-2055) excludes real first meetings and then applies IG I,
Theorem 1.5(ii), "merger throughout the available common continuation" (IG.tex 2029-2031). This
file checks the IG I step for two boundary lines of one field at one angle, from Leo's
`InteractingSLE.IsFlowLine.merges_of_contact` (all contacts, real ones included):

* `agree_symm`, `ae_agree`: at every contact of the closed available paths the two flow lines agree
  as curves afterwards, for either order of the roots;
* `ctFun`, `continuousOn_ctFun`, `trace_ofFun`, `finiteTrace_completed`: the finite trace of the
  completed curve `completedTrace η ζ` is `η '' [0, ζ]` when `η` is continuous on `[0, ζ]` and, if
  `ζ = ∞`, tends to the pole;
* `contact_of_meet`: two such completed curves that meet at a finite point have a contact;
* `ae_noMeeting_or_merge`: almost surely `A` and `B` miss at finite points, or they have a contact
  after which they agree as curves. It assumes the transience of the flow lines (`Transient`),
  which is not in Leo's library.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-! ### Merging at contacts -/

theorem agree_symm {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t : ℝ≥0}
    (h : InteractingSLE.AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t) :
    InteractingSLE.AgreeAsCurvesAfter η₂ ζ₂ t η₁ ζ₁ s := by
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  refine ⟨c, a, h3, h4, h1, h2, h5.symm, e.symm, fun s' => ?_⟩
  have := he (e.symm s')
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

variable {Ω : Type} [MeasurableSpace Ω]

/-- **IG I, Theorem 1.5(ii)** for two roots in either order: at every contact of the closed
available paths the flow lines agree as curves afterwards. -/
theorem ae_agree {P : Measure Ω} [IsProbabilityMeasure P] {k u v θ : ℝ} (hk : flowing k)
    {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (h₁ : InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → (t : ℝ≥0∞) ≤ ζ₂ ω → η₁ ω s = η₂ ω t →
      InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t := by
  rcases le_total v u with hvu | huv
  · exact InteractingSLE.IsFlowLine.merges_of_contact hk.1 hk.2 b.value b.changes hb hvu hh h₁ h₂
  · filter_upwards [InteractingSLE.IsFlowLine.merges_of_contact hk.1 hk.2 b.value b.changes hb
      huv hh h₂ h₁] with ω hω s t hs ht hst
    exact agree_symm (hω t s ht hs hst.symm)

/-- A flow line is continuous on its closed available interval. -/
theorem ae_continuousOn {k : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {x θ : ℝ} {P : Measure Ω}
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hη : InteractingSLE.IsFlowLine k b J x θ P h η ζ) :
    ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
  obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := hη
  filter_upwards [hg] with ω hω
  exact (hω.2.1.add (continuousOn_const (c := ((x : ℝ) : ℂ)))).congr fun t _ => by
    simp only [Pi.add_apply, sub_add_cancel]

/-! ### The completed curve -/

/-- The parametrization inside `completedTrace`. -/
def ctFun (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : ℝ → Sph := fun t => if t < 1 then
    pt (η (min ζ (↑(t/(1-t)).toNNReal : ℝ≥0∞)).toNNReal)
    else if ζ = ⊤ then pole else pt (η ζ.toNNReal)

theorem completedTrace_eq (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) :
    completedTrace η ζ = Curve.ofFun (ctFun η ζ) := rfl

/-- Continuity on the closed available interval, and transience when the lifetime is infinite. -/
def Regular (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Prop :=
  ContinuousOn η {t | (t : ℝ≥0∞) ≤ ζ} ∧ (ζ = ⊤ → Tendsto (pt ∘ η) atTop (𝓝 pole))

/-- The compactified clock with an arbitrary end value. -/
theorem continuousOn_clockTo {f : ℝ → Sph} {g : ℝ≥0 → Sph} {L : Sph} (hg : Continuous g)
    (hlim : Tendsto g atTop (𝓝 L))
    (h1 : ∀ u : ℝ, 0 ≤ u → u < 1 → f u = g (u / (1 - u)).toNNReal) (h2 : f 1 = L) :
    ContinuousOn f unitInterval := by
  have hφ : ∀ u : ℝ, u < 1 → ContinuousAt (fun v : ℝ => g (v / (1 - v)).toNNReal) u := by
    intro u hu
    exact hg.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hu.ne')))
  intro u hu
  rcases hu.2.lt_or_eq with hlt | rfl
  · refine ((hφ u hlt).continuousWithinAt).congr_of_eventuallyEq ?_ (h1 u hu.1 hlt)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with v hv hv'
    exact h1 v hv.1 hv'
  · have hsub : unitInterval ⊆ (unitInterval ∩ Iio 1) ∪ {1} := by
      intro v hv
      rcases hv.2.lt_or_eq with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr h
    refine ContinuousWithinAt.mono ?_ hsub
    refine continuousWithinAt_union.2 ⟨?_, continuousWithinAt_singleton⟩
    rw [ContinuousWithinAt, h2]
    have hT : Tendsto (fun v : ℝ => g (v / (1 - v)).toNNReal) (𝓝[unitInterval ∩ Iio 1] 1)
        (𝓝 L) :=
      (hlim.comp N1_2.tendsto_clock).mono_left (nhdsWithin_mono _ inter_subset_right)
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (h1 v hv.1.1 hv.2).symm

theorem continuousOn_ctFun {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) :
    ContinuousOn (ctFun η ζ) unitInterval := by
  rcases eq_or_ne ζ ⊤ with rfl | hζ
  · have hc : Continuous η := by
      refine continuousOn_univ.1 ?_
      convert hr.1 using 1
      ext t
      simp
    refine continuousOn_clockTo (g := pt ∘ η) (OnePoint.continuous_coe.comp hc) (hr.2 rfl)
      (fun u _ hu => ?_) (by simp [ctFun])
    simp only [ctFun, Function.comp_apply]
    rw [if_pos hu, min_eq_right le_top, ENNReal.toNNReal_coe]
  · lift ζ to ℝ≥0 using hζ with z
    have hz : ∀ y : ℝ≥0, min z y ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (z : ℝ≥0∞)} := fun y =>
      ENNReal.coe_le_coe.2 (min_le_left _ _)
    have hc : Continuous fun y : ℝ≥0 => η (min z y) :=
      hr.1.comp_continuous (continuous_const.min continuous_id) hz
    refine continuousOn_clockTo (g := fun y => pt (η (min z y))) (L := pt (η z))
      (OnePoint.continuous_coe.comp hc) ?_ (fun u _ hu => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop z] with y hy
      rw [min_eq_left hy]
    · simp only [ctFun]
      rw [if_pos hu, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
    · simp [ctFun]

theorem trace_ofFun {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    (Curve.ofFun f).trace = f '' unitInterval := by
  unfold Curve.ofFun
  rw [N15_3G1Cut.trace_ofRaw]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, (N1_2.ofFun_spec hf u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, N1_2.ofFun_spec hf ⟨u, hu⟩⟩

/-- The finite trace of the completed curve is the available trace. -/
theorem finiteTrace_completed {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) :
    (completedTrace η ζ).finiteTrace = η '' {t | (t : ℝ≥0∞) ≤ ζ} := by
  have ht : (completedTrace η ζ).trace = ctFun η ζ '' unitInterval :=
    trace_ofFun (continuousOn_ctFun hr)
  ext z
  simp only [Curve.finiteTrace, Set.mem_preimage, ht, Set.mem_image]
  constructor
  · rintro ⟨u, -, hz⟩
    by_cases h1 : u < 1
    · simp only [ctFun] at hz
      rw [if_pos h1] at hz
      refine ⟨(min ζ (↑(u/(1-u)).toNNReal : ℝ≥0∞)).toNNReal, ?_, OnePoint.coe_injective hz⟩
      rcases eq_or_ne ζ ⊤ with hζ | hζ
      · rw [hζ]
        show (_ : ℝ≥0∞) ≤ ⊤
        exact le_top
      · have hm : min ζ (↑(u/(1-u)).toNNReal : ℝ≥0∞) ≠ ⊤ :=
          ne_top_of_le_ne_top hζ (min_le_left _ _)
        show ((min ζ (↑(u/(1-u)).toNNReal : ℝ≥0∞)).toNNReal : ℝ≥0∞) ≤ ζ
        rw [ENNReal.coe_toNNReal hm]
        exact min_le_left _ _
    · simp only [ctFun] at hz
      rw [if_neg h1] at hz
      split_ifs at hz with hζ
      · exact absurd hz (OnePoint.infty_ne_coe _)
      · exact ⟨_, ENNReal.coe_toNNReal_le_self, OnePoint.coe_injective hz⟩
  · rintro ⟨s, hs, rfl⟩
    have hpos : (0 : ℝ) < 1 + s := by positivity
    have h1 : (s : ℝ) / (1 + s) < 1 := by rw [div_lt_one hpos]; linarith
    have h3 : 1 - (s : ℝ) / (1 + s) = 1 / (1 + s) := by
      rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have h2 : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
      rw [h3, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hpos.ne']
    refine ⟨(s : ℝ) / (1 + s), ⟨by positivity, h1.le⟩, ?_⟩
    simp only [ctFun]
    rw [if_pos h1, h2, Real.toNNReal_coe, min_eq_right hs, ENNReal.toNNReal_coe]

/-- Two completed curves that meet at a finite point have a contact of their available paths. -/
theorem contact_of_meet {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} (h1 : Regular η₁ ζ₁)
    (h2 : Regular η₂ ζ₂) (h : ¬ NoMeeting (completedTrace η₁ ζ₁) (completedTrace η₂ ζ₂)) :
    ∃ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ∧ (t : ℝ≥0∞) ≤ ζ₂ ∧ η₁ s = η₂ t := by
  unfold NoMeeting at h
  rw [finiteTrace_completed h1, finiteTrace_completed h2, Set.not_disjoint_iff] at h
  obtain ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩ := h
  exact ⟨s, t, hs, ht, he.symm⟩

/-! ### Two boundary lines -/

/-- Transience of the flow lines of `b` at angle `θ` (not in Leo's library). -/
def Transient (k : ℝ) (b : Steps) (θ : ℝ) (P : Measure Ω) (h : Ω → HField) : Prop :=
  ∀ (x : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
    InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ →
      ∀ᵐ ω ∂P, ζ ω = ⊤ → Tendsto (pt ∘ η ω) atTop (𝓝 pole)

/-- **Two boundary lines at one angle miss or merge.** Almost surely they miss at finite points,
or their available paths have a contact after which they agree as curves (IG I, Theorem 1.5(ii)).
Either order of the roots. -/
theorem ae_noMeeting_or_merge {P : Measure Ω} [IsProbabilityMeasure P] {k u v θ : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hT : Transient k b θ P h)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ∃ (η₁ η₂ : Ω → ℝ≥0 → ℂ) (ζ₁ ζ₂ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁ ∧
      InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂ ∧
      ∀ᵐ ω ∂P, A ω = completedTrace (η₁ ω) (ζ₁ ω) ∧ B ω = completedTrace (η₂ ω) (ζ₂ ω) ∧
        (NoMeeting (A ω) (B ω) ∨ ∃ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω ∧ (t : ℝ≥0∞) ≤ ζ₂ ω ∧
          η₁ ω s = η₂ ω t ∧
          InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t) := by
  obtain ⟨-, η₁, ζ₁, h₁, hA'⟩ := hA
  obtain ⟨-, η₂, ζ₂, h₂, hB'⟩ := hB
  refine ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, ?_⟩
  filter_upwards [hA', hB', ae_continuousOn h₁, ae_continuousOn h₂, hT u η₁ ζ₁ h₁,
    hT v η₂ ζ₂ h₂, ae_agree hk hb hh h₁ h₂] with ω e1 e2 c1 c2 t1 t2 hag
  refine ⟨e1, e2, ?_⟩
  by_cases hm : NoMeeting (A ω) (B ω)
  · exact Or.inl hm
  · rw [e1, e2] at hm
    obtain ⟨s, t, hs, ht, hst⟩ := contact_of_meet ⟨c1, t1⟩ ⟨c2, t2⟩ hm
    exact Or.inr ⟨s, t, hs, ht, hst, hag s t hs ht hst⟩


end IGBlueprint.Lib.N5_2
