import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N5_2P

/-!
# Node 5.2, final assembly, part H: measurable first-contact events and disintegration

* `flk s ρ`: the closed ray of the side `s` from the distance `ρ` on, with the pole;
* `Hits y F c d`: the curve `d`, moved by `y`, first meets the trace of `c` off the closed set `F`;
  `measurableSet_hits`;
* `Esc s ρ c`: the curve first meets `flk s ρ` strictly beyond the distance `ρ` and not at the pole;
  `measurableSet_esc`;
* `ae_of_given_on`: a jointly measurable property which holds almost surely under the conditional
  law, for almost every value in a set which need not be measurable, holds almost surely there;
* `ae_kernel_of_ae`: an almost sure measurable property holds almost surely under the conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

/-! ### First contacts off a closed set -/

section First

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The first time in `K` exists and is not in `L`. -/
def FirstOff (K L : Set (X × I)) : Set X :=
  {x | ∃ t : I, (x, t) ∈ K ∧ (x, t) ∉ L ∧ ∀ r : I, r < t → (x, r) ∉ K}

/-- The set is met by the time `a`. -/
def By (K : Set (X × I)) (a : ℝ) : Set X := {x | ∃ t : I, (t : ℝ) ≤ a ∧ (x, t) ∈ K}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem isClosed_by {K : Set (X × I)} (hK : IsClosed K) (a : ℝ) : IsClosed (By K a) := by
  have h : By K a = Prod.fst '' (K ∩ {z : X × I | (z.2 : ℝ) ≤ a}) := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    · rintro ⟨⟨x', t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨t, ht, hx⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hK.inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const))

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem exists_first {K : Set (X × I)} (hK : IsClosed K) {x : X} (h : ∃ t : I, (x, t) ∈ K) :
    ∃ t : I, (x, t) ∈ K ∧ ∀ r : I, r < t → (x, r) ∉ K := by
  have hc : IsClosed {t : I | (x, t) ∈ K} := hK.preimage (Continuous.prodMk_right x)
  obtain ⟨t, ht, hmin⟩ := hc.isCompact.exists_isMinOn h continuous_id.continuousOn
  exact ⟨t, ht, fun r hr hrK => absurd (hmin hrK) (not_le.2 hr)⟩

/-- **The first contact off a closed set is measurable.** -/
theorem measurableSet_firstOff {K L : Set (X × I)} (hK : IsClosed K) (hL : IsClosed L)
    (hLK : L ⊆ K) : MeasurableSet (FirstOff K L) := by
  have e : FirstOff K L =
      By K 1 \ (By L 1 ∩ ⋂ q : ℚ, ((By K q)ᶜ ∪ By L q)) := by
    ext x
    constructor
    · rintro ⟨t, htK, htL, hmin⟩
      refine ⟨⟨t, t.2.2, htK⟩, ?_⟩
      rintro ⟨⟨u, -, huL⟩, hall⟩
      -- the first time in `L`
      obtain ⟨u, huL, humin⟩ := exists_first hL ⟨u, huL⟩
      have htu : t < u := by
        refine lt_of_le_of_ne (not_lt.1 fun h => hmin u h (hLK huL)) fun h => ?_
        exact htL (h ▸ huL)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < u from htu)
      rcases mem_iInter.1 hall q with h | ⟨r, hr, hrL⟩
      · exact h ⟨t, hq1.le, htK⟩
      · have hru : (r : ℝ) < u := lt_of_le_of_lt hr hq2
        exact humin r hru hrL
    · rintro ⟨⟨t, -, htK⟩, hno⟩
      obtain ⟨t, htK, hmin⟩ := exists_first hK ⟨t, htK⟩
      refine ⟨t, htK, fun htL => hno ⟨⟨t, t.2.2, htL⟩, mem_iInter.2 fun q => ?_⟩, hmin⟩
      by_cases h : x ∈ By K q
      · right
        obtain ⟨r, hr, hrK⟩ := h
        refine ⟨t, le_trans ?_ hr, htL⟩
        exact not_lt.1 fun hlt => hmin r hlt hrK
      · exact Or.inl h
  rw [e]
  refine (isClosed_by hK 1).measurableSet.diff ((isClosed_by hL 1).measurableSet.inter
    (MeasurableSet.iInter fun q => ?_))
  exact (isClosed_by hK q).measurableSet.compl.union (isClosed_by hL q).measurableSet

end First

/-! ### The two events of curves -/

/-- The closed ray of the side `s` from the distance `ρ` on, with the pole. -/
def flk (s : Side) (ρ : ℝ) : Set Sph := insert pole (realPt '' {x : ℝ | ρ ≤ s.sign * x})

theorem isClosed_insert_pole {C : Set ℂ} (hC : IsClosed C) : IsClosed (insert pole (pt '' C)) := by
  have h : (insert pole (pt '' C))ᶜ = pt '' Cᶜ := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      constructor
      · intro h; exact absurd (mem_insert _ _) h
      · rintro ⟨z, -, hz⟩; exact absurd hz (OnePoint.coe_ne_infty z)
    | coe z =>
      constructor
      · intro h
        exact ⟨z, fun hz => h (Or.inr ⟨z, hz, rfl⟩), rfl⟩
      · rintro ⟨z', hz', he⟩ (h | ⟨z'', hz'', he'⟩)
        · exact OnePoint.coe_ne_infty z h
        · exact hz' (OnePoint.coe_injective (he.trans he'.symm) ▸ hz'')
  refine ⟨?_⟩
  rw [h]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hC.isOpen_compl

theorem isClosed_flk (s : Side) (ρ : ℝ) : IsClosed (flk s ρ) := by
  have h : flk s ρ = insert pole (pt '' ({z : ℂ | z.im = 0} ∩ {z : ℂ | ρ ≤ s.sign * z.re})) := by
    unfold flk
    congr 1
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : ℂ), ⟨Complex.ofReal_im x, by simpa using hx⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨z.re, hz', ?_⟩
      show pt ((z.re : ℝ) : ℂ) = pt z
      exact congrArg pt (Complex.ext (by simp) (by simpa using hz.symm))
  rw [h]
  exact isClosed_insert_pole ((isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)))

theorem realPt_mem_flk {s : Side} {ρ x : ℝ} : realPt x ∈ flk s ρ ↔ ρ ≤ s.sign * x := by
  constructor
  · rintro (h | ⟨y, hy, he⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have : y = x := by
        have := OnePoint.coe_injective he
        exact_mod_cast this
      exact this ▸ hy
  · exact fun h => Or.inr ⟨x, h, rfl⟩

/-- The curve `d`, moved by `y`, first meets the trace of `c` off `F`. -/
def Hits (y : ℝ) (F : Set Sph) (c d : Curve) : Prop :=
  ∃ t : I, translate y (d.rep t) ∈ range c.rep ∧ translate y (d.rep t) ∉ F ∧
    ∀ r : I, r < t → translate y (d.rep r) ∉ range c.rep

theorem measurableSet_hits (y : ℝ) {F : Set Sph} (hF : IsClosed F) :
    MeasurableSet {z : Curve × Curve | Hits y F z.1 z.2} := by
  have hct := N5_2.continuous_translate (y : ℂ)
  have hev : Continuous fun z : ((RawCurve × RawCurve) × I) × I => z.1.1.1 z.2 :=
    (continuous_fst.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
  have hev' : Continuous fun z : (RawCurve × RawCurve) × I => translate y (z.1.2 z.2) :=
    hct.comp ((continuous_snd.comp continuous_fst).eval continuous_snd)
  set K : Set ((RawCurve × RawCurve) × I) := {z | translate y (z.1.2 z.2) ∈ range z.1.1} with hKdef
  have hK : IsClosed K := by
    have e : K = Prod.fst '' {z : ((RawCurve × RawCurve) × I) × I |
        z.1.1.1 z.2 = translate y (z.1.1.2 z.1.2)} := by
      ext z
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨(z, s), hs, rfl⟩
      · rintro ⟨⟨z', s⟩, hs, rfl⟩
        exact ⟨s, hs⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hev (hev'.comp continuous_fst))
  have hL : IsClosed (K ∩ {z | translate y (z.1.2 z.2) ∈ F}) := hK.inter (hF.preimage hev')
  have hm := measurableSet_firstOff hK hL inter_subset_left
  have hrep : Measurable fun z : Curve × Curve => (z.1.rep, z.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have e : {z : Curve × Curve | Hits y F z.1 z.2} =
      (fun z : Curve × Curve => (z.1.rep, z.2.rep)) ⁻¹'
        FirstOff K (K ∩ {z | translate y (z.1.2 z.2) ∈ F}) := by
    ext z
    constructor
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨t, h1, fun h => h2 h.2, h3⟩
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨t, h1, fun h => h2 ⟨h1, h⟩, h3⟩
  rw [e]
  exact hrep hm

/-- The curve first meets `flk s ρ` strictly beyond the distance `ρ`, and not at the pole. -/
def Esc (s : Side) (ρ : ℝ) (c : Curve) : Prop :=
  ∃ t : I, (∃ x : ℝ, ρ < s.sign * x ∧ c.rep t = realPt x) ∧ ∀ r : I, r < t → c.rep r ∉ flk s ρ

theorem measurableSet_esc (s : Side) (ρ : ℝ) : MeasurableSet {c : Curve | Esc s ρ c} := by
  have hev : Continuous fun z : RawCurve × I => z.1 z.2 := continuous_fst.eval continuous_snd
  have hK : IsClosed {z : RawCurve × I | z.1 z.2 ∈ flk s ρ} := (isClosed_flk s ρ).preimage hev
  have hE : IsClosed (insert pole (pt '' ({((s.sign * ρ : ℝ) : ℂ)} : Set ℂ))) :=
    isClosed_insert_pole isClosed_singleton
  have hL : IsClosed ({z : RawCurve × I | z.1 z.2 ∈ flk s ρ} ∩
      {z | z.1 z.2 ∈ insert pole (pt '' ({((s.sign * ρ : ℝ) : ℂ)} : Set ℂ))}) :=
    hK.inter (hE.preimage hev)
  have hm := measurableSet_firstOff hK hL inter_subset_left
  have hs2 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have e : {c : Curve | Esc s ρ c} = Curve.rep ⁻¹'
      FirstOff {z : RawCurve × I | z.1 z.2 ∈ flk s ρ} ({z : RawCurve × I | z.1 z.2 ∈ flk s ρ} ∩
      {z | z.1 z.2 ∈ insert pole (pt '' ({((s.sign * ρ : ℝ) : ℂ)} : Set ℂ))}) := by
    ext c
    constructor
    · rintro ⟨t, ⟨x, hx, he⟩, h3⟩
      refine ⟨t, ?_, ?_, h3⟩
      · show c.rep t ∈ flk s ρ
        rw [he]
        exact realPt_mem_flk.2 hx.le
      · rintro ⟨-, h⟩
        have h' : c.rep t ∈ insert pole (pt '' ({((s.sign * ρ : ℝ) : ℂ)} : Set ℂ)) := h
        rw [he] at h'
        rcases h' with h' | ⟨z, hz, hz'⟩
        · exact OnePoint.coe_ne_infty _ h'
        · have h1 : z = (x : ℂ) := OnePoint.coe_injective hz'
          have h2 : ((s.sign * ρ : ℝ) : ℂ) = (x : ℂ) := (mem_singleton_iff.1 hz).symm.trans h1
          have h3 : s.sign * ρ = x := by exact_mod_cast h2
          rw [← h3, ← mul_assoc, hs2, one_mul] at hx
          exact lt_irrefl _ hx
    · rintro ⟨t, h1, h2, h3⟩
      refine ⟨t, ?_, h3⟩
      rcases h1 with h1 | ⟨x, hx, he⟩
      · exact absurd ⟨Or.inl h1, Or.inl h1⟩ h2
      · refine ⟨x, lt_of_le_of_ne hx fun hh => h2 ⟨Or.inr ⟨x, hx, he⟩, Or.inr ⟨_, rfl, ?_⟩⟩, he.symm⟩
        show pt ((s.sign * ρ : ℝ) : ℂ) = c.rep t
        rw [← he, hh, ← mul_assoc, hs2, one_mul]
        rfl
  rw [e]
  exact CurveRepMeasurable.measurable_rep hm

/-! ### Disintegration -/

section Given

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Conditional almost sure properties on a set of values**, which need not be measurable. -/
theorem ae_of_given_on [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hG : Given P F G K) {S : Set (X × Y)} (hS : MeasurableSet S)
    {A : X → Prop} (h : ∀ᵐ x ∂P.map F, A x → ∀ᵐ y ∂K x, (x, y) ∈ S) :
    ∀ᵐ ω ∂P, A (F ω) → (F ω, G ω) ∈ S := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  set M : Set X := {x | κ x (Prod.mk x ⁻¹' Sᶜ) = 0} with hM
  have hMm : MeasurableSet M :=
    (Kernel.measurable_kernel_prodMk_left hS.compl) (measurableSet_singleton 0)
  have hS' : MeasurableSet {z : X × Y | z.1 ∈ M → z ∈ S} := by
    have e : {z : X × Y | z.1 ∈ M → z ∈ S} = (Prod.fst ⁻¹' M)ᶜ ∪ S := by
      ext z
      simp only [mem_union, mem_compl_iff, mem_preimage]
      exact imp_iff_not_or
    rw [e]
    exact (measurable_fst hMm).compl.union hS
  have h' : ∀ᵐ p ∂(P.map F) ⊗ₘ κ, p ∈ {z : X × Y | z.1 ∈ M → z ∈ S} := by
    rw [Measure.ae_compProd_iff (p := fun q => q ∈ {z : X × Y | z.1 ∈ M → z ∈ S}) hS']
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ M
    · filter_upwards [ae_iff.2 (show κ x {y | ¬ (x, y) ∈ S} = 0 from hx)] with y hy _ using hy
    · exact Eventually.of_forall fun y hy => absurd hy hx
  rw [← hlaw] at h'
  filter_upwards [ae_of_ae_map hFG h', ae_of_ae_map hG.1 h, ae_of_ae_map hG.1 hκK] with ω h1 h2 h3 h4
  refine h1 ?_
  show κ (F ω) (Prod.mk (F ω) ⁻¹' Sᶜ) = 0
  rw [h3]
  exact ae_iff.1 (h2 h4)

/-- **An almost sure measurable property holds under the conditional laws.** -/
theorem ae_kernel_of_ae [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hG : Given P F G K) {S : Set (X × Y)} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂P, (F ω, G ω) ∈ S) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, (x, y) ∈ S := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  have h1 : ∀ᵐ p ∂P.map (fun ω => (F ω, G ω)), p ∈ S := (ae_map_iff hFG hS).2 h
  rw [hlaw] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, hκK] with x hx hxK
  rw [← hxK]
  exact hx

end Given

end IGBlueprint.Lib.N5_2Fin
