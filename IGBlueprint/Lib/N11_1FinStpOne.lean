import IGBlueprint.Lib.N11_1FinStpHit
import IGBlueprint.Lib.N11_1FinObs

/-! # Node 11.1, `Step`: one restart

`step_one`: if the assertion holds for all twins with fewer separators, the curves of a coupling which land
before the time `N` cover each other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpOne

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinOne
open IGBlueprint.Lib.N11_1FinStpBase IGBlueprint.Lib.N11_1FinStpHit

variable {k : ℝ} {s : Twin}

/-- The two curves cover each other. -/
def Both (s : Twin) (a b : Stage) : Prop := Covers s false a b ∧ Covers s true b a

section One

variable {Ω₀ Ω₁ : Type} [MeasurableSpace Ω₀] [Nonempty Ω₀] [Nonempty Ω₁]
  [MeasurableSpace Ω₁] [StandardBorelSpace Ω₀] [StandardBorelSpace Ω₁] {P₀ : Measure Ω₀}
  {P₁ : Measure Ω₁} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ : Ω₀ → Stage × HField}
  {X₁ : Ω₁ → Stage × HField} {F₀ F₁ : Set ℂ} {N : ℕ} {T₀ : Ω₀ → ℝ≥0} {T₁ : Ω₁ → ℝ≥0}
  {g₀ : Ω₀ → ℝ≥0 × (ℕ → ℝ)} {g₁ : Ω₁ → ℝ≥0 × (ℕ → ℝ)} {A₀ : Set Ω₀} {A₁ : Set Ω₁}

/-- The samples of full measure. -/
structure Good (s : Twin) (k : ℝ) (X₀ : Ω₀ → Stage × HField) (X₁ : Ω₁ → Stage × HField) (A₀ : Set Ω₀)
    (A₁ : Set Ω₁) (y : Ω₀ × Ω₁) : Prop where
  na : Nice k (s.w false) (X₀ y.1).1
  nb : Nice k (s.w true) (X₁ y.2).1
  ha : y.1 ∈ A₀
  hb : y.2 ∈ A₁
  same : s.read k false (X₀ y.1).2 = s.read k true (X₁ y.2).2
  one : Both (first s) (X₀ y.1).1 (X₁ y.2).1

/-- The sample `ω` lands at the time `T`. -/
def AtLand (X : Stage) (T : ℝ≥0) (S : Set ℂ) : Prop := Continuous X.η ∧ (T : ℝ≥0∞) < X.life ∧ X.η T ∈ S

variable (hk : ordinary k) (h : s.Ok k) (hL : Landing)
  (hF₀ : IsClosed F₀) (hF₀' : ∀ z : ℂ, 0 ≤ z.im → (z ∈ F₀ ↔ z ∉ s.E false '' (first s).dom))
  (hF₁ : IsClosed F₁) (hF₁' : ∀ z : ℂ, 0 ≤ z.im → (z ∈ F₁ ↔ z ∉ s.E true '' (first s).dom))
  {O₀ O₁ : Set ℂ} (hO₀ : ∀ z : ℂ, 0 ≤ z.im → (z ∈ O₀ ↔ z ∈ s.E false '' s.dom))
  (hO₁ : ∀ z : ℂ, 0 ≤ z.im → (z ∈ O₁ ↔ z ∈ s.E true '' s.dom))
  (D₀ : Stopped P₀ k (s.w false) X₀ F₀ N T₀ g₀ A₀)
  (D₁ : Stopped P₁ k (s.w true) X₁ F₁ N T₁ g₁ A₁)

include h in
theorem first_time {Ω : Type} [Nonempty Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Stage × HField} {F : Set ℂ} {T : Ω → ℝ≥0}
    {g : Ω → ℝ≥0 × (ℕ → ℝ)} {A : Set Ω} {t : Bool} {w w' : Word} (hF : IsClosed F)
    (hF' : ∀ z : ℂ, 0 ≤ z.im → (z ∈ F ↔ z ∉ s.E t '' (first s).dom)) (D : Stopped P k w X F N T g A)
    {ω : Ω} (ha : Nice k w' (X ω).1) (hA : ω ∈ A) (hl : (T ω : ℝ≥0∞) < (X ω).1.life)
    (hT : (X ω).1.η (T ω) ∈ F) : ∀ u < T ω, (X ω).1.η u ∉ F := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := first_hit hF ha.cont (zero_notMem h hF' ha) hT
  have e := D.first ω hA τ h2 (h1.trans (D.cap ω)) (lt_of_le_of_lt (by exact_mod_cast h1) hl) h3 h4
  rwa [e]

include hk h hL hF₀ hF₀' hF₁ hF₁' hO₀ D₀ D₁ in
/-- On the landing event the two curves meet at the two stopping times. -/
theorem meets_of {y : Ω₀ × Ω₁} (hy : Good s k X₀ X₁ A₀ A₁ y)
    (h0 : AtLand (X₀ y.1).1 (T₀ y.1) (F₀ ∩ O₀)) (h1 : AtLand (X₁ y.2).1 (T₁ y.2) (F₁ ∩ O₁)) :
    ∃ x, Meets s (X₀ y.1).1 (X₁ y.2).1 (T₀ y.1) (T₁ y.2) x := by
  obtain ⟨-, h2, h3, h4⟩ := h0
  obtain ⟨-, h5, h6, h7⟩ := h1
  have f0 := first_time h hF₀ hF₀' D₀ hy.na hy.ha h2 h3
  have f1 := first_time h hF₁ hF₁' D₁ hy.nb hy.hb h5 h6
  have hs1 : (X₀ y.1).1.track (T₀ y.1) ⊆ s.E false '' s.dom := by
    rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
    rcases hu.lt_or_eq with hu | rfl
    · have := f0 u hu
      rw [hF₀' _ (hy.na.im u), not_not] at this
      exact image_mono first_dom this
    · exact (hO₀ _ (hy.na.im _)).1 h4
  have hs2 : ¬ (X₀ y.1).1.track (T₀ y.1) ⊆ s.E false '' (first s).dom := fun hh =>
    (hF₀' _ (hy.na.im _)).1 h3 (hh ⟨T₀ y.1, ⟨zero_le, le_rfl⟩, rfl⟩)
  obtain ⟨τ, σ, x, hM⟩ := hL k s hk h _ _ hy.na hy.nb hy.one.1 hy.one.2 _ h2 hs1 hs2
  have e0 := tau_eq h hF₀' hy.na hM.one h3 f0
  have e1 := tau_eq h hF₁' hy.nb hM.two h6 f1
  subst e0 e1
  exact ⟨x, hM⟩

include h hF₀' hF₁' hO₀ hO₁ D₀ D₁ in
/-- Curves which meet before the time `N` are in the landing event. -/
theorem atLand_of {y : Ω₀ × Ω₁} (hy : Good s k X₀ X₁ A₀ A₁ y) {τ σ : ℝ≥0} {x : ℝ} (hτ : τ ≤ N) (hσ : σ ≤ N)
    (hM : Meets s (X₀ y.1).1 (X₁ y.2).1 τ σ x) :
    AtLand (X₀ y.1).1 (T₀ y.1) (F₀ ∩ O₀) ∧ AtLand (X₁ y.2).1 (T₁ y.2) (F₁ ∩ O₁) := by
  obtain ⟨h1, h2⟩ := lands_first h hF₀' hy.na hM.one
  obtain ⟨h3, h4⟩ := lands_first h hF₁' hy.nb hM.two
  have e0 := D₀.first y.1 hy.ha τ hM.one.pos hτ hM.one.lt h1 h2
  have e1 := D₁.first y.2 hy.hb σ hM.two.pos hσ hM.two.lt h3 h4
  rw [e0, e1]
  exact ⟨⟨hy.na.cont, hM.one.lt, h1, (hO₀ _ (hy.na.im _)).2 (hM.one.hits h).1⟩,
    ⟨hy.nb.cont, hM.two.lt, h3, (hO₁ _ (hy.nb.im _)).2 (hM.two.hits h).1⟩⟩

/-- The records of the stops. -/
theorem rec_iff {Ω : Type} [Nonempty Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Stage × HField} {F : Set ℂ} {T : Ω → ℝ≥0}
    {g : Ω → ℝ≥0 × (ℕ → ℝ)} {A : Set Ω} {w : Word} (D : Stopped P k w X F N T g A) {ω ω' : Ω}
    (ha : Nice k w (X ω).1) (ha' : Nice k w (X ω').1) (hA : ω ∈ A) (hA' : ω' ∈ A)
    (hl : (T ω : ℝ≥0∞) < (X ω).1.life) (hl' : (T ω' : ℝ≥0∞) < (X ω').1.life) :
    g ω = g ω' ↔ T ω = T ω' ∧ SameTo (T ω) (X ω).1 (X ω').1 := by
  rw [D.read ω hA hl, D.read ω' hA' hl', Prod.mk.injEq]
  refine and_congr_right fun e => ?_
  rw [sameTo_iff ha.contW ha'.contW, ← e, funext_iff]

omit [StandardBorelSpace Ω₀] [StandardBorelSpace Ω₁] [Nonempty Ω₀] [Nonempty Ω₁] in
/-- The restarted law is a coupling of the new twin. -/
theorem joined_new {s' : Twin} (h' : s'.Ok k) {ν : Measure (Ω₀ × Ω₁)} [IsProbabilityMeasure ν]
    {κ₀ : Measure Ω₀} {κ₁ : Measure Ω₁} (hκ₀ : ν.map Prod.fst ≪ κ₀) (hκ₁ : ν.map Prod.snd ≪ κ₁)
    {Z₀ : Ω₀ → Stage × HField} {Z₁ : Ω₁ → Stage × HField} (hZ₀ : Measurable Z₀) (hZ₁ : Measurable Z₁)
    (h0 : κ₀.map Z₀ = coupled k (s'.w false)) (h1 : κ₁.map Z₁ = coupled k (s'.w true))
    (hs : ∀ᵐ y ∂ν, s'.read k false (Z₀ y.1).2 = s'.read k true (Z₁ y.2).2) :
    s'.Joined k (ν.map (Prod.map Z₀ Z₁)) := by
  have hm : Measurable (Prod.map Z₀ Z₁) := hZ₀.prodMap hZ₁
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, show Prod.fst ∘ Prod.map Z₀ Z₁ = Z₀ ∘ Prod.fst from rfl,
      ← Measure.map_map hZ₀ measurable_fst, ← h0]
    exact hκ₀.map hZ₀
  · rw [Measure.map_map measurable_snd hm, show Prod.snd ∘ Prod.map Z₀ Z₁ = Z₁ ∘ Prod.snd from rfl,
      ← Measure.map_map hZ₁ measurable_snd, ← h1]
    exact hκ₁.map hZ₁
  · refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      ((measurable_read h' false).comp measurable_fst.snd)
      ((measurable_read h' true).comp measurable_snd.snd))).2 hs

include hk h hL hF₀ hF₀' hF₁ hF₁' hO₀ hO₁ D₀ D₁ in
/-- **One restart.** -/
theorem step_one (hA : Again) (hT : Tied) (hC : CoverMeas) (hFib : Fibres)
    (ih : ∀ s' : Twin, s'.Ok k → s'.M.card < s.M.card → s'.Agree k)
    (hX₀ : Measurable X₀) (hX₁ : Measurable X₁) (hOo₀ : IsOpen O₀) (hOo₁ : IsOpen O₁)
    (J : Measure (Ω₀ × Ω₁)) [IsProbabilityMeasure J] (hJ₀ : J.map Prod.fst ≪ P₀) (hJ₁ : J.map Prod.snd ≪ P₁)
    (hG : ∀ᵐ y ∂J, Good s k X₀ X₁ A₀ A₁ y) :
    ∀ᵐ y ∂J, (∃ (τ σ : ℝ≥0) (x : ℝ), τ ≤ N ∧ σ ≤ N ∧ Meets s (X₀ y.1).1 (X₁ y.2).1 τ σ x) →
      Both s (X₀ y.1).1 (X₁ y.2).1 := by
  -- the landing event
  set B : Set (Ω₀ × Ω₁) := {y | AtLand (X₀ y.1).1 (T₀ y.1) (F₀ ∩ O₀) ∧ AtLand (X₁ y.2).1 (T₁ y.2) (F₁ ∩ O₁)}
    with hB
  have hBm : MeasurableSet B :=
    (measurable_fst (meas_at hX₀.fst D₀.meas (hF₀.measurableSet.inter hOo₀.measurableSet))).inter
      (measurable_snd (meas_at hX₁.fst D₁.meas (hF₁.measurableSet.inter hOo₁.measurableSet)))
  suffices hmain : ∀ᵐ y ∂J, y ∈ B → Both s (X₀ y.1).1 (X₁ y.2).1 by
    filter_upwards [hmain, hG] with y h1 h2 ⟨τ, σ, x, h3, h4, h5⟩
    exact h1 (atLand_of h hF₀' hF₁' hO₀ hO₁ D₀ D₁ h2 h3 h4 h5)
  by_cases hB0 : J B = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with y hy hy'
    exact absurd hy' hy
  -- the covering event
  obtain ⟨C₀, hC₀, hC₀'⟩ := hC k s h false
  obtain ⟨C₁, hC₁, hC₁'⟩ := hC k s h true
  set C : Set (Ω₀ × Ω₁) := {y | ((X₀ y.1).1, (X₁ y.2).1) ∈ C₀ ∧ ((X₁ y.2).1, (X₀ y.1).1) ∈ C₁} with hCdef
  have m0 : Measurable fun y : Ω₀ × Ω₁ => (X₀ y.1).1 := hX₀.fst.comp measurable_fst
  have m1 : Measurable fun y : Ω₀ × Ω₁ => (X₁ y.2).1 := hX₁.fst.comp measurable_snd
  have hCm : MeasurableSet C := ((m0.prodMk m1) hC₀).inter ((m1.prodMk m0) hC₁)
  have hCiff : ∀ y, Good s k X₀ X₁ A₀ A₁ y → (y ∈ C ↔ Both s (X₀ y.1).1 (X₁ y.2).1) := fun y hy =>
    and_congr (hC₀' _ _ hy.na.cont hy.nb.cont hy.na.im) (hC₁' _ _ hy.nb.cont hy.na.cont hy.nb.im)
  -- the law on the landing event
  have : IsProbabilityMeasure (J[|B]) := cond_isProbabilityMeasure hB0
  have hac : J[|B] ≪ J := cond_absolutelyContinuous
  have hGB : ∀ᵐ y ∂J[|B], y ∈ {y | Good s k X₀ X₁ A₀ A₁ y ∧ y ∈ B} :=
    Filter.Eventually.and (hac.ae_le hG) (ae_cond_mem hBm)
  have h0' := (hac.map measurable_fst).trans hJ₀
  have h1' := (hac.map measurable_snd).trans hJ₁
  have hmeets : ∀ y, Good s k X₀ X₁ A₀ A₁ y → y ∈ B →
      ∃ x, Meets s (X₀ y.1).1 (X₁ y.2).1 (T₀ y.1) (T₁ y.2) x := fun y hy hyB =>
    meets_of hk h hL hF₀ hF₀' hF₁ hF₁' hO₀ D₀ D₁ hy hyB.1 hyB.2
  obtain ⟨ν, hν⟩ := hFib P₀ P₁ (J[|B]) g₀ g₁ D₀.hist D₁.hist h0' h1' ⟨_, hGB, by
    rintro y ⟨hy, hyB⟩ y' ⟨hy', hyB'⟩
    rw [rec_iff D₀ hy.na hy'.na hy.ha hy'.ha hyB.1.2.1 hyB'.1.2.1,
      rec_iff D₁ hy.nb hy'.nb hy.hb hy'.hb hyB.2.2.1 hyB'.2.2.1]
    obtain ⟨x, hx⟩ := hmeets y hy hyB
    obtain ⟨x', hx'⟩ := hmeets y' hy' hyB'
    constructor
    · rintro ⟨e, e'⟩
      rw [← e] at hx'
      exact hT k s hk h _ _ _ _ _ _ _ x x' hy.na hy.nb hy'.na hy'.nb hx hx' e'
    · rintro ⟨e, e'⟩
      rw [← e] at hx'
      exact hT k (flip s) hk (flip_ok h) _ _ _ _ _ _ _ x x' hy.nb hy.na hy'.nb hy'.na
        (meets_flip.2 hx) (meets_flip.2 hx') e'⟩
  have hup := hν.up C hCm ?_
  · have := InteractingSLE.Sec7.ae_imp_of_ae_cond hBm hup
    filter_upwards [this, hG] with y h1 h2 h3
    exact (hCiff y h2).1 (h1 h3)
  have l0 := ae_of_ae_map measurable_fst.aemeasurable (h0'.ae_le D₀.law)
  have l1 := ae_of_ae_map measurable_snd.aemeasurable (h1'.ae_le D₁.law)
  filter_upwards [hGB, hν.same, hν.left, hν.right, hν.down _ hGB, l0, l1] with x hx hsame hleft hright hdown l0 l1
  obtain ⟨hx, hxB⟩ := hx
  obtain ⟨ξ, hξ⟩ := hmeets x hx hxB
  obtain ⟨Z₀, hZ₀, hZ₀', hZ₀''⟩ := l0 hxB.1.2.1
  obtain ⟨Z₁, hZ₁, hZ₁', hZ₁''⟩ := l1 hxB.2.2.1
  obtain ⟨s', h', hcard, hglue⟩ := hA k s hk h _ _ _ _ _ hx.na hx.nb hξ
  obtain ⟨w0, w1, -, -⟩ := hglue _ _ hx.na hx.nb hξ (fun _ _ => rfl) fun _ _ => rfl
  have := hν.prob x
  -- the pairs in the fibre
  have hfib : ∀ᵐ y ∂ν x, Good s k X₀ X₁ A₀ A₁ y ∧ y ∈ B ∧ T₀ y.1 = T₀ x.1 ∧ T₁ y.2 = T₁ x.2 ∧
      SameTo (T₀ x.1) (X₀ x.1).1 (X₀ y.1).1 ∧ SameTo (T₁ x.2) (X₁ x.2).1 (X₁ y.2).1 := by
    filter_upwards [hsame, hdown] with y ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨e1, e2⟩ := (rec_iff D₀ hx.na h3.na hx.ha h3.ha hxB.1.2.1 h4.1.2.1).1 h1.symm
    obtain ⟨e3, e4⟩ := (rec_iff D₁ hx.nb h3.nb hx.hb h3.hb hxB.2.2.1 h4.2.2.1).1 h2.symm
    exact ⟨h3, h4, e1.symm, e3.symm, e2, e4⟩
  have hfib' : ∀ᵐ y ∂ν x, Good s k X₀ X₁ A₀ A₁ y ∧
      Meets s (X₀ y.1).1 (X₁ y.2).1 (T₀ x.1) (T₁ x.2) ξ ∧
      SameTo (T₀ x.1) (X₀ x.1).1 (X₀ y.1).1 ∧ SameTo (T₁ x.2) (X₁ x.2).1 (X₁ y.2).1 ∧
      RestartOf (X₀ y.1).1 (T₀ x.1) (Z₀ y.1).1 ∧ (Z₀ y.1).2 = (X₀ y.1).1.active k (X₀ y.1).2 (T₀ x.1) ∧
      RestartOf (X₁ y.2).1 (T₁ x.2) (Z₁ y.2).1 ∧ (Z₁ y.2).2 = (X₁ y.2).1.active k (X₁ y.2).2 (T₁ x.2) := by
    filter_upwards [hfib] with y ⟨h1, h2, e1, e2, h3, h4⟩
    obtain ⟨ζ, hζ⟩ := hmeets y h1 h2
    obtain ⟨r1, r2⟩ := hZ₀'' y.1 h1.ha h2.1.2.1
    obtain ⟨r3, r4⟩ := hZ₁'' y.2 h1.hb h2.2.2.1
    rw [e1] at hζ r1 r2
    rw [e2] at hζ r3 r4
    have e := eta_eq hx.na.gen h1.na.gen h3 hξ.one.lt.le hζ.one.lt.le le_rfl
    rw [hξ.one.hit, hζ.one.hit] at e
    have e' : ξ = ζ := (h.mono false).injOn hξ.one.mem hζ.one.mem (by exact_mod_cast e)
    exact ⟨h1, e' ▸ hζ, h3, h4, r1, r2, r3, r4⟩
  have hJ := joined_new h' hleft hright hZ₀ hZ₁ (hZ₀'.trans (by rw [w0])) (hZ₁'.trans (by rw [w1])) (by
    filter_upwards [hfib'] with y ⟨h1, h2, h3, h4, _, r2, _, r4⟩
    rw [r2, r4]
    exact (hglue _ _ h1.na h1.nb h2 h3 h4).2.2.1 _ _ h1.same)
  have hag := ae_of_ae_map (hZ₀.prodMap hZ₁).aemeasurable (ih s' h' hcard _ hJ)
  filter_upwards [hfib', hag] with y ⟨h1, h2, h3, h4, r1, _, r3, _⟩ ⟨f1, f2⟩
  exact (hCiff y h1).2 ((hglue _ _ h1.na h1.nb h2 h3 h4).2.2.2 _ _ r1 r3 f1 f2)

include hk h hL hF₀ hF₀' hF₁ hF₁' hO₀ hO₁ D₀ D₁ in
theorem step_one' (hA : Again) (hT : Tied) (hC : CoverMeas) (hFib : Fibres)
    (ih : ∀ s' : Twin, s'.Ok k → s'.M.card < s.M.card → s'.Agree k)
    (hX₀ : Measurable X₀) (hX₁ : Measurable X₁) (hOo₀ : IsOpen O₀) (hOo₁ : IsOpen O₁)
    (J : Measure (Ω₀ × Ω₁)) [IsProbabilityMeasure J] (hJ₀ : J.map Prod.fst ≪ P₀) (hJ₁ : J.map Prod.snd ≪ P₁)
    (hG : ∀ᵐ y ∂J, Nice k (s.w false) (X₀ y.1).1 ∧ Nice k (s.w true) (X₁ y.2).1 ∧
      s.read k false (X₀ y.1).2 = s.read k true (X₁ y.2).2 ∧ Both (first s) (X₀ y.1).1 (X₁ y.2).1) :
    ∀ᵐ y ∂J, (∃ (τ σ : ℝ≥0) (x : ℝ), τ ≤ N ∧ σ ≤ N ∧ Meets s (X₀ y.1).1 (X₁ y.2).1 τ σ x) →
      Both s (X₀ y.1).1 (X₁ y.2).1 := by
  refine step_one hk h hL hF₀ hF₀' hF₁ hF₁' hO₀ hO₁ D₀ D₁ hA hT hC hFib ih hX₀ hX₁ hOo₀ hOo₁ J hJ₀ hJ₁ ?_
  filter_upwards [hG, ae_of_ae_map measurable_fst.aemeasurable (hJ₀.ae_le D₀.full),
    ae_of_ae_map measurable_snd.aemeasurable (hJ₁.ae_le D₁.full)] with y h2 h3 h4
  exact ⟨h2.1, h2.2.1, h3, h4, h2.2.2.1, h2.2.2.2⟩

end One

end IGBlueprint.Lib.N11_1FinStpOne
