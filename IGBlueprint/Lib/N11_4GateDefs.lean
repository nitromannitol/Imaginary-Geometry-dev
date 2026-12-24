import IGBlueprint.BoxData
import IGBlueprint.S11BoxData
import IGBlueprint.S11CompareData

/-!
# Node 11.4: the new gate clause under other names

`Gate.clear` of the frozen file reads every gate as a conformal rectangle of the fixed shape of
`rect`. Group L's correction lets the rectangle be `(-4a, 4a) × (0, 1)` with `a ∈ [min δ 1, 1]`,
read in the same frame `withRails`. Here that clause and everything which is built on it has the
suffix `W`; no frozen text is touched. The statements of 11.1 and 11.3 with the new clause are the
two `Prop`s at the end: 11.4 takes them as hypotheses until group L's change is on `main`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

/-- From the rectangle of half length `4 * a` to the fixed frame. -/
def stretch (a : ℝ) (z : ℂ) : ℂ := ⟨z.re / a, z.im⟩

/-- `Gate.clear` with a conformal rectangle of free length. -/
def clearW (g : Gate) (d : ChordData) (δ : ℝ) :=
  ContinuousOn g withRails ∧ InjOn g withRails ∧ MapsTo g rect half ∧
  (∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    g z = realPt x ∧ x ∉ d.w.marks) ∧
  ∃ a ∈ Icc (min δ 1) 1,
    DifferentiableOn ℂ (value ∘ g ∘ stretch a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} ∧
    let F := value ∘ d.f ∘ g ∘ stretch a
    δ ≤ ‖deriv F rCenter‖ / ‖F rCenter‖

theorem stretch_one : stretch 1 = id := by
  funext z
  simp [stretch]

/-- Every gate in the frozen sense is one in the new sense. -/
theorem clearW_of_clear {g : Gate} {d : ChordData} {δ : ℝ} (h : Gate.clear g d δ) :
    clearW g d δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h5, 1, ⟨min_le_right _ _, le_rfl⟩, ?_, ?_⟩
  · have e : {z : ℂ | |z.re| < 4 * 1 ∧ z.im ∈ Ioo 0 1} = rect := by
      rw [mul_one]
      rfl
    rw [e, stretch_one]
    exact h4
  · rw [stretch_one]
    exact h6

def Partition.validW {n : ℕ} (P : Partition n) (N : ℕ) (B δ : ℝ) : Prop :=
  P.d.good ∧ P.d.bounded N B ∧
  (∀ i, clearW (P.gate i) P.d δ) ∧
  (∀ i j, i ≠ j → Disjoint (P.gate i '' withRails) (P.gate j '' withRails)) ∧
  StripChart P.core P.common (pt 0) (P.core pole) ∧ IsComp (half \ P.wall) P.common ∧
  (∀ i, ∀ z ∈ rect, P.gate i z ∈ P.common ↔ z.re < 0)

def Comparison.validW {n : ℕ} (C : Comparison n) (N : ℕ) (B δ : ℝ) :=
  C.S.Valid ∧ MeasurableSet C.keep ∧ C.sameCore ∧
  (∀ t, Partition.validW (C.A t) N B δ) ∧
  (∀ i, EqOn (C.before.place i) (C.alt.place i) withRails) ∧
  (∀ i, ∀ z ∈ withRails \ rect,
    C.before.d.sameReading C.alt.d (C.before.gate i z) (C.alt.gate i z))

def arrivalW (F : BoxData) (A : Comparison 2) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :=
  Comparison.validW A N B δ ∧ A.bands H ∧ A.shieldsAll F.arrivalArc ∧
  A.before.d.goal = F.point ∧ A.alt.d.goal = F.point ∧ A.before.d.launch ∈ F.box.v ∧
  (∀ t, ∀ u ∈ closure half, (A.A t).d.f u = F.point → u = pole) ∧
  A.alt.d.w.legal ∧ A.alt.d.w.atMostOne ∧
  ∀ s, A.alt.d.w.cum s 0 = 0 ∧ A.alt.d.w.total s = r s

def departureW (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :=
  Comparison.validW A N B δ ∧ A.bands H ∧ A.shieldsAll F.front ∧
  A.before.d.launch = F.point ∧ F.changes A.alt.d r δ ∧
  (∀ c, F.front c → A.alt.d.launch = c.start →
    F.small.beyond A.alt.d (fun _ => 0) δ c) ∧
  ∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
    E.before.d = A.alt.d.reverse ∧ E.alt.d = F.fixed ∧ E.shieldsAll F.rear

def arrivalsW (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  ∃ (g : Comparison 2 → Curve → ℝ) (ok : Comparison 2 → Set Curve),
    (∀ A, arrivalW F A r N B δ H →
      let μ := F.outer.complete A.alt.d k
      μ univ ≤ 1 ∧ (F.outer.room A.alt.d r δ → p ≤ μ.real univ) ∧
      logDensity (F.outer.complete A.before.d k) μ (g A) ∧
      (∀ᵐ c ∂μ, c ∈ ok A) ∧ ∀ c ∈ ok A, |g A c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, arrivalW F A r N B δ H → arrivalW F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ c ∈ ok A ∩ ok D, |g A c - g D c| < ε

def departuresW (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  IsFiniteMeasure (F.base k) ∧
  ∃ (E : ChordData → Curve → Measure OutsideAux)
    (g : Comparison 1 → BoxRecord → ℝ) (ok : Comparison 1 → Set BoxRecord),
    (∀ A, departureW F A r N B δ H →
      Measurable (E A.alt.d) ∧ Measurable (g A) ∧
      (∀ᵐ c ∂F.base k, E A.alt.d c univ ≤ 1 ∧
        (F.openRoute A r δ c → p ≤ (E A.alt.d c).real univ)) ∧
      (∀ᵐ x ∂F.ambient k A E, x ∈ ok A ∧ F.admitted x) ∧
      (∀ x ∈ ok A, |g A x| ≤ M) ∧
      F.restores k A (weight (F.ambient k A E) (Real.exp ∘ g A))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, departureW F A r N B δ H → departureW F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ x ∈ ok A ∩ ok D, |g A x - g D x| < ε

/-- 11.1 with the new clause (`n11_1_wide` of group L). -/
def N11_1W : Prop :=
  ∀ (k δ B : ℝ), ordinary k → 0 < δ → 0 < B → ∀ (n N : ℕ),
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve)
      (m : Comparison n → Bool → Curve → ℂ → ℝ),
    0 < M ∧
    (∀ C : Comparison n, Comparison.validW C N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      C.bankMeans k (ok C) (m C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, Comparison.validW C N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, Comparison.validW E N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
        (∀ t, Comparison.bankMatch k (C.before.nearby R) (C.A t) (E.A t)
          c e (m C t c) (m E t e)) →
          |g C c - g E e| < ε

/-- 11.3 with the new clause (`n11_3_wide` of group L). -/
def N11_3W : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (F : BoxData), F.valid N H →
    F.fixed.launch ∉ F.box.w →
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      arrivalsW F k r N B δ H p M ∧ departuresW F k r N B δ H p M

end IGBlueprint.Lib.N11_4
