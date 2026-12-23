import IGBlueprint.Lib.N72_7FinFotDefs
import IGBlueprint.Lib.N42_1FinTerm

/-!
# Node 72.7, the foot, `TurnStep`: the parts

One program is followed stage by stage in the two coordinates. `c` is the state in the field `h` (target infinity), `c'` the state in the field `targetField k m h`
(target `m`). In the chart of `c` the point `m` is at `e > 0`, and the chart of `c'` is the chart of `c` after `mv e κ` (`κ` a dilation). This is `Lnk`; it holds as long as
the path does not visit the line from `m` to infinity (`Safe`). The new plan reads from its own log the old log, and from the new strand the old strand (`Mat`: the same
path in the two clocks).

* `InitStep`: the data `b'`, the law, the first state.                 * `StrandStep` (the only random part): the two strands are matched.
* `TestStep`, `ReadStep` (one strand, measurable): the tests and the records in the new clock.
* `FlowStep`, `WalkStep` (not random): `Lnk` after an active stage and after a stage on the line.
* `FindStep` (not random, old program): the stage which reaches `q`.   * `EndStep` (not random, new program): the visit to `q` and the run along the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (St Path StrandOK cutStage ftime wside wtime wend)

/-! ### The two coordinates -/

/-- From the new chart to the old chart: the dilation by `κ`, then the target `e`. -/
def mv (e κ : ℝ) : SphereMap := targetMap e ∘ dilation κ

/-- The same on the line. -/
def mr (e κ x : ℝ) : ℝ := e * (κ * x) / (e + κ * x)

/-- The field seen through `mv e κ`. -/
def tf (e κ k : ℝ) (h : HField) : HField :=
  coordField hWin (fun z => localCoord (targetMap e) (κ * z)) (fun z => targetArgument e (κ * z)) (chi k) h

/-- **The two states are the same path**, seen from infinity and from `m`. -/
structure Lnk (k θ m : ℝ) (c c' : SwitchState) (e κ : ℝ) : Prop where
  pe : 0 < e
  pk : 0 < κ
  live : c.done = false
  live' : c'.done = false
  last : c'.last = c.last
  chart : ∀ z ∈ closure half, targetMap m (c'.chart z) = c.chart (mv e κ z)
  past : c'.past.map (targetMap m) = c.past
  sites : ∀ s : Side, ∀ x ∈ s.ray, 0 < e + κ * x → (x ∈ c'.w.sites s ↔ mr e κ x ∈ c.w.sites s)
  none : ∀ y ∈ c.w.sites .right, y < e
  none' : ∀ x ∈ c'.w.sites .left, 0 ≤ e + κ * x
  zero : ∀ s, c'.w.cum s 0 = c.w.cum s 0
  word : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, c'.w.heights k x = c.w.heights k (mr e κ x) + if e + κ * x < 0 then 2 * π * chi k else 0
  far : ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e < y → c.w.heights k y = lam k * (k - 3) - (θ - c.last) * chi k
  field : c'.h = tf e κ k c.h

/-- The path has not visited the line from `m` to infinity. -/
def Safe (m : ℝ) (c : Outward) : Prop := c.state.done = false ∧ ∀ y : ℝ, m ≤ y → realPt y ∉ c.state.past.trace

/-- **The same strand in the two clocks**, up to the times `T` (old) and `T'` (new). -/
def Mat (e κ : ℝ) (a a' : Stage) (T T' : ℝ≥0) : Prop :=
  ∃ σ : ℝ≥0 → ℝ≥0, ContinuousOn σ (Icc 0 T') ∧ StrictMonoOn σ (Icc 0 T') ∧ σ 0 = 0 ∧ σ T' = T ∧
    ∀ t ∈ Icc 0 T', pt (a.η (σ t)) = mv e κ (pt (a'.η t))

/-- Up to each time at which the old strand has not visited the line beyond `e`, the strands are matched, and they end together. -/
def Cmp (e κ : ℝ) (a a' : Stage) : Prop := ∀ T : ℝ≥0, (T : ℝ≥0∞) ≤ a.life → (∀ t ≤ T, ∀ y : ℝ, e ≤ y → a.η t ≠ (y : ℂ)) →
  ∃ T' : ℝ≥0, (T' : ℝ≥0∞) ≤ a'.life ∧ Mat e κ a a' T T' ∧ ((T' : ℝ≥0∞) = a'.life ↔ (T : ℝ≥0∞) = a.life)

/-- At the first visit of the old strand to the line beyond `e` the new strand ends. -/
def Lst (e κ : ℝ) (a a' : Stage) : Prop := ∀ (T : ℝ≥0) (y : ℝ), (T : ℝ≥0∞) ≤ a.life → e < y → a.η T = (y : ℂ) →
  (∀ t < T, ∀ x : ℝ, e ≤ x → a.η t ≠ (x : ℂ)) → ∃ T' : ℝ≥0, (T' : ℝ≥0∞) = a'.life ∧ Mat e κ a a' T T'

/-! ### The plans and the logs -/

/-- `v` has the angles and the sides of `u`. -/
structure Cv (u v : BoundaryPlan) : Prop where
  len : v.length = u.length
  ang : ∀ (j : ℕ) (i i' : BoundaryTurn), u[j]? = some i → v[j]? = some i' → i'.θ = i.θ ∧ i'.atTie = i.atTie
  val : ∀ i ∈ v, BoundaryTurn.valid i

/-- The two states, with the readings: `L` gives the old log from the new one, `p` the numbers `e`, `κ`, and `W` the word and the last angle, from the old log. -/
structure Sim (k θ m : ℝ) (L : WordLog → WordLog) (p : WordLog → ℝ × ℝ) (W : WordLog → Word × ℝ) (c c' : Outward) : Prop where
  lnk : Lnk k θ m c.state c'.state (p c.log).1 (p c.log).2
  idx : c'.index = c.index
  log : L c'.log = c.log
  wrd : W c.log = (c.state.w, c.state.last)

/-- The data beyond `m`. -/
def Far (k θ m : ℝ) (b : Steps) : Prop := ∀ y : ℝ, m ≤ y → y ∉ b.changes ∧ b.reading k θ .right y = k - 4

/-- The angle `φ` is permitted. -/
def Per (k φ : ℝ) (b : Steps) : Prop := ∀ s : Side, ∀ x ∈ s.ray, x ∉ b.changes → avoid k - 2 < b.reading k φ s x

/-- A length on the side `s` in the new coordinate, and back. -/
def cv (e κ : ℝ) (s : Side) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  if τ = ⊤ ∨ e ≤ s.sign * τ.toReal then ⊤ else ENNReal.ofReal (τ.toReal * e / (κ * (e - s.sign * τ.toReal)))

def vc (e κ : ℝ) (s : Side) (τ : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (e * κ * τ.toReal / (e + s.sign * κ * τ.toReal))

/-! ### The parts -/

/-- **The data seen from `m`, and the first state.** -/
def InitStep : Prop := ∀ (k θ m : ℝ) (b : Steps), flowing k → b.valid → 0 < m → Far k θ m b →
  ∃ b' : Steps, b'.valid ∧ b.law.map (targetField k m) = b'.law ∧ (∀ φ < θ + π, Per k φ b → Per k φ b') ∧
    ∀ (h : HField) (U V : BoundaryPlan), Lnk k θ m (Outward.atStage k b U h 0).state (Outward.atStage k b' V (targetField k m h) 0).state m 1

/-- **The strands of linked states are matched**, almost surely. -/
def StrandStep : Prop := ∀ (k θ m : ℝ) (s : Side) (b b' : Steps) (u v : BoundaryPlan), flowing k → b.valid → b'.valid → 0 < m → Far k θ m b →
  b.law.map (targetField k m) = b'.law → (up u θ s).valid → b.permits k (up u θ s) → (up v θ s).valid → b'.permits k (up v θ s) → Cv u v →
  ∀ (n : ℕ) (L : WordLog → WordLog) (p : WordLog → ℝ × ℝ) (W : WordLog → Word × ℝ), Measurable L → Measurable p → Measurable W →
    (∀ᵐ h ∂b.law, Safe m (Outward.atStage k b (up u θ s) h n) →
      Sim k θ m L p W (Outward.atStage k b (up u θ s) h n) (Outward.atStage k b' (up v θ s) (targetField k m h) n)) →
    ∀ᵐ h ∂b.law, let c := Outward.atStage k b (up u θ s) h n
      let c' := Outward.atStage k b' (up v θ s) (targetField k m h) n
      Safe m c → ∀ i, (up u θ s)[c.index]? = some i → c.state.runs k i.θ →
        Cmp (p c.log).1 (p c.log).2 (c.state.strand k i.θ) (c'.state.strand k i.θ) ∧
          (i.θ = θ → Lst (p c.log).1 (p c.log).2 (c.state.strand k i.θ) (c'.state.strand k i.θ))

/-- **A test in the new clock.** -/
def TestStep : Prop := ∀ (k : ℝ) (i : BoundaryTurn), flowing k → i.valid → ∀ (L : WordLog → WordLog) (p : WordLog → ℝ × ℝ) (w : WordLog → Word),
  Measurable L → Measurable p → Measurable w → ∃ τ : WordLog → Stage → ℝ≥0∞, Measurable (Function.uncurry τ) ∧
    (∀ r a b (t : ℝ≥0), Stage.readAt a t = b.readAt t → (τ r a ≤ (t : ℝ≥0∞) ↔ τ r b ≤ (t : ℝ≥0∞))) ∧
    ∀ (r : WordLog) (a a' : Stage) (v' : Word) (T T' : ℝ≥0), 0 < (p r).1 → 0 < (p r).2 → StrandOK k (w r) a → StrandOK k v' a' →
      (T : ℝ≥0∞) ≤ a.life → (T' : ℝ≥0∞) ≤ a'.life → ((T' : ℝ≥0∞) = a'.life ↔ (T : ℝ≥0∞) = a.life) → Mat (p r).1 (p r).2 a a' T T' →
        (τ r a' ≤ (T' : ℝ≥0∞) ↔ i.test (L r) a ≤ (T : ℝ≥0∞))

/-- **The record of the old strand from the record of the new one.** -/
def ReadStep : Prop := ∀ k : ℝ, flowing k → ∃ R : ((ℝ × ℝ) × Word) × Stage → Stage, Measurable R ∧
  ∀ (e κ : ℝ) (w v' : Word) (a a' : Stage) (T T' : ℝ≥0), 0 < e → 0 < κ → StrandOK k w a → StrandOK k v' a' →
    (T : ℝ≥0∞) ≤ a.life → (T' : ℝ≥0∞) ≤ a'.life → Mat e κ a a' T T' → R (((e, κ), w), cutStage a' T') = cutStage a T

/-- **An active stage keeps the link.** -/
def FlowStep : Prop := ∀ k : ℝ, flowing k → ∃ F : (ℝ × ℝ) × Stage → ℝ × ℝ, Measurable F ∧
  ∀ (θ m : ℝ) (b b' : Steps) (U V : BoundaryPlan) (c c' : Outward) (e κ : ℝ) (i i' : BoundaryTurn) (T T' : ℝ≥0), 0 < m → St k b U c → St k b' V c' →
    Lnk k θ m c.state c'.state e κ → i ∈ U → i' ∈ V → i'.θ = i.θ → c.state.runs k i.θ → c'.state.runs k i.θ →
    StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ) → StrandOK k (c'.state.turn k i.θ) (c'.state.strand k i.θ) →
    ftime c k i = T → ftime c' k i' = T' → Mat e κ (c.state.strand k i.θ) (c'.state.strand k i.θ) T T' →
    (∀ t ≤ T, ∀ y : ℝ, e ≤ y → (c.state.strand k i.θ).η t ≠ (y : ℂ)) →
      let q := F ((e, κ), cutStage (c.state.strand k i.θ) T)
      Lnk k θ m (c.flow k i).state (c'.flow k i').state q.1 q.2

/-- **A stage on the line keeps the link.** -/
def WalkStep : Prop := ∀ (k θ m : ℝ) (b b' : Steps) (U V : BoundaryPlan) (c c' : Outward) (e κ : ℝ) (i i' : BoundaryTurn), flowing k → 0 < m →
  St k b U c → St k b' V c' → Lnk k θ m c.state c'.state e κ → i ∈ U → i' ∈ V → i'.θ = i.θ → i'.atTie = i.atTie → ¬ (c.state.turn k i.θ).ready →
  (∀ s, i'.walk c'.log s = cv e κ s (i.walk c.log s)) → wtime c k i < ⊤ → wend c k i < e →
    wside c' k i' = wside c k i ∧ wtime c' k i' = cv e κ (wside c k i) (wtime c k i) ∧
    (Outward.lengthToVertex (c'.state.turn k i'.θ) (wside c' k i') ≤ i'.walk c'.log (wside c' k i') ↔
      Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) ≤ i.walk c.log (wside c k i)) ∧
    (i'.walk c'.log (wside c' k i') ≤ Outward.lengthToVertex (c'.state.turn k i'.θ) (wside c' k i') ↔
      i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i)) ∧
    Lnk k θ m (c.goAlong k i).state (c'.goAlong k i').state (e - wend c k i) (κ * (e - wend c k i) ^ 2 / e ^ 2)

/-- **The stage of the old program which reaches `q`.** -/
def FindStep : Prop := ∀ (k θ m c q : ℝ) (s : Side) (b : Steps) (u : BoundaryPlan) (h : HField), flowing k → b.valid → (up u θ s).valid → 0 < m →
  Far k θ m b → Path k b (up u θ s) h → Arrives k b u θ s h m c q → ∃ N M : ℕ, N ≤ M ∧
    (∀ n < N, ¬ (Outward.atStage k b (up u θ s) h n).ended u) ∧ (Outward.atStage k b (up u θ s) h N).ended u ∧
    let C := Outward.atStage k b (up u θ s) h M
    Safe m C ∧ C.index = u.length ∧ C.state.runs k θ ∧ ∃ (T : ℝ≥0) (y : ℝ), (T : ℝ≥0∞) ≤ (C.state.strand k θ).life ∧ (C.state.strand k θ).η T = (y : ℂ) ∧
      C.state.chart (realPt y) = realPt q ∧
      (∀ e : ℝ, 0 < e → C.state.chart (realPt e) = realPt m → e < y ∧ ∀ t < T, ∀ x : ℝ, e ≤ x → (C.state.strand k θ).η t ≠ (x : ℂ)) ∧
      (cu k b (up u θ s) h).part 0 c = C.state.past.join (((C.state.strand k θ).segment T).map C.state.chart)

/-- **The visit to `q` and the run along the line**, in the new program. -/
def EndStep : Prop := ∀ (k θ m e κ q y : ℝ) (s : Side) (b' : Steps) (v : BoundaryPlan) (g : HField) (c : SwitchState) (N M : ℕ) (T T' : ℝ≥0), flowing k →
  b'.valid → (up v θ s).valid → Path k b' (up v θ s) g → 0 < m → m < q → N ≤ M → (Outward.atStage k b' (up v θ s) g N).state.past = cu k b' v g →
  let C := Outward.atStage k b' (up v θ s) g M
  C.index = v.length → Lnk k θ m c C.state e κ → c.runs k θ → C.state.runs k θ → StrandOK k (c.turn k θ) (c.strand k θ) →
  (T : ℝ≥0∞) ≤ (c.strand k θ).life → (c.strand k θ).η T = (y : ℂ) → e < y → c.chart (realPt y) = realPt q →
  (∀ t < T, ∀ x : ℝ, e ≤ x → (c.strand k θ).η t ≠ (x : ℂ)) → (T' : ℝ≥0∞) = (C.state.strand k θ).life →
  Mat e κ (c.strand k θ) (C.state.strand k θ) T T' →
    Turned k θ s m b' v g (c.past.join (((c.strand k θ).segment T).map c.chart)) q

end IGBlueprint.Lib.N72_7Fin.Fot.Tu
