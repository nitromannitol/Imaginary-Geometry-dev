import IGBlueprint.Lib.PrintedP5LocalRecord

/-!
# IG IV, Theorem 1.7: the height of a line, definitions

**What is added to `offLine`.** On every simple arc `offLine` allows an integer of its own, which may depend on the
field. Here the ray, the clock and the integer for an arc come from one rule `W`. The rule sees only three pieces of
the line, in logarithmic coordinates: the line up to the reference size `q`, up to the start of the arc, and up to
its end. So two fields with the same stopped line have the same data on every arc, also if the lines go on differently.

**The integers.** `N q f` is the height at the reference size `q`. It is a function of the field alone and serves all
stopping times past `q`. Nothing is said for lines which do not reach the size `q`.

**The whole plane.** There the heights of the two lines stand on the mean up to one shift `m`, the same for both lines
and for all arcs. So only the difference `N₁ - N₂` is seen (`seenHeights`), and for one line alone nothing is seen.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- The ray, its clock and the integer on an arc, from the line up to the reference size, up to the start of the arc
and up to its end. -/
abbrev ArcRule := Curve → Curve → Curve → PlaneRay × ℝ × ℤ

/-- As `offLine`, with the data on every simple arc given by the rule `W` at the reference size `q`. -/
def offRead {U : Window} (p : Seed) (W : ArcRule) (q : ℝ) (a : OffRay) (J : Set ℝ) (v c : ℝ) (K : Set ℂ)
    (M : Fld U) : Prop :=
  ∀ s r : ℝ, s < r → Icc s r ⊆ J → InjOn a.pos (Icc s r) →
    let w := W (offStopped a q) (a.liftedPart s) (a.liftedPart r)
    w.1.canonicalTo w.2.1 ∧ w.1.hasBanks (Seed.flow p.q 0 0) w.2.1 ∧
      w.1.prefixTo w.2.1 = (a.piece s r).map (translate (-a.pos s)) ∧
      offArc p a s r w.1 w.2.1 (c + w.2.2 * period p.q - v) K M

theorem offRead.offLine {U : Window} {p : Seed} {W : ArcRule} {q : ℝ} {a : OffRay} {J : Set ℝ} {v c : ℝ}
    {K : Set ℂ} {M : Fld U} (h : offRead p W q a J v c K M) : offLine p a J v c K M :=
  fun s r hs hJ hi => ⟨_, _, _, h s r hs hJ hi⟩

/-- A stopping time of the line which is positive and is reached. -/
def LineStop (b : Background) (F : Fld b.U → OffRay) (T : Fld b.U → ℝ) : Prop :=
  RecordStop b.law (fun f => offPast (F f)) T ∧
    ∀ᵐ f ∂b.law, 0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f

/-- `M` is the mean of the field off the line stopped at `T`, and the stopped line is a local record. -/
def LineMean (b : Background) (F : Fld b.U → OffRay) (T : Fld b.U → ℝ) (M : Fld b.U → Fld b.U) : Prop :=
  LocalRecord b (fun f => offStopped (F f) (T f))
    (fun f => win (points b.U \ offSet (offStopped (F f) (T f)))) M

/-- `M` is the mean of the field off two lines, stopped at `T₁` and at `T₂`, and the pair is a local record. -/
def PairMean (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T₁ T₂ : Fld b.U → ℝ) (M : Fld b.U → Fld b.U) : Prop :=
  LocalRecord b (fun f => (offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f)))
    (fun f => win (points b.U \ (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))))) M

/-- `N q` is the height of the line `F` at the reference size `q`, with the rule `W` for the arcs. -/
structure IsHeight (b : Background) (p : Seed) (v : ℝ) (F : Fld b.U → OffRay) (W : ArcRule)
    (N : ℝ → Fld b.U → ℤ) : Prop where
  /-- The height is a function of the field. -/
  meas : ∀ q, Measurable (N q)
  /-- The heights at two reference sizes differ by a function of the line up to the larger size. -/
  change : ∀ q q' : ℝ, 0 < q → q ≤ q' → ∃ D : Curve → ℤ, Measurable D ∧
    ∀ᵐ f ∂b.law, (∃ t : ℝ, 0 ≤ t ∧ (F f).size t = q') → N q f = N q' f + D (offStopped (F f) q')
  /-- The values on every simple arc, for every stopping time past the reference size. -/
  line : ∀ T, LineStop b F T → ∀ M, LineMean b F T M → ∃ m : Fld b.U → ℤ, Measurable m ∧
    (b.U ≠ ⊤ → m = 0) ∧ ∀ q > 0, ∀ᵐ f ∂b.law, q ≤ T f →
      offRead p W q (F f) (Icc 0 (offTime (F f) (T f))) v ((N q f + m f : ℤ) * period p.q)
        (offSet (offStopped (F f) (T f))) (M f)

/-- `N₁` and `N₂` are the heights of two lines of the same field: they stand together on the union of the two stopped
lines, with one shift for both. -/
structure IsHeightPair (b : Background) (p : Seed) (v₁ v₂ : ℝ) (F₁ F₂ : Fld b.U → OffRay) (W₁ W₂ : ArcRule)
    (N₁ N₂ : ℝ → Fld b.U → ℤ) : Prop where
  fst : IsHeight b p v₁ F₁ W₁ N₁
  snd : IsHeight b p v₂ F₂ W₂ N₂
  /-- The values on every simple arc of the two lines. -/
  both : ∀ T₁ T₂, LineStop b F₁ T₁ → LineStop b F₂ T₂ → ∀ M, PairMean b F₁ F₂ T₁ T₂ M →
    ∃ m : Fld b.U → ℤ, Measurable m ∧ (b.U ≠ ⊤ → m = 0) ∧ ∀ q₁ > 0, ∀ q₂ > 0, ∀ᵐ f ∂b.law,
      let K := offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))
      (q₁ ≤ T₁ f → offRead p W₁ q₁ (F₁ f) (Icc 0 (offTime (F₁ f) (T₁ f))) v₁
        ((N₁ q₁ f + m f : ℤ) * period p.q) K (M f)) ∧
      (q₂ ≤ T₂ f → offRead p W₂ q₂ (F₂ f) (Icc 0 (offTime (F₂ f) (T₂ f))) v₂
        ((N₂ q₂ f + m f : ℤ) * period p.q) K (M f))

/-- The heights of two lines which are seen on a record: both in a proper domain, their difference in the plane. -/
def seenHeights (b : Background) (n₁ n₂ : ℤ) : ℤ × ℤ := if b.U = ⊤ then (n₁ - n₂, 0) else (n₁, n₂)

end IGBlueprint.PrintedP5
