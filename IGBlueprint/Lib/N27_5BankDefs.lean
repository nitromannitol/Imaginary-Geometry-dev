import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.N25_5BankRandomMoment
import IGBlueprint.Lib.N25_5BankWeak

/-! 27.5 banks: the countable chart family and the data one sample knows in a
chart. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-! ### The countable chart family -/

def qpt (a : ℚ × ℚ) : ℂ := ⟨(a.1 : ℝ), (a.2 : ℝ)⟩

structure BankIndex where
  c : ℚ × ℚ
  ρ : ℚ
  a : ℚ × ℚ
  rot : ℚ
  sc : ℚ

def BankIndex.disk (i : BankIndex) : Set ℂ := Metric.ball (qpt i.c) (i.ρ : ℝ)

/-- The component of the rational disk minus the past which holds the anchor. -/
def pocket (K : Set ℂ) (i : BankIndex) : Set ℂ :=
  connectedComponentIn (i.disk \ K) (qpt i.a)

/-- The normalized disk map. -/
def riemannAt (V : Set ℂ) (a : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun φ : ℂ → ℂ => DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    BijOn φ (Metric.ball 0 1) V ∧ φ 0 = a ∧ 0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0

/-- The half disk chart of a pocket: its flat side goes to a small arc of the circle. -/
def bankMap (K : Set ℂ) (i : BankIndex) : ℂ → ℂ := fun w =>
  riemannAt (pocket K i) (qpt i.a)
    (Complex.exp (((i.rot : ℝ) : ℂ) * Complex.I) *
      ((((i.sc : ℝ) : ℂ) * w - Complex.I) / (((i.sc : ℝ) : ℂ) * w + Complex.I)))

/-! ### One sample -/

variable {Ω : Type} [MeasurableSpace Ω]

def history (d : View Ω) (x : Ω) (q : ℚ) : Set ℂ :=
  closure ((d.line x 0).pos '' ((d.line x 0).I ∩ Iic (q : ℝ)))

/-- The anchor lies off the past and the start of the line outside the disk,
so the pocket is simply connected. The scale is positive and the anchor lies
in the unbounded complementary component of the past: the chart shows a side
which is seen from outside at time `q`. -/
def Adm (d : View Ω) (O : Window) (x : Ω) (q : ℚ) (i : BankIndex) : Prop :=
  i.disk ⊆ points O ∧
    bankChart (points d.b.U \ history d x q) 1 (bankMap (history d x q) i) ∧
    (q : ℝ) ∈ (d.line x 0).I ∧ qpt i.a ∈ i.disk \ history d x q ∧ d.l.z ∉ i.disk ∧ (0 : ℝ) < i.sc ∧
    ¬ Bornology.IsBounded (connectedComponentIn (history d x q)ᶜ (qpt i.a))

/-- The flat side of the chart runs once along the traversal times `s0` to `s1`,
in the direction `dir`, and these times are isolated in the past at time `q`. -/
def OnArc (f : ℂ → ℂ) (u : Passage) (dir : Bool) (s0 s1 q : ℝ) (τ : ℝ → ℝ) : Prop :=
  s0 < s1 ∧ s1 ≤ q ∧ Icc s0 s1 ⊆ u.I ∧ ContinuousOn u.pos (Icc s0 s1) ∧
    InjOn u.pos (Icc s0 s1) ∧ liftedSecants (Icc s0 s1) u.pos u.arg ∧
    ContinuousOn τ (Ioo (-1) 1) ∧
    (if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1)) ∧
    MapsTo τ (Ioo (-1) 1) (Ioo s0 s1) ∧
    ∀ x ∈ Ioo (-1 : ℝ) 1, u.isolatedIn (u.I ∩ Iic q) (τ x) ∧
      Tendsto f (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (u.pos (τ x)))

def Config (d : View Ω) (O : Window) (x : Ω) (q : ℚ) (i : BankIndex) (m : ℤ)
    (dir : Bool) (s0 s1 : ℝ) (τ : ℝ → ℝ) : Prop :=
  Adm d O x q i ∧
    OnArc (bankMap (history d x q) i) (d.line x m) dir s0 s1 (q : ℝ) τ ∧
    MapsTo (d.line x m).pos (Icc s0 s1) (points O) ∧
    ∃ s ∈ Icc s0 s1, d.l.marked d.b.U (d.γ x) s m

def flat : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ioo (-1) 1

def chordDomain : Set (ℂ × ℂ) :=
  {p | p.1 ∈ halfDisk 1 ∪ flat ∧ p.2 ∈ halfDisk 1 ∪ flat ∧ (p.1 = p.2 → p.1 ∈ halfDisk 1)}

/-- Divided difference of the chart, up to the flat side. -/
def chord (f : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  if p.1 = p.2 then deriv f p.1
  else (extendFrom (halfDisk 1) f p.2 - extendFrom (halfDisk 1) f p.1) / (p.2 - p.1)

/-- A lift of the chord angle. Inside, on the diagonal, it is a lift of `arg f'`. -/
def ChordLift (f : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry Λ) chordDomain ∧
    ∀ p ∈ chordDomain, ArgOf (Λ p.1 p.2) (chord f p)

def testFn (ψ : ℝ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  ψ z.re * (2 : ℝ) ^ n * bumpIn (Ioo (1/2) 1) ((2 : ℝ) ^ n * z.im)

/-- The angle of the chord between two flat points, read on the traversal. -/
def argSel (u : Passage) (dir : Bool) (τ : ℝ → ℝ) (x x' : ℝ) : ℝ :=
  if dir then u.arg (τ x) (τ x') else u.arg (τ x') (τ x) - π

def bankConst (k : ℝ) (u : Passage) (dir : Bool) : ℝ :=
  u.offset + (if dir then -lam k else lam k)

/-- What one sample knows of its field in one chart. -/
def BankData (d : View Ω) (O : Window) (k : ℝ) (x : Ω) (m : ℤ) (dir : Bool)
    (τ : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ Λ : ℂ → ℂ → ℝ, ChordLift f Λ ∧
    (∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
      Λ z z' = argSel (d.line x m) dir τ z z') ∧
    Tendsto (fun n =>
      pullAdd (hCap 1) f (fun _ => 0) (d.read O x) (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) n)
        - ∫ z, (chi k * Λ z z + bankConst k (d.line x m) dir) * testFn (bumpIn (Ioo (1/2) 1)) n z)
      atTop (𝓝 0)

/-- The secant angle of a traversal is a continuous lift near the diagonal. On a
long secant the stored representative may jump by a full turn. The line can
touch itself, where a secant has no angle. -/
def LocalLift (u : Passage) : Prop :=
  (∀ s ∈ u.I, ∀ t ∈ u.I, s < t → u.pos s ≠ u.pos t →
      ArgOf (u.arg s t) (u.pos t - u.pos s)) ∧
    ∀ w ∈ u.I, ∃ ε : ℝ, 0 < ε ∧
      ContinuousOn (Function.uncurry u.arg) (secantDomain u.I ∩ Metric.ball (w, w) ε)

def LineReg (d : View Ω) (x : Ω) : Prop :=
  ContinuousOn (d.line x 0).pos (d.line x 0).I ∧
    (∀ t ∈ (d.line x 0).I, Iic t ⊆ (d.line x 0).I) ∧
    MapsTo (d.line x 0).pos (d.line x 0).I (points d.b.U) ∧
    Tendsto (d.line x 0).pos atBot (𝓝 d.l.z) ∧
    (∀ m : ℤ, LocalLift (d.line x m)) ∧
    ∀ q : ℚ, (q : ℝ) ∈ (d.line x 0).I → ∀ r : ℝ, 0 < r →
      ∃ z ∈ Metric.ball ((d.line x 0).pos q) r, z ∉ history d x q ∧
        ¬ Bornology.IsBounded (connectedComponentIn (history d x q)ᶜ z)

end IGBlueprint.Lib.N27_5
