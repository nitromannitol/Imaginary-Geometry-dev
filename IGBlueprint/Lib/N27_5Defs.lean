import IGBlueprint.S27CommonData
import IGBlueprint.S27ArrivalData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

def Disk (D : Window) : Prop :=
  ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ points D = Metric.ball w r

def Runs (D : Window) (c J : Curve) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
    MapsTo c.run (Icc 0 t) (onSphere D) ∧
    Disjoint (c.run '' Ico 0 s) J.trace ∧
    InjOn c.run (Icc s t) ∧ c.part s t = J

abbrev Test := (D : Window) → Fld D → ℂ → Curve → Prop

def Sites (k : ℝ) (R : Test) : Prop :=
  (∀ D, Disk D → MeasurableSet {x : Fld D × ℂ × Curve | R D x.1 x.2.1 x.2.2}) ∧
  ∀ U D, Disk U → Disk D → insideCompactly D U → ∀ z ∈ points D, ∀ β : ℝ,
    let W := around U z
    let μ := maximal (.flow k 0 0) W (fun _ => β * chi k)
    ∃ K : Fld W → Measure OpenPath,
      Given μ Prod.snd (fun y => Ray.code W y.1) K ∧
      ∀ᵐ f ∂μ.map Prod.snd, ∀ J : Curve, J.Simple → J.Nontrivial →
        (R D (moveField D (-z) 0 f) z J ↔
          0 < K f {a | ∃ i : ℕ, Runs D ((a i).map (translate z)) J})

def Visible (R : Test) {D : Window} (H : Fld D) (a : Passage) (s : ℝ) : Prop :=
  ∃ r t : ℚ, (r : ℝ) < s ∧ s < (t : ℝ) ∧ Icc (r : ℝ) (t : ℝ) ⊆ a.I ∧
    MapsTo a.pos (Icc (r : ℝ) (t : ℝ)) (points D) ∧
    InjOn a.pos (Icc (r : ℝ) (t : ℝ)) ∧
    0 < volume {z ∈ points D | R D (shift H (-a.offset)) z (a.piece r t)}

structure View (Ω : Type) where
  b : Background
  p : Seed
  l : Sheet
  θ : ℝ
  h : Ω → Fld b.U
  γ : Ω → Ray

variable {Ω : Type} [MeasurableSpace Ω]

def View.valid (d : View Ω) (P : Measure Ω) (k : ℝ) (O : Window) :=
  OnSheet P k d.b d.p d.θ d.h d.γ O d.l

def View.line (d : View Ω) (x : Ω) (m : ℤ) :=
  Passage.fromRay d.b.U d.l.z (d.γ x) d.p d.θ m

def View.read (d : View Ω) (O : Window) (x : Ω) :=
  d.l.field O d.p (d.h x)

def Signals (R : Test) (P : Measure Ω) (O : Window) (d : View Ω) : Prop :=
  ∀ D, Disk D → insideCompactly D O →
    ∀ᵐ x ∂P, ∀ m s, (d.line x m).fresh s → (d.line x m).pos s ∈ points D →
      d.l.marked d.b.U (d.γ x) s m →
      Visible R (restrictField D (d.read O x)) (d.line x m) s

def Banks (k : ℝ) : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X)
    (Q : Measure Y) (O : Window) (a : View X) (b : View Y),
    IsProbabilityMeasure P → IsProbabilityMeasure Q →
    a.valid P k O → b.valid Q k O →
    ∃ A : Set X, ∃ B : Set Y, (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ y ∂Q, y ∈ B) ∧
      ∀ x ∈ A, ∀ y ∈ B, a.read O x = b.read O y →
      ∀ (m n : ℤ) (s t : ℝ),
        let u := a.line x m
        let v := b.line y n
        u.freshAt v s t → u.pos s ∈ points O →
        a.l.marked a.b.U (a.γ x) s m → b.l.marked b.b.U (b.γ y) t n →
        (u.sameIn v s t → u.matchedIn v k s t) ∧
        ¬ ∃ i ∈ u.I, ∃ j ∈ v.I, s < i ∧ j < t ∧ u.piece s i = v.piece t j

def Ordinary (k : ℝ) (T : GatePair → Set HField) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (U D : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray), Disk U → Disk D → insideCompactly D U →
    OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ →
    (∀ i : Fin 2, denseList U (fun n : ℕ => z (i,n+1))) →
    ∀ᵐ x ∂μ, let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0);
      let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1);
      ∀ s t, a.freshAt b s t → a.pos s ∈ points D →
        LocalRule k T (restrictField D (h x)) a b s t

def SameRead (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  OrdConnected a.I ∧ ContinuousOn a.pos a.I ∧
  OrdConnected b.I ∧ ContinuousOn b.pos b.I ∧
  ∃ I ∈ 𝓝 s, I ⊆ a.I ∧ ∃ f : ℝ → ℝ, f s = t ∧ MapsTo f I b.I ∧
    StrictMonoOn f I ∧ ContinuousOn f I ∧
    (∀ i ∈ I, b.pos (f i) = a.pos i) ∧
    ∀ i ∈ I, ∀ j ∈ I, i < j →
      a.offset + chi k * a.arg i j = b.offset + chi k * b.arg (f i) (f j)

def Copy (k : ℝ) (T : GatePair → Set HField) {O : Window} (H : Fld O)
    (a b : Passage) (s t : ℝ) : Prop :=
  ∃ (D : Window) (u v : Passage) (r w : ℝ), D ≤ O ∧ u.freshAt v r w ∧
    SameRead k a u s r ∧ SameRead k b v t w ∧
    LocalRule k T (restrictField D H) u v r w

end IGBlueprint.Lib.N27_5
