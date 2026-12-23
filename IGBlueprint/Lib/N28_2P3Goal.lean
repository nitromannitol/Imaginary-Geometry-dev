import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P2cReads
import IGBlueprint.Lib.N27_5FinHRBack
import IGBlueprint.Lib.N28_1FinGood

/-!
# Node 28.2, piece P3: the vocabulary and the steps

At a return `τ` of the conical ray `e` to its past `K = e.trace τ` the exterior chart of `K` is seen from the half-plane
through the opening `opn` (`phys K o = F K ∘ o.f`; the tip is at `0`, the pole of the chart is `seat r`). The chart `χ` of the
landing is `phys K o ∘ G` for an `Inlay` `G` of the half-plane (`ChartGoal`, step 1), the force point is on the side of the
wall (`SideGoal`), nests are carried by `G` (`NestGoal`, `ShrinkGoal`, step 2), given the past the reading function reads
the path in the chart `χ` (`FibreGoal`, step 3), and this passes from the fibres to the joint law (`MeasGoal`, step 4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N22_1Fin (StdAe Adm)

/-- The point of the half-plane which the opening sends to the pole: `star (seat r) / seat r = cis r`. -/
def seat (r : ℝ) : ℂ := ⟨-(Real.cos (r / 2) / Real.sin (r / 2)), 1⟩

/-- The opening at the time `τ` of the ray `e` for a force on the side `s` of the tip. -/
def opn (ρ r : ℝ) (s : Side) (e : PlaneRay) (τ : ℝ) : Opening :=
  ⟨e.lifted ρ τ, seat r, 1 / 16, -s.sign * (7 / 64)⟩

/-- The region `D` off the past `K`, seen in the half-plane. -/
def seen (D K : Set ℂ) (o : Opening) : Set ℂ := {z | z ∈ Hp o ∧ phys K o z ∈ D}

/-- The half-plane with the open base of a cap. -/
def Hb (A : Cap) : Set ℂ := H ∪ Complex.ofReal '' Ioo A.l A.r

/-- The nest with a new outer cap. -/
def reouter (N : Nest) (A : Cap) : Nest := ⟨N.inner, N.middle, A⟩

/-- The point of the closed half-plane on the sphere at a point of the closed disc. -/
def sinv (o : Opening) (v : ℂ) : Sph := open Classical in if v = o.poleImage then pole else pt (o.inv v)

/-- The ray `e` between the times `τ` and `S`, seen in the half-plane of the opening. -/
def tail (o : Opening) (e : PlaneRay) (τ S : ℝ) : Curve :=
  Curve.ofFun fun t => sinv o ((e.inward τ).tip ((S - τ) * t).toNNReal)

/-- The reading function reads in the chart `χ` the pull-back of the curve `c` by `B`. -/
def ReadsIn (k m : ℝ) (s : Side) (N : Nest) (B χ : ℂ → ℂ) (α : ℂ → ℝ) (c : Curve) {O : Window} (h : Fld O) : Prop :=
  let C := (launchOf (.one s 0 m) B 0).segment N c
  C.Simple ∧ C.finish ∈ N.inner.edge.trace ∧ ∃ κ : ℝ,
    let η := shift (coordField N.middle.inside χ α (chi k) h) κ
    (∀ i : Side, BankVal N i η ((Word.one s 0 m).heights k i.sign)) ∧ landG k m s N η = C

/-! ### Step 1 -/

/-- **Step 1. The chart of a landing in the half-plane.** No probability. -/
def ChartGoal : Prop :=
  ∀ (e : PlaneRay) (T τ ρ : ℝ) (s : Side) (D : Set ℂ) (u : ℂ) (N : Nest) (A : Cap) (E : Side) (χ : ℂ → ℂ),
    e.geometricTo T → τ < T → IsOpen D → Bornology.IsBounded D → N.valid → (reouter N A).valid →
    closure (points A.inside) ⊆ Hb N.outer → Lands D (e.trace τ) u N E e.η τ χ →
    ∃ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn ∧ ∃ (G : ℂ → ℂ) (β : ℂ → ℝ),
      Inlay (reouter N A) (seen D (e.trace τ) (opn ρ r s e τ)) (G Complex.I) G β ∧
      ∀ z ∈ Hb A, G z ≠ seat r ∧ phys (e.trace τ) (opn ρ r s e τ) (G z) = χ z

/-- **Step 1b. The force point is on the side of the wall which is hit.** No probability. -/
def SideGoal : Prop :=
  ∀ (e : PlaneRay) (τ : ℝ) (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (χ : ℂ → ℂ), N28_1Fin.GoodPlane e →
    (∃ q < τ, e.η τ ∈ e.trace q ∧ ∀ v ∈ Ioo q τ, e.η v ∉ e.trace q) → IsOpen D → N.valid →
    Lands D (e.trace τ) u N E e.η τ χ → e.X τ = E.select 0 fullTurn

/-! ### Step 2 -/

/-- **Step 2a. A smaller outer cap.** -/
def ShrinkGoal : Prop :=
  ∀ N : Nest, N.valid → ∃ A : Cap, (reouter N A).valid ∧ closure (points A.inside) ⊆ Hb N.outer

/-- **Step 2b. The image of a nest is inside a nest.** -/
def NestGoal : Prop :=
  ∀ (N : Nest) (V : Set ℂ) (c : ℂ) (G : ℂ → ℂ) (β : ℂ → ℝ), N.valid → V ⊆ H → Inlay N V c G β →
    ∃ N' : Nest, N'.valid ∧ closure (points N'.outer.inside) ⊆ G '' Hb N.outer ∧
      MapsTo G (closure (points N.inner.inside))
        (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r) ∧
      MapsTo G (points N.middle.inside) (points N'.middle.inside)

/-- **Step 2c. The opening at a return.** -/
def OpenGoal : Prop :=
  ∀ (ρ r : ℝ) (s : Side) (e : PlaneRay) (τ : ℝ), -2 < ρ → r ∈ Ioo 0 fullTurn → e.X τ = s.select 0 fullTurn →
    (opn ρ r s e τ).valid ∧ (opn ρ r s e τ).unforced ∧ (opn ρ r s e τ).word = .one s 0 ρ

/-! ### Step 3 -/

/-- **Step 3. The reading in a fibre.** The measure `κ` is the conditional law given the past `e.absolute τ`. -/
def FibreGoal (k : ℝ) : Prop :=
  ∀ {U V O : Window} {p : Seed} {l : Sheet} {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ] {e : PlaneRay}
    {T τ r : ℝ} {s : Side} {D : Set ℂ} {N N' : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ},
    flowing k → p.good → p.q = k → l.z = 0 → l.over O → O ≤ U → D ⊆ points O → D ⊆ points V →
    e.geometricTo T → τ ≤ T → r ∈ Ioo 0 fullTurn → e.X τ = s.select 0 fullTurn →
    (∀ᵐ x ∂κ, x.1.absolute τ = e.absolute τ ∧ Adm p V x.1 ∧ τ < x.1.exitTime V) → N.valid → N'.valid →
    Inlay N (seen D (e.trace τ) (opn p.ρ r s e τ)) (G Complex.I) G β →
    (∀ z ∈ Hb N.outer, G z ≠ seat r ∧ phys (e.trace τ) (opn p.ρ r s e τ) (G z) = χ z ∧ χ z ∈ D) → Lift H χ α →
    closure (points N'.outer.inside) ⊆ G '' Hb N.outer →
    MapsTo G (closure (points N.inner.inside))
      (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r) →
    MapsTo G (points N.middle.inside) (points N'.middle.inside) →
    (opn p.ρ r s e τ).tested N' p.q (κ.map ((opn p.ρ r s e τ).fromExit N' p τ)) →
    ∀ᵐ x ∂κ, ReadsIn k p.ρ s N G χ α (tail (opn p.ρ r s e τ) x.1 τ (x.1.exitTime V)) (l.field O p x.2)

/-! ### Step 4 -/

/-- **Step 4. From the fibres to the joint law.** A sample `x` with a past `y x`, a field `h x` and a curve `c x` in the
half-plane. If given the past the curve is read from the field in all inlays which the past determines, then almost
surely it is read in all inlays of its own past. The set `T` of pasts is arbitrary. -/
def MeasGoal (k : ℝ) : Prop :=
  ∀ {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {J : Measure Ω} [IsProbabilityMeasure J] {y : Ω → Y}
    {K : Y → Measure Ω} {O : Window} {h : Ω → Fld O} {c : Ω → Curve} {m : ℝ} (s : Side) {N : Nest} {T : Set Y}
    {V : T → Set ℂ} {f : T × ℂ → ℂ} {C : Set (T × ℂ)},
    flowing k → -2 < m → N.valid → StdAe J → AEMeasurable y J → Given J y id K →
    (∀ᵐ x ∂J, IsProbabilityMeasure (K (y x)) ∧ ∀ᵐ x' ∂K (y x), y x' = y x) → AEMeasurable h J → AEMeasurable c J →
    (∀ᵐ x ∂J, (c x).start = pt 0 ∧ (c x).trace ⊆ closure half) → Measurable f →
    (∀ t, IsOpen (V t) ∧ V t ⊆ H ∧ DifferentiableOn ℂ (fun z => f (t, z)) (V t) ∧ InjOn (fun z => f (t, z)) (V t) ∧
      MapsTo (fun z => f (t, z)) (V t) (points O)) →
    MeasurableSet {q : T × ℂ | q.2 ∈ V q.1} → MeasurableSet C → (∀ a z z', (a, z) ∈ C → (a, z') ∈ C → z = z') →
    let R (t : T) (x : Ω) : Prop := ∀ z, (t, z) ∈ C → ∀ (B : ℂ → ℂ) (β α : ℂ → ℝ), Inlay N (V t) z B β →
      Lift H (fun w => f (t, B w)) α → ReadsIn k m s N B (fun w => f (t, B w)) α (c x) (h x)
    (∀ᵐ x ∂J, ∀ ht : y x ∈ T, ∀ᵐ x' ∂K (y x), R ⟨y x, ht⟩ x') → ∀ᵐ x ∂J, ∀ ht : y x ∈ T, R ⟨y x, ht⟩ x

end IGBlueprint.Lib.N28_2P3
