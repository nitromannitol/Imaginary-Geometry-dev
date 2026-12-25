import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N21_2Complete

/-!
# Components cut off by the path: the statements

Statements only. `TheoremA` (the arcs) and `TheoremB` (the limit of the mean) are
the two results; `K1` to `K6` are the pieces below them. `cutoff_of_AB` is the root: with the
library it gives the statement for the coupled field.

Taken from the library, not stated again as something to prove:
* the left limit at the loss time exists, equals `mean` and is harmonic: `hasBanks`, which is part
  of `PlanePrescription` and is `N29_7.Setup.ae_hasBanks` for the law of the path;
* the coupling, the conditional law on all of `outside`, and one integer for all components:
  `N21_2.exists_complete_entrance`.

Only the whole plane is treated. Left and right are the labels of the mark `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

/-- `V` is a component of the plane without the path up to time `s`, and not the outer one. -/
def CutOff (e : PlaneRay) (s : ℝ) (V : Set ℂ) : Prop :=
  IsComp (e.outside s) V ∧ Disjoint V (e.exterior s)

/-- `F` maps the disk conformally onto `V` and is continuous on the closed disk. -/
def DiskMap (F : ℂ → ℂ) (V : Set ℂ) : Prop :=
  ContinuousOn F (closure D) ∧ DifferentiableOn ℂ F D ∧ InjOn F D ∧ F '' D = V

/-- Branches of the logarithms of `F` and of its derivative. -/
def Branches (F LF LD : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ LF D ∧ DifferentiableOn ℂ LD D ∧
    ∀ x ∈ D, Complex.exp (LF x) = F x ∧ Complex.exp (LD x) = deriv F x

/-- The cut-off component seen in the chart of the outer component at time `t`. -/
def psi (e : PlaneRay) (F : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ := e.jCoord t (F x)

/-- The boundary value of `h` at the prime end `cis u`. -/
def BdryValue {Y : Type} [TopologicalSpace Y] (h : ℂ → Y) (u : ℝ) (y : Y) : Prop :=
  Tendsto h (𝓝[D] cis u) (𝓝 y)

/-- The rest of the path until the cut, in the chart at time `t`. -/
def rest (e : PlaneRay) (t S : ℝ) : Set ℂ := (e.inward t).tip '' {u : ℝ≥0 | t + u ≤ S}

/-- `psi` extends across the arc `cis '' J`, maps it into the circle in increasing order and off the
rest of the path until `S`, and its angles lie in the interval `I`. -/
def OnArc (e : PlaneRay) (F : ℂ → ℂ) (S t : ℝ) (J I : Set ℝ) : Prop :=
  (∃ (N : Set ℂ) (G : ℂ → ℂ), IsOpen N ∧ cis '' J ⊆ N ∧ DifferentiableOn ℂ G N ∧ InjOn G N ∧
    EqOn G (psi e F t) (N ∩ D)) ∧
  ∃ x : ℝ → ℝ, ContinuousOn x J ∧ StrictMonoOn x J ∧
    ∀ u ∈ J, x u ∈ I ∧ BdryValue (psi e F t) u (cis (x u)) ∧ cis (x u) ∉ rest e t S

def leftArc (e : PlaneRay) (t : ℝ) : Set ℝ := Ioo (-e.U t - e.X t) (-e.U t)
def rightArc (e : PlaneRay) (t : ℝ) : Set ℝ := Ioo (-e.U t) (-e.U t + fullTurn - e.X t)

/-- **The arcs.** `cis uP` is the closing end. The part `(uP, m)` of the circle comes from the
right side, the part `(m, uP + 2π)` from the left side. If `m` is one of the two ends, the whole
boundary is one side; otherwise `cis m` is carried to the mark. -/
def Sides (e : PlaneRay) (F : ℂ → ℂ) (S uP m : ℝ) : Prop :=
  F (cis uP) = e.η S ∧ m ∈ Icc uP (uP + fullTurn) ∧
  (∀ α β, uP < α → α ≤ β → β < m →
    ∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc α β) (rightArc e t)) ∧
  (∀ α β, m < α → α ≤ β → β < uP + fullTurn →
    ∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc α β) (leftArc e t)) ∧
  (m ∈ Ioo uP (uP + fullTurn) →
    ∀ᶠ t in 𝓝[<] S, BdryValue (psi e F t) m (cis (-e.U t - e.X t)))

/-- **Theorem A.** Deterministic. -/
def TheoremA : Prop :=
  ∀ (e : PlaneRay) (s : ℝ) (V : Set ℂ) (F : ℂ → ℂ), e.admissibleTo s → CutOff e s V →
    DiskMap F V → ∃ uP ∈ Ico 0 fullTurn, ∃ m, Sides e F (e.loss (F 0)) uP m

/-- The values of the field of the seed on the two arcs, with the winding of the circle added.
They do not depend on the time, on the weight or on the place of the mark. -/
def leftData (p : Seed) (x : ℝ) : ℝ := p.σ * (x + π / 2) - lam p.q
def rightData (p : Seed) (x : ℝ) : ℝ := p.σ * (x + π / 2) + lam p.q

/-- The word of the hull has these values (closed form of `arc_data`, for every seed). -/
def WordData : Prop :=
  ∀ (p : Seed) (e : PlaneRay) (t : ℝ), p.good → e.X t ∈ Icc 0 fullTurn →
    (∀ x ∈ leftArc e t,
      (e.lifted p.ρ t).harmonic p.q p.C (cis x) + p.a * x = leftData p x) ∧
    ∀ x ∈ rightArc e t,
      (e.lifted p.ρ t).harmonic p.q p.C (cis x) + p.a * x = rightData p x

/-- A function on `V` read in the disk, without its singularity and with the winding of `F`. -/
def corrected (p : Seed) (F LF LD : ℂ → ℂ) (h : ℂ → ℝ) (x : ℂ) : ℝ :=
  h (F x) - p.A * (LF x).im - p.b * (LF x).re - p.σ * (LD x).im

/-- `H` has the data of the two sides, up to one constant. The jump `r` is the period of the
field: one lift is followed around the circle through the mark. -/
def HasData (p : Seed) (uP m c : ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  (∀ u ∈ Ioo uP m, P u (rightData p u - p.r + c)) ∧
    ∀ u ∈ Ioo m (uP + fullTurn), P u (leftData p u + c)

def period (p : Seed) (c : ℝ) : Prop := ∃ j k : ℤ, c = j * p.r + k * (fullTurn * p.σ)

/-- The mean on the cut-off component: bounded harmonic in the disk with the data of the two sides,
and at each prime end the outer mean had the same value from some time before the cut on. -/
def MeanData (p : Seed) (e : PlaneRay) (s : ℝ) (F LF LD : ℂ → ℂ) (uP m c : ℝ) : Prop :=
  Harmonic D (corrected p F LF LD (e.mean p s)) ∧
  (∃ B, ∀ x ∈ D, |corrected p F LF LD (e.mean p s) x| ≤ B) ∧
  HasData p uP m c (BdryValue (corrected p F LF LD (e.mean p s))) ∧
  HasData p uP m c (fun u y => ∀ᶠ t in 𝓝[<] e.loss (F 0),
    BdryValue (corrected p F LF LD (e.extMean p t)) u y)

/-- **Theorem B.** `hasBanks` is a hypothesis here, since the library has it.
-/
def TheoremB : Prop :=
  ∀ (p : Seed) (e : PlaneRay) (s : ℝ) (V : Set ℂ) (F LF LD : ℂ → ℂ) (uP m : ℝ), p.good →
    e.admissibleTo s → e.hasBanks p s → CutOff e s V → DiskMap F V → Branches F LF LD →
    Sides e F (e.loss (F 0)) uP m → ∃ c, period p c ∧ MeanData p e s F LF LD uP m c

/-- What a coupling gives at a stopping time of the record. `n` is one integer for all
components, the outer one included. -/
def CutoffLaw (p : Seed) (J : Measure (PlanePair p)) : Prop :=
  ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
    let H := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, (∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
          (fun z => x.1.mean p (τ x.1) z + n * p.r)) ∧
        ∀ (V : Set ℂ) (F LF LD : ℂ → ℂ), CutOff x.1 (τ x.1) V → DiskMap F V → Branches F LF LD →
          ∃ uP ∈ Ico 0 fullTurn, ∃ m c, Sides x.1 F (x.1.loss (F 0)) uP m ∧ period p c ∧
            MeanData p x.1 (τ x.1) F LF LD uP m c) ∧
      ModGreenGiven J (readSigma J H) Prod.snd M (fun x => x.1.outside (τ x.1))

/-- **The root.** Theorems A and B are enough for every coupling of the library. -/
theorem cutoff_of_AB (hA : TheoremA) (hB : TheoremB) (p : Seed) (hp : p.good)
    (J : Measure (PlanePair p)) (hJ : PlanePrescription p J) : CutoffLaw p J := by
  intro τ hτ
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 τ hτ
  refine ⟨M, ?_, hG⟩
  filter_upwards [hM, hJ.2.2.1] with x hx ha
  refine ⟨hx.2, fun V F LF LD hV hF hL => ?_⟩
  obtain ⟨uP, hu, m, hS⟩ := hA x.1 (τ x.1) V F (ha.2 _) hV hF
  obtain ⟨c, hc, hD⟩ := hB p x.1 (τ x.1) V F LF LD uP m hp (ha.2 _) hx.1 hV hF hL hS
  exact ⟨uP, hu, m, c, hS, hc, hD⟩

/-- Such a coupling exists, with the law of the path and of the field. -/
theorem exists_cutoff_of_AB (hA : TheoremA) (hB : TheoremB) (p : Seed) (hp : p.good) :
    ∃ J : Measure (PlanePair p), Coupling J p.rayLaw (wpField p.r) ∧ CutoffLaw p J := by
  obtain ⟨J, hc, hJ, -⟩ := Lib.N21_2.exists_complete_entrance p hp
  exact ⟨J, hc, cutoff_of_AB hA hB p hp J hJ⟩

/-! ## The pieces -/

/-- One loss time, the component does not change after it, and it has a disk map. -/
def K1 : Prop :=
  ∀ (e : PlaneRay) (s : ℝ) (V : Set ℂ), e.geometricTo s → CutOff e s V →
    (0 : ℂ) ∉ V ∧ (∃ F, DiskMap F V) ∧ ∃ S ≤ s, (∀ z ∈ V, e.loss z = S) ∧
      (∀ t < S, V ⊆ e.exterior t) ∧ CutOff e S V

/-- Boundary points across which `psi` extends, with value on the circle and off the rest. -/
def good (e : PlaneRay) (F : ℂ → ℂ) (S t : ℝ) : Set ℂ :=
  {Z | Z ∈ circle ∧ ∃ (N : Set ℂ) (G : ℂ → ℂ), IsOpen N ∧ Z ∈ N ∧ DifferentiableOn ℂ G N ∧
    EqOn G (psi e F t) (N ∩ D) ∧ (∀ x ∈ N ∩ circle, G x ∈ circle) ∧ G Z ∉ rest e t S}

/-- The situation of the pieces `K2` to `K6`: the cut happens at the time `S` itself. -/
def AtCut (e : PlaneRay) (F : ℂ → ℂ) (S : ℝ) : Prop :=
  e.geometricTo S ∧ ∃ V, CutOff e S V ∧ DiskMap F V ∧ (∀ z ∈ V, e.loss z = S) ∧
    ∀ t < S, V ⊆ e.exterior t

/-- The rest of the path is a continuum in the closed disk, and boundary points off the later path
are good. -/
def K2 : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t : ℝ), AtCut e F S → t < S →
    IsCompact (rest e t S) ∧ IsConnected (rest e t S) ∧ rest e t S ⊆ closure D ∧
    (∀ y ∈ D, y ∈ rest e t S ↔ e.inv t (pt y) ∈ pt '' e.trace S) ∧
    ∀ Z ∈ circle, F Z ∉ e.η '' Icc t S → Z ∈ good e F S t

/-- Good points stay good until the cut. -/
def K3 : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t t' : ℝ), AtCut e F S → t ≤ t' → t' < S →
    good e F S t ⊆ good e F S t'

/-- The closing point is seen on a null set, and the set of points which are not good shrinks to a
null set. -/
def K4 : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S : ℝ), AtCut e F S →
    volume {u ∈ Ico 0 fullTurn | F (cis u) = e.η S} = 0 ∧
    Tendsto (fun t => volume {u ∈ Ico 0 fullTurn | cis u ∉ good e F S t}) (𝓝[<] S) (𝓝 0)

/-- The disk automorphism which brings `psi 0` to `0` and makes the derivative there positive. -/
def norm (e : PlaneRay) (F : ℂ → ℂ) (t : ℝ) (y : ℂ) : ℂ :=
  let a := psi e F t 0
  let d := deriv (psi e F t) 0
  conj d / (‖d‖ : ℂ) * ((y - a) / (1 - conj a * y))

/-- The normalized chart map. -/
def hmap (e : PlaneRay) (F : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ := norm e F t (psi e F t x)

/-- The normalized chart map tends to the identity near each point of the disk and each good point.
The last clause says that it covers the circle near such a point. -/
def K5 : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t₀ : ℝ), AtCut e F S → t₀ < S →
    ∀ Z ∈ D ∪ good e F S t₀, ∃ N ∈ 𝓝 Z,
      TendstoUniformlyOn (hmap e F) id (𝓝[<] S) (N ∩ D) ∧
      TendstoUniformlyOn (fun t => deriv (hmap e F t)) (fun _ => 1) (𝓝[<] S) (N ∩ D) ∧
      ∀ᶠ t in 𝓝[<] S, N ∩ D ⊆ hmap e F t '' D ∧
        ∀ y ∈ N ∩ circle, ∃ Z' ∈ good e F S t, Tendsto (hmap e F t) (𝓝[D] Z') (𝓝 y)

/-- The rest of the path shrinks to one point, the closing end. -/
def K6 : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S : ℝ), AtCut e F S →
    ∃ uP ∈ Ico 0 fullTurn, F (cis uP) = e.η S ∧
      (∀ Z ∈ circle, Z ≠ cis uP → ∃ t < S, Z ∈ good e F S t) ∧
      (∀ ε > 0, ∀ᶠ t in 𝓝[<] S, norm e F t '' rest e t S ⊆ Metric.ball (cis uP) ε) ∧
      Tendsto (fun t => norm e F t 0) (𝓝[<] S) (𝓝 (cis uP))

end IGBlueprint.PrintedIV.Cutoff
