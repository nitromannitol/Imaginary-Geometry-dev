import IGBlueprint.Lib.N11_4SchDefs

/-! # Node 11.4, the middle of a walk: the parts of `ChainPart`

* `BedStep` (almost every first walk): the wall of the pass has a bounded number of marks, and the flank tells its values.
* `ReadyStep` (geometry): a state is `Ready`.
* `NextStep` (paths): after a whole stroke and the way along the flank there is a state again.
* `IdleStep` (geometry): a walk which only follows the flank.
* `CodeStep` (Borel): the live points are an analytic set, with Borel states.
* `KerStep` (Borel): the laws of the strokes of a Borel family of states are a kernel.
* `WholeStep` (one chord): almost every stroke is whole; the whole strokes contain an analytic set of full measure.
* `RuleStep` (paths): the reference sees how the path goes on, and whether it is an arc.
* `BackStep` (paths): from the path the reference reads the last stroke.
* `LawPart` (strong Markov property, one environment): the arc is drawn by the rule.

`N11_4SchAsm` proves `ChainPart AdmUsedK i k p` from them. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Ready Stroke BorelPt Over strokeLaw)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open Strand (Based)

variable {A : Scheme}

/-- What is known of a strand. -/
structure Site (Φ : Strand A) (Dm : ℝ) : Prop where
  hk : ordinary Φ.k
  hp : Φ.p.valid
  one : Φ.p.one = none
  geo : Geo Φ
  big : 40 * Φ.L < Φ.D
  base₀ : Based Φ.p Φ.L A Φ.a Φ.J₀
  base₁ : Based Φ.p Φ.L A Φ.b Φ.J₁
  ok : Φ.OK Dm

/-- For all large `L`, all labels and all junctions there are constants `c` such that `P c` holds for all copies which are deep enough. -/
def Large (i : Bool) (k : ℝ) (p : Profile) {T : Type} (P : T → ∀ {A : Scheme}, Strand A → Prop) : Prop :=
  ordinary k → p.valid → p.one = none → ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction,
    Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side, ∃ (c : T) (Dm : ℝ), ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Site Φ Dm → P c Φ

/-- **The wall of the pass**: almost every first walk is in an analytic set of walks for which the wall has at most `n` marks and the values which are read
from the flank. For the first walk itself (`i = true`) it says nothing new. -/
def BedStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ordinary k → p.valid → p.one = none → ∃ (n : ℕ) (B : ℝ),
  Large i k p (T := Unit) fun _ _ Φ => ∃ G : Set (Curve × Curve), Ana G ∧ (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G) ∧
    ∀ x y w φ, (x, y) ∈ G → x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → BedOf Φ x y w φ → Bd Φ w φ n B x y

/-- **A state is ready.** -/
def ReadyStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := ℕ × ℝ) fun c _ Φ =>
  ∀ x y w φ u m z, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → Live Φ w φ x y u m z → Ready Φ c.1 c.2 z

/-- **After a whole stroke there is a state again.** `m'` is the path at the next start of a stroke. -/
def NextStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ u m z σ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → Live Φ w φ x y u m z →
    Stroke Φ z σ → Rests Φ w φ (way u (m.join σ)) → (Boxed Φ.i Φ.a Φ.u → N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way u (m.join σ))) →
    0 ≤ r₀ → fp (sd Φ) φ r₀ = σ.finish → Stop Φ w φ r₀ r₁ → fp (sd Φ) φ r₁ ∉ Φ.V Φ.b →
    let m' := (m.join σ).join (leg (sd Φ) φ r₀ r₁)
    Keep Φ y u m' → ∃ z', Live Φ w φ x y u m' z'

/-- **The first state at an end without a box.** -/
def FirstStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ¬Boxed Φ.i Φ.a Φ.u → ∀ x y w φ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ ∈ Φ.W Φ.a → (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ → fp (sd Φ) φ r₁ ∉ Φ.V Φ.b →
    let u := Φ.front (leg (sd Φ) φ 0 r₀)
    Keep Φ y u (leg (sd Φ) φ r₀ r₁) → ∃ z, Live Φ w φ x y u (leg (sd Φ) φ r₀ r₁) z

/-- **A walk which only follows the flank.** -/
def IdleStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := ℕ × ℝ) fun c _ Φ =>
  ¬Boxed Φ.i Φ.a Φ.u → ∀ x y w φ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ ∈ Φ.W Φ.a → (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ →
    let u := Φ.front (leg (sd Φ) φ 0 r₀)
    Over Φ y u (leg (sd Φ) φ r₀ r₁) → ∃ z, Ready Φ c.1 c.2 z ∧ z.μ = .idle ∧ z.x = x ∧ z.y = y ∧ z.u = u ∧ z.m = leg (sd Φ) φ r₀ r₁

/-- **The live points are an analytic set, with Borel states.** -/
def CodeStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (Dm : ℝ), Site Φ Dm → ∀ (n : ℕ) (B : ℝ) (G : Set (Curve × Curve)) (w : View → Wall)
  (φ : View → SphereMap) (f : View × Sph → Sph), Fam Φ n B G w φ f →
    Ana (liveS Φ G w φ) ∧ Ana (envS Φ G w φ) ∧ ∃ S : Env × Curve → Pt, (∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)) ∧ BorelPt (liveS Φ G w φ) S

/-- **The laws of the strokes are a kernel.** -/
def KerStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (Dm : ℝ), Site Φ Dm → ∀ (N₀ : ℕ) (B₀ : ℝ) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
  (V : Set Z) (S : Z → Pt), Ana V → BorelPt V S → (∀ z ∈ V, Ready Φ N₀ B₀ (S z) ∧ (S z).μ ≠ .idle) →
    ∃ St : Kernel Z Curve, IsFiniteKernel St ∧ ∀ z ∈ V, St z = strokeLaw Φ (S z)

/-- **Almost every stroke is whole.** -/
def WholeStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (Dm : ℝ), Site Φ Dm → ∀ (n : ℕ) (B : ℝ) (G : Set (Curve × Curve)) (w : View → Wall)
  (φ : View → SphereMap) (f : View × Sph → Sph), Fam Φ n B G w φ f → ∀ (N₀ : ℕ) (B₀ : ℝ) (V : Set (Env × Curve)) (S : Env × Curve → Pt), Ana V →
    BorelPt V S → (∀ z ∈ V, z.1.1 ∈ goodV Φ G ∧ LiveAt Φ w φ z (S z) ∧ Ready Φ N₀ B₀ (S z)) →
    ∃ Gs : Set ((Env × Curve) × Curve), Ana Gs ∧ (∀ q ∈ Gs, q.1 ∈ V ∧ Stroke Φ (S q.1) q.2 ∧ Whole Φ w φ q.1 q.2) ∧
      ∀ z ∈ V, ∀ᵐ σ ∂strokeLaw Φ (S z), (z, σ) ∈ Gs

/-- **The reference sees how the path goes on.** -/
def RuleStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ G w φ f, Fam Φ n B G w φ f → Ana (envS Φ G w φ) → ∃ (r : Rule Ref) (F : Set (Ref × Curve)), RuleOK Φ G w φ r F

/-- **From the path the reference reads the last stroke.** -/
def BackStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ G w φ f, Fam Φ n B G w φ f → Ana (envS Φ G w φ) → ∀ r F, RuleOK Φ G w φ r F →
    Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ ∃ j, Hist Φ r q.1 j q.2} ∧ ∃ b : N11_4Sdm.Back r, ∀ y ∈ envS Φ G w φ,
      (∀ j m, Hist Φ r y j m → b.cnt (see y, m) = j) ∧
      ∀ j m σ, Hist Φ r y j m → m.finish ∉ Φ.V Φ.b → Keep Φ (resY Φ.i y.1) y.2 m → Cut Φ (resX y.1) (resY Φ.i y.1) y.2 m σ →
        b.prv (see y, r.nx ((see y, m), σ)) = (m, σ)

/-- **The arc is drawn by the rule.** One environment: the strong Markov property at the second gate of a boxed end and at the start of every stroke. -/
def LawPart (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ G w φ f, Fam Φ n B G w φ f → ∀ (r : Rule Ref) (F : Set (Ref × Curve)) (hF : RuleOK Φ G w φ r F) (S : Env × Curve → Pt)
    (St : Kernel (Env × Curve) Curve) [IsFiniteKernel St], (∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)) →
    (∀ z ∈ ptS Φ G w φ r, St z = strokeLaw Φ (S z)) →
    (∀ y ∈ envS Φ G w φ, ∀ j, ∀ᵐ m ∂(r.pull see meas_see).run St j y, (∃ j', Hist Φ r y j' m) ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r)) →
    (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, (Φ.view x y, u) ∈ envS Φ G w φ) ∧
    ∃ N : ℕ, ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ
      ((r.pull see meas_see).tot St N (measurableSet_preimage ((meas_see.comp measurable_fst).prodMk measurable_snd) hF.mF)).comap
        (Prod.mk (Φ.view x y)) measurable_prodMk_left

end IGBlueprint.Lib.N11_4Sch
