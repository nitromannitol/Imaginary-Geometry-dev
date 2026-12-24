import IGBlueprint.Lib.N11_4SchPar

/-! # Node 11.4, the middle of a walk: `LawPart` cut into parts (words)

One environment: the middle `x`, the first walk `y`, the wall `w` and the chart `φ` of the pass (`Spot`); `wlk` is the law of the walk. No rule and no family
occurs in the parts.

* `EnvStep`: almost every walk which has crossed the gates has a first state.
* `DedStep`: the dead points of the flank are those where the wall is not positive.
* `FollowStep`: between two strokes the walk follows the flank; the strokes come in the order of the flank.
* `MarkStep μ`: the strong Markov property at the states of mode `μ`: `.fresh`, at the second gate of a boxed end, and `.launch`, at the start of a stroke.
* `FineStep`: the next stroke of a walk is a `Stroke`. `ProgStep`: in a walk of `Mid` there is a next stroke. `KeepStep`: the path up to the next start of a stroke is `Far`.

`LawPartA`: `LawPart` with three more hypotheses. `N11_4ShbRoot` proves `LawPartA i k p` from the parts, `N11_4ShbChn` proves `ChainPart` with it. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref Rule see meas_see Stroke strokeLaw ded wal wnd)
open IGBlueprint.Lib.N11_4Sdg (sd)
open IGBlueprint.Lib.N11_4Sdj (Before)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

variable {A : Scheme}

/-- One environment, with the wall and the chart of the pass. -/
structure Spot (Φ : Strand A) (n : ℕ) (B : ℝ) (x y : Curve) (w : Wall) (φ : SphereMap) : Prop where
  mid : x ∈ Φ.mids false
  bef : Before Φ y
  dum : Φ.i = true → y = default
  bd : Bd Φ w φ n B x y

/-- The law of the walk. -/
def wlk (Φ : Strand A) (w : Wall) (φ : SphereMap) : Measure Curve := (upLaw Φ.k (sd Φ) w).map fun c => c.map φ

/-- What `envS` asks of the crossing `u`. -/
structure Start (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) (u : Curve × Curve) : Prop where
  box : Boxed Φ.i Φ.a Φ.u → ∃ z, Live Φ w φ x y u (Curve.const u.1.finish) z
  free : ¬Boxed Φ.i Φ.a Φ.u → ∃ r : ℝ, 0 ≤ r ∧ fp (sd Φ) φ r ∈ Φ.W Φ.a ∧ (∀ q, 0 ≤ q → q < r → fp (sd Φ) φ q ∉ Φ.W Φ.a) ∧
    Φ.front (leg (sd Φ) φ 0 r) = u

/-- **The first state.** At a boxed end the first stroke is under way at the second gate (`Under` for `frs Φ`); at any other end the walk has followed the flank. -/
def EnvStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, Φ.Dep y c → Start Φ x y w φ (Φ.front c)

/-- **The dead points of the flank.** -/
def DedStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → ∀ r : ℝ, 0 < r → (fp (sd Φ) φ r ∈ ded Φ y ↔ w.val r ≤ 0)

/-- What `FollowStep` says of one environment. -/
structure Follows (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) : Prop where
  box : Boxed Φ.i Φ.a Φ.u → ∀ᵐ c ∂wlk Φ w φ, Φ.Dep y c → (way (Φ.front c) (Curve.const (Φ.front c).1.finish)).Prefix c
  free : ¬Boxed Φ.i Φ.a Φ.u → ∀ᵐ c ∂wlk Φ w φ, Φ.Dep y c → ∀ r₀ r₁, 0 ≤ r₀ → fp (sd Φ) φ r₀ ∈ Φ.W Φ.a →
    (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ → (way (Φ.front c) (leg (sd Φ) φ r₀ r₁)).Prefix c
  /-- after a stroke which has not ended at the gate of the other box -/
  aft : ∀ᵐ c ∂wlk Φ w φ, ∀ u m z σ r₀ r₁, Live Φ w φ x y u m z → Stroke Φ z σ → (way u (m.join σ)).Prefix c → σ.finish ∉ Φ.V Φ.b →
    0 ≤ r₀ → fp (sd Φ) φ r₀ = σ.finish → Stop Φ w φ r₀ r₁ → (way u ((m.join σ).join (leg (sd Φ) φ r₀ r₁))).Prefix c
  /-- a stroke ends further along the flank than it starts -/
  ord : ∀ u m z σ r r₀, Live Φ w φ x y u m z → z.μ = .launch → Stroke Φ z σ → 0 ≤ r → fp (sd Φ) φ r = m.finish → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ = σ.finish → r < r₀

/-- **Between the strokes.** -/
def FollowStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → Follows Φ x y w φ

/-- **The strong Markov property at the states of mode `μ`.** `S` is any Borel set of points `(u, m)` with a state `Z`, such that a walk comes through one of
them at most; `Λ` is the law of this point. Then the walk goes on with a stroke of the law `strokeLaw`, or with none. All sets of walks are measured with the
outer measure, their measurability (up to null sets) is a part of the claim. -/
def MarkStep (μ : Mode) (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → ∀ (S : Set ((Curve × Curve) × Curve)) (Z : (Curve × Curve) × Curve → Pt) (St : Kernel ((Curve × Curve) × Curve) Curve)
    (Λ : Measure ((Curve × Curve) × Curve)), IsFiniteKernel St → IsFiniteMeasure Λ → MeasurableSet S →
    (∀ q ∈ S, Live Φ w φ x y q.1 q.2 (Z q) ∧ (Z q).μ = μ ∧ St q = strokeLaw Φ (Z q)) →
    (∀ᵐ c ∂wlk Φ w φ, ∀ m m', (Φ.front c, m) ∈ S → (way (Φ.front c) m).Prefix c → (Φ.front c, m') ∈ S → (way (Φ.front c) m').Prefix c → m = m') →
    (∀ E : Set ((Curve × Curve) × Curve), MeasurableSet E →
      wlk Φ w φ {c | Φ.Dep y c ∧ ∃ m, (Φ.front c, m) ∈ S ∩ E ∧ (way (Φ.front c) m).Prefix c} = Λ (S ∩ E)) →
    ∀ E : Set (((Curve × Curve) × Curve) × Curve), MeasurableSet E →
      wlk Φ w φ {c | Φ.Dep y c ∧ ∃ m σ, (Φ.front c, m) ∈ S ∧ Stroke Φ (Z (Φ.front c, m)) σ ∧ (way (Φ.front c) (m.join σ)).Prefix c ∧ ((Φ.front c, m), σ) ∈ E} =
        ∫⁻ q in S, St q {σ | (q, σ) ∈ E} ∂Λ

/-- **The next stroke of a walk is a stroke of the chord**: it is the picture of a fine stage and stays in the domain. -/
def FineStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, ∀ m z σ, Live Φ w φ x y (Φ.front c) m z → Cut Φ x y (Φ.front c) m σ →
    (way (Φ.front c) (m.join σ)).Prefix c → Stroke Φ z σ

/-- **A walk of `Mid` has a next stroke**: the piece up to the first gate of the other box, or to the first dead point of the flank. -/
def ProgStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, Φ.Mid y c → ∀ m z, Live Φ w φ x y (Φ.front c) m z → m.Prefix (Φ.arc c) →
    ∃ σ, Cut Φ x y (Φ.front c) m σ ∧ (m.join σ).Prefix (Φ.arc c)

/-- **The path of a walk of `Mid` up to the next start of a stroke** is `Far`. Before it the walk has followed the flank, from the end of a stroke, or from the
gate at the first end. -/
def KeepStep (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, Φ.Mid y c → ∀ m r₀ r₁, m.Prefix (Φ.arc c) → m.finish = fp (sd Φ) φ r₁ → 0 ≤ r₀ → Stop Φ w φ r₀ r₁ →
    fp (sd Φ) φ r₁ ∉ Φ.V Φ.b → (¬Boxed Φ.i Φ.a Φ.u ∧ fp (sd Φ) φ r₀ ∈ Φ.W Φ.a ∨ fp (sd Φ) φ r₀ ∈ ded Φ y ∧ fp (sd Φ) φ r₀ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) →
    Far Φ y (Φ.front c) m

/-- **The arc is drawn by the rule.** One environment: the strong Markov property at the second gate of a boxed end and at the start of every stroke.

The words of `N11_4Sch.LawPart`, with three more facts for its use, which `chain_of` has at hand: the paths after `j` strokes are an analytic set, so are the live
points, and almost every path of `run St j` has `j` strokes (in `LawPart`: some number of strokes). -/
def LawPartA (i : Bool) (k : ℝ) (p : Profile) : Prop := ∀ (n : ℕ) (B : ℝ), Large i k p (T := Unit) fun _ _ Φ =>
  ∀ G w φ f, Fam Φ n B G w φ f → ∀ (r : Rule Ref) (F : Set (Ref × Curve)) (hF : RuleOK Φ G w φ r F) (S : Env × Curve → Pt)
    (St : Kernel (Env × Curve) Curve) [IsFiniteKernel St], (∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)) →
    (∀ z ∈ ptS Φ G w φ r, St z = strokeLaw Φ (S z)) →
    (∀ j, Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ Hist Φ r q.1 j q.2}) → Ana (ptS Φ G w φ r) →
    (∀ y ∈ envS Φ G w φ, ∀ j, ∀ᵐ m ∂(r.pull see meas_see).run St j y, Hist Φ r y j m ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r)) →
    (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, (Φ.view x y, u) ∈ envS Φ G w φ) ∧
    ∃ N : ℕ, ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ
      ((r.pull see meas_see).tot St N (measurableSet_preimage ((meas_see.comp measurable_fst).prodMk measurable_snd) hF.mF)).comap
        (Prod.mk (Φ.view x y)) measurable_prodMk_left

/-- The parts of `LawPartA`. -/
structure Parts (i : Bool) (k : ℝ) (p : Profile) : Prop where
  env : EnvStep i k p
  ded : DedStep i k p
  follow : FollowStep i k p
  fresh : MarkStep .fresh i k p
  launch : MarkStep .launch i k p
  fine : FineStep i k p
  prog : ProgStep i k p
  keep : KeepStep i k p

end IGBlueprint.Lib.N11_4Shb
