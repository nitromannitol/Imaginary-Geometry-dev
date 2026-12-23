import IGBlueprint.Lib.N72_8FinTsnRp2
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N42_1FinFit
import IGBlueprint.Lib.N72_4FinText

/-!
# Node 72.8, `TurnSeenT`: the parts (U8TS, round 4)

Samples are (word, stage, field). A set of samples is `FullS` if it is Borel and has full measure for each ready word.
* `TurnLaw` (5.3, one legal word): the path of the field `h`, the path of `h - d`, and the pockets on the right of the first one.
* `CutSample` (the walk of the lap): at a cut inside a strand the rest of the strand is a sample of a given full set, in the slit chart.
* `TubePartner` (law): a sample has, for each tube chart and each fixed word of countable lists, a partner field in given full sets, equal to its field on a window.
* `LocalGo` (one full set of samples, then not random): two samples whose fields agree through a chart, and whose paths agree up to a time, go on together.
* `TubeExists` (plane geometry): countably many tube charts are enough for all compact sets.
* `TurnPlane` (plane): a stage on the right of the lap is the turned path of a partner, near the landing.
* `TurnCone` (cone): from `CutAtT` to the plane and back. `SeenReal`: from a sample which runs along the bank through a real landing to `Seen`. `LandMark`: no mark there.
The assembly is in `N72_8FinTsnAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- Word, stage, field. -/
abbrev StS := Word × (Stage × HField)

/-- A Borel set of samples which has full measure for every ready word. -/
def FullS (k : ℝ) (E : Set StS) : Prop := MeasurableSet E ∧ ∀ w : Word, w.ready → ∀ᵐ z ∂coupled k w, (w, z) ∈ E

/-! ### 1. The turned path (5.3) -/

/-- The word of the field `h - d`, if `w` is the word of `h`. -/
def low (k d : ℝ) (w : Word) : Word := ⟨(0, d / lam k) :: w.left, (0, -(d / lam k)) :: w.right⟩

/-- The fields `h` for which the path `XL` of `h` and the path `XR` of `h - d` are samples of `E`, and in each pocket of `XL` on its right the piece of `XR` is, in some chart
of this pocket, the path of a sample of `E`. (In some chart: `E` need not be invariant under scaling.) -/
def turnSet (E : Set StS) (k d : ℝ) (w : Word) : Set HField := {h | ∃ XL XR : Stage,
  (w, (XL, h)) ∈ E ∧ (low k d w, (XR, shift h (-d))) ∈ E ∧ XL.path.Simple ∧ halfChord XL.path ∧ XR.path.Simple ∧ halfChord XR.path ∧
  ∀ P : Pocket, P.ofChord XL.path → P.side = .right → ∃ P' : Pocket, P'.ofChord XL.path ∧ P'.side = .right ∧ P'.dom = P.dom ∧ P'.follows XR.path ∧
    ∃ (v : Word) (XP : Stage), P'.readsWord (low k d w) v (d / lam k - 2) ∧ v.ready ∧ XP.path = P'.branch XR.path ∧ (v, (XP, P'.inPocket k (shift h (-d)))) ∈ E}

def TurnLaw : Prop := ∀ k, flowing k → ∀ E, FullS k E → ∀ d, 0 < d → d < 2 * lam k → ∀ w : Word, w.legal → (low k d w).legal →
  ∀ᵐ h ∂w.field k, h ∈ turnSet E k d w

/-! ### 2. The lap beyond a cut -/

/-- **The rest of the strand beyond the cut `v` of the curve `R`** (one strand from `s₀` to `s₁`), in the slit chart `Z` with the argument `α`: the sample `(w, X, h)`, with the clock
`κ`. On the right side of the strand, and at the points of the line off the past, the word has the right heights. -/
structure Rest (k : ℝ) (b : Steps) (G : HField) (R : Curve) (θ s₀ v s₁ : ℝ) (Z : SphereMap) (α : ℂ → ℝ) (w : Word) (X : Stage) (h : HField) (κ : ℝ → ℝ) : Prop where
  chart : ChordChart Z (Z '' half) (R.run v) pole
  comp : IsComp (half \ (R.part 0 v).trace) (Z '' half)
  lift : Lift H (localCoord Z) α
  fld : h = shift (coordField hWin (localCoord Z) α (chi k) G) (θ * chi k)
  simple : R.Simple
  opening : openingWord w = Word.adjacent 0 0
  zero : κ v = 0
  cont : ContinuousOn κ (Ico v s₁)
  mono : StrictMonoOn κ (Ico v s₁)
  maps : MapsTo κ (Ico v s₁) (Ico 0 1)
  run : ∀ o ∈ Ico v s₁, Z (X.path.run (κ o)) = R.run o
  flank : ∀ y > 0, (∀ y' ∈ Ioc 0 y, Z (realPt y') ∈ R.run '' Ioo s₀ v) → ∀ y' ∈ Ioo 0 y, y' ∉ w.marks ∧ w.heights k y' = lam k
  circ : ∀ y y' : ℝ, Z (realPt y) = realPt y' → y' ∉ b.changes → realPt y' ∉ (R.part 0 v).trace →
    y ∉ w.marks ∧ w.heights k y = b.value y' + θ * chi k ∧ Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0)
  miss : ∀ o ∈ Ioo v s₁, ∀ y ∈ b.changes, R.run o ≠ realPt y

/-- **The test**: at each cut (two closed rational balls) inside a strand of the last turns the rest of the strand is a sample of `E`. -/
def cutTest (E : Set StS) (k : ℝ) : WalkTests := fun b u => {G |
  let R := (Outward.result k b u G).state.past
  ∀ n < u.length, ∀ θ : ℝ, (∀ i ∈ u.drop n, i.θ = θ) → ∀ c ∈ unitInterval, R.part 0 c = (Outward.result k b (u.take n) G).state.past →
    ∀ v ∈ Ioo c 1, R.run v ∈ half → (∃ (m₀ e₀ ρ₀ m e ρ : ℚ) (o₀ : ℝ),
      IsLeast {o : ℝ | value (R.run o) ∈ closedBall ((m₀ : ℂ) + (e₀ : ℂ) * Complex.I) ρ₀} o₀ ∧
      IsLeast {o : ℝ | o₀ ≤ o ∧ value (R.run o) ∈ closedBall ((m : ℂ) + (e : ℂ) * Complex.I) ρ} v) →
    ∀ j : ℕ, ∀ s₀ ∈ Ico (0 : ℝ) v, ∀ s₁ ∈ Ioc v 1, (Outward.atStage k b u G j).state.past = R.part 0 s₀ →
      (Outward.atStage k b u G (j + 1)).state.past = R.part 0 s₁ →
        ∃ Z α w X h κ, (w, (X, h)) ∈ E ∧ Rest k b G R θ s₀ v s₁ Z α w X h κ}

def CutSample : Prop := ∀ k, flowing k → ∀ E, FullS k E → Full k (cutTest E k)

/-! ### 3. Tube charts and partners -/

/-- A chart of a part of the half-plane, its argument, the real points which go to real points, and a window. -/
structure Tube where
  ψ : ℂ → ℂ
  β : ℂ → ℝ
  J : Set ℝ
  V : Window

/-- The chart `ψ` maps the half-plane into itself and the real points in `J` to real points, with their order; the root is kept. The other real points go to the open half-plane, but for
finitely many. The window `V` is bounded, has a half disc at the root, and meets the line in `J` only. -/
structure Tube.Good (τ : Tube) : Prop where
  diff : DifferentiableOn ℂ τ.ψ H
  maps : MapsTo τ.ψ H H
  lift : Lift H τ.ψ τ.β
  opn : IsOpen τ.J
  mem : (0 : ℝ) ∈ τ.J
  zero : τ.ψ 0 = 0
  real : ∀ x ∈ τ.J, (τ.ψ x).im = 0 ∧ Tendsto τ.β (𝓝[H] (x : ℂ)) (𝓝 0)
  mono : StrictMonoOn (fun x : ℝ => (τ.ψ x).re) τ.J
  ext : ∃ F : SphereMap, ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧ (∀ z : ℂ, 0 ≤ z.im → F (pt z) = pt (τ.ψ z)) ∧ F pole ∈ half
  wall : {x : ℝ | x ∉ τ.J ∧ τ.ψ x ∉ H}.Finite
  reg : IsRegion (points τ.V)
  up : points τ.V ⊆ H
  bdd : IsCompact (closure (points τ.V))
  flat : ∀ x : ℝ, (x : ℂ) ∈ closure (points τ.V) → x ∈ τ.J
  root : ∃ r > 0, halfDisk r ⊆ points τ.V

/-- The word `v` in the tube has the heights of the word `w`, near the real points of the window. -/
def Matched (k : ℝ) (τ : Tube) (v w : Word) : Prop :=
  ∀ x : ℝ, (x : ℂ) ∈ closure (points τ.V) → ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), t ≠ 0 →
    t ∉ v.marks ∧ (τ.ψ t).re ∉ w.marks ∧ v.heights k t = w.heights k (τ.ψ t).re

/-- **Partners**: for countably many tubes and words, and full sets `A v` of fields chosen before. -/
def TubePartner : Prop := ∀ k, flowing k → ∀ 𝒯 : Set Tube, 𝒯.Countable → (∀ τ ∈ 𝒯, τ.Good) → ∀ 𝒲 : Set Word, 𝒲.Countable → (∀ v ∈ 𝒲, v.ready) →
  ∀ A : Word → Set HField, (∀ v ∈ 𝒲, ∀ᵐ h ∂v.field k, h ∈ A v) → ∃ E, FullS k E ∧ ∀ w X h, (w, (X, h)) ∈ E → ∀ τ ∈ 𝒯, ∀ v ∈ 𝒲, Matched k τ v w →
    ∃ h' ∈ A v, restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h

/-- **Countably many tubes are enough**: a compact connected set `S` of the closed half-plane which has the root and does not separate the plane, in an open set `N`, has a tube in `N`
whose window covers a neighbourhood of `S`. -/
def TubeExists : Prop := ∃ 𝒯 : Set Tube, 𝒯.Countable ∧ (∀ τ ∈ 𝒯, τ.Good) ∧
  ∀ S N : Set ℂ, IsCompact S → IsConnected S → (0 : ℂ) ∈ S → S ⊆ {z | 0 ≤ z.im} → IsConnected Sᶜ → IsOpen N → S ⊆ N → ∃ τ ∈ 𝒯,
    (∀ z : ℂ, 0 ≤ z.im → τ.ψ z ∈ N) ∧ ∃ M : Set ℂ, IsOpen M ∧ S ⊆ M ∧ M ∩ H ⊆ τ.ψ '' points τ.V ∧
      ∀ x : ℝ, (x : ℂ) ∈ M → ∃ y ∈ τ.J, τ.ψ y = x ∧ ∃ r > 0, H ∩ ball (y : ℂ) r ⊆ points τ.V

/-! ### 4. Two samples go on together -/

/-- The path of `Y` follows the path of `X` through the map `Φ` at the times in `I`, with the clock `σ`; the points of `X` are in `W`. -/
def Fol (Φ : ℂ → ℂ) (W : Set ℂ) (X Y : Stage) (σ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn σ I ∧ StrictMonoOn σ I ∧ MapsTo σ I (Ico 0 1) ∧ ∀ u ∈ I, ∃ z ∈ W, X.path.run u = pt z ∧ Y.path.run (σ u) = pt (Φ z)

/-- The chart `Φ` takes the open set `W` of the half-plane into the half-plane, and real points in `J` to real points, on the same side of the root. In it the field `g` is the field `h`,
and no real point in `J` other than the root is a mark. -/
structure Match (k : ℝ) (w v : Word) (g h : HField) (Φ : ℂ → ℂ) (a : ℂ → ℝ) (W : Set ℂ) (J : Set ℝ) : Prop where
  opn : IsOpen W
  up : W ⊆ H
  diff : DifferentiableOn ℂ Φ W
  inj : InjOn Φ (W ∪ Complex.ofReal '' J)
  maps : MapsTo Φ W H
  lift : Lift W Φ a
  fld : restrictField (win W) g = coordField (win W) Φ a (chi k) h
  nhd : ∀ x ∈ J, ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ W ∧ Ioo (x - r) (x + r) ⊆ J
  cont : ContinuousOn Φ (W ∪ Complex.ofReal '' J)
  real : ∀ x ∈ J, (Φ x).im = 0 ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0) ∧ (0 < x ↔ 0 < (Φ x).re) ∧ (x < 0 ↔ (Φ x).re < 0)
  marks : ∀ x ∈ J, x ≠ 0 → x ∉ w.marks ∧ (Φ x).re ∉ v.marks

/-- **One full set of samples** in which paths of fields which agree in a chart start together at a common root, and go on together at each time up to which they agree. -/
def LocalGo : Prop := ∀ k, flowing k → ∃ E, FullS k E ∧ ∀ w v X Y g h, (w, (X, g)) ∈ E → (v, (Y, h)) ∈ E → ∀ Φ a W J, Match k w v g h Φ a W J →
  ((0 : ℝ) ∈ J → Φ 0 = 0 → openingWord w = openingWord v → ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 o)) ∧
  ∀ o ∈ Ioo (0 : ℝ) 1, ∀ o₁ ∈ Ioo (0 : ℝ) o, ∀ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc o₁ o) →
    ∃ o₂ ∈ Ioo o 1, ∃ σ', EqOn σ' σ (Icc o₁ o) ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ' (Icc o₁ o₂)

/-! ### 5. The stage on the right of the lap, in the plane -/

/-- **A sample runs along the curve `A` through a real point, at the time `t`**: analogue of `Goi.Ride` at the line. The path of `(w, X, h)` is at `x₀ ≠ 0` at the time `κ t`; on the
half disc of radius `ρ` about `x₀` the chart `Φ` goes into the window `W`, real points go to real points, and `h` is the field `g` there. -/
structure RealRide (k : ℝ) {W : Window} (g : Fld W) (A : ℝ → ℂ) (t : ℝ) (w : Word) (X : Stage) (h : HField) (Φ : ℂ → ℂ) (a : ℂ → ℝ) (a₀ x₀ ρ ε : ℝ) (κ : ℝ → ℝ) : Prop where
  rad : 0 < ρ
  eps : 0 < ε
  root : ρ < |x₀|
  cont : ContinuousOn Φ ({z | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ)
  inj : InjOn Φ ({z | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ)
  diff : DifferentiableOn ℂ Φ (H ∩ ball (x₀ : ℂ) ρ)
  maps : MapsTo Φ (H ∩ ball (x₀ : ℂ) ρ) (points W)
  lift : Lift (H ∩ ball (x₀ : ℂ) ρ) Φ a
  real : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), (Φ x).im = 0 ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 a₀) ∧ x ∉ w.marks
  fld : restrictField (win (H ∩ ball (x₀ : ℂ) ρ)) h = coordField (win (H ∩ ball (x₀ : ℂ) ρ)) Φ a (chi k) g
  clk : ContinuousOn κ (Icc (t - ε) (t + ε))
  mono : StrictMonoOn κ (Icc (t - ε) (t + ε))
  mem : MapsTo κ (Icc (t - ε) (t + ε)) (Ioo 0 1)
  at_ : X.path.run (κ t) = realPt x₀
  run : ∀ o ∈ Icc (t - ε) (t + ε), ∃ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ, X.path.run (κ o) = pt z ∧ A o = Φ z

/-- **The stage `(w, Y, g)` stands on the right of the lap `(w₁, X₁, h)`** at its root. The chart `Γ` takes the half disc of radius `r` to the right side of the lap; there `g` is
`h - d`. The base ahead (`x < 0`) goes to the lap up to the time `T₁`, with the clock `ν`, and the base behind to the real points `> 0`, which have the height of the flank.
Up to the time `t₁` the stage is in a smaller half disc, and at the time `t` it is at a point `y₀` of the base ahead which goes to a real point. Near the real points of the lap the word `w₁` has
one height, of the list `ℋ`. -/
structure CapSlit (k d : ℝ) (ℋ : Set ℝ) (w₁ : Word) (X₁ : Stage) (h : HField) (w : Word) (Y : Stage) (g : HField) (Γ : ℂ → ℂ) (a : ℂ → ℝ) (r q T₁ t t₁ y₀ : ℝ) (ν : ℝ → ℝ) :
    Prop where
  rad : 0 < r
  opening : openingWord w₁ = Word.adjacent 0 0
  low : -2 < q
  fwd : OpenReading w .left (Ioo (-r) 0) q
  back : OpenReading w .right (Ioo 0 r) (-2 - q)
  cont : ContinuousOn Γ {z | 0 ≤ z.im ∧ ‖z‖ < r}
  inj : InjOn Γ {z | 0 ≤ z.im ∧ ‖z‖ < r}
  diff : DifferentiableOn ℂ Γ (halfDisk r)
  maps : MapsTo Γ (halfDisk r) H
  lift : Lift (halfDisk r) Γ a
  fld : restrictField (hCap r) g = coordField (hCap r) Γ a (chi k) (shift h (-d))
  zero : Γ 0 = 0
  time : T₁ ∈ Ioo (0 : ℝ) 1
  off : ∀ z ∈ halfDisk r, ∀ o ∈ Icc 0 T₁, X₁.path.run o ≠ pt (Γ z)
  behind : ∀ x ∈ Ioo 0 r, (Γ x).im = 0 ∧ 0 < (Γ x).re ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0) ∧ ∀ y ∈ Ioc 0 (Γ x).re, y ∉ w₁.marks ∧ w₁.heights k y = lam k
  clk : ContinuousOn ν (Ioc (-r) 0)
  anti : StrictAntiOn ν (Ioc (-r) 0)
  start : ν 0 = 0
  onto : ν '' Ioo (-r) 0 = Ioo 0 T₁
  ahead : ∀ x ∈ Ioo (-r) 0, X₁.path.run (ν x) = pt (Γ x)
  circ : ∀ o ∈ Ioo 0 T₁, ∀ y : ℝ, X₁.path.run o = realPt y → ∃ δ > 0, ∃ η ∈ ℋ, ∀ y' ∈ Ioo (y - δ) (y + δ), y' ∉ w₁.marks ∧ w₁.heights k y' = η
  stay : 0 < t ∧ t < t₁ ∧ t₁ < 1 ∧ ∃ ρ ∈ Ioo 0 r, ∀ o ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ Y.path.run o = pt z
  land : y₀ ∈ Ioo (-r) 0 ∧ Y.path.run t = realPt y₀ ∧ (Γ y₀).im = 0

/-- **The turned path in the plane.** `E₀`: the samples which are wanted for the turned path. The lists `ℋ` of heights and `𝒟` of gaps are chosen before. -/
def TurnPlane : Prop := TurnLaw → TubePartner → LocalGo → TubeExists → ∀ k, flowing k → ∀ E₀, FullS k E₀ → ∀ ℋ 𝒟 : Set ℝ, ℋ.Countable → 𝒟.Countable →
  ∃ E, FullS k E ∧ ∀ w₁ X₁ h w Y g, (w₁, (X₁, h)) ∈ E → (w, (Y, g)) ∈ E → ∀ d ∈ 𝒟, 0 < d → d < 2 * lam k →
    ∀ Γ a r q T₁ t t₁ y₀ ν, CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν →
      ∃ w' X' h', (w', (X', h')) ∈ E₀ ∧ ∃ Φ a' x₀ ρ ε κ, Φ x₀ = Γ y₀ ∧
        RealRide k (W := hWin) (shift h (-d)) (fun o => Γ (value (Y.path.run o))) t w' X' h' Φ a' 0 x₀ ρ ε κ

/-! ### 6. The cone -/

/-- A sample of `E` runs along the curve `X` through its time `t`, in the field of the banks of the side `s`. -/
def RideAt (p : ConeProfile) (E : Set StS) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  ∃ W : Window, points W ⊆ H ∧ InjOn (localCoord coneProjection) (points W) ∧ ∃ w Y h, (w, (Y, h)) ∈ E ∧ ∃ Φ a a₀ x₀ ρ ε κ,
    RealRide (dual p.K) (shift (Goi.plane p x W) (s.θ * chi (dual p.K))) (fun o => value (X.run o)) t w Y h Φ a a₀ x₀ ρ ε κ

/-- **From the cone to the plane and back**: the lists come from the profile; the stage and the lap are samples of `E`, and stand as in `CapSlit`; a turned path of `E₀` in the plane
gives one along the bank. -/
def TurnCone : Prop := ∀ p, Fit p → ∃ ℋ 𝒟 : Set ℝ, ℋ.Countable ∧ 𝒟.Countable ∧ ∀ E, FullS (dual p.K) E → ∀ S : WalkTests, Full (dual p.K) S →
  (∀ b u, S b u ⊆ cutTest E (dual p.K) b u) → AtCur p S fun x d => ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False →
    (∀ z : ℝ, (banks p x s).run t = realPt z → ¬p.realMark z) → ∀ w Y g, (w, (Y, g)) ∈ E → ∀ e : ℕ → ℝ, CutAtT p S x d s (banks p x s) t ⟨w, e, g, Y⟩ →
      ∃ w₁ X₁ h, (w₁, (X₁, h)) ∈ E ∧ ∃ gp ∈ 𝒟, 0 < gp ∧ gp < 2 * lam (dual p.K) ∧ ∃ Γ a r q T₁ t₀ t₁ y₀ ν,
        CapSlit (dual p.K) gp ℋ w₁ X₁ h w Y g Γ a r q T₁ t₀ t₁ y₀ ν ∧
        ∀ E₀ : Set StS, (∃ w' X' h', (w', (X', h')) ∈ E₀ ∧ ∃ Φ a' x₀ ρ ε κ, Φ x₀ = Γ y₀ ∧
          RealRide (dual p.K) (W := hWin) (shift h (-gp)) (fun o => Γ (value (Y.path.run o))) t₀ w' X' h' Φ a' 0 x₀ ρ ε κ) → RideAt p E₀ x s (banks p x s) t

/-- **A sample which runs along the bank through a real landing gives a clear walk there**: restart it shortly before the landing, take a tube along the path, and a partner in `S'`. -/
def SeenReal : Prop := TubePartner → LocalGo → TubeExists → ∀ p, Fit p → ∀ S' : WalkTests, Full (dual p.K) S' → ∃ E, FullS (dual p.K) E ∧
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d => ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False →
    (∀ z : ℝ, (banks p x s).run t = realPt z → ¬p.realMark z) → RideAt p E x s (banks p x s) t → Seen p S' x s (banks p x s) t

/-- **No real landing is at a mark.** -/
def LandMark : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d => ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False →
  ∀ z : ℝ, (banks p x s).run t = realPt z → ¬p.realMark z

end IGBlueprint.Lib.N72_8Fin.Tsn
