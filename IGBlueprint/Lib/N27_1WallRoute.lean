import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1WallTube
import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1Law

/-! Node 27.1 (board draft, igc-c2): **the Part A premise assembly.**

`WallRoute k` states what is left of Part A (small `WallTrial`), as explicit Lean statements, on top of
the proved field route `Route.wallTrial_of_fieldRoute_ae`. For each side `e` and `0 < δ ≤ 2` it asks for:

* a conditioning variable `F`, a prefix decoder `X`, a conditioning event `A` of positive mass and a
  measurable prefix event `B`;
* `DecodedWall` (I-e): almost surely on `X ∈ B`, the ray has range in `B(0,2)` (e1), lands at a point
  of `(-δ, δ)` (e3), and carries the tube data of `WallTube` (e4). The tube data are the contact turn
  `s` at the target (I-c(map)) and the F06 secant calibration (F06-cal, cut to ig-astra-b).
  Freshness (e2) is not asked for; it is proved a.s. (`WallAE`);
* `SliceChart` for every Given kernel, almost surely on `F ∈ A`:
  - (I-b) the slice field on a window `V` is the GFF with a harmonic mean `m`;
  - (I-c(map)) a corridor chart `f : H → D ⊆ V`, a lift `a`, the observation window, collar limits
    outside `V`, and boundary limits of `m ∘ f` and `a` matching the word heights (`CorridorPlace`);
  - (I-d) step decoders for both prefix sequences (the ray side carries W1, CandidateRep; the chordal
    side carries W3, the 24.3 coupling, through (G2-id));
  - (I-f) chordal positivity of the decoded event under `paired k w` (n5_4 for the wall word).

`wallTrial_of_wallRoute`: H22 + H23 + `flowing k` + `WallRoute k` give the small wall trials.
`n27_1_of_wallRoute`: with `CollarRef k` (Part B; its residue is S4a and S5) this gives `Goal k`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace WallAssembly

/-- **(I-e) The decoded event gives the wall data.** Almost surely on `X ∈ B`: a landing point
`x ∈ J` with `|x| < 2`, range in `B(0,2)`, landing at `x`, and the tube data of
`WallTube.ae_mem_wallSet_of_tube` (contact turn `e.select (-1) 1` at the target; carried secants
tending to the chordal secant plus `Δ` plus `e.select 1 0` turns). -/
def DecodedWall (k : ℝ) (e : Side) (J : Set ℝ)
    (X : MaxPair (around hWin Complex.I) → ℕ → Curve) (B : Set (ℕ → Curve)) : Prop :=
  ∀ᵐ y ∂wallLaw k e, X y ∈ B → ∃ x ∈ J, |x| < 2 ∧
    Ray.rangeAt hWin Complex.I y.1 ⊆ Metric.ball 0 2 ∧
    Ray.lands hWin Complex.I y.1 (realPt x) ∧
    ∃ (x' : ℝ) (c : ℝ → ℂ) (Δ : ℝ → ℝ),
      Tendsto (Passage.ray hWin Complex.I y.1 k 0).pos
        (late (Passage.ray hWin Complex.I y.1 k 0).I) (𝓝 (x : ℂ)) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        (Passage.ray hWin Complex.I y.1 k 0).pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H) ∧
      Tendsto Δ (late (Passage.ray hWin Complex.I y.1 k 0).I)
        (𝓝 ((e.select (-1 : ℤ) 1 : ℤ) * fullTurn)) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I, ∃ n : ℤ,
        ((x : ℂ) - (Passage.ray hWin Complex.I y.1 k 0).pos u).arg =
          ((x' : ℂ) - c u).arg + Δ u + n * fullTurn) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        Tendsto ((Passage.ray hWin Complex.I y.1 k 0).arg u)
          (late (Passage.ray hWin Complex.I y.1 k 0).I)
          (𝓝 (((x' : ℂ) - c u).arg + Δ u + (e.select (1 : ℤ) 0 : ℤ) * fullTurn)))

/-- **One slice of the field route, with the corridor given by a chart.** `L` is the slice law of
(field, prefix sequence). -/
def SliceChart (k : ℝ) (B : Set (ℕ → Curve))
    (L : Measure (Fld (around hWin Complex.I) × (ℕ → Curve))) : Prop :=
  ∃ (V : Window) (m : ℂ → ℝ) (R : Fld (around hWin Complex.I) × (ℕ → Curve) → Fld V)
    (obs : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) (D : Set ℂ) (x y : ℝ) (w : Word)
    (Φ₀ : Fld obs → Curve) (Φ : ℕ → Fld obs × Curve → Curve) (X₂ : Curve × HField → ℕ → Curve),
    -- (I-b) the slice field
    Measurable R ∧ L.map R = gffLaw V m ∧ Harmonic (points V) m ∧
    -- (I-c(map)) the corridor chart
    Greenian V ∧ SupercriticalConformalCovariance.IsConformalBijection f IGBlueprint.H D ∧
    D ⊆ points V ∧ Lift IGBlueprint.H f a ∧
    IsRegion (points obs) ∧ IsCompact (closure (points obs)) ∧ points obs ⊆ IGBlueprint.H ∧
    x ≠ y ∧ x ∈ interior (Corridor.mk hWin obs x y f a).contacts ∧
    y ∈ interior (Corridor.mk hWin obs x y f a).contacts ∧
    (∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u - r) (u + r), ∃ q' ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q')) ∧
    (∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r > 0, ∀ t ∈ Ioo (u - r) (u + r),
      ∃ M A : ℝ, Tendsto (fun z => m (f z)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 M) ∧
        Tendsto a (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 A) ∧
        t ∉ w.marks ∧ w.heights k t = M - chi k * A) ∧
    -- (I-d) step decoders
    w.ordered ∧ Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
    (∀ᵐ z ∂L, z.2 0 = Φ₀ (coordField obs f a (chi k) (R z))) ∧
    (∀ n, ∀ᵐ z ∂L, z.2 (n + 1) = Φ n (coordField obs f a (chi k) (R z), z.2 n)) ∧
    (∀ᵐ z ∂paired k w, X₂ z 0 = Φ₀ (restrictField obs z.2)) ∧
    (∀ n, ∀ᵐ z ∂paired k w, X₂ z (n + 1) = Φ n (restrictField obs z.2, X₂ z n)) ∧
    -- (I-f) chordal positivity
    0 < paired k w (X₂ ⁻¹' B)

/-- **The Part A premise.** -/
def WallRoute (k : ℝ) : Prop :=
  ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 →
    ∃ (Y : Type) (_ : MeasurableSpace Y) (F : MaxPair (around hWin Complex.I) → Y)
      (X : MaxPair (around hWin Complex.I) → ℕ → Curve) (A : Set Y) (B : Set (ℕ → Curve)),
      Measurable F ∧ Measurable X ∧ MeasurableSet A ∧ 0 < wallLaw k e (F ⁻¹' A) ∧
      MeasurableSet B ∧ DecodedWall k e (Ioo (-δ) δ) X B ∧
      ∀ K : Kernel Y (Fld (around hWin Complex.I) × (ℕ → Curve)), IsMarkovKernel K →
        Given (wallLaw k e) F (fun x => (x.2, X x)) K →
        ∀ᵐ x₀ ∂wallLaw k e, F x₀ ∈ A → SliceChart k B (K (F x₀))

/-- `DecodedWall` gives the almost sure inclusion of the field route (`WallTube`). -/
theorem ae_mem_of_decodedWall (h22 : H22) (h23 : H23) {k : ℝ} (hk : flowing k) {e : Side}
    {J : Set ℝ} {X : MaxPair (around hWin Complex.I) → ℕ → Curve} {B : Set (ℕ → Curve)}
    (hD : DecodedWall k e J X B) : ∀ᵐ y ∂wallLaw k e, X y ∈ B → y ∈ wallSet k e J := by
  filter_upwards [hD, WallTube.ae_mem_wallSet_of_tube h22 h23 hk e J] with y hy hw hyB
  obtain ⟨x, hx, hx2, hR, hl, x', c, Δ, hpos, hH, hΔ, hlift, harg⟩ := hy hyB
  exact hw x hx hx2 hR hl x' c Δ hpos hH hΔ hlift harg

/-- **Part A from `WallRoute`.** -/
theorem wallTrial_of_wallRoute (h22 : H22) (h23 : H23) {k : ℝ} (hk : flowing k)
    (hW : WallRoute k) :
    ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ) := by
  intro e δ hδ hδ2
  obtain ⟨Y, mY, F, X, A, B, hF, hX, hA, hApos, hB, hD, hS⟩ := hW e δ hδ hδ2
  have hP : IsProbabilityMeasure (wallLaw k e) :=
    isProb_maximal h22 (flow_good' hk) (properData_aroundI _)
  refine wallTrial_of_fieldRoute_ae hk hP hF hX hA hApos hB
    (ae_mem_of_decodedWall h22 h23 hk hD) ?_
  intro K hK hG
  filter_upwards [hS K hK hG] with x₀ hx₀ hx₀A
  obtain ⟨V, m, R, obs, f, a, D, x, y, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hV, hf, hDV, ha, hobs,
    hcpt, hobsH, hxy, hx, hy, hlim, hmt, hw, hΦ₀, hΦ, h10, h1s, h20, h2s, hpos⟩ := hx₀ hx₀A
  obtain ⟨hfits, hmatch, hcoord⟩ :=
    CorridorPlace.corridor_of_chart hV hf hDV ha hobs hcpt hobsH hxy hx hy hlim hmt
  exact ⟨V, m, R, Corridor.mk hWin obs x y f a, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch,
    hcoord, hΦ₀, hΦ, h10, h1s, h20, h2s, hpos⟩

/-- **27.1 from the two premise assemblies.** Part A is `WallRoute k`; Part B is `CollarRef k`. -/
theorem n27_1_of_wallRoute (h22 : H22) (h23 : H23) {k : ℝ} (hk : flowing k)
    (hW : WallRoute k) (hR : CollarRef.CollarRef k) : Goal k :=
  CollarRef.n27_1_of_collarRef h22 hk (wallTrial_of_wallRoute h22 h23 hk hW) hR

end WallAssembly

end IGBlueprint.Lib.N27_1
