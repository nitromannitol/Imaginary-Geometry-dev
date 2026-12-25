import MoT.SfcCurve
import MoT.SrfChain

/-!
# The two halves at a time, and the two shores of a walk

Text: Section 19, first paragraph and Proposition 19.1 ("intrinsic half"); Section 18, first paragraph (the open sides of a
directed ray). Words of SRF used here: `chg`, `Dec`, `RawChain`, `Chain`, `DBead`, `beads`, `DSphere`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-! ### The decorated cone and its re-rooting -/

/-- The curve without its clock, as a loop of the sphere from `∞` to `∞`. -/
def loop (c : Contour) : Curve :=
  Curve.ofFun fun u => if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole

/-- The path-decorated surface `(ℂ, h, η; 0, ∞)`, modulo `z ↦ a z`. The clock is not lost: it is the quantum area, and time
zero is the visit of the marked point. -/
def onSphere₁ (γ : ℝ) (h : PlaneField) (c : Contour) : DSphere γ 1 := DSphere.mk γ (h, fun _ => loop c)

/-- `h(· + η(t))`, the field seen from the new root; (1.10) of the paper. -/
def rerootField (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) : PlaneField := chg γ ⊤ (fun z => z + c.η t) h

/-! ### Halves -/

/-- The half-image: the closed past (`left`) or the closed future (`right`). -/
def halfImage (c : Contour) (t : ℝ) (e : Side) : Set ℂ := e.select (past c t) (future c t)

/-- The curve of a half, always directed outwards, from `η(t)` to `∞`: "on the past half the order of the curve is
reversed". -/
def outward (c : Contour) (t : ℝ) (e : Side) : Curve :=
  Curve.ofFun fun u => if u < 1 then pt (c.η (t + e.sign * u / (1 - u))) else pole

/-- `p = (g, b)` is the component `V` of a half, in the chart `(ℍ; 0, ∞)` with opening `0` and closing `∞`: `g` is the field in
this chart and `b` the continuous filling, a curve in the closed half-plane whose physical image is the traversal of `V` by
`A`. The chart need not be injective on the boundary: `b` keeps the accesses. Unique up to a dilation. -/
def IsBlock (γ : ℝ) (h : PlaneField) (A : Curve) (V : Region) (p : Dec hWin 1) : Prop :=
  ∃ (f : SphereMap) (x y : Sph), ChordChart f V x y ∧ p.1 = chg γ hWin (localCoord f) h ∧
    (p.2 0).start = pt 0 ∧ (p.2 0).finish = pole ∧ (p.2 0).trace = closure half ∧ (p.2 0).map f = A.inBlock V

/-- `r` lists the intrinsic half of side `e` at time `t`: one entry for each component of the open half, labelled by the
time at which the outward curve opens it, with its field and its filling. For `K ≥ 8` there is one component. -/
def IsHalf (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) : Prop :=
  let A := outward c t e
  let W := onSphere (win (halfImage c t e))
  ∃ V : ℕ → Region,
    (∀ n l p, r n = some (l, p) → IsComp W (V n) ∧ l = A.firstIn (V n) ∧ IsBlock γ h A (V n) p) ∧
    ∀ U, IsComp W U → ∃! n, (r n).isSome ∧ V n = U

/-- The law of the independent chordal space-filling `SLE_K(0;0)` in `(ℍ; 0, ∞)`, `K = 16/γ² > 4`: the filling of
`IGBlueprint.n36_2`. For `K ≥ 8` it is almost surely the ordinary chordal `SLE_K` (last clause of `intrinsicPlain`). -/
def chordFill (γ : ℝ) : Measure Curve :=
  (Word.bare.field (dual (γ ^ 2))).map (plainFill (dual (γ ^ 2)))

/-- The same as the decoration of a bead by one curve. -/
def fillLaw (γ : ℝ) : Measure (Fin 1 → Curve) := (chordFill γ).map fun b _ => b

instance (γ : ℝ) : IsProbabilityMeasure (chordFill γ) := by
  have := Lib.N15_8Fin.isProb_field (dual (γ ^ 2)) .bare
  unfold chordFill; infer_instance

instance (γ : ℝ) : IsProbabilityMeasure (fillLaw γ) := by unfold fillLaw; infer_instance

/-! ### Shores -/

/-- `u` reads the arc `J` of the real line as times of the directed curve `A`, on the shore of side `i`: `F` is a conformal
chart of a component of the complement of `A`, continuous up to the boundary. The upper half-plane lies on the left of the
line, so on the left shore `u` is increasing and on the right shore decreasing. -/
structure ShoreChart (A : Curve) (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ) : Prop where
  comp : ∃ U ∈ componentsOf A.traceᶜ, Extended F half U
  isOpen : IsOpen J
  conn : J.OrdConnected
  cont : ContinuousOn u J
  mono : i.select (StrictMonoOn u J) (StrictAntiOn u J)
  maps : MapsTo u J (Ioo 0 1)
  value : ∀ x ∈ J, F (realPt x) = A.run (u x)

/-- The times of `A` which are seen from the open side `i`. -/
def seen (A : Curve) (i : Side) : Set ℝ := {t | ∃ F J u, ShoreChart A i F J u ∧ t ∈ u '' J}

theorem seen_subset (A : Curve) (i : Side) : seen A i ⊆ Ioo 0 1 := by
  rintro t ⟨F, J, u, h, x, hx, rfl⟩; exact h.maps hx

theorem ShoreChart.injOn {A : Curve} {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    InjOn u J := by
  have := h.mono
  cases i
  · exact StrictMonoOn.injOn (by simpa [Side.select] using this)
  · exact StrictAntiOn.injOn (by simpa [Side.select] using this)

/-- A smaller open arc is again a shore chart. -/
theorem ShoreChart.restrict {A : Curve} {i : Side} {F : SphereMap} {J J' : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u)
    (ho : IsOpen J') (hc : J'.OrdConnected) (hs : J' ⊆ J) : ShoreChart A i F J' u := by
  refine ⟨h.comp, ho, hc, h.cont.mono hs, ?_, h.maps.mono_left hs, fun x hx => h.value x (hs hx)⟩
  have := h.mono
  cases i
  · exact (show StrictMonoOn u J by simpa [Side.select] using this).mono hs
  · exact (show StrictAntiOn u J by simpa [Side.select] using this).mono hs

theorem halfImage_union {c : Contour} (h : Function.Surjective c.η) (t : ℝ) :
    halfImage c t .left ∪ halfImage c t .right = univ := by
  simpa [halfImage, Side.select] using past_union_future h t

end MoT.Sfc
