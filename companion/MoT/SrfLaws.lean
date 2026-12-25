import MoT.SrfRad
import MoT.SrfPoisson
import MoT.SrfMeas

/-!
# The laws of the surfaces: wedges, cones, disks, spheres (text §4)

In the chart `x = log |z|` a field on `ℍ` (or `ℂ`) is a radial process plus a lateral field:
`h(z) = X(log |z|) - Q log |z| + Y(z)`. Here `-Q log |z|` is the coordinate change of the exponential
map (text after (4.3): "pulling back by `exp` adds `Q x` to the circle values at radius `e^x`").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

instance (U : Window) : Inhabited (ℝ × Fld U) := ⟨(0, 0)⟩

/-! ## The lateral field (text §3.2) -/

/-- Covariance of the free field on `ℍ` minus its semicircle averages around `0`. Text §3.2: the
kernel `-log|z-w| - log|z-w̄|` with the pin `2(log⁺|z| + log⁺|w|)`, minus the covariance of two-sided
Brownian motion of variance rate two. -/
def latH (z w : ℂ) : ℝ :=
  -Real.log ‖z - w‖ - Real.log ‖z - star w‖ + 2 * Real.log (max ‖z‖ ‖w‖)

/-- The same on `ℂ`, with circle averages and variance rate one. -/
def latC (z w : ℂ) : ℝ := -Real.log ‖z - w‖ + Real.log (max ‖z‖ ‖w‖)

/-- The centered Gaussian field on `U` with covariance kernel `G`. -/
def IsGaussField (U : Window) (G : ℂ → ℂ → ℝ) (P : Measure (Fld U)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ φ : Test U,
    ∫ h, cis (h φ) ∂P = charGaussian 0 (∫ z, ∫ w, G z w * φ z * φ w)

/-- Its law (existence for `latH`, `latC` is an open obligation in `SrfOpen.lean`; without it this
would be a point mass). -/
def gaussField (U : Window) (G : ℂ → ℂ → ℝ) : Measure (Fld U) :=
  if H : ∃ P, IsGaussField U G P then H.choose else Measure.dirac 0

instance (U : Window) (G : ℂ → ℂ → ℝ) : IsProbabilityMeasure (gaussField U G) := by
  unfold gaussField
  split_ifs with H
  · exact H.choose_spec.1
  · infer_instance

/-- The field with radial process `X` and lateral part `Y`. -/
def radField (γ : ℝ) {U : Window} (X : ℝ → ℝ) (Y : Fld U) : Fld U :=
  Y + regular U fun z => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖

/-! ## Wedges -/

/-- The weights of text (4.2): `d = (W - k/2)/γ` for the wedge, `d = W/(2γ)` for the cone. -/
def wedgeDrift (γ W : ℝ) : ℝ := (W - γ ^ 2 / 2) / γ
def coneDrift (γ W : ℝ) : ℝ := W / (2 * γ)

/-- The sample space of one field: Brownian motions and lateral field. -/
def fieldSample (U : Window) (G : ℂ → ℂ → ℝ) : Measure (TwoSided × Fld U) :=
  twoSided.prod (gaussField U G)

instance (U : Window) (G : ℂ → ℂ → ℝ) : IsProbabilityMeasure (fieldSample U G) := by
  unfold fieldSample; infer_instance

/-- **Thick wedge**, `W ≥ k/2`, as a field in `(ℍ; 0, ∞)`, first-hit chart, text (4.1) with `v = 2`.
At `W = k/2` this is the critical wedge: "weight `k/2` means the zero-drift first-hit law". -/
def thickField (γ W : ℝ) : Measure HField :=
  (fieldSample hWin latH).map fun p => radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2

/-- A bead of maximum `m`. -/
def beadOf (γ c : ℝ) {U : Window} (v : ℝ) (p : (TwoSided × Fld U) × ℝ) : Fld U :=
  radField γ (fun x => p.2 + hat v c p.1.1 x) p.1.2

/-- Intensity of the maximum: text (4.6), `n(H ≥ r) = exp (-2 c r / v)`. -/
def maxInt (v c : ℝ) : Measure ℝ :=
  volume.withDensity fun m => ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * m))

instance (v c : ℝ) : SFinite (maxInt v c) := by unfold maxInt; infer_instance

/-- The measure `n` of text §4.2, §4.3 on fields in `(ℍ; 0, ∞)` whose radial part is the excursion of
drift `±c`: an infinite measure on doubly marked disks. -/
def beadMeasure (γ c : ℝ) : Measure HField :=
  ((fieldSample hWin latH).prod (maxInt 2 c)).map (beadOf γ c 2)

instance (γ c : ℝ) : SFinite (beadMeasure γ c) := by unfold beadMeasure; infer_instance

/-- Labelled beads of the **thin wedge**, `0 < W < k/2`. Text §4.3: "Use `Π` Poisson of intensity
`ds n_w` for `0 < s < ∞`. Its chain in increasing order of `s` is the DMS thin wedge", with
`c = γ/2 - W/γ`. -/
def thinRaw (γ W : ℝ) : Measure (RawChain HField) :=
  poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)))

/-- The **wedge of weight `W > 0`** as a labelled collection of fields. -/
def rawWedge (γ W : ℝ) : Measure (RawChain HField) :=
  if γ ^ 2 / 2 ≤ W then (thickField γ W).map RawChain.single else thinRaw γ W

instance (γ W : ℝ) : IsProbabilityMeasure (thickField γ W) := by unfold thickField; infer_instance

instance (γ W : ℝ) : IsProbabilityMeasure (rawWedge γ W) := by
  unfold rawWedge thinRaw; split_ifs <;> infer_instance

/-- **The law of the quantum wedge of weight `W`** (text: "the actual wedge law, thick or thin"), on
ordered chains of doubly marked disks. DMS §1.1.2 (thick, thin), Def. 4.5 and 4.15. -/
def wedge (γ W : ℝ) : Measure (Chain (Bead γ)) := (rawWedge γ W).map (plainBeads γ)

instance (γ W : ℝ) : IsProbabilityMeasure (wedge γ W) := by unfold wedge; infer_instance

/-! ## Decoration by independent curves -/

/-- Give the bead `n` the curves `c n`. -/
def attach {U : Window} {n : ℕ} (p : RawChain (Fld U) × (ℕ → Fin n → Curve)) : RawChain (Dec U n) :=
  fun i => (p.1 i).map fun q => (q.1, q.2, p.2 i)

/-- `μ` if it is a probability measure (the laws of the curve library are chosen by `epsilon`), else a
point mass. For the laws used here it is `μ` (`SrfOpen.lean`, `asProb_adjLaw`, `asProb_fanLaw`). -/
def asProb {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) : Measure X :=
  if IsProbabilityMeasure μ then μ else Measure.dirac default

instance {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) :
    IsProbabilityMeasure (asProb μ) := by
  unfold asProb; split_ifs with h
  · exact h
  · infer_instance

theorem asProb_eq {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X)
    [h : IsProbabilityMeasure μ] : asProb μ = μ := by simp [asProb, h]

/-- The wedge of weight `W` with, in each bead, an independent `n`-tuple of curves of law `μ`. Text,
Theorem 15.4: "In a thin wedge use independent such paths in the ordered beads"; the curves are
independent *given the wedge*. -/
def rawDecorated (γ W : ℝ) {n : ℕ} (μ : Measure (Fin n → Curve)) : Measure (RawChain (Dec hWin n)) :=
  ((rawWedge γ W).prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map attach

instance (γ W : ℝ) {n : ℕ} (μ : Measure (Fin n → Curve)) :
    IsProbabilityMeasure (rawDecorated γ W μ) := by unfold rawDecorated; infer_instance

/-! ## Cones, disks, spheres -/

/-- **Cone of weight `W > 0`** as a field in `(ℂ; 0, ∞)`: text (4.1), (4.4) with `v = 1`; DMS Def.
4.10. -/
def coneField (γ W : ℝ) : Measure PlaneField :=
  (fieldSample ⊤ latC).map fun p => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2

instance (γ W : ℝ) : IsProbabilityMeasure (coneField γ W) := by unfold coneField; infer_instance

/-- The cone as a doubly marked surface. -/
def cone (γ W : ℝ) : Measure (DSphere γ 0) :=
  (coneField γ W).map fun h => DSphere.mk γ (h, Fin.elim0)

instance (γ W : ℝ) : IsProbabilityMeasure (cone γ W) := by unfold cone; infer_instance

/-- **Quantum disk of weight `W > k/2`**, an infinite measure on fields in `(ℍ; 0, ∞)`: text §4.3,
"For `W > k/2` take `c = (W - k/2)/γ` and `v = 2`"; DMS §1.1.4. The ordinary disk has `W = 2`. A bead
of the thin wedge of weight `W` is a disk of weight `k - W`. -/
def diskField (γ W : ℝ) : Measure HField := beadMeasure γ (wedgeDrift γ W)

instance (γ W : ℝ) : SFinite (diskField γ W) := by unfold diskField; infer_instance

/-- **Quantum sphere of weight `W > 0`**, an infinite measure on fields in `(ℂ; 0, ∞)`: text §4.3,
"For a sphere with positive weight `W`, use the cylinder with `v = 1`, `c = W/(2γ)`". The ordinary
sphere has `W = 4 - k`. -/
def sphereField (γ W : ℝ) : Measure PlaneField :=
  ((fieldSample ⊤ latC).prod (maxInt 1 (coneDrift γ W))).map (beadOf γ (coneDrift γ W) 1)

/-- The bead of a thin wedge is a disk of the dual weight. DMS l. 536: `W̃ = γ² - W`. -/
theorem thinRaw_eq_disk {γ : ℝ} (W : ℝ) : thinRaw γ W =
    poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (diskField γ (γ ^ 2 - W))) := by
  have h : -wedgeDrift γ W = wedgeDrift γ (γ ^ 2 - W) := by unfold wedgeDrift; ring
  unfold thinRaw diskField
  simp only [h]

/-- Total boundary length of a disk. -/
def perimeter (γ : ℝ) (h : HField) : ℝ := (bankTotal γ h .left + bankTotal γ h .right).toReal

/-- Total area of a sphere. -/
def sphereArea (γ : ℝ) (h : PlaneField) : ℝ := (planeArea γ h univ).toReal

/-- The law with a prescribed value `l` of a size `D` which is multiplied by `e^{lam b}` when `b` is
added to the field. Text §4.3: "Given `D = l`, bias the entire maximum-zero field by `D_0^a / E D_0^a`
and add `λ⁻¹ log (l / D_0)`". Here `P₀` is the law of the maximum-zero field. -/
def withSize {U : Window} (P₀ : Measure (Fld U)) (D : Fld U → ℝ) (a lam l : ℝ) : Measure (Fld U) :=
  (normalize (weight P₀ fun h => D h ^ a)).map fun h => shift h (lam⁻¹ * Real.log (l / D h))

/-- The disk of weight `W` and perimeter `l > 0`: a probability measure for `γ^2/2 < W < 2 + γ^2/2`; for
larger `W` the biasing moment is infinite and this is the measure `0`. -/
def diskAt (γ W l : ℝ) : Measure HField :=
  withSize ((fieldSample hWin latH).map fun p => beadOf γ (wedgeDrift γ W) 2 (p, 0))
    (perimeter γ) (2 * wedgeDrift γ W / γ) (γ / 2) l

/-- The sphere of weight `W` and area `A > 0`: a probability measure for `0 < W < 4`; for `W ≥ 4` the biasing
moment is infinite and this is the measure `0`. -/
def sphereAt (γ W A : ℝ) : Measure PlaneField :=
  withSize ((fieldSample ⊤ latC).map fun p => beadOf γ (coneDrift γ W) 1 (p, 0))
    (sphereArea γ) (2 * coneDrift γ W / γ) γ A

end MoT
