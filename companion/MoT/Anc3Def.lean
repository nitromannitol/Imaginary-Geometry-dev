import MoT.SrfLaws
import MoT.S03F1Def

/-!
# Words for the statements of Section 3: the class of fields, and the length on a flat edge

Lemma 3.1 of the text speaks of "Gaussian fields as above".
`LocGFF U μ`: the law `μ` on fields on `U` is, on each disk of a countable cover, absolutely continuous with respect to
the law of (zero boundary field of the disk) + (random continuous function), with any dependence between the two.
`LocGFFEdge U J μ`: the same up to the flat free edge `J`, with the mixed field of a half-disk. `μ` need not be finite
(bead, disk and sphere measures are infinite).

The length of `SrfMeas` (`qLenOn`) is defined for fields on `ℍ` only. Local statements need fields on any domain which lies
above an open part `J` of the real line: `edgeLen`. On `ℍ` it is `qLenOn` (`edgeLen_half`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-! ## Domains -/

/-- The open disk. -/
def ballW (z : ℂ) (r : ℝ) : Window := ⟨Metric.ball z r, Metric.isOpen_ball⟩

/-- The open upper half-disk with center `x` on the real line. -/
def halfBallW (x r : ℝ) : Window := ballW x r ⊓ hWin

/-- The strip `0 < Im z < π` of the text (`IGBlueprint.quantumStrip`). -/
abbrev stripWin : Window := quantumStrip

/-- `J` as a subset of the plane. -/
def onLine (J : Set ℝ) : Set ℂ := (fun x : ℝ => (x : ℂ)) '' J

/-- `J` is a flat edge of `U`, and `U` lies above it: near each point of the open set `J ⊆ ℝ` the domain is the upper
half-disk. Text: "locally in the interior or up to an open straight free edge", "with the domain above the edge". -/
def FlatEdge (U : Window) (J : Set ℝ) : Prop :=
  IsOpen J ∧ ∀ x ∈ J, ∃ r > 0, points U ∩ Metric.ball (x : ℂ) r = Metric.ball (x : ℂ) r ∩ {z | 0 < z.im}

/-! ## The class of fields -/

/-- The law `μ` on `Fld B` is absolutely continuous with respect to the law of `Z + u`, where `Z` is the zero boundary field
on `B` and `u` is a random continuous function on `B`; nothing is asked about the joint law of `Z` and `u`. -/
def DomGFF (B : Window) (μ : Measure (Fld B)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld B) (u : Ω → ℂ → ℝ),
    GFF P Z (fun _ => 0) ∧ (∀ ω, ContinuousOn (u ω) (points B)) ∧
    AEMeasurable (fun ω => Z ω + regular B (u ω)) P ∧ μ ≪ P.map fun ω => Z ω + regular B (u ω)

/-- The same for the mixed field of the half-disk (zero boundary value on the half-circle, free on the diameter): it is
`(Z + Z ∘ conj)/√2` with `Z` the zero boundary field of the whole disk (text, proof of 3.1). `u` is continuous up to the diameter. -/
def DomMixed (x r : ℝ) (μ : Measure (Fld (halfBallW x r))) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW x r)) (u : Ω → ℂ → ℝ),
    GFF P Z (fun _ => 0) ∧ (∀ ω, ContinuousOn (u ω) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) ∧
    AEMeasurable (fun ω => S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω)) P ∧
    μ ≪ P.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω)

/-- **Fields which are locally a GFF plus a continuous function** (text 3.3: "fields locally equal to a GFF plus a continuous
function", `LocGood`), in the interior of `U`. -/
def LocGFF (U : Window) (μ : Measure (Fld U)) : Prop :=
  ∃ (z : ℕ → ℂ) (r : ℕ → ℝ), (∀ i, Metric.closedBall (z i) (r i) ⊆ points U) ∧
    points U ⊆ ⋃ i, Metric.ball (z i) (r i) ∧
    ∀ i, DomGFF (ballW (z i) (r i)) (μ.map (restrictField (ballW (z i) (r i))))

/-- The same up to the flat free edge `J` of `U`. -/
def LocGFFEdge (U : Window) (J : Set ℝ) (μ : Measure (Fld U)) : Prop :=
  ∃ (x r : ℕ → ℝ), (∀ i, points (halfBallW (x i) (r i)) ⊆ points U) ∧
    J ⊆ ⋃ i, Ioo (x i - r i) (x i + r i) ∧
    ∀ i, DomMixed (x i) (r i) (μ.map (restrictField (halfBallW (x i) (r i))))

/-! ## Length on a flat edge of any domain -/

/-- `ε^{k/4} exp ((γ/2) h_ε(x)) · exp (-(k/4) I)`, `ε = e^{-s}`, as in `lenDens`; zero where the test function at `x` does not
stay in `U` (it lives in the disk of radius `ε/4` around `x + i ε/2`; the disk of radius `ε/3` is asked to be in `U`). -/
def edgeDens (γ : ℝ) {U : Window} (h : Fld U) (s x : ℝ) : ℝ :=
  if Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆ points U then
    Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
      Real.exp (γ / 2 * h (asTest U (atScale edgeBump x s)))
  else 0

def edgeApp (γ : ℝ) {U : Window} (h : Fld U) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), edgeDens γ h s x)

def edgeSeq (γ : ℝ) {U : Window} (h : Fld U) (j : ℕ) : Measure ℝ := edgeApp γ h (2 ^ j)

/-- **Quantum length** on the flat edge `J` of `U`, for a field on `U`: the vague limit on `J`, if it exists, else `0`. -/
def edgeLen (γ : ℝ) {U : Window} (J : Set ℝ) (h : Fld U) : Measure ℝ :=
  if H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν then H.choose else 0

theorem edgeDens_half (γ : ℝ) (h : HField) (s x : ℝ) : edgeDens γ h s x = lenDens γ h s x := by
  unfold edgeDens lenDens
  refine ite_eq_left fun z hz => ?_
  have hε : 0 < Real.exp (-s) := Real.exp_pos _
  have h1 : |(z - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).im| ≤ Real.exp (-s) / 3 :=
    (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hz)
  have h2 : (z - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).im = z.im - Real.exp (-s) / 2 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, Complex.ofReal_re]
    ring
  rw [h2] at h1
  show 0 < z.im
  have := (abs_le.1 h1).1
  linarith

theorem edgeSeq_half (γ : ℝ) (h : HField) : edgeSeq γ h = lenSeq γ h := by
  funext j
  simp only [edgeSeq, lenSeq, edgeApp, lenApp, edgeDens_half]

/-- On the half-plane the word is `qLenOn` of `SrfMeas`. -/
theorem edgeLen_half (γ : ℝ) (J : Set ℝ) (h : HField) : edgeLen γ J h = qLenOn γ J h := by
  unfold edgeLen qLenOn
  simp only [edgeSeq_half]

/-! ## The rules of area and length, for all charts and all continuous additions at once -/

/-- **The rule of the area.** One field `h` on `U`; for EVERY continuous `u` and EVERY conformal chart `ψ : V → U` the area of
`(h + u) ∘ ψ + Q log |ψ'|` exists as a limit, has no atoms and full support, and is the image under `ψ⁻¹` of `e^{γu}` times the
area of `h`. -/
def AreaRule (γ : ℝ) (U : Window) (h : Fld U) : Prop :=
  ∀ u : ℂ → ℝ, ContinuousOn u (points U) → ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V U →
    QuantumZipper.IsVagueLimitOn (points V) (areaSeq γ (chg γ V ψ (h + regular U u)))
      (qArea γ (chg γ V ψ (h + regular U u))) ∧
    diffuseSupport (points V) (qArea γ (chg γ V ψ (h + regular U u))) ∧
    ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ (h + regular U u)) B =
      ∫⁻ z in ψ '' B, ENNReal.ofReal (Real.exp (γ * u z)) ∂qArea γ h

/-- `ψ : V → U` carries the flat edge `I` of `V` into the flat edge `J` of `U`, by the boundary values `g`. (By reflection `ψ` is
then analytic across `I` with positive derivative: the text's "edges related by analytic boundary diffeomorphisms".) -/
def EdgeChart (ψ : ℂ → ℂ) (V U : Window) (I J : Set ℝ) (g : ℝ → ℝ) : Prop :=
  Conf ψ V U ∧ FlatEdge V I ∧ ∀ x ∈ I, g x ∈ J ∧ Tendsto ψ (𝓝[points V] (x : ℂ)) (𝓝 (g x : ℂ))

/-- **The rule of the length** on the flat edge `J` of `U`, for every `u` which is continuous up to the edge and every chart
which carries an edge into `J`, all at once. -/
def EdgeRule (γ : ℝ) (U : Window) (J : Set ℝ) (h : Fld U) : Prop :=
  ∀ u : ℂ → ℝ, ContinuousOn u (points U ∪ onLine J) →
    ∀ (V : Window) (ψ : ℂ → ℂ) (I : Set ℝ) (g : ℝ → ℝ), EdgeChart ψ V U I J g →
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (chg γ V ψ (h + regular U u)))
      (edgeLen γ I (chg γ V ψ (h + regular U u))) ∧
    diffuseSupport I (edgeLen γ I (chg γ V ψ (h + regular U u))) ∧
    ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ (h + regular U u)) B =
      ∫⁻ x in g '' B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂edgeLen γ J h

/-! ## Kernels -/

/-- Covariance in the bulk: `-log|z-w|` plus the function `g`. The Robin function of the text is `R(z) = g(z,z)`. -/
def bulkKer (g : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := -Real.log ‖z - w‖ + g z w

/-- Covariance above a free edge: `-log|z-w| - log|z-w̄|` plus the function `g`; on the edge the logarithm has the coefficient
`2`, and `R(x) = g(x,x)`. -/
def edgeKer (g : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := S03F1.kerH z w + g z w

/-- `g` is continuous in both variables together on `A`. -/
def Cont2 (g : ℂ → ℂ → ℝ) (A : Set ℂ) : Prop := ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (A ×ˢ A)

/-! ## Bands and marks -/

/-- The unit band `x ≤ log|z| ≤ x+1`, the part `[x,x+1] × (0,π)` of the strip (or `[x,x+1] × ℝ/2πℤ` of the cylinder). -/
def band (x : ℝ) : Set ℂ := {z | ‖z‖ ∈ Icc (Real.exp x) (Real.exp (x + 1))}

/-- The lateral field as a field on `ℍ` or `ℂ`, with the coordinate change of the exponential map: its strip version is `Y ∘ exp`. -/
def latField (γ : ℝ) {U : Window} (Y : Fld U) : Fld U := radField γ (fun _ => 0) Y

/-- The plane without the marked points `p`. -/
def offMarks {n : ℕ} (p : Fin n → ℂ) : Window := win (range p)ᶜ

/-- Fields on the plane with `n` marked points: off the marks locally a GFF plus a continuous function; near a mark a GFF **through
the mark** plus a locally integrable function which is continuous off the marks (text 3.3: "a logarithm at a marked point, or a
locally integrable radial addition continuous off it, is allowed if the Gaussian part is defined through the point"). -/
def MarkedGFF {n : ℕ} (p : Fin n → ℂ) (μ : Measure PlaneField) : Prop :=
  LocGFF (offMarks p) (μ.map (restrictField (offMarks p))) ∧
  ∀ i, ∃ r > 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW (p i) r)) (u : Ω → ℂ → ℝ),
    GFF P Z (fun _ => 0) ∧ (∀ ω, ContinuousOn (u ω) (Metric.ball (p i) r \ range p)) ∧
    (∀ ω, LocallyIntegrableOn (u ω) (Metric.ball (p i) r)) ∧
    AEMeasurable (fun ω => Z ω + regular (ballW (p i) r) (u ω)) P ∧
    μ.map (restrictField (ballW (p i) r)) ≪ P.map fun ω => Z ω + regular (ballW (p i) r) (u ω)

end MoT.Anc
