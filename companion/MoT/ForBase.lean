import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import MoT.SrfLaws
import MoT.LevGoodDef

/-!
# Forested lines, part 1: the rooted disk, the record of a forested line, its law

Text: Section 27, "The loop and line coordinates" and "Disk attachment and orientation"; DMS, before Definition 1.14.
`k = γ²`, `2 < k < 4`, `K = 16/k = dual (γ^2)`, `p = 4/k = K/4` (DMS: `α = κ'/4`).

the
*surface* (`ForSurf`) is its image with contour and time forgotten.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

/-! ## Quantum disks with one boundary mark -/

/-- The charts of `(ℍ; ∞)`. -/
def affChart (a b : ℝ) : ℂ → ℂ := fun z => a * z + b

/-- Two embeddings in `(ℍ; ∞)` of the same disk with one boundary mark, the *root*, which sits at `∞`. -/
def SameRooted (γ : ℝ) (h h' : HField) : Prop := ∃ a b : ℝ, 0 < a ∧ h' = chg γ hWin (affChart a b) h

/-- Quantum disk with one boundary mark, as a surface. Events are the chart invariant Borel sets of fields. -/
def RDisk (γ : ℝ) : Type := Quot (SameRooted γ)

instance (γ : ℝ) : MeasurableSpace (RDisk γ) := MeasurableSpace.map (Quot.mk (SameRooted γ)) inferInstance

def RDisk.mk (γ : ℝ) (h : HField) : RDisk γ := Quot.mk _ h

theorem RDisk.measurable_mk (γ : ℝ) : Measurable (RDisk.mk γ) := measurable_iff_le_map.2 le_rfl

instance (γ : ℝ) : Inhabited (RDisk γ) := ⟨RDisk.mk γ 0⟩

/-- An embedding. The words below do not depend on the choice (`ForOpen`, `Sk27.rootLen_chart`, `glued_congr`). -/
def RDisk.rep {γ : ℝ} (d : RDisk γ) : HField := Quot.out d

theorem RDisk.mk_rep {γ : ℝ} (d : RDisk γ) : RDisk.mk γ d.rep = d := Quot.out_eq d

/-- Boundary length of a disk with root `∞`, on the whole real line. -/
def rootLen (γ : ℝ) (h : HField) : Measure ℝ := qLenOn γ univ h

/-- The boundary point at *counterclockwise* length `v` from the root: the real line is run from `-∞` to `+∞`, with the half-plane on
its left. The root itself for `v ≤ 0` and for `v` at least the perimeter. -/
def bdryPt (γ : ℝ) (h : HField) (v : ℝ) : Sph :=
  if 0 < v ∧ ENNReal.ofReal v < rootLen γ h univ then realPt (sInf {x : ℝ | ENNReal.ofReal v ≤ rootLen γ h (Iic x)}) else pole

/-! ## The disk of given perimeter -/

/-- The law of the disk modulo its size: the maximum-zero field, biased by the power of its perimeter (text after (4.8)). -/
def diskSeed (γ : ℝ) : Measure HField :=
  normalize (weight ((fieldSample hWin latH).map fun p => beadOf γ (wedgeDrift γ 2) 2 (p, 0))
    fun h => perimeter γ h ^ (2 * wedgeDrift γ 2 / γ))

/-- The disk `h`, enlarged to the perimeter `l`. -/
def resize (γ l : ℝ) (h : HField) : HField := shift h ((γ / 2)⁻¹ * Real.log (l / perimeter γ h))

/-- `diskAt γ 2 l` of SRF (weight 2: the ordinary disk, text: `n_{k-2}`) is the seed enlarged to `l`. -/
theorem diskAt_eq_resize (γ l : ℝ) : diskAt γ 2 l = (diskSeed γ).map (resize γ l) := rfl

/-- **The rooted disk of perimeter `l`.** The two construction marks `0, ∞` are independent samples of the normalized length (24.5);
`∞` is retained as root, `0` is forgotten. Text: "retain one construction mark as root and discard the other". -/
def rootedAt (γ l : ℝ) : Measure (RDisk γ) := (diskAt γ 2 l).map (RDisk.mk γ)

instance : Inhabited HField := ⟨0⟩

/-! ## The jumps, the path, the law -/

/-- The jump measure `Π(dz) = c_p z^{-1-p} dz` on `z > 0` of the process with `E e^{-λX_t} = e^{tλ^p}`. -/
def jumpMeas (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun z => ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p))

instance (p : ℝ) : SFinite (jumpMeas p) := by unfold jumpMeas; infer_instance

/-- A list of the jumps: label = contour time, object = size and disk. -/
abbrev RawForest : Type := RawChain (ℝ × HField)

/-- Give the jump `n` the disk `h n`, enlarged to the size of the jump. -/
def attachDisk (γ : ℝ) (q : RawChain ℝ × (ℕ → HField)) : RawForest :=
  fun n => (q.1 n).map fun j => (j.1, j.2, resize γ j.2 (q.2 n))

/-- Poisson jumps of intensity `dt Π(dl)`, and *given the jumps* independent disks of perimeters `l`. -/
def rawForest (γ : ℝ) : Measure RawForest :=
  ((poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas (4 / γ ^ 2)))).prod
    (Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ))).map (attachDisk γ)

instance (γ : ℝ) : IsProbabilityMeasure (rawForest γ) := by unfold rawForest; infer_instance

/-- `∑_{r ≤ t, l_r > ε} l_r - t ∫_ε^∞ z Π(dz)`; the integral is `c_p ε^{1-p}/(p-1)` (`ForTest`, `lintegral_jumpMeas`). -/
def compSum (p : ℝ) (r : RawForest) (ε t : ℝ) : ℝ :=
  (∑' n, (r n).elim 0 fun q => if q.1 ≤ t ∧ ε < q.2.1 then q.2.1 else 0) - t * (Lev.cStable p * ε ^ (1 - p) / (p - 1))

/-- Text: `X_t = lim_n (∑_{r ≤ t, ΔX_r > 2^{-n}} ΔX_r - t ∫_{2^{-n}}^∞ z Π(dz))`. -/
def rawPath (p : ℝ) (r : RawForest) (t : ℝ≥0) : ℝ := limUnder atTop fun n : ℕ => compSum p r ((1 / 2 : ℝ) ^ n) t

/-- **The record of a forested line of side `s`**: the path `X`, and for every jump `r` a disk with one boundary mark, whose perimeter
is the size of the jump. The side is in the type; it does not enter the law but the placement of the disks (`ForSurf`). `L = left` lies
on the *left* of the outward contour and is swept counterclockwise, `R = right` on its right, clockwise (text 26.1, 27.6). -/
structure Forest (γ : ℝ) (s : Side) where
  path : ℝ≥0 → ℝ
  disk : ℝ≥0 → RDisk γ
  /-- no information off the jumps -/
  off : ∀ v, v ∉ Lev.jumps path → disk v = default

variable {γ : ℝ} {s : Side}

/-- The σ-algebra of the path, of the marked point measure of the jumps, and of the event that the path is right continuous with left
limits. The last one is needed: a measurable set of paths depends on countably many times only, so that without it no law on this
space could be carried by paths which are right continuous with left limits. -/
instance : MeasurableSpace (Forest γ s) :=
  MeasurableSpace.comap (fun F : Forest γ s => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path)) inferInstance

/-- The line alone: the path `-t`, without jumps. -/
instance : Inhabited (Forest γ s) := ⟨⟨fun t => -(t : ℝ), fun _ => default, fun _ _ => rfl⟩⟩

/-- The record of a list of jumps. -/
def toForest (γ : ℝ) (s : Side) (r : RawForest) : Forest γ s where
  path := rawPath (4 / γ ^ 2) r
  disk v := if H : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧ ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = v then
    RDisk.mk γ H.2.choose.2.2 else default
  off _ hv := dite_eq_right fun H => hv H.1

/-- **The law of the forested line of side `s`.** DMS: "begin with an `α = κ'/4`-stable Lévy process with only upward jumps … given the
looptree, independently sample one quantum disk of boundary length `L` corresponding to each loop … with the rotation chosen uniformly
at random". -/
def forestLaw (γ : ℝ) (s : Side) : Measure (Forest γ s) := (rawForest γ).map (toForest γ s)

instance : IsProbabilityMeasure (forestLaw γ s) := by unfold forestLaw; infer_instance

/-! ## The generalized boundary length -/

/-- `(p/c_p) δ^p #{r ≤ t : l_r > δ}`, the normalized number of the disks of perimeter above `δ` met up to the contour time `t`. -/
def Forest.count (F : Forest γ s) (δ : ℝ) (t : ℝ≥0) : ℝ :=
  4 / γ ^ 2 / Lev.cStable (4 / γ ^ 2) * δ ^ (4 / γ ^ 2) * ({r | r ≤ t ∧ δ < Lev.jump F.path r}.ncard : ℝ)

/-- **The generalized boundary length** (natural time) of the outer boundary up to the contour time `t`, read from the ordered disks:
formula (forestclock). -/
def Forest.genLen (F : Forest γ s) (t : ℝ≥0) : ℝ := limUnder (𝓝[>] 0) fun δ => F.count δ t

/-- The time of the record is its generalized boundary length. -/
def Forest.Timed (F : Forest γ s) : Prop := ∀ t : ℝ≥0, Tendsto (fun δ => F.count δ t) (𝓝[>] 0) (𝓝 t)

/-- What almost every forested line is: a good path in its natural time. -/
def Forest.Good (F : Forest γ s) : Prop := Lev.IsGoodPath F.path ∧ F.Timed

theorem Forest.Timed.genLen {F : Forest γ s} (h : F.Timed) (t : ℝ≥0) : F.genLen t = t := (h t).limUnder_eq

end MoT.For
