import MoT.LevRecordDef
import MoT.SfcSides
import MoT.SfcTree
import MoT.SrfCut
import MoT.SrfLaws

/-!
# Words for Section 24, first part: the record potential as a measure, the law `ℙ°`, the tagged bead

* `recPot`: the measure `𝔘` on `Ω × [0,∞)` of the text; `potInt` of `LevRecord` is the integral against it (`lintegral_recPot`).
* `tagLaw`: `ℙ°`, the measure `𝔘` weighted by `e^{-X} Y` (`tilt 0` of `LevRecord`) and normalized. "Given `Y > R`" is `cond (tagLaw .) (longSide Z R)`.
* `scaledData`, `gapData`: what is seen of `X`, `l = Y/R`, `T' = T/R²`, `E'` through finitely many windows (`seen` of `LevRecord`), and its limit.
* `tagExp`: `ℙ°` with one independent uniform variable `u`; the tag is the point at the length `u Y` of the right bank of the prefix, from the origin.
  Its bead has the label `tagLab` (local time), the traversal interval `(tagOpen, tagClose)`, and the tag is at `tagPos` in the chart of the bead.
* `Lists`: the raw chain `r` lists the beads of the prefixes: one entry for each gap of the records, its label is the local time.
* `markBead`: `n_c(dB) ν_{B,right}(dz)`; `tagBead`: the normalized law `e^{-x} n_w(dB) ν_{B,right}(dz)` of Lemma 24.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk24

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## The record potential and `ℙ°` -/

/-- `𝔘(dω, dT) = P(dω) dℓ_*(T)`: the image of `P ⊗ dv` under `(ω, v) ↦ (ω, T_v)`. -/
def recPot (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) : Measure (Ω × ℝ≥0) := (P.prod leb).map fun q => (q.1, invR (path ℓ q.1) q.2)

/-- `X = -Z¹_T`, the total length of the left bank of the prefix. -/
def bankX (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Ω × ℝ≥0) : ℝ := -(Z q.2 q.1).1

/-- `Y = -Z²_T`, the total length of the right bank of the prefix. -/
def bankY (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Ω × ℝ≥0) : ℝ := -(Z q.2 q.1).2

/-- `ℙ°`: the measure `e^{-X} Y 𝔘`, normalized. -/
def tagLaw (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Measure (Ω × ℝ≥0) :=
  ((recPot P ℓ).withDensity (fun q => tilt 0 (Z q.2 q.1)) univ)⁻¹ • (recPot P ℓ).withDensity fun q => tilt 0 (Z q.2 q.1)

/-- The event `Y > R`. -/
def longSide (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ) : Set (Ω × ℝ≥0) := {q | R < bankY Z q}

/-! ## The scaled data and their limit -/

/-- The scaled path `E'(u) = E(R² u)/R`. -/
def scaledPath (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Ω × ℝ≥0) (u : ℝ≥0) : ℂ :=
  backPath σ ρ (path Z q.1) q.2 (R ^ 2 * u) / (R : ℝ)

/-- `X`, `l = Y/R`, `T' = T/R²`, and `E'` on each window `[a_i,b_i]` with `b_i < T'`. -/
def scaledData (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) {n : ℕ} (a b : Fin n → ℝ≥0) (R : ℝ≥0) (q : Ω × ℝ≥0) :
    ℝ × (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ))) :=
  (bankX Z q, seen a b (bankY Z q / R) (q.2 / R ^ 2) (scaledPath σ ρ Z R q))

/-- The density `x e^{-x}` on `x > 0`: the limit of the law of `X`. -/
def gammaTwo : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x * Real.exp (-x))

/-- The density `(p-1) l^{-p}` on `l > 1`. -/
def sizeLaw (p : ℝ) : Measure ℝ := (volume.restrict (Ioi 1)).withDensity fun l => ENNReal.ofReal ((p - 1) * l ^ (-p))

/-- The law of `(l, (ε, ζ))`: `l` has the law `sizeLaw p`, and given `l` the path with its lifetime is the excursion from the vertex to `(0,l)`. -/
def gapLaw (σ ρ : ℝ) : Measure (ℝ × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) :=
  (sizeLaw (expo ρ)).bind fun l => (coneExc σ ρ (0, l)).map fun e => (l, e)

/-- The same data of `(x, (l, (ε, ζ)))`, in whitened coordinates. -/
def gapData (σ ρ : ℝ) {n : ℕ} (a b : Fin n → ℝ≥0) (q : ℝ × (ℝ × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0))) : ℝ × (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ))) :=
  (q.1, seen a b q.2.1 q.2.2.2 fun u => whiten σ ρ (q.2.2.1 u))

/-- The density of the lifetime of the excursion to a point at distance `r`: `(π b_p/2) t^{-p-1} r^{2p} e^{-r²/(2t)}`. -/
def lifeDens (p r t : ℝ) : ℝ := π * bConst p / 2 * t ^ (-p - 1) * r ^ (2 * p) * Real.exp (-r ^ 2 / (2 * t))

/-! ## The tag -/

/-- `ℙ°` together with an independent uniform variable on `[0,1]`. -/
def tagExp (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Measure ((Ω × ℝ≥0) × ℝ) :=
  (tagLaw P ℓ Z).prod (volume.restrict (Icc 0 1))

/-- The label of the tagged bead: the first label at which the right bank of the prefix has at least the length `u Y`. -/
def tagLab (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : (Ω × ℝ≥0) × ℝ) : ℝ≥0 :=
  sInf {s | q.2 * bankY Z q.1 ≤ bankY Z (q.1.1, invR (path ℓ q.1.1) s)}

/-- The time at which the tagged bead is opened. -/
def tagOpen (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : (Ω × ℝ≥0) × ℝ) : ℝ≥0 := invL (path ℓ q.1.1) (tagLab ℓ Z q)

/-- The time at which the tagged bead is closed. -/
def tagClose (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : (Ω × ℝ≥0) × ℝ) : ℝ≥0 := invR (path ℓ q.1.1) (tagLab ℓ Z q)

/-- `x`: the length of the left bank of the tagged bead. -/
def tagX (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : (Ω × ℝ≥0) × ℝ) : ℝ := (Z (tagOpen ℓ Z q) q.1.1).1 - (Z (tagClose ℓ Z q) q.1.1).1

/-- `y`: the length of the right bank of the tagged bead. -/
def tagY (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : (Ω × ℝ≥0) × ℝ) : ℝ := (Z (tagOpen ℓ Z q) q.1.1).2 - (Z (tagClose ℓ Z q) q.1.1).2

/-- The number of the entry with label `s` (`0` if there is none). -/
def entryAt {X : Type} (r : RawChain X) (s : ℝ) : ℕ := sInf {n | (r n).isSome ∧ lab r n = s}

/-- The tagged bead with its filling, in the chart of the list `r`; the default value if the list has no such entry. -/
def tagEntry (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (r : Ω → RawChain (Dec hWin 1)) (q : (Ω × ℝ≥0) × ℝ) : Dec hWin 1 :=
  ((r q.1.1 (entryAt (r q.1.1) (tagLab ℓ Z q))).map Prod.snd).getD (0, fun _ => default)

/-- The position of the tag on the right bank (the positive ray) of the chart of the tagged bead: the point at the length `u Y` minus the length of the
right bank before the bead. -/
def tagPos (γ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (r : Ω → RawChain (Dec hWin 1)) (q : (Ω × ℝ≥0) × ℝ) : ℝ :=
  sInf {x | 0 < x ∧ ENNReal.ofReal (q.2 * bankY Z q.1 - bankY Z (q.1.1, tagOpen ℓ Z q)) ≤ bankLen γ (tagEntry ℓ Z r q).1 .right (Ioc 0 x)}

/-- The entries with label in the open interval `(a,b)`, labels counted from `a`. -/
def between {X : Type} (a b : ℝ) (r : RawChain X) : RawChain X :=
  fun n => (r n).bind fun p => if a < p.1 ∧ p.1 < b then some (p.1 - a, p.2) else none

/-! ## The chain of the records -/

/-- The entries of `r` are the beads of the prefixes of one path `z` with the clock `ℓ` of its records: labels are the labels of the gaps, each once; the
area of the bead is the duration of the gap; the lengths of its banks are the decreases of the two coordinates; and at each label the sums over the
entries up to there are the time and the two coordinates. -/
structure Lists (γ : ℝ) (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (r : RawChain (Dec hWin 1)) : Prop where
  label : ∀ n, (r n).isSome → 0 < lab r n ∧ (lab r n).toNNReal ∈ gapLabels ℓ
  each : ∀ s ∈ gapLabels ℓ, ∃! n, (r n).isSome ∧ lab r n = s
  area : ∀ n s p, r n = some (s, p) → qArea γ p.1 univ = (invR ℓ s.toNNReal - invL ℓ s.toNNReal : ℝ≥0)
  bank : ∀ n s p, r n = some (s, p) → ∀ i : Side,
    bankTotal γ p.1 i = ENNReal.ofReal (Sfc.coord i (z (invL ℓ s.toNNReal)) - Sfc.coord i (z (invR ℓ s.toNNReal)))
  time : ∀ s : ℝ≥0, (invR ℓ s : ℝ≥0∞) = ∑' n, if (r n).isSome ∧ lab r n ≤ s then qArea γ (fieldAt (forget r) n) univ else 0
  total : ∀ (s : ℝ≥0) (i : Side), Sfc.coord i (z (invR ℓ s)) ≤ 0 ∧ ENNReal.ofReal (-Sfc.coord i (z (invR ℓ s))) =
    ∑' n, if (r n).isSome ∧ lab r n ≤ s then bankTotal γ (fieldAt (forget r) n) i else 0

/-- Each entry of `r` is the block of a component `V` of the future half at the time zero, traversed during the gap of its label. -/
def Blocks (γ : ℝ) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) (r : RawChain (Dec hWin 1)) : Prop :=
  ∀ n s p, r n = some (s, p) → ∃ V : Region, IsComp (onSphere (win (Sfc.halfImage η 0 .right))) V ∧
    Sfc.IsBlock γ h (Sfc.outward η 0 .right) V p ∧
    sInf {u : ℝ≥0 | pt (η.η u) ∈ V} = invL ℓ s.toNNReal ∧ sSup {u : ℝ≥0 | pt (η.η u) ∈ V} = invR ℓ s.toNNReal

/-- The intensity of the marks: a bead of the thin wedge of weight `w = 2 - k/2` and an independent filling. -/
def beadFill (γ : ℝ) : Measure (Dec hWin 1) := (beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2))).prod (Sfc.fillLaw γ)

/-! ## The law of the tagged bead -/

/-- `n_c(dB) ν_{B,right}(dz)`: a bead with one more point from the length of its right bank (the positive ray). -/
def markBead (γ c : ℝ) : Measure (HField × ℝ) := (beadMeasure γ c).bind fun h => (bankLen γ h .right).map fun x => (h, x)

/-- **The law of the tagged bead**, `eq:taglaw`: `e^{-x} n_w(dB) ν_{B,right}(dz)`, normalized; `w = 2 - k/2`, `x` the length of the left bank. -/
def tagBead (γ : ℝ) : Measure (HField × ℝ) :=
  normalize ((markBead γ (-wedgeDrift γ (2 - γ ^ 2 / 2))).withDensity fun p => ENNReal.ofReal (Real.exp (-(bankTotal γ p.1 .left).toReal)))

/-- The event `y > R` for a marked bead. -/
def longBead (γ R : ℝ) : Set (HField × ℝ) := {p | ENNReal.ofReal R < bankTotal γ p.1 .right}

end MoT.Sk24
