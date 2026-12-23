import IGBlueprint.Lib.N50_2FinLdf
import IGBlueprint.Lib.N57_2FinGoo
import IGBlueprint.Lib.N64_2FinWlk

/-!
# Node 50.2, `LawStep`: its parts

The cells of the band come from two sources: the later lenses of `u` in the upper disk (`Ltr`, field `low d l`), and the cells between the two
sides of the closing chord (codes `e` of 47.2 with `Cod`, field `e.act K (ofl d)`).

* `LaterStep`, `InnerStep`: geometry for one sample. Each disk of the band has a valid cell, and the field of this cell is the field of its source up to a
  dilation. In both, `c T` is grounded at the target, so that the lift of the argument has no free multiple of the period.
* `DetStep`: the walls, the depths and the two sides of the closing chord determine the band. Deterministic, for two samples.
* `KerStep`: with the walls of the first label held fixed there is a record such that, given the record, the fields of the sources are independent
  and critical.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N47_2Fin (gaps)
open IGBlueprint.Lib.N47_2FinLaw (Cod Rel Btw)
open IGBlueprint.Lib.N57_2Fin (Jc Gc)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

/-! ### The sources -/

/-- The projection of the cover at the target to the plane. -/
def ovr (d : Host) : SphereMap := d.inC ∘ coverIn d.q

/-- The field of the closing chord, read outwards. -/
def ofl (d : Host) : HField := centeredOut (dual d.K) (field d)

/-- The data at the opening of the common disk, in the form of 47.2 (a slit of length zero). -/
def bas (d : Host) : Word × ℝ := N64_2Fin.base d.K (word d)

/-- The field of a lens at the walls of `u`. -/
def low (d : Host) (l : Lens) : HField := l.lowerField d.k d.u (d.b.actual d.k d.j)

/-- A lens at the walls of `u`. -/
def Lwa (d : Host) (l : Lens) : Prop := l.atWalls d.k (d.b.walls d.j) .left ∧ l.scaled

/-- The disk `T` lies over the lens `l`. -/
def Ltr (d : Host) (T : Chamber) (l : Lens) : Prop := Lwa d l ∧ BijOn (ovr d) T.U (onSphere (l.window d.u))

/-- The code `e` is a cell between the two sides of the closing chord. -/
def Cde (d : Host) (n : ℕ) (e : Cod) : Prop :=
  Btw (bnk d .left) (bnk d .right) n ∧ Rel d.K (bas d) (bnk d .left) (bnk d .right) n e

/-- A valid cell without genuine boundary. -/
def Val (d : Host) (Z : BankPair) (T : Chamber) (c : RoundCell) : Prop :=
  c.coverValid d.K .bare d.q Z T ∧ (c.projected d.q).genuine d.q = ∅

/-! ### Geometry of the valid cells -/

/-- **The cells behind the common disk.** -/
def LaterStep : Prop := Inp → Every fun d => ∀ F C Z, Fra d F C → Chd d F C → BandEq d F C Z → ∀ T ∈ Z.disks, ∀ l, Ltr d T l →
  ∃ (c : RoundCell) (a : ℝ) (ha : 0 < a), Val d Z T c ∧
    EqOn (ovr d ∘ c.f) (l.chartAt d.u ∘ dilation a) (closure half) ∧
    c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (low d l) ∧
    T.piece (pth d) = (Gc d.K (low d l)).map (c.f ∘ dilation a⁻¹ ∘ exchange)

/-- **The cells inside the common disk.** -/
def InnerStep : Prop := Inp → Every fun d => ∀ F C Z, Fra d F C → Chd d F C → BandEq d F C Z → ∀ T ∈ Z.disks, ∀ n e, Cde d n e →
  T = e.cham.image (F ∘ exchange) →
  ∃ (c : RoundCell) (a : ℝ) (ha : 0 < a), Val d Z T c ∧
    EqOn c.f (F ∘ exchange ∘ e.sp ∘ dilation a) (closure half) ∧
    c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (e.act d.K (ofl d)) ∧
    T.piece (pth d) = (e.cham.piece ((closing d).map exchange)).map (F ∘ exchange)

/-! ### Two samples -/

/-- The two hosts have the same labels, walls, depths and sides of the closing chord. -/
structure Same (d d' : Host) : Prop where
  K : d'.K = d.K
  z : d'.z = d.z
  u : d'.u = d.u
  wz : d'.b.walls d'.i = d.b.walls d.i
  wu : d'.b.walls d'.j = d.b.walls d.j
  dep : depth d' = depth d
  bnk : bnk d' = bnk d

/-- The two sides of the closing chord are in the closed half-plane, and the two walls of `u` are continuous. -/
structure Tame (d : Host) : Prop where
  bks : ∀ s, (bnk d s).trace ⊆ closure half
  lin : ∀ s, ContinuousOn (N29_5Fin.lineArc (wal d s).pos) (Icc 0 1)

/-- **The band is determined by the walls, the depths and the two sides of the closing chord.** -/
def DetStep : Prop := ∀ d d' F F' C C' Z Z', narrow d.K → d.clean → d'.clean → Site d → Site d' → resolved d → resolved d' → Tame d → Same d d' →
  Fra d F C → Fra d' F' C' → BandEq d F C Z → BandEq d' F' C' Z' → C' = C ∧ EqOn F' F (closure half) ∧ Z' = Z

/-! ### The law given the record -/

/-- A source: a lens of `u`, or a code with its number. -/
abbrev Src := Lens ⊕ (ℕ × Cod)

/-- The field of a source. -/
def Src.fld (d : Host) : Src → HField := Sum.elim (low d) fun x => x.2.act d.K (ofl d)

/-- A source of the host: a lens in the upper disk, or a cell of the closing chord. -/
def Src.ok (d : Host) : Src → Prop :=
  Sum.elim (fun l => Lwa d l ∧ onSphere (l.window d.u) ⊆ onSphere (d.C.window d.z)) fun x => Cde d x.1 x.2

/-- Two sources with different places. -/
def Src.apart (d : Host) : Src → Src → Prop
  | .inl l, .inl l' => onSphere (l.window d.u) ≠ onSphere (l'.window d.u)
  | .inr x, .inr y => x.2.cham ≠ y.2.cham
  | _, _ => True

/-- **The law `ν` of the samples with the record of `d`.** -/
structure Fib (d : Host) (D : PlaneField → Host) (ν : Measure PlaneField) : Prop where
  same : ∀ᵐ h ∂ν, Same d (D h)
  code : ∀ B ∈ gaps (bnk d), ∃ n e, Cde d n e ∧ e.cham = B
  law : ∀ x : Src, x.ok d → HasLawOn ν (fun h => x.fld (D h)) (Jc d.K)
  ind : ∀ (ι : Type) [Finite ι] (x : ι → Src), (∀ i, (x i).ok d) → Pairwise (fun i j => (x i).apart d (x j)) →
    iIndepFun (fun i h => (x i).fld (D h)) ν
  drn : ∀ n e, Cde d n e → ∀ᵐ h ∂ν,
    e.cham.piece ((closing (D h)).map exchange) = (Gc d.K (e.act d.K (ofl (D h)))).map (e.sp ∘ exchange)

/-- **The kernel part.** `Φ` stands for the facts which hold for almost every plane field. `P` is the law of the plane field when the walls of the first
label are held fixed, `V` the record, `η` the law given the record. -/
def KerStep : Prop := Inp → ∀ (Φ : PlaneField → Prop) K z L R, narrow K → Rays K z L R → ∀ i j, (∀ᵐ h ∂plaw (sd (dual K)), Φ h) →
  ∀ᵐ h₀ ∂plaw (sd (dual K)), (hst K z L R h₀ i j).clean →
    ∃ (P : Measure PlaneField) (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (V : PlaneField → S) (η : Kernel S PlaneField),
      IsProbabilityMeasure P ∧ IsMarkovKernel η ∧ Measurable V ∧
      P.map (fun h => (V h, h)) = P.map V ⊗ₘ η ∧
      HasLawOn P (fun h => (hst K z L R h i j).g) (Word.bare.field K) ∧
      ∀ᵐ h ∂P, Φ h ∧ (hst K z L R h i j).clean ∧ (hst K z L R h i j).q = (hst K z L R h₀ i j).q ∧
        Fib (hst K z L R h i j) (fun h' => hst K z L R h' i j) (η (V h))

end IGBlueprint.Lib.N50_2Fin
