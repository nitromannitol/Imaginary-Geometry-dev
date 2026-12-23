import IGBlueprint.Lib.N72_6FinGraC
import IGBlueprint.Lib.N72_6FinGraD
import IGBlueprint.Lib.N72_6FinGraF
import IGBlueprint.Lib.N72_6FinGraG
import IGBlueprint.Lib.N72_8FinText
import IGBlueprint.Lib.N66_3FinCel

/-!
# Node 72.6, `GraphStep`: the parts

Everything is read on the space `Cp` of codes (`N24_2Fin.pc`), which is standard Borel; `rc`, `bc`, `hc` are the path, the banks and the field in the half-plane there.
* `KnownStep`: the field determines the banks. It is the second clause of 72.8.
* `RoughStep`: the turned path has no piece on a simple arc.
* `PastStep`: the marks, the good times, the law of the field, and the kernel of the field given the past at a fixed time.
* `BankStep`: the kernel of the field given the banks, with a mean which is read from the field.
* `JoinStep` (general): two records with kernels, the first one read from the field, have a joint kernel.
* `MeanStep`: on a fibre of the banks the field of a cell has the force means of the path, with an integer multiple of `K - 4` at the edges.
`N72_6FinGraI` has the assembly.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N43_5Fin (Grows Mean)
open IGBlueprint.Lib.N23_1Fin (ForceEq)
open IGBlueprint.Lib.N24_2Fin (cod pc pd)
open IGBlueprint.Lib.N33_1Fin (dh)
open IGBlueprint.Lib.N66_3Fin (Ed Knl Knh)
open IGBlueprint.Lib.N29_8Fin (bR)
open IGBlueprint.Lib.N57_2Fin (liftC)

/-! ### The space of codes -/

/-- The codes of pairs. -/
abbrev Cp : Type := N21_1Pair.RadialCode × DiskField

/-- The path of a code. -/
def rc (y : Cp) : Radial := (pd y).1

/-- The law of the codes. -/
def Pc (p : ConeProfile) : Measure Cp := (markedLaw p).map pc

/-- The banks of a code. -/
def bc (p : ConeProfile) (y : Cp) : BankPair := banks p (pd y)

/-- The field of the disc, turned by `π`, in the half-plane. -/
def Eh (K : ℝ) (g : DiskField) : HField := Ed K I_H (N36_2Fin.Rad.rot π 0 g)

/-- The part of the half-plane which the banks leave open. -/
def Ao (Z : BankPair) : Set ℂ := H \ {z | pt z ∈ coverIn Complex.I '' Z.rim}

/-- The part of the half-plane which the past of the turned path leaves open. -/
def Or (r : Radial) (t : ℝ≥0) : Set ℂ := dh Complex.I '' (tr r).residual t

/-- The complement of an open part of the half-plane is connected on the sphere. -/
def Rem (A : Set ℂ) : Prop := IsConnected (pt '' A)ᶜ

/-- The marks and the means `N` of one path. -/
structure Past (p : ConeProfile) (N : Radial → ℝ≥0 → DiskField) (r : Radial) : Prop where
  tame : N51_1Fin.Tame r
  force : ∀ k : (markedWord p).Idx, ForceEq r.W (r.gap (markedWord p) k)
  start : ∀ k : (markedWord p).Idx, r.gap (markedWord p) k 0 = (markedWord p).gap k
  mean : r.sealedMeans (markedWord p) p.K (-p.b) p.C (N r)

/-! ### The parts on the law of the cone -/

/-- **The banks are read from the field** (second clause of 72.8). -/
def KnownStep : Prop := ∀ p, Fit p → N72_8Fin.KnownClause p

/-- **The turned path has no piece on a simple arc.** -/
def RoughStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, N64_8Fin.Rough (tr x.1)

/-- **The past.** `F`: the record of the past at the time `t`, from which the code of the stopped path is read. -/
def PastStep : Prop := ∀ p, Fit p → (∃ m, Mean m ∧ GFF (Pc p) (fun y => Eh p.K y.2) m) ∧
  ∃ (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0), Function.Injective s ∧ DenseRange s ∧ (∀ᵐ y ∂Pc p, Past p N (rc y)) ∧
    (∀ i, ∀ᵐ y ∂Pc p, ∀ k : (markedWord p).Idx, (rc y).gap (markedWord p) k (s i) ∈ Ioo 0 (2 * π)) ∧
    ∀ t, ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (F : Cp → Y) (S : Y → Set ℂ) (e : Y → N21_1Pair.RadialCode), Measurable e ∧
      KernO (Pc p) (fun y => Eh p.K y.2) F S (fun y => Eh p.K (N (rc y) t)) ∧
      ∀ᵐ y ∂Pc p, e (F y) = cod t (tr (rc y)) ∧ H \ S (F y) = Or (rc y) t ∧ Rem (H \ S (F y))

/-- **The banks.** `F`: a record of the banks and of a mean around them, which is read from the field. -/
def BankStep : Prop := ∀ p, Fit p → N72_8Fin.KnownClause p → (∀ᵐ x ∂markedLaw p, shape p x (banks p x)) → (∃ T, Around p T) →
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (F : Cp → Y) (S : Y → Set ℂ) (T₀ : Cp → HField) (e : Y → BankPair), Measurable e ∧
    KernO (Pc p) (fun y => Eh p.K y.2) F S T₀ ∧ Recovers (Pc p) (fun y => Eh p.K y.2) F ∧
    ∀ᵐ y ∂Pc p, e (F y) = bc p y ∧ H \ S (F y) = Ao (bc p y) ∧ Rem (H \ S (F y))

/-- **Two records, of which the first one is read from the field** (general): the joint kernel given both and the mean, the banks which it misses, and the growth
of its mean. -/
def JoinStep : Prop := ∀ (Ω Y₁ Y₂ : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y₁] [StandardBorelSpace Y₁] [MeasurableSpace Y₂]
  [StandardBorelSpace Y₂] (P : Measure Ω) (h : Ω → HField) (m : ℂ → ℝ) (F₁ : Ω → Y₁) (F₂ : Ω → Y₂) (S₁ : Y₁ → Set ℂ) (S₂ : Y₂ → Set ℂ) (T₁ T₂ : Ω → HField),
  Mean m → GFF P h m → KernO P h F₁ S₁ T₁ → KernO P h F₂ S₂ T₂ → Recovers P h F₁ → (∀ᵐ ω ∂P, Rem (H \ S₁ (F₁ ω)) ∧ Rem (H \ S₂ (F₂ ω))) →
    ∃ M : Ω → HField, Measurable M ∧ KernO P h (fun ω => ((F₁ ω, F₂ ω), M ω)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M ∧
      ∀ᵐ ω ∂P, inheritsOn (H \ S₁ (F₁ ω)) (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) (T₁ ω) (M ω) ∧
        inheritsOn (H \ S₂ (F₂ ω)) (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) (T₂ ω) (M ω) ∧ Grows (S₁ (F₁ ω) ∪ S₂ (F₂ ω)) (M ω)

/-! ### One fibre of the banks -/

/-- The traversal of the disk `C` in the chart `F`. -/
def trv (r : Radial) (C : Chamber) (F : SphereMap) : Trg := ⟨Complex.I, tr r, liftC (tr r), C, F⟩

/-- **What is used of the law `J` on the fibre of the banks `Z`.** `r`, `g`: the path and the field. `T₀`: the mean given the banks. `s`: the observed times. `ℋ`, `M`: what
is known at them, and the means. -/
structure CFib (p : ConeProfile) {Ω : Type} [mΩ : MeasurableSpace Ω] (r : Ω → Radial) (g : Ω → DiskField) (T₀ : Ω → HField) (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0)
    (ℋ : ℕ → MeasurableSpace Ω) (M : ℕ → Ω → HField) (Z : BankPair) (J : Measure Ω) : Prop where
  prob : IsProbabilityMeasure J
  shp : ∃ x, shape p x Z
  path : AEMeasurable (fun ω => tr (r ω)) J
  fld : Measurable g
  trav : ∀ᵐ ω ∂J, ∀ C ∈ Z.disks, ∀ F, StripChart F C.U C.enter C.leave → Trw (tr (r ω)) (trv (r ω) C F)
  rad : ∀ᵐ ω ∂J, Past p N (r ω)
  gap : ∀ i, ∀ᵐ ω ∂J, ∀ k : (markedWord p).Idx, (r ω).gap (markedWord p) k (s i) ∈ Ioo 0 (2 * π)
  ban : ∃ 𝒢 : MeasurableSpace Ω, 𝒢 ≤ mΩ ∧ AEMeasurable T₀ J ∧ ∀ φ : HTest, ∀ᵐ ω ∂J,
    condExp 𝒢 J (fun ω => cis (Eh p.K (g ω) φ)) ω = charGaussian (T₀ ω φ) (greenCov (Ao Z) φ φ)
  banH : ∀ᵐ ω ∂J, HarmonicDist (T₀ ω) (Ao Z)
  le : ∀ i, ℋ i ≤ mΩ
  code : ∀ i, readSigma J (fun ω => cod (s i) (tr (r ω))) ≤ ℋ i
  meas : ∀ i, Measurable (M i)
  ker : ∀ i, ∀ φ : HTest, ∀ᵐ ω ∂J, condExp (ℋ i) J (fun ω => cis (Eh p.K (g ω) φ)) ω = charGaussian (M i ω φ) (greenCov (Ao Z ∩ Or (r ω) (s i)) φ φ)
  kerH : ∀ i, ∀ᵐ ω ∂J, IsOpen (Ao Z ∩ Or (r ω) (s i)) ∧ HarmonicDist (M i ω) (Ao Z ∩ Or (r ω) (s i)) ∧
    inheritsOn (Ao Z) (Ao Z ∩ Or (r ω) (s i)) (T₀ ω) (M i ω) ∧ inheritsOn (Or (r ω) (s i)) (Ao Z ∩ Or (r ω) (s i)) (Eh p.K (N (r ω) (s i))) (M i ω) ∧
    ∃ S : Set ℂ, H \ S = Ao Z ∩ Or (r ω) (s i) ∧ Grows S (M i ω)

/-- **The means in a cell.** On a fibre of the banks the field of the cell has the kernels of the labels (`Knl`, `Knh` of 66.3), with an integer multiple of `K - 4` at
the edges. The half path is the traversal of the disk in the clock of its capacity. -/
def MeanStep : Prop := ∀ (p : ConeProfile), p.good → p.a₀ ≤ p.r → ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (r : Ω → Radial) (g : Ω → DiskField)
  (T₀ : Ω → HField) (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0) (ℋ : ℕ → MeasurableSpace Ω) (M : ℕ → Ω → HField) (Z : BankPair) (J : Measure Ω),
  Function.Injective s → DenseRange s → CFib p r g T₀ N s ℋ M Z J → ∀ C ∈ Z.disks, ∀ d, Cell p Z C d →
    HasLawOn J (fun ω => cellField p d ((r ω), g ω)) ((d.b.innerWord p.K).field p.K) →
      let j := fun ω => trv (r ω) C (d.f ∘ exchange)
      let E := fun i => {ω | ∃ t, 0 < t ∧ globalTime (j ω) t = s i}
      let T := fun i ω => Function.invFun (globalTime (j ω)) (s i)
      let v := d.b.innerWord p.K
      ∃ (G : Set Ω) (W : Ω → ℝ≥0 → ℝ) (n : ℕ → Ω → ℤ) (𝒦 : ℕ → MeasurableSpace Ω) (M' : ℕ → Ω → HField) (D : ℕ → Ω → Set ℂ), (∀ᵐ ω ∂J, ω ∈ G) ∧
        G ⊆ Gr (fun ω => tr (r ω)) j C (d.f ∘ exchange) ∧
        Knl J (fun i ω => cod (s i) (tr (r ω))) G E T (fun ω => hatX (j ω)) p.K v (bR p.K v) (p.K - 4) (fun ω => cellField p d ((r ω), g ω)) W n 𝒦 M' D ∧
        Knh J G E T (fun ω => hatX (j ω)) W M' D

end IGBlueprint.Lib.N72_6Fin.Gra
