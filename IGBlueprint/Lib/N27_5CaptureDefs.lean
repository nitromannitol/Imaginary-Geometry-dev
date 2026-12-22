import IGBlueprint.S27Common
import IGBlueprint.Lib.N27_5Defs

/-! The helper ensemble used to compare two views (Node 27.5, capture). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

variable {Ω : Type} [MeasurableSpace Ω]

/-- Row, column and repetition of a helper ray. -/
abbrev Lab := Fin 2 × ℕ × ℕ
abbrev Draw := Lab → Ray
abbrev List2 := Fin 2 → ℕ → ℂ

def diskLaw0 (U : Window) := gffLaw U (fun _ => 0)

def auxRay (k : ℝ) (U : Window) (z : List2) (θ : Fin 2 → ℝ)
    (y : Draw) (i : Lab) :=
  Passage.ray U (z i.1 i.2.1) (y i) k (θ i.1)

def Ensemble (k : ℝ) (U : Window) (z : List2) (θ : Fin 2 → ℝ)
    (μ : Measure (Fld U × Draw)) (Q : Kernel (Fld U) Draw) : Prop :=
  OrdinaryFamily (Background.proper U (fun _ => 0)) k μ
    (fun i : Lab => z i.1 i.2.1) (fun i => θ i.1) Prod.fst Prod.snd ∧
  IsMarkovKernel Q ∧ μ = (diskLaw0 U).compProd Q ∧
  (∀ᵐ f ∂diskLaw0 U, iIndepFun (fun i (y : Draw) => y i) (Q f))

def OnList (R : Test) {D : Window} (H : Fld D) (a : Passage) (s : ℝ)
    (w : ℕ → ℂ) : Prop :=
  ∃ l r : ℚ, (l : ℝ) < s ∧ s < (r : ℝ) ∧ Icc (l : ℝ) (r : ℝ) ⊆ a.I ∧
    MapsTo a.pos (Icc (l : ℝ) (r : ℝ)) (points D) ∧
    InjOn a.pos (Icc (l : ℝ) (r : ℝ)) ∧
    ∃ j, w j ∈ points D ∧ R D (shift H (-a.offset)) (w j) (a.piece l r)

def Appears (D U : Window) (w : ℕ → ℂ) (y : Draw) (i : Fin 2)
    (a : Passage) (s : ℝ) : Prop :=
  ∃ l r : ℚ, (l : ℝ) < s ∧ s < (r : ℝ) ∧ Icc (l : ℝ) (r : ℝ) ⊆ a.I ∧
    InjOn a.pos (Icc (l : ℝ) (r : ℝ)) ∧
    ∃ j n e : ℕ, Runs D (Ray.geometry U (w j) (y (i,j,n)) e) (a.piece l r)

def HitCopy (k : ℝ) (U : Window) (z : List2) (θ : Fin 2 → ℝ)
    (y : Draw) (i : Fin 2) (a : Passage) (s : ℝ) : Prop :=
  ∃ j n : ℕ, ∃ w : ℝ, let u := auxRay k U z θ y (i,j,n)
    u.fresh w ∧ u.pos w = a.pos s ∧ SameRead k a u s w

def ReadAll (k : ℝ) (T : GatePair → Set HField) (D U : Window)
    (z : List2) (θ : Fin 2 → ℝ) (f : Fld U) (y : Draw) : Prop :=
  ∀ j n j' n' : ℕ, let u := auxRay k U z θ y (0,j,n)
    let v := auxRay k U z θ y (1,j',n')
    ∀ s t, u.freshAt v s t → u.pos s ∈ points D →
      LocalRule k T (restrictField D f) u v s t

def ReadyOn (k : ℝ) (D U O : Window) (z : List2) (θ : Fin 2 → ℝ)
    (i : Fin 2) (d : View Ω) (m : ℤ) (x : Ω) (y : Draw) : Prop :=
  ∀ s, (d.line x m).fresh s → (d.line x m).pos s ∈ points D →
    d.l.marked d.b.U (d.γ x) s m → HitCopy k U z θ y i (d.line x m) s

end IGBlueprint.Lib.N27_5
