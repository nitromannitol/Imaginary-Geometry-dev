import IGBlueprint.S27Secant
import IGBlueprint.S25InteriorData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! For a wall arrival use an end of the maximal preterminal path.
In a half-plane coordinate every incoming secant to the landing
point has principal lower argument. The integer is determined by
the actual carried lift on a final arc. -/

def late (I : Set ℝ) : Filter ℝ := ⨅ s ∈ I, 𝓟 (I ∩ Ioi s)

namespace Passage

def terminalIndex (a : Passage) (x : ℝ) (j : ℤ) :=
  Tendsto a.pos (late a.I) (𝓝 (x : ℂ)) ∧
  ∀ᶠ u in late a.I, a.pos u ∈ H ∧
    Tendsto (a.arg u) (late a.I) (𝓝 (((x : ℂ) - a.pos u).arg + j*fullTurn))

def wallGap (a : Passage) (k x w : ℝ) (e : Side) (d : ℝ) :=
  ∃ j : ℤ, a.terminalIndex x j ∧
    d = a.offset + j*period k + e.select (-lam k) (lam k - period k) - w

/-- An initial arc of b arriving at the stopped receiver a. -/
def firstAt (a b : Passage) (T s t : ℝ) :=
  T ∈ a.I ∧ s < T ∧ a.isolatedIn (a.I ∩ Iic T) s ∧ b.fresh t ∧
    a.pos s = b.pos t ∧
    Disjoint (b.pos '' (b.I ∩ Iio t)) (a.pos '' (a.I ∩ Iic T))

def earlier (a : Passage) (s : ℝ) := closure (a.pos '' (a.I ∩ Iic s))

def trial (a b : Passage) (k : ℝ) (e : Side) (T : ℝ) (V : Set ℂ) :=
  ∃ s t, a.firstAt b T s t ∧ b.earlier t ⊆ V ∧
    a.signed b k s t e 0 ∧
    (∀ᶠ u in 𝓝[<] t, b.pos u ∉ a.earlier T)

def approaching (a : Passage) (s : ℝ) (e : Side) (z : ℕ → ℂ) :=
  Tendsto z atTop (𝓝 (a.pos s)) ∧
    ∃ F : Flattening, F.straight a s ∧ ∀ᶠ n in atTop, e.sign * (F.F (z n)).im < 0

end Passage

namespace Ray

/-- Report the stopped sequence. In the plane use one common
normalization and forget the absolute turn of the whole sample. -/
def history (U : Window) (γ : Ray) (t : ℝ) :=
  let n := if U = ⊤ then (γ 0).index (min t (endTime U γ 0)) else 0
  fun i => ((γ i).absolute t).addIndex (-n)

def individual {Ω : Type} [MeasurableSpace Ω] (U : Window)
    (P : Measure Ω) (γ : Ω → Ray) (T : Ω → ℝ) :=
  RecordStop P (fun x => history U (γ x)) T ∧ ∀ᵐ x ∂P, live U (γ x) (T x)

def markedRecord {Ω : Type} (U : Window) (γ : Ω → Ray) (T : Ω → ℝ) (x : Ω) :=
  (T x,history U (γ x) (T x))

end Ray

def WallTrial (k : ℝ) (e : Side) (J : Set ℝ) :=
  let z := Complex.I
  let V := around hWin z
  let m := e.sign * lam k
  Positive (maximal (.flow k 0 0) V (fun _ => m)) {y |
    let b := Passage.ray hWin z y.1 k 0
    (Ray.rangeAt hWin z y.1 ⊆ Metric.ball 0 2) ∧
    (∃ s, Ray.fresh hWin z y.1 s) ∧
    ∃ x ∈ J, |x| < 2 ∧ Ray.lands hWin z y.1 (realPt x) ∧ b.wallGap k x m e 0}

/-- The receiver is label 0. Index choices are fixed by its
marked record. No future auxiliary information is available. -/
def ShrinkingTrials (k : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
        (a x 0).pos (s x) ≠ z 0 →
        Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
        (a x 0).approaching (s x) e (z ∘ i x) →
        ∀ O ∈ 𝓝 ((a x 0).pos (s x)), ∃ᶠ n in atTop,
          (a x 0).trial (a x (i x n)) k e (T x) O

end IGBlueprint
