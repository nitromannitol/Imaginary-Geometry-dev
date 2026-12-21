import IGBlueprint.S31Samples

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def differentAngles (θ φ : ℝ) := ¬∃ n : ℤ, φ-θ = n*fullTurn

def interfaceValue (k c : ℝ) (same : Prop) (e : Side) :=
  if same then c else e.select (c-2*lam k) (c+2*lam k-period k)

def incidentSide (F : Flattening) (e : Side) (R : ℝ) :=
  {z | ‖F.F z‖ < R ∧ e.sign*(F.F z).im < 0}

namespace Passage

def along (a b : Passage) (s t u v : ℝ) :=
  s < t ∧ u ≠ v ∧ Icc s t ⊆ a.I ∧ uIcc u v ⊆ b.I ∧
    (a.piece s t).Simple ∧ a.piece s t = b.piece u v ∧
    InjOn a.pos (Icc s t) ∧ InjOn b.pos (uIcc u v)

/-- Heights are first field minus second field. Side e is labelled
in the direction of a. On reversed intervals use the actual forward
secant of b, measured from the corresponding earlier point. -/
def bankDeltas {U : Window} (a b : Passage) (H₀ : Fld U) (k θ φ : ℝ) :=
  ∀ s t u v, a.along b s t u v →
    ∃ n : ℤ, let c := chi k*(φ-θ) + n*period k
    ∀ i ∈ Ioo s t, ∀ j ∈ uIoo u v, a.pos i = b.pos j →
      ∀ e : Side,
        let e' := if u < v then e else e.opp
        let d := interfaceValue k c (u < v) e
        (∀ᶠ q : ℝ × ℝ in 𝓝 (i,j), i < q.1 → q.1 < t → q.2 ∈ uIoo u v →
          a.pos q.1 = b.pos q.2 →
          straightValue k e a.offset (a.arg i q.1) -
            straightValue k e' b.offset (b.arg (min j q.2) (max j q.2)) = d) ∧
        ∀ F : Flattening, F.straight a i → ∀ R : ℝ, 0 < R →
          incidentSide F e R ⊆ points U → ∀ y : ℝ,
            Represents H₀ (incidentSide F e R) (fun _ => y) → y = d

end Passage

variable {Ω : Type} [MeasurableSpace Ω]

def ordinarySample (P : Measure Ω) (b : Background) (k : ℝ)
    (z : ℂ) (θ : ℝ) (h : Ω → Fld b.U) (a : Ω → Ray) :=
  b.fits (.flow k 0 0) ∧ HasLawOn P h b.law ∧ RaySample b (.flow k 0 0) P z θ h a

/-- 31.5. Actual representatives are compared on the common open
set. They may be coupled arbitrarily. -/
theorem n31_5 (P : Measure Ω) (hp : IsProbabilityMeasure P) (k θ φ : ℝ) (hk : flowing k)
    (b c : Background) (z w : ℂ) (h : Ω → Fld b.U) (g : Ω → Fld c.U)
    (a f : Ω → Ray)
    (h₁ : ordinarySample P b k z θ h a) (h₂ : ordinarySample P c k w φ g f) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U z (a x) k θ
      let B := Passage.ray c.U w (f x) k φ
      let V := b.U ⊓ c.U
      let F := restrictField V (h x) - restrictField V (g x)
      A.bankDeltas B F k θ φ ∧
      (F = 0 → differentAngles θ φ → ¬ A.sharedAny B) := by
  sorry

end IGBlueprint
