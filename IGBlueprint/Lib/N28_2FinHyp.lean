import IGBlueprint.Lib.Stm27_5
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N28_2FinHelp
import IGBlueprint.S27ArrivalData

/-!
# Node 28.2: the two facts about conical receivers that the frozen 27.3 and 27.5 do not give

* `Persistence k`: an ordinary ray which arrives together with a conical ray at a visit which is
  NOT fresh for the conical ray (and is fresh for the ordinary one) leaves together with it. The
  frozen 27.5 gives this only when both visits are fresh.
* `ConicalHelpers k`: the frozen `ShortHelpers k` (first half of 27.3) with a conical receiver, whose
  field agrees in a window with the field of the ordinary family. The frozen 27.3 has only ordinary
  receivers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint

/-- The frozen statement of node 27.5. -/
def Frozen27_5 : Prop := IGBlueprint.Lib.Stm.n27_5

/-- **The joint experiment**: a conical ray in the field `h`, and a dense family of ordinary rays in
the zero-boundary field `g` of `V`. The law of the family is conditional on `g` being the regular
field of the conical experiment in `O`; given this field it does not look at the conical ray. -/
structure JointLaw {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (Q : Measure (Ω × S))
    (P : Measure Ω) (Λ : Measure S) (k : ℝ) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (O : Window) (l : Sheet) (V : Window) (z : ℕ → ℂ) (φ : ℝ) (g : S → Fld V)
    (δ : S → ℕ → Ray) : Prop where
  prob : IsProbabilityMeasure P
  force : p.ρ < avoid k
  root : l.z = 0
  sheet : OnSheet P k b p θ h γ O l
  fam : OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) g δ
  dense : denseList V z
  mg : Measurable g
  mδ : Measurable δ
  le : O ≤ V
  dom : P.map (fun x => l.field O p (h x)) ≪ Λ.map fun e => restrictField O (g e)
  law : ∃ (κ : Kernel (Fld O) S) (_ : IsMarkovKernel κ) (F : Ω → Fld O) (hF : Measurable F),
    (Λ.map fun e => (restrictField O (g e), e)) = (Λ.map fun e => restrictField O (g e)) ⊗ₘ κ ∧
    (fun x => l.field O p (h x)) =ᵐ[P] F ∧ Q = P ⊗ₘ κ.comap F hF

/-- **Persistence at a return of the conical ray.** A helper of the family which arrives together
with the conical ray at a visit which is not fresh for the conical ray leaves together with it. -/
def Persistence (k : ℝ) : Prop :=
  ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (Q : Measure (Ω × S)) (P : Measure Ω)
    (Λ : Measure S) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray)
    (O : Window) (l : Sheet) (V : Window) (z : ℕ → ℂ) (φ : ℝ) (g : S → Fld V) (δ : S → ℕ → Ray),
    JointLaw Q P Λ k b p θ h γ O l V z φ g δ →
    ∀ (B : Window) (j : Sheet) (i : ℕ), B ≤ O → j.z = z i → j.over B →
    ∀ᵐ e ∂Q, ∀ (m n : ℤ) (s t : ℝ),
      let a := Passage.fromRay b.U l.z (γ e.1) p θ m
      let c := Passage.fromRay V (z i) (δ e.2 i) (.flow k 0 0) φ n
      a.localArc s → ¬ a.fresh s → c.fresh t → a.pos s = c.pos t → a.pos s ∈ points B →
        l.marked b.U (γ e.1) s m → j.marked V (δ e.2 i) t n →
          a.matchedIn c k s t → a.matchedOut c k s t

/-- **Short ordinary helpers of a conical receiver.** -/
def ConicalHelpers (k : ℝ) : Prop :=
  ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (Q : Measure (Ω × S)) (P : Measure Ω)
    (Λ : Measure S) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray)
    (O : Window) (l : Sheet) (V : Window) (z : ℕ → ℂ) (φ : ℝ) (g : S → Fld V) (δ : S → ℕ → Ray),
    JointLaw Q P Λ k b p θ h γ O l V z φ g δ →
    ∀ m : ℤ, -θ * p.σ - m * p.r = -φ * chi k →
    ∀ᵐ e ∂Q,
      let a := Passage.fromRay b.U l.z (γ e.1) p θ m
      ∀ r T, a.freshInterval r T → a.pos '' Icc r T ⊆ points O → l.marked b.U (γ e.1) r m →
        ∀ N ∈ 𝓝 (a.pos r), ∃ i, ∃ s ∈ Ioo r T,
          let c := Passage.ray V (z i) (δ e.2 i) k φ
          ∃ t ∈ c.I, c.fresh t ∧ c.earlier t ⊆ N ∧ c.earlier t ∩ a.pos '' Icc r T ⊆ {a.pos s} ∧
            a.matchedOut c k s t

end IGBlueprint.Lib.N28_2Fin
