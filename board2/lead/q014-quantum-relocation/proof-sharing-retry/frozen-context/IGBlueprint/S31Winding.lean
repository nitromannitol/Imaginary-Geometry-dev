import IGBlueprint.S31Banks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Curve

def winds (c : Curve) (z : ℂ) (n : ℤ) :=
  c.start = c.finish ∧ pole ∉ c.trace ∧
  ∃ a : ℝ → ℝ, ContinuousOn a unitInterval ∧
    (∀ t ∈ unitInterval, ArgOf (a t) (value (c.run t) - z)) ∧ a 1 - a 0 = n*fullTurn

def indexAt (c : Curve) (z : ℂ) := Classical.epsilon (c.winds z)

/-- Lift starting in the open gap, and follow the bordering line
in its positive direction on a terminal interval. -/
def attaches (c : Curve) (z : ℂ) (p : ℤ → Passage) (i : Fin 2) :=
  ∃ l : ℝ → ℂ, ContinuousOn l (Ico 0 1) ∧ l 0 ∈ (p 0).gapRegion (p 1) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l s)+z) = c.run s ∧
      l s ∈ closure (p 0).above ∩ closure (p 1).below) ∧
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (t : ℝ) (τ : ℝ → ℝ),
      StrictMonoOn τ (Ico s 1) ∧ BijOn τ (Ico s 1) (Ici t) ∧
      ∀ v ∈ Ico s 1, l v = (p i.val).pos (τ v)

end Curve

variable {ι Ω : Type} [MeasurableSpace Ω]

def planeSamples (k θ : ℝ) (P : Measure Ω) (z : ι → ℂ)
    (h : Ω → PlaneField) (γ : Ω → ι → Ray) :=
  SameField (.plane (period k)) k P z (fun _ => θ) h γ

def branches (z : ι → ℂ) (γ : ι → Ray) (i : ι) := planeBranch (z i) (γ i)

def treeJoin (z : ι → ℂ) (γ : ι → Ray) (i j : ι) :=
  (branches z γ i).joinPath (branches z γ j)

def walkAround (z : ι → ℂ) (L R : ι → Ray) (i j : ι) :=
  (treeJoin z L i j).join (treeJoin z R j i)

def attachesTo (k θ : ℝ) (z : ι → ℂ) (L : ι → Ray) (i j : ι) :=
  (branches z L i).attaches (z j) (sheets (.flow k 0 0) θ (L j))

def port (k θ : ℝ) (z : ι → ℂ) (L : ι → Ray) (i j : ι) :=
  Classical.epsilon (attachesTo k θ z L i j)

/-- 31.6. The winding is signed, using the order of the two joins. -/
theorem n31_6 [Countable ι] (k θ : ℝ) (P : Measure Ω) (z : ι → ℂ)
    (h : Ω → PlaneField) (L R : Ω → ι → Ray)
    (hl : planeSamples k θ P z h L) (hr : planeSamples k (θ+π) P z h R) :
    ∀ᵐ x ∂P,
      (∀ i j, z i ≠ z j → ∃! e, attachesTo k θ z (L x) i j e) ∧
      ∀ i j a, z i ≠ z j → z i ≠ z a → z j ≠ z a →
        let e := fun u => port k θ z (L x) u a
        (walkAround z (L x) (R x) i j).winds (z a) (((e i).val : ℤ) - (e j).val) := by
  sorry

end IGBlueprint
