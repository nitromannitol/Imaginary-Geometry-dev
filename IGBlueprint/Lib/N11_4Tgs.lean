import IGBlueprint.Lib.N11_4TgaSeat
import IGBlueprint.Lib.N11_4SqoSta

/-! # Node 11.4: the two feet of each gate, on the crossing and on the flank of its side

A gate between the arc `A` of the crossing and the arc `B s` of a flank (`RefGate`) has one rail on `A` and the other one on `B s`: `A` is the lower one if it is the left arc (`ori s`, the gate
on the right side of the chord), else the upper one. `N11_4Tga.Shut.rails` only says that each rail lies on `A` or on `B s`.
* `Foot`: what `Shut` has to say more, both ends of the middle line; `shut_foot` proves it from the hypotheses of `N11_4Tga.ShutStep`.
* `side_inj`: the two gates belong to the two sides.
This file imports neither `N11_4TgaCut` nor `N11_4TgaDefs`, so that `shutStep` can use it. -/

set_option autoImplicit false
open Set

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tga
open IGBlueprint.Lib.N11_4Sqg (RefGate lft rgt)

/-- **Each gate has a foot on `A` and the other one on the arc `B` of its side**: the ends of its middle line. -/
def Foot (c : ℝ) (A : Curve) (B : Side → Curve) (G : Fin 2 → ℂ → Sph) : Prop :=
  ∀ i, ∃ y ∈ ({0, 1} : Set ℝ), G i ⟨0, y⟩ ∈ dilation c '' A.trace ∧ G i ⟨0, 1 - y⟩ ∈ dilation c '' (B (sd i)).trace

/-- One gate: the feet on the two arcs, with their heights. -/
theorem ref_foot {N C : Set Sph} {A B : Curve} {o : Bool} {δ : ℝ} {g : ℂ → Sph} (h : RefGate N C (lft o A B) (rgt o A B) δ g) :
    g ⟨0, if o then 0 else 1⟩ ∈ A.trace ∧ g ⟨0, 1 - if o then 0 else 1⟩ ∈ B.trace := by
  obtain ⟨N', C', -, -, -, G⟩ := h
  obtain ⟨⟨s₀, s₁, S, α, -, a2, a3⟩, t₀, t₁, T, β, -, b2, b3⟩ := N11_4Sqo.rails_split G.rails
  have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have e : (⟨0, if o then 0 else 1⟩ : ℂ) = N11_4Sqo.rl (!o) 0 := by cases o <;> rfl
  have e' : (⟨0, 1 - if o then 0 else 1⟩ : ℂ) = N11_4Sqo.rl o 0 := by cases o <;> exact Complex.ext rfl (by simp [N11_4Sqo.rl])
  rw [e, e', a3 0 h0, b3 0 h0]
  exact ⟨⟨_, ⟨S.lo.trans (a2 h0).1.le, (a2 h0).2.le.trans S.hi⟩, rfl⟩, _, ⟨T.lo.trans (b2 h0).1.le, (b2 h0).2.le.trans T.hi⟩, rfl⟩

/-- **The feet of the two gates**, from the gates of `N11_4Tga.ShutStep`. -/
theorem shut_foot {N C : Side → Set Sph} {A : Curve} {B : Side → Curve} {δ : ℝ} {g : Side → ℂ → Sph} (c : ℝ)
    (hg : ∀ s, RefGate (N s) (C s) (lft (ori s) A (B s)) (rgt (ori s) A (B s)) δ (g s)) : Foot c A B fun i => dilation c ∘ g (sd i) := fun i =>
  ⟨if ori (sd i) then 0 else 1, by cases ori (sd i) <;> simp, ⟨_, (ref_foot (hg (sd i))).1, rfl⟩, _, (ref_foot (hg (sd i))).2, rfl⟩

/-- The two gates belong to the two sides, also in the picture. -/
theorem side_inj (e : End) : Function.Injective fun i : Fin 2 => departSide e (sd i) := by
  intro i j h
  revert h
  cases e <;> fin_cases i <;> fin_cases j <;> simp [departSide, sd, Side.opp]

end IGBlueprint.Lib.N11_4Tgs
