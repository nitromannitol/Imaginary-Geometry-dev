import IGBlueprint.Lib.N11_4Tgs
import IGBlueprint.Lib.N11_4TgaDefs

/-! # Node 11.4: the clause `foot` of `TrimGateAt`, with both ends of the gates

`foot`: each gate goes from the crossing of the first box to the trimmed flank of its side, and the two sides are different; from the hypotheses of `N11_4Tga.ReadStep .redraw` and the
companion `Foot` of `Shut`, which `shut_foot` gives for the gates of `N11_4Tga.ShutStep`. The hypotheses `hA`, `hB` of `ReadStep` carry the two arcs from the base coordinates (`scl J₀ x`) to
the crossing (`height₀`) and to the trimmed flanks. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tga

/-- **The clause at one chord.** -/
theorem foot_of {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {A : Curve} {B : Side → Curve} {G : Fin 2 → ℂ → Sph}
    (hA : dilation (scl J₀ x) '' A.trace ⊆ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ∩ x.P.trace)
    (hB : ∀ t, dilation (scl J₀ x) '' (B t).trace ⊆ ((trim J₀ J₁ κ x).2.1 t).trace) (F : Foot (scl J₀ x) A (fun s => B (departSide J₀.e s)) G) :
    ∃ s : Fin 2 → Side, Function.Injective s ∧ ∀ i, ∃ y ∈ ({0, 1} : Set ℝ),
      G i ⟨0, y⟩ ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ∧ G i ⟨0, 1 - y⟩ ∈ ((trim J₀ J₁ κ x).2.1 (s i)).trace :=
  ⟨_, side_inj J₀.e, fun i => (F i).imp fun _ h => ⟨h.1, (hA h.2.1).1, hB _ h.2.2⟩⟩

/-- **Each gate goes from the crossing to the trimmed flank of its side**, from the hypotheses of `N11_4Tga.ReadStep .redraw` and `Foot`. -/
theorem foot : MidSetupAt .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom .redraw →
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∀ (N C : Set Sph) (KA : Set Curve) (KB : Side → Set Curve), N11_4Sqg.Pair N C → Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB →
      ∀ (C' : Side → Set Sph) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph), (∀ s, C ⊆ C' s) →
        dilation (scl J₀ x) '' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace ⊆
          dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace ∩ x.P.trace →
        (∀ t, dilation (scl J₀ x) '' (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 t).trace ⊆ ((trim J₀ J₁ .redraw x).2.1 t).trace) →
        (∀ i, EqOn (W (trim J₀ J₁ .redraw x) i) (phys (x.key J₀ J₁ .redraw) i) withRails) →
        Shut x.d (scl J₀ x) (backN J₀ .redraw) C' (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1)
          (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) (phys (x.key J₀ J₁ .redraw)) →
        Foot (scl J₀ x) (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s))
          (phys (x.key J₀ J₁ .redraw)) →
        ∃ s : Fin 2 → Side, Function.Injective s ∧ ∀ i, ∃ y ∈ ({0, 1} : Set ℝ),
          phys (x.key J₀ J₁ .redraw) i ⟨0, y⟩ ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace ∧
          phys (x.key J₀ J₁ .redraw) i ⟨0, 1 - y⟩ ∈ ((trim J₀ J₁ .redraw x).2.1 (s i)).trace :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB _ _ F => foot_of hA hB F

end IGBlueprint.Lib.N11_4Tgs
