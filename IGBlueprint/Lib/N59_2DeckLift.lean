import IGBlueprint.Lib.N59_2DeckReal
import IGBlueprint.Lib.N59_2HydroLift
import IGBlueprint.Lib.N59_2HydroArgBoundary
import IGBlueprint.Lib.N59_2FreshTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

def deckShiftArg (n : ℤ) (z : ℂ) : ℝ :=
    -2*(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z).arg

theorem deckShiftArg_lift (n : ℤ) : Lift H (localCoord (coverShift n)) (deckShiftArg n) := by
  let t := fullTurn*(n:ℝ)
  have h := (mobius_normalized_argument (a:=1) (b:=0) (c:=-t) (d:=1) (x:=0)
    (by norm_num) (by norm_num)).1
  have he (z : ℂ) (hz : z∈H) : localCoord (coverShift n) z=realMobius 1 0 (-t) 1 z := by
    rw [coverShift_localCoord hz n]
    simp [realMobius,t,sub_eq_add_neg,add_comm]
  have harg (z : ℂ) : deckShiftArg n z=-2*(((↑(-t):ℂ)*z+1)/(((-t)*0+1:ℝ):ℂ)).arg := by
    simp [deckShiftArg,t,sub_eq_add_neg,add_comm]
  refine ⟨h.1.congr (fun z hz => harg z),fun z hz => ?_⟩
  have hEq : localCoord (coverShift n) =ᶠ[𝓝 z] realMobius 1 0 (-t) 1 :=
    (QuantumZipper.isOpen_H.eventually_mem hz).mono (fun w hw => he w hw)
  rw [harg z,hEq.deriv_eq]
  exact h.2 z hz

theorem deckShiftArg_zero_at_real (n : ℤ) {r : ℝ}
    (hr : 0<1-fullTurn*(n:ℝ)*r) :
    Tendsto (deckShiftArg n) (𝓝[H] (r:ℂ)) (𝓝 0) := by
  let t := fullTurn*(n:ℝ)
  have h := (mobius_normalized_argument (a:=1) (b:=0) (c:=-t) (d:=1) (x:=0)
    (by norm_num) (by norm_num)).2 r (by simpa [t,sub_eq_add_neg,add_comm] using hr)
  change Tendsto (fun z => -2*(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z).arg) (𝓝[H] (r:ℂ)) (𝓝 0)
  simpa [t,sub_eq_add_neg,add_comm] using h

/-- If the two hydro arguments and the transition lifts share their
boundary normalization, the physical cover lift changes by the exact
integer deck increment. -/
theorem cover_chart_lift_change {A : Curve} {u : ℂ} (hu : u∈H)
    (ha : A.liftedStem u) (hopen : A.openTrace⊆half) (n : ℤ)
    {a b c d : ℝ} (hdet : 0<a*d-b*c)
    (he : EqOn ((A.map (coverShift n)).hydroChart ∘ mobiusSphere a b c d)
      (coverShift n ∘ A.hydroChart) (closure half))
    {β : ℂ→ℝ} (hβ : Lift H (realMobius a b c d) β)
    {r : ℝ} (h₁ : Tendsto (fun z => (A.map (coverShift n)).hydroArg (realMobius a b c d z)+β z)
      (𝓝[H] (r:ℂ)) (𝓝 0))
    (h₂ : Tendsto (fun z => deckShiftArg n (localCoord A.hydroChart z)+A.hydroArg z)
      (𝓝[H] (r:ℂ)) (𝓝 0)) :
    ∀ z∈H,
      coverArgument (localCoord (A.map (coverShift n)).hydroChart (realMobius a b c d z))+
        (A.map (coverShift n)).hydroArg (realMobius a b c d z)+β z =
      coverArgument (localCoord A.hydroChart z)+A.hydroArg z+fullTurn*(n:ℝ) := by
  let B := A.map (coverShift n)
  let f := localCoord A.hydroChart
  let g := localCoord B.hydroChart
  let M := realMobius a b c d
  let T := localCoord (coverShift n)
  obtain ⟨hb,hopen'⟩ := coverShift_liftedStem hu ha hopen n
  have hf := finite_halfCut_hydro ⟨0,ha.2.1⟩ ha.2.2.1.1
  have hg := finite_halfCut_hydro ⟨0,hb.2.1⟩ hb.2.2.1.1
  have hfa := finite_hydroArg_lift ⟨0,ha.2.1⟩ ha.2.2.1.1
  have hga := finite_hydroArg_lift ⟨0,hb.2.1⟩ hb.2.2.1.1
  have hfc := Hydro.isConformalBijection_localCoord hf.1.1
  have hgc := Hydro.isConformalBijection_localCoord hg.1.1
  have hm (z : ℂ) (hz : z∈H) : M z∈H := realMobius_mem_H hdet hz
  have hF (z : ℂ) (hz : z∈H) : f z∈H := (hfc.2.mapsTo hz).1
  have hEq (z : ℂ) (hz : z∈H) : g (M z)=T (f z) := by
    have h := he (subset_closure (show pt z∈half from ⟨z,hz,rfl⟩))
    change B.hydroChart (mobiusSphere a b c d (pt z))=coverShift n (A.hydroChart (pt z)) at h
    rw [mobiusSphere_pt hdet (realMobius_denom_ne_zero hdet hz)] at h
    obtain ⟨w,hw,heq⟩ := hf.1.1.2.2.1.mapsTo (show pt z∈half from ⟨z,hz,rfl⟩)
    rw [←heq] at h
    change localCoord B.hydroChart (M z)=localCoord (coverShift n) (localCoord A.hydroChart z)
    rw [Hydro.localCoord_pt heq.symm]
    exact congrArg value h
  have hM : DifferentiableOn ℂ M H := fun z hz =>
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero hdet hz)).differentiableAt.differentiableWithinAt
  have hTd : DifferentiableOn ℂ T H := fun z hz =>
    (differentiableAt_of_deriv_ne_zero ((deckShiftArg_lift n).2 z hz).1).differentiableWithinAt
  have hcal := calibrated_compositions_equal QuantumZipper.isOpen_H QuantumZipper.isOpen_H hfc.1 hgc.1 hTd hM hF hm
    hfa hga (deckShiftArg_lift n) hβ hEq h₁ h₂
  intro z hz
  have hdeck := cover_deck_lift_change (hF z hz) n
  change coverArgument (T (f z))-2*(1-((fullTurn*(n:ℝ):ℝ):ℂ)*f z).arg=coverArgument (f z)+fullTurn*(n:ℝ) at hdeck
  change coverArgument (g (M z))+B.hydroArg (M z)+β z=coverArgument (f z)+A.hydroArg z+fullTurn*(n:ℝ)
  rw [hEq z hz]
  have h := hcal hz
  change B.hydroArg (M z)+β z=deckShiftArg n (f z)+A.hydroArg z at h
  dsimp only [deckShiftArg] at h
  linarith

end IGBlueprint.Lib.N59_2
