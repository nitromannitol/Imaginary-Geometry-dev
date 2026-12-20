import IGBlueprint.Lib.N22_1RayLift
import IGBlueprint.Lib.N22_1Clip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N29_2Seq

theorem liftRay_cont {e : PlaneRay} (he : e∈planeCont) (i : ℤ) : liftRay e i∈planeCont :=
  ⟨⟨he.1.1.add continuous_const,he.1.2⟩,he.2⟩

theorem measurable_liftRay {Ω : Type} [MeasurableSpace Ω] {E : Ω→PlaneRay} (hE : Measurable E)
    (hC : ∀ x,E x∈planeCont) {I : Ω→ℤ} (hI : Measurable I) : Measurable (fun x=>liftRay (E x) (I x)) := by
  have hV (u : ℝ) := measurable_planeEval hE hC (measurable_const : Measurable (fun _ : Ω=>u))
  have hJ : Measurable (fun x=>(I x:ℝ)*fullTurn) := ((measurable_of_countable (fun n : ℤ=>(n:ℝ))).comp hI).mul_const _
  refine measurable_planeRay_of (fun u=>(hV u).1.add hJ) (fun u=>(hV u).2.1) (fun u=>(hV u).2.2) ?_ ?_
  · have he : (fun x=>decide (Continuous (liftRay (E x) (I x)).U ∧ Continuous (liftRay (E x) (I x)).η))=fun _=>true := by
      funext x;exact decide_eq_true (liftRay_cont (hC x) (I x)).1
    rw [he];exact measurable_const
  · have he : (fun x=>decide (Continuous (liftRay (E x) (I x)).X))=fun _=>true := by
      funext x;exact decide_eq_true (liftRay_cont (hC x) (I x)).2
    rw [he];exact measurable_const

theorem liftRay_geometric {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) (i : ℤ) : (liftRay e i).geometricTo T := by
  refine ⟨he.1,he.2.1.add continuousOn_const,he.2.2.1,?_⟩
  intro s hs
  obtain ⟨hX,hTip,hcont,hstep⟩ := he.2.2.2 s hs
  have hw : (liftRay e i).w s=e.w s := by unfold PlaneRay.w;rw [liftRay_frac]
  refine ⟨hX,?_,?_,?_⟩
  · change reciprocalDisk (e.trace s) s (e.inv s) ∧ e.inv s (cpt ((liftRay e i).w s))=pt (e.η s)
    rwa [hw]
  · rw [liftRay_inward]
    exact hcont
  · intro t ht
    have hh := hstep t ht
    unfold PlaneRay.step at hh ⊢
    rw [liftRay_inward]
    exact hh

theorem liftRay_oldPoint (e : PlaneRay) (i : ℤ) (s t x y : ℝ) :
    (liftRay e i).oldPoint s t x y ↔ e.oldPoint s t x y := by
  constructor
  · rintro ⟨g,hs,ht,hg⟩
    refine ⟨fun u=>g u+(i:ℝ)*fullTurn,?_,?_,?_⟩
    · change g s+ (e.U s+(i:ℝ)*fullTurn)=x at hs
      linarith
    · change g t+ (e.U t+(i:ℝ)*fullTurn)=y at ht
      linarith
    · intro u hu
      obtain ⟨hU,hD⟩ := hg u hu
      change g u+(e.U u+(i:ℝ)*fullTurn)∈Ioo 0 fullTurn at hU
      change HasDerivWithinAt g (Real.cot ((g u+(e.U u+(i:ℝ)*fullTurn))/2)) (Icc s t) u at hD
      rw [show g u+(i:ℝ)*fullTurn+e.U u=g u+(e.U u+(i:ℝ)*fullTurn) by ring]
      exact ⟨hU,hD.add_const _⟩
  · rintro ⟨g,hs,ht,hg⟩
    refine ⟨fun u=>g u-(i:ℝ)*fullTurn,?_,?_,?_⟩
    · change g s-(i:ℝ)*fullTurn+(e.U s+(i:ℝ)*fullTurn)=x
      linarith
    · change g t-(i:ℝ)*fullTurn+(e.U t+(i:ℝ)*fullTurn)=y
      linarith
    · intro u hu
      change g u-(i:ℝ)*fullTurn+(e.U u+(i:ℝ)*fullTurn)∈Ioo 0 fullTurn ∧ _
      have hE : g u-(i:ℝ)*fullTurn+(e.U u+(i:ℝ)*fullTurn)=g u+e.U u := by ring
      refine ⟨hE.symm ▸ (hg u hu).1,?_⟩
      change HasDerivWithinAt (fun u=>g u-(i:ℝ)*fullTurn) (Real.cot ((g u-(i:ℝ)*fullTurn+(e.U u+(i:ℝ)*fullTurn))/2)) (Icc s t) u
      rw [hE]
      exact (hg u hu).2.sub_const _

theorem liftRay_canonical {e : PlaneRay} {T : ℝ} (he : e.canonicalTo T) (i : ℤ) : (liftRay e i).canonicalTo T := by
  refine ⟨liftRay_geometric he.1 i,?_⟩
  unfold PlaneRay.passiveTo PlaneRay.coherentTo at *
  simp only [liftRay_oldPoint,show ∀ s,(liftRay e i).cut s=e.cut s from fun _=>rfl]
  exact he.2

end IGBlueprint.Lib.N22_1
