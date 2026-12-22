import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4_SlitInverse
import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_SlotShift
import IGBlueprint.Lib.N27_4_WallLift

/-! The active field after a cut is the slot field (Node 27.4, card 187). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_active {W : Window} {N : Nest} (hN : N.valid) (hw : W ≤ hWin)
    {x θ k c d : ℝ} (hs : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W)
    {a : Stage} {t : ℝ≥0} (ha : InnerStage a) (ht : 0 < t) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : Lift H f α)
    (hf : MapsTo f H (H \ fillH (a.track t))) (hc : c + θ * chi k = d) (h : HField) :
    (bareCut a t f α x).localField N k (a.active k (shift h d) t) =
      slotField W N x θ k (coordField W f α (chi k) (shift h c)) := by
  have hfH : MapsTo f H H := fun z hz => (hf hz).1
  obtain ⟨t1, t2, t3, t4⟩ := cutTransition_analytic (link_hull ha t) hd hi hl hf x
  obtain ⟨-, -, -, -, -, s6, -⟩ := slit_inverse ha ht
  obtain ⟨u1, u2, u3, u4⟩ := unzip_facts ha.2.1 ha.2.2.1 t
  have hmid : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hin : points N.middle.inside ⊆ H := fun z hz => hmid hz
  have hx : ∀ z ∈ points N.middle.inside, z + (x : ℂ) ∈ H := fun z hz =>
    add_real_mem_H (x := x) (hin hz)
  have hJ : EqOn (cutTransition a t f x) (localCoord (bareCut a t f α x).embed)
      (points N.middle.inside) := fun z hz =>
    (show N4_6LaunchGeometry.closedValue (cutTransition a t f x) z = _ from
      if_pos (hin hz)).symm
  have hback : ∀ z ∈ points N.middle.inside,
      a.unzip t (localCoord (bareCut a t f α x).embed z) = f (z + (x : ℂ)) := fun z hz => by
    rw [← hJ hz]
    exact s6 (hf (hx z hz))
  have hgt : IsGeneratingTrace a.W ⊤ a.η := by
    have h1 := ha.1.1
    rw [ha.2.2.2.1] at h1
    exact h1
  have hlog := InteractingSLE.Sec7.Lemma71O.canonDerivLog_eqOn_logDerivFwd hgt ha.2.1 ha.2.2.1 t
  rw [slot_shift hw hs hd hi hfH hl hc h, active_eq_coordField]
  have e1 : (bareCut a t f α x).localField N k (coordField hWin (a.unzip t)
      (fun z => -(QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) (chi k)
      (shift h d)) =
      pullAdd N.middle.inside (a.unzip t ∘ localCoord (bareCut a t f α x).embed)
        (fun z => -(chi k) * -(QuantumZipper.logDerivFwd a.toDrive.realDriver t
            (a.unzip t (localCoord (bareCut a t f α x).embed z))).im +
          -(chi k) * postCutArg a t f α x z) (shift h d) :=
    N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := N.middle.inside)
      (a := fun z => -(chi k) * -(QuantumZipper.logDerivFwd a.toDrive.realDriver t
        (a.unzip t z)).im) u1 u3
      (show MapsTo (a.unzip t) (points hWin) (points hWin) from u2) (continuousOn_const.mul u4)
      ((t1.mono hin).congr fun z hz => (hJ hz).symm) ((t2.mono hin).congr hJ)
      ((t3.mono_left hin).congr hJ) (continuousOn_const.mul (t4.1.mono hin)) (shift h d)
  rw [e1]
  refine N4_6FieldRead.pullAdd_congr_on (shift h d) (fun z hz => hback z hz) (fun z hz => ?_)
  have g3 : postCutArg a t f α x z = α (z + (x : ℂ)) +
      (QuantumZipper.logDerivFwd a.toDrive.realDriver t (f (z + (x : ℂ)))).im :=
    congrArg (fun w : ℂ => α (z + (x : ℂ)) + w.im) (hlog (hf (hx z hz)))
  change -(chi k) * -(QuantumZipper.logDerivFwd a.toDrive.realDriver t
      (a.unzip t (localCoord (bareCut a t f α x).embed z))).im +
    -(chi k) * postCutArg a t f α x z = -(chi k) * α (z + (x : ℂ))
  rw [hback z hz, g3]
  ring

end IGBlueprint.Lib.N27_4
