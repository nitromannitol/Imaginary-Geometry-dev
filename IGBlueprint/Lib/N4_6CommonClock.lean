import IGBlueprint.Lib.N4_6ClearArc
import IGBlueprint.Lib.N4_5B

/-! The common directed incoming piece identifies the two original clocks by
an order isomorphism. Thus landing-end tests at the same physical point do
not require the two capacity times to agree. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N4_6CommonClock

open IGBlueprint IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_5B

/-- Injective parametrizations of the same oriented curve are related by an
increasing homeomorphism of the unit interval. -/
theorem exists_common_clock {p q : RawCurve} (hp : Function.Injective p) (hq : Function.Injective q)
    (he : Curve.ofRaw p = Curve.ofRaw q) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t, p t = q (e t) := by
  let ep : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective (Phi p)
    ((Phi_mono p).strictMono_of_injective (Phi_inj hp)) (Phi_surj p (clock_pos hp))
  let eq : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective (Phi q)
    ((Phi_mono q).strictMono_of_injective (Phi_inj hq)) (Phi_surj q (clock_pos hq))
  let e := ep.trans eq.symm
  have hep : ∀ u, ep u = Phi p u := fun u => congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) u
  have heq : ∀ u, eq u = Phi q u := fun u => congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) u
  refine ⟨e,fun u => ?_⟩
  have hclock : Phi q (e u) = Phi p u := by
    rw [← heq,← hep]
    exact eq.apply_symm_apply (ep u)
  rw [← run_Phi hp u,← run_Phi hq (e u),he,hclock]

/-- The actual bank piece is the raw affine restriction of the original
curve, mapped by the inverse bank chart. -/
theorem bank_piece_raw_of_interval {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ 1)
    (hinside : c.run '' Icc u t ⊆ A.neighborhood C) (hinj : InjOn c.run (Icc u t)) :
    ∃ p : RawCurve, A.piece C c u t = Curve.ofRaw p ∧
      Function.Injective p ∧ ∀ θ : unitInterval,
        p θ = InverseOn A.f (closure (onSphere C.inside)) (c.run (u+(t-u)*θ)) := by
  let K := A.neighborhood C
  let f := InverseOn A.f (closure (onSphere C.inside))
  let P := partP c u t
  have hP (θ : unitInterval) : P θ ∈ K := by
    apply hinside
    refine ⟨u+(t-u)*(θ : ℝ),?_,rfl⟩
    constructor <;> nlinarith [θ.2.1,θ.2.2]
  have hK : IsCompact K := isClosed_closure.isCompact.image_of_continuousOn hA.2.1
  have hf := continuousOn_inverse hA
  let p := N17_2Chart.comp f P hf hP
  have hmap : A.piece C c u t = Curve.ofRaw p := by
    unfold BankView.piece
    rw [part_eq,N17_2Chart.map_ofRaw hK hP hf]
  have hp : Function.Injective P := by
    intro θ θ' he
    have hm (θ : unitInterval) : u+(t-u)*(θ : ℝ) ∈ Icc u t := by
      constructor <;> nlinarith [θ.2.1,θ.2.2]
    have hθ : u+(t-u)*(θ : ℝ) = u+(t-u)*(θ' : ℝ) := hinj (hm θ) (hm θ') he
    apply Subtype.ext
    exact mul_left_cancel₀ (sub_ne_zero.2 hut.ne') (add_left_cancel hθ)
  refine ⟨p,hmap,?_ ,fun θ => rfl⟩
  intro θ θ' he
  apply hp
  have hh := congrArg A.f he
  change A.f (f (P θ)) = A.f (f (P θ')) at hh
  rwa [(inverse_spec hA (hP θ)).2,(inverse_spec hA (hP θ')).2] at hh

/-- The original cleared-bank form of the raw piece representation. -/
theorem bank_piece_raw {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {u t x : ℝ} (hc : A.clear C c u t x)
    (hinj : InjOn c.run (Icc u t)) :
    ∃ p : RawCurve, A.piece C c u t = Curve.ofRaw p ∧
      Function.Injective p ∧ ∀ θ : unitInterval,
        p θ = InverseOn A.f (closure (onSphere C.inside)) (c.run (u+(t-u)*θ)) :=
  bank_piece_raw_of_interval hA hc.1 hc.2.1 hc.2.2.1.le hc.2.2.2.2.1 hinj

end IGBlueprint.Lib.N4_6CommonClock
