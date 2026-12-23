import IGBlueprint.Lib.N79_1FedSndPts
import IGBlueprint.Lib.N79_1FedSrpEnd

/-!
# Node 79.1: for the first line the parts of `N79_1FedSndPts` are the proved ones

A check of the texts: each part at `s = false` follows from the part of `N79_1Fed…` with the same content, and `DiskFollowAt false` is `DiskFollowStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1Fed (EdgeAt OkT InRefs Fresh)

variable {p : PairParameters} {I : AnnularCut} {x r t : ℝ} {A : Curve} {h : Fld I.window}

theorem edgeAtS_false : EdgeAtS false p I h A t r ↔ EdgeAt p I h A t r := by
  simp only [EdgeAtS, EdgeAt, Bool.false_eq_true, ite_false]

theorem okAt_false {c ε y : ℚ} : OkAt false p I r c ε y ↔ OkT p I r c ε y :=
  ⟨fun h => ⟨h.pos, h.small, h.lt, h.near, h.ready⟩, fun h => ⟨h.pos, h.small, h.lt, h.near, h.ready⟩⟩

theorem between_false {y : ℝ} : Between false p I y ↔ |I.leftHeight p y + π * chi p.q / 2| < lam p.q := by
  simp only [Between, AnnularCut.pathAngle, Bool.false_eq_true, ite_false, zero_mul, add_zero]

theorem inRefsAt_false {T : (p : PairParameters) → (I : AnnularCut) → ℝ → Fld I.window → Curve → Prop} : InRefsAt false T ↔ InRefs T := by
  simp only [InRefsAt, InRefs, refLineAt_false, refWordAt, Bool.false_eq_true, ite_false]

theorem zeroAt_false (h : N79_1Fed.ZeroStep) : ZeroAt false := fun r hr => inRefsAt_false.2 fun p I hp hI hs ht x hx L hL => by
  filter_upwards [h p I hp hI hs ht x hx L hL r hr] with y k A hA h hh hb
  exact edgeAtS_false.2 (k A hA h hh 0 ⟨le_rfl, one_pos⟩ hb rfl)

theorem freshAt_false (h : N79_1Fed.FreshStep) : FreshAt false := fun r hr => inRefsAt_false.2 fun p I hp hI hs ht x hx L hL => by
  filter_upwards [h p I hp hI hs ht x hx L hL r hr] with y k A hA h hh t htt hb hf
  exact edgeAtS_false.2 (k A hA h hh t ⟨htt.1.le, htt.2⟩ hb ⟨htt.1, hf⟩)

theorem turnAt_false : TurnAt false ↔ N79_1Fed.TurnStep := by
  simp only [TurnAt, N79_1Fed.TurnStep, inRefsAt_false, edgeAtS_false]

theorem missAt_false : MissAt false ↔ N79_1Fed.MissStep := by
  simp only [MissAt, N79_1Fed.MissStep, inRefsAt_false]

theorem weightAt_false : WeightAt false ↔ N79_1FedWgt.WeightHold := by
  simp only [WeightAt, N79_1FedWgt.WeightHold, inRefsAt_false, between_false]

theorem hitAt_false : HitAt false ↔ N79_1Fed.HitStep := by
  simp only [HitAt, N79_1Fed.HitStep, inRefsAt_false, between_false, okAt_false]

theorem stayInAt_false : StayInAt false ↔ N79_1Fed.StayInStep := by
  simp only [StayInAt, StaysAt, N79_1Fed.StayInStep, N79_1Fed.Stays, inRefsAt_false, okAt_false]

theorem stayFreshAt_false : StayFreshAt false ↔ N79_1Fed.StayFreshStep := by
  simp only [StayFreshAt, StaysAt, N79_1Fed.StayFreshStep, N79_1Fed.Stays, inRefsAt_false, okAt_false]

theorem stayRepeatAt_false : StayRepeatAt false ↔ N79_1Fed.StayRepeatHold := by
  simp only [StayRepeatAt, StaysAt, N79_1Fed.StayRepeatHold, inRefsAt_false, okAt_false, edgeAtS_false, and_imp]

theorem diskFollowAt_false : DiskFollowAt false ↔ N79_1Fed.DiskFollowStep := by
  have e : ∀ (p : PairParameters) (σ β : ℝ) (V O U : Window) (z : ℂ) (φ : DiskField), diskRayAt false p σ β V O U z φ = diskRay p σ β V O U z φ := by
    intros; simp only [diskRayAt, diskRay, AnnularCut.pathAngle, Bool.false_eq_true, ite_false, zero_mul]
  simp only [DiskFollowAt, N79_1Fed.DiskFollowStep, DiskFollowedAt, DiskFollowed, e, diskWord, Bool.false_eq_true, ite_false]

end IGBlueprint.Lib.N79_1FedSnd
