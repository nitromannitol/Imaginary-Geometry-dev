import IGBlueprint.Lib.N78_SexFinLift
import IGBlueprint.Lib.N78_SexFinOrd
import IGBlueprint.Lib.N78_FlfFinEdg

/-!
# 78.1, the lift of the second path: the place of landing

`exists_lifted`: the lift of the second path lands in ITS lift of the receiver. The disk angle of the arrival gives the landing up to a number `k` of turns. With
`k` in place of the offset of the second receiver all conditions on a lift hold, so `OrderStep` gives the order of the two lifts; with it `matched` allows only one offset.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N78_SexFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_CrossPath (startPt mark Lifted Ordering)

variable {I : AnnularCut} {x : DirectedPair} {a b : Passage} {s t₁ t₂ : ℝ}

/-- The cut with another offset of the second receiver. -/
def withOffset (I : AnnularCut) (k : ℤ) : AnnularCut :=
  { I with outer := { I.outer with offsets := fun j => if j then k else I.outer.offsets false } }

theorem withOffset_cut (h : CutOf I x.1 s) (k : ℤ) : CutOf (withOffset I k) x.1 s :=
  ⟨h.stub, h.time, h.marked, h.sep, h.marks⟩

theorem withOffset_first {X : Curve} {β : ℝ → ℂ} (h : Lifted I false X t₁ t₂ β) (k : ℤ) : Lifted (withOffset I k) false X t₁ t₂ β :=
  ⟨h.ne, h.times, h.first, h.exit, h.tail, h.cont, h.inj, h.start, h.closed, h.before, h.finish, h.off, h.reads, h.lands⟩

/-- A lift with its landing. -/
theorem Rise.lifted {β : ℝ → ℂ} (R : Rise I x.2 t₁ t₂ β) (hx : x.2 ∈ properCurves) (hE : Exits I x t₁ t₂)
    (hexit : t₂ = x.2.firstTime (frontier I.outer.region))
    (htail : x.2.part t₂ 1 = I.outer.paths.2.between (x.2.run t₂) pole)
    (hl : I.edgeAngle (β 1).im - fullTurn * I.outer.offsets true ∈ I.outer.receivers true) : Lifted I true x.2 t₁ t₂ β := by
  have h1 : t₁ ∈ x.2.times (startPt I true) := by rw [hE.once]; rfl
  refine ⟨?_, ⟨h1.1.1, hE.lt.le, hE.le_one⟩, ?_, hexit, htail, R.cont, R.inj, R.start, R.closed, R.before, R.finish, R.off, R.reads,
    ⟨⟨β 1, R.finish, rfl⟩, hl⟩⟩
  · rw [hx.1, hx.2.1]; exact OnePoint.coe_ne_infty _
  · refine (N47_4Fin.firstTime_eq h1.1 h1.2 fun s hs hsp => hs.2.ne ?_).symm
    have : s ∈ x.2.times (startPt I true) := ⟨⟨hs.1, hs.2.le.trans h1.1.2⟩, hsp⟩
    rwa [hE.once] at this

theorem exists_lifted (hS : SideStep) (hM : MarkStep) (hO : OrderStep) (hC : CutOf I x.1 s) (hP : PairOf a b x s) (hE : Exits I x t₁ t₂)
    (h1 : t₂ < 1) (hout : x.2.run t₂ ∉ I.outer.region) (htip : I.stub.finish ∉ x.2.trace)
    (hexit : t₂ = x.2.firstTime (frontier I.outer.region))
    (htail : x.2.part t₂ 1 = I.outer.paths.2.between (x.2.run t₂) pole)
    {θ : ℝ} (hθ : θ ∈ I.outer.receivers true)
    (harr : Tendsto (fun t => InverseOn I.outer.diskChart disc (x.2.run t)) (𝓝[<] t₂) (𝓝 (pt (cis θ))))
    (hmat : ∀ a ∈ I.outer.receivers false, ∀ b ∈ I.outer.receivers true,
      (b + fullTurn * I.outer.offsets true) - (a + fullTurn * I.outer.offsets false) ∈ Ioo 0 fullTurn)
    {a₁ a₂ : ℝ} {β₁ : ℝ → ℂ} (l1 : Lifted I false x.1 a₁ a₂ β₁) : ∃ β₂ : ℝ → ℂ, Lifted I true x.2 t₁ t₂ β₂ := by
  obtain ⟨β, R⟩ := exists_lift hS hM hC hP hE h1 hout htip
  have hm : 0 < I.modulus := hC.marked.2.2.2.1
  have hw : N78_FlfFin.Way I x.2 t₁ t₂ β := ⟨hE.lt, h1, R.cont, R.closed, by rw [R.start]; simp, R.reads, R.free⟩
  obtain ⟨k, hk⟩ := hw.lands hC.marked R.finish harr
  refine ⟨β, R.lifted hP.second hE hexit htail ?_⟩
  -- the lift for the offset `k`
  have R' : Rise (withOffset I k) x.2 t₁ t₂ β := ⟨R.cont, R.inj, R.start, R.closed, R.before, R.finish, R.off, R.reads, R.free⟩
  have hE' : Exits (withOffset I k) x t₁ t₂ := ⟨hE.once, hE.lt, hE.le_one, hE.inside⟩
  have l2 : Lifted (withOffset I k) true x.2 t₁ t₂ β := by
    refine R'.lifted hP.second hE' hexit htail ?_
    show I.edgeAngle (β 1).im - fullTurn * k ∈ I.outer.receivers true
    rw [hk, add_sub_cancel_right]; exact hθ
  have ho := hO (withOffset I k) x a b s (withOffset_cut hC k) hP a₁ a₂ t₁ t₂ β₁ β (withOffset_first l1 k) l2
  have h2 : (β 1).im - (β₁ 1).im ∈ Ioo 0 fullTurn := edge_order (I := withOffset I k) hm (withOffset_first l1 k) l2 ho
  -- the edge angles are in the same order
  have hmono := AnnularCut.edgeAngle_mono I hC.marked
  have h3 : I.edgeAngle (β₁ 1).im < I.edgeAngle (β 1).im := hmono (by linarith [h2.1])
  have h4 : I.edgeAngle (β 1).im < I.edgeAngle (β₁ 1).im + fullTurn := by
    rw [← N79_1Pos.edge_turn hC.marked]; exact hmono (by linarith [h2.2])
  have h5 := hmat _ l1.lands.2 θ hθ
  have h6 : I.edgeAngle (value (pt (β₁ 1))).im = I.edgeAngle (β₁ 1).im := rfl
  rw [h6] at h5
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  have h7 : I.outer.offsets true = k := by
    have e1 : fullTurn * ((I.outer.offsets true : ℝ) - k) < fullTurn * 1 := by nlinarith [h5.2]
    have e2 : fullTurn * (-1) < fullTurn * ((I.outer.offsets true : ℝ) - k) := by nlinarith [h5.1]
    have e3 := lt_of_mul_lt_mul_left e1 hT.le
    have e4 := lt_of_mul_lt_mul_left e2 hT.le
    have e5 : I.outer.offsets true - k < 1 := by exact_mod_cast e3
    have e6 : -1 < I.outer.offsets true - k := by exact_mod_cast e4
    omega
  rw [h7, hk, add_sub_cancel_right]; exact hθ

end IGBlueprint.Lib.N78_SexFin
