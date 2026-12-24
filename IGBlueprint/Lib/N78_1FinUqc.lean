import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.SphereTopology
import Mathlib.Geometry.Manifold.Instances.Sphere
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N23_1Capacity
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N27_4_DiskAtlas

/-! Join of node 78.1, taken over from `proposals/open-pieces/78.1/CutUnique.lean` of the other group, l. 3103 to 3421, text and names unchanged, over the common
words `N78_1FinWrd`. -/

section
set_option autoImplicit false
namespace IGBlueprint.E3

/-- On proper paths with a good cut there is one annular cut and one crossing pair. -/
def CutUnique : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves → x.2 ∈ properCurves →
  CutGood o x s → ∀ I I' : AnnularCut, ∀ B B' : DirectedPair, cutProp o x s I → cutProp o x s I' → crossProp I x B →
    crossProp I' x B' → I = I' ∧ B = B'

end IGBlueprint.E3
end

section
/-! `CutUnique` (node 78.1) from five named parts: the modulus, the driver up to whole turns, the force, the number of
turns, and the crossing pair. Proved here: all clauses on the cut are invariant under a joint shift of driver and force by
whole turns, and the parts give `CutUnique`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

/-- Driver and force moved by `k` turns. -/
def turnCut (I : AnnularCut) (k : ℤ) : AnnularCut :=
  ⟨I.outer, I.stub, I.time, I.modulus, I.driver + k * fullTurn, I.force + k * fullTurn⟩

/-- The clauses of `cutProp` on the three numbers. -/
def Numbers (I : AnnularCut) : Prop := I.marked ∧ I.separated ∧ I.stubMark

/-- Same observed data. -/
def SameData (I I' : AnnularCut) : Prop := I'.outer = I.outer ∧ I'.stub = I.stub ∧ I'.time = I.time

/-! ### The five parts -/

/-- The modulus of the ring is an invariant of the region. -/
def ModulusUnique : Prop := ∀ I I' : AnnularCut, Numbers I → Numbers I' → SameData I I' → I'.modulus = I.modulus

/-- The tip is read at one height of each turn. -/
def DriverUnique : Prop := ∀ I I' : AnnularCut, Numbers I → Numbers I' → SameData I I' → I'.modulus = I.modulus →
  ∃ k : ℤ, I'.driver = I.driver + k * fullTurn

/-- The two banks of the stub meet at one height. -/
def ForceUnique : Prop := ∀ I I' : AnnularCut, Numbers I → Numbers I' → SameData I I' → I'.modulus = I.modulus →
  I'.driver = I.driver → I'.force = I.force

/-- The receiving condition fixes the number of turns. -/
def TurnUnique : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves →
  x.2 ∈ properCurves → CutGood o x s → ∀ (I : AnnularCut) (k : ℤ) (B B' : DirectedPair), cutProp o x s I →
  crossProp I x B → crossProp (turnCut I k) x B' → k = 0

/-- One crossing pair for one cut. -/
def PairUnique : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves →
  x.2 ∈ properCurves → CutGood o x s → ∀ (I : AnnularCut) (B B' : DirectedPair), cutProp o x s I →
  crossProp I x B → crossProp I x B' → B = B'

/-! ### Whole turns -/

theorem logPoint_turn (I : AnnularCut) (k : ℤ) (z : ℂ) :
    I.logPoint (z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I)) = I.logPoint z := by
  have h : Complex.exp (z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I) - (I.modulus : ℂ)) =
      Complex.exp (z - (I.modulus : ℂ)) := by
    have h2 : ((fullTurn : ℂ) * Complex.I) = 2 * (π : ℂ) * Complex.I := by
      simp [fullTurn]
    rw [h2, add_sub_right_comm]
    exact Complex.exp_periodic.int_mul k _
  unfold AnnularCut.logPoint
  rw [h]

theorem turn_height (y : ℝ) (k : ℤ) :
    ((y + k * fullTurn : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + (k : ℂ) * ((fullTurn : ℂ) * Complex.I) := by
  push_cast
  ring

theorem marked_turn {I : AnnularCut} (h : I.marked) (k : ℤ) : (turnCut I k).marked := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨e, he, hstub, htip⟩, h9⟩ := h
  have hlp : (turnCut I k).logPoint = I.logPoint := rfl
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ⟨e, he, hstub, ?_⟩, h9⟩
  · show I.logPoint (((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I) = I.stub.finish
    rw [turn_height, logPoint_turn]
    exact h6
  · show I.force + k * fullTurn - (I.driver + k * fullTurn) ∈ Icc 0 fullTurn
    rw [add_sub_add_right_eq_sub]
    exact h7
  · set c : ℂ := (k : ℂ) * ((fullTurn : ℂ) * Complex.I) with hc
    have hre : c.re = 0 := by simp [hc]
    have hmap : Tendsto (fun w : ℂ => w - c) (𝓝[I.openStrip] ((turnCut I k).driver * Complex.I))
        (𝓝[I.openStrip] (I.driver * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hpt : ((turnCut I k).driver : ℂ) * Complex.I - c = (I.driver : ℂ) * Complex.I := by
          show ((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I - c = _
          rw [turn_height, hc, add_sub_cancel_right]
        rw [← hpt]
        exact ((continuous_sub_right c).tendsto _).mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun w hw => ?_
        show (w - c).re ∈ Ioo 0 I.modulus
        rw [Complex.sub_re, hre, sub_zero]
        exact hw
    refine (htip.comp hmap).congr fun w => ?_
    have h' : I.logPoint w = I.logPoint (w - c) := by
      conv_lhs => rw [← sub_add_cancel w c, hc]
      rw [logPoint_turn]
    show value (e.j I.time (I.logPoint (w - c))) = value (e.j I.time (I.logPoint w))
    rw [h']

theorem separated_turn {I : AnnularCut} (h : I.separated) (k : ℤ) : (turnCut I k).separated := by
  show I.force + k * fullTurn - (I.driver + k * fullTurn) ∈ Ioo 0 fullTurn
  rw [add_sub_add_right_eq_sub]
  exact h

theorem stubMark_turn {I : AnnularCut} (h : I.stubMark) (k : ℤ) : (turnCut I k).stubMark := by
  obtain ⟨m₁, m₂, ⟨c1, a1, e1, f1⟩, ⟨c2, a2, e2, f2⟩, hne⟩ := h
  set d : ℝ := k * fullTurn with hd
  have sub1 : MapsTo (fun y => y - d) (Icc (I.driver + d) (I.force + d)) (Icc I.driver I.force) :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have sub2 : MapsTo (fun y => y - d) (Icc (I.force + d) (I.driver + d + fullTurn))
      (Icc I.force (I.driver + fullTurn)) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlog : ∀ y : ℝ, I.logPoint (((y - d : ℝ) : ℂ) * Complex.I) = I.logPoint ((y : ℂ) * Complex.I) := by
    intro y
    have h := turn_height (y - d) k
    rw [← hd, sub_add_cancel] at h
    rw [h, logPoint_turn]
  refine ⟨fun y => m₁ (y - d), fun y => m₂ (y - d), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact c1.comp (continuous_sub_right d).continuousOn sub1
  · exact fun y hy z hz hyz => a1 (sub1 hy) (sub1 hz) (by linarith)
  · show m₁ (I.driver + d - d) = 1
    rw [add_sub_cancel_right]
    exact e1
  · intro y hy
    refine ⟨(f1 _ (sub1 hy)).1, ?_⟩
    show I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₁ (y - d))
    rw [← hlog]
    exact (f1 _ (sub1 hy)).2
  · exact c2.comp (continuous_sub_right d).continuousOn sub2
  · exact fun y hy z hz hyz => a2 (sub2 hy) (sub2 hz) (by linarith)
  · show m₂ (I.driver + d + fullTurn - d) = 1
    rw [show I.driver + d + fullTurn - d = I.driver + fullTurn by ring]
    exact e2
  · intro y hy
    refine ⟨(f2 _ (sub2 hy)).1, ?_⟩
    show I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₂ (y - d))
    rw [← hlog]
    exact (f2 _ (sub2 hy)).2
  · show m₁ (I.force + d - d) ≠ m₂ (I.force + d - d) ∨ (m₁ (I.force + d - d) = 0 ∧ m₂ (I.force + d - d) = 0)
    rw [add_sub_cancel_right]
    exact hne

theorem numbers_turn {I : AnnularCut} (h : Numbers I) (k : ℤ) : Numbers (turnCut I k) :=
  ⟨marked_turn h.1 k, separated_turn h.2.1 k, stubMark_turn h.2.2 k⟩

/-! ### The root -/

theorem cutUnique_of (hM : ModulusUnique) (hD : DriverUnique) (hF : ForceUnique) (hT : TurnUnique)
    (hP : PairUnique) : CutUnique := by
  intro o x s hx1 hx2 hg I I' B B' hI hI' hB hB'
  have n : Numbers I := ⟨hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  have n' : Numbers I' := ⟨hI'.2.2.2.1, hI'.2.2.2.2.1, hI'.2.2.2.2.2.1⟩
  have d : SameData I I' :=
    ⟨hI'.1.trans hI.1.symm, hI'.2.1.trans hI.2.1.symm, hI'.2.2.1.trans hI.2.2.1.symm⟩
  have hm := hM I I' n n' d
  obtain ⟨k, hk⟩ := hD I I' n n' d hm
  have hf : I'.force = (turnCut I k).force := hF (turnCut I k) I' (numbers_turn n k) n' d hm hk
  have he : I' = turnCut I k := by
    obtain ⟨d1, d2, d3⟩ := d
    cases I'
    unfold turnCut at hf ⊢
    simp only at d1 d2 d3 hm hk hf
    rw [d1, d2, d3, hm, hk, hf]
  have hk0 : k = 0 := hT o x s hx1 hx2 hg I k B B' hI hB (he ▸ hB')
  have hII : I' = I := by
    rw [he, hk0]
    unfold turnCut
    simp
  exact ⟨hII.symm, hP o x s hx1 hx2 hg I B B' hI hB (hII ▸ hB')⟩


end IGBlueprint.E3
end

section
/-! `TurnUnique` and `PairUnique` of the root of `CutUnique`, from two named parts: `LiftShift` (the crossing pair of a
cut whose two heights are moved by `k` turns is the old pair moved by `k` turns) and `EdgeTurn` (the disk angle of the
outer edge gains one turn over one turn). -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

/-- Part: the crossing pair follows the heights of the cut. -/
def LiftShift : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves →
  x.2 ∈ properCurves → CutGood o x s → ∀ (I : AnnularCut) (k : ℤ) (B B' : DirectedPair), cutProp o x s I →
  crossProp I x B → crossProp (turnCut I k) x B' →
  B' = (AnnularCut.liftShift B.1 k, AnnularCut.liftShift B.2 k)

/-- Part: the disk angle of the outer edge goes once round in one turn. -/
def EdgeTurn : Prop := ∀ I : AnnularCut, I.marked → ∀ (y : ℝ) (k : ℤ),
  I.edgeAngle (y + fullTurn * k) = I.edgeAngle y + fullTurn * k

theorem cis_turn (θ : ℝ) (n : ℤ) : cis (θ + fullTurn * n) = cis θ := by
  unfold cis fullTurn
  rw [show (((θ + 2 * π * (n : ℝ) : ℝ)) : ℂ) * Complex.I
    = (θ : ℂ) * Complex.I + (n : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A receiver of a good observation is not longer than one turn, since the other one is not empty. -/
theorem receiver_short {o : OuterObservation} (h : o.good) (j : Bool) :
    (o.receiverEnds j).2 - (o.receiverEnds j).1 ≤ fullTurn := by
  obtain ⟨-, -, -, -, -, -, -, hlt, hdis, -⟩ := h
  by_contra hc
  rw [not_le] at hc
  have hp : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  obtain ⟨c, hc1, hc2⟩ := exists_between (hlt (!j))
  set c' := toIocMod hp (o.receiverEnds j).1 c with hc'
  have hm := toIocMod_mem_Ioc hp (o.receiverEnds j).1 c
  rw [← hc'] at hm
  have h1 : c' ∈ o.receivers j := ⟨hm.1, by linarith [hm.2]⟩
  have h2 : c ∈ o.receivers (!j) := ⟨hc1, hc2⟩
  have e : cis c' = cis c := by
    have e1 : c' = c + fullTurn * ((-(toIocDiv hp (o.receiverEnds j).1 c) : ℤ) : ℝ) := by
      rw [hc', toIocMod, zsmul_eq_mul]
      push_cast
      ring
    rw [e1, cis_turn]
  have m1 : cis c ∈ cis '' o.receivers j := ⟨c', h1, e⟩
  have m2 : cis c ∈ cis '' o.receivers (!j) := ⟨c, h2, rfl⟩
  cases j
  · exact Set.disjoint_left.1 hdis m1 m2
  · exact Set.disjoint_left.1 hdis m2 m1

theorem finish_mapC (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).finish = g c.finish := by
  have hr : Continuous c.run := by
    have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := by
      funext t
      unfold Curve.run
      split_ifs with h h0
      · rw [projIcc_of_mem _ h]
      · rw [projIcc_of_le_left _ h0.le]; rfl
      · have h1 : 1 ≤ t := by
          by_contra hc
          exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
        rw [projIcc_of_right_le _ h1]; rfl
    rw [e]
    exact c.rep.continuous.comp continuous_projIcc
  have h : Curve.ofFun (g ∘ c.run) = Curve.ofRaw
      ⟨unitInterval.restrict (g ∘ c.run), (hg.comp hr).continuousOn.restrict⟩ :=
    N17_2Chart.ofFun_eq fun _ => rfl
  show (Curve.ofFun (g ∘ c.run)).finish = g c.finish
  rw [h, N4_3Rep.finish_ofRaw]
  rfl

theorem liftShift_zero (A : Curve) : AnnularCut.liftShift A 0 = A := by
  have e : atInfinity (deck 0) = id := by
    have h : deck 0 = id := by funext w; simp [deck]
    rw [h]
    exact OnePoint.map_id
  show Curve.ofFun (atInfinity (deck 0) ∘ A.run) = A
  rw [e, Function.id_comp]
  have h : Curve.ofFun A.run = Curve.ofRaw A.rep := by
    refine N17_2Chart.ofFun_eq fun u => ?_
    unfold Curve.run
    rw [dif_pos u.2]
  rw [h]
  exact CurveMeas.ofRaw_rep A

theorem continuous_deckInf (k : ℤ) : Continuous (atInfinity (deck k)) := by
  have h : deck k = Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I) := by
    funext w; simp [deck]
  rw [h]
  exact (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).onePointCongr.continuous

theorem turnUnique_of (hL : LiftShift) (hE : EdgeTurn) : TurnUnique := by
  intro o x s h1 h2 hg I k B B' hI hB hB'
  have e := hL o x s h1 h2 hg I k B B' hI hB hB'
  have hm : I.marked := hI.2.2.2.1
  have r1 : B.1.finish ∈ I.receive false := hB.1.2.1
  have r2 : B'.1.finish ∈ I.receive false := hB'.1.2.1
  obtain ⟨⟨w, -, hw⟩, u1⟩ := r1
  have hf : B'.1.finish = pt (deck k w) := by
    rw [e]
    show (B.1.map (atInfinity (deck k))).finish = _
    rw [finish_mapC _ (continuous_deckInf k), ← hw]
    rfl
  have u2 := r2.2
  rw [hf] at u2
  rw [← hw] at u1
  have him : (value (pt (deck k w))).im = (value (pt w)).im + fullTurn * k := by
    show (deck k w).im = w.im + fullTurn * k
    simp [deck]
  rw [him, hE I hm] at u2
  have short := receiver_short hm.1 false
  set a := I.edgeAngle (value (pt w)).im - fullTurn * I.outer.offsets false with ha
  have u3 : a + fullTurn * k ∈ I.outer.receivers false := by
    have : a + fullTurn * k
        = I.edgeAngle (value (pt w)).im + fullTurn * k - fullTurn * I.outer.offsets false := by
      rw [ha]; ring
    rw [this]; exact u2
  have hp : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have b1 : fullTurn * (k : ℝ) < fullTurn * 1 := by
    linarith [u1.1, u1.2, u3.1, u3.2, short]
  have b2 : fullTurn * (-1) < fullTurn * (k : ℝ) := by
    linarith [u1.1, u1.2, u3.1, u3.2, short]
  have k1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left b1 hp.le
  have k2 : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_left b2 hp.le
  have k3 : k < 1 := by exact_mod_cast k1
  have k4 : -1 < k := by exact_mod_cast k2
  omega

theorem pairUnique_of (hL : LiftShift) : PairUnique := by
  intro o x s h1 h2 hg I B B' hI hB hB'
  have e0 : turnCut I 0 = I := by
    unfold turnCut
    rw [Int.cast_zero, zero_mul, add_zero, add_zero]
  have e := hL o x s h1 h2 hg I 0 B B' hI hB (by rw [e0]; exact hB')
  rw [e, liftShift_zero, liftShift_zero]

end IGBlueprint.E3
end
