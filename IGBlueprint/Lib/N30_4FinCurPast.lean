import IGBlueprint.Lib.N30_4FinCurFar
import IGBlueprint.Lib.N25_1FinReplay

/-!
# Node 30.4: earlier times of one ray are read from its stored past

`rE`: the entry of the ray at the time `w`, normalized at the time `v`, read from a later stored entry. `rd_past`: events of the
past up to `v` are read from the past up to `t ≥ v`. `rd_mix`: the same for events of the two stops before the time `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n : ℕ}

/-- The integer at the time `v` of a stored ray. -/
def off (U : Window) (a : Ray) (v : ℝ) : ℤ := if U = ⊤ then idxv (evalU (a 0, v)) else 0

/-- The entry at the time `w` of a stored ray, normalized at the time `v`. -/
def rE (U : Window) (i : Fin n) (a : Ray) (v w : ℝ) : Entry n :=
  (i, .cut w, true, Ray.addIndex (fun k => (a k).absolute w) (-off U a v))

/-- The rays with regular levels. -/
def GoodR : Set Ray := {a | ∀ k, a k ∈ Good}

theorem measurableSet_goodR : MeasurableSet GoodR := by
  have : GoodR = ⋂ k, (fun a : Ray => a k) ⁻¹' Good := by ext; simp [GoodR]
  rw [this]
  exact MeasurableSet.iInter fun k => (measurable_pi_apply k) measurableSet_good

theorem measurable_off (U : Window) : Measurable fun q : Ray × ℝ => off U q.1 q.2 := by
  unfold off
  split_ifs
  · exact measurable_idxv.comp (measurable_evalU.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  · exact measurable_const

theorem on_rE (U : Window) (i : Fin n) :
    On {q : Ray × ℝ × ℝ | q.1 ∈ GoodR} fun q => rE U i q.1 q.2.1 q.2.2 := by
  refine (On.of measurable_const).prodMk ((On.of (N25_1Fin.measurable_cutOf.comp measurable_snd.snd)).prodMk
    ((On.of measurable_const).prodMk ?_))
  refine (On.comp (f := fun q : Ray × ℝ × ℝ => ((fun k => (q.1 k).absolute q.2.2 : Ray), -off U q.1 q.2.1)) ?_ measurable_rayAddIndex)
  refine On.prodMk ?_ (On.of ((measurable_off U).comp (measurable_fst.prodMk measurable_snd.fst)).neg)
  refine measurable_pi_iff.2 fun k => ?_
  exact On.absolute (D := {q : Ray × ℝ × ℝ | q.1 ∈ GoodR}) (R := fun q => q.1 k) (τ := fun q => q.2.2)
    (On.of ((measurable_pi_apply k).comp measurable_fst)) (fun q hq => hq k) (On.of measurable_snd.snd)

/-- A measurable version of `rE`. -/
def rM (U : Window) (i : Fin n) (q : Ray × ℝ × ℝ) : Entry n := if q.1 ∈ GoodR then rE U i q.1 q.2.1 q.2.2 else (i, .seed, true, default)

theorem measurable_rM (U : Window) (i : Fin n) : Measurable (rM U i) := by
  have hD : MeasurableSet {q : Ray × ℝ × ℝ | q.1 ∈ GoodR} := measurable_fst measurableSet_goodR
  exact Measurable.dite (s := {q : Ray × ℝ × ℝ | q.1 ∈ GoodR}) (f := fun q => rE U i q.1.1 q.1.2.1 q.1.2.2)
    (g := fun _ => (i, .seed, true, default)) (on_rE U i) measurable_const hD

variable {p : Seed} {d : Survey n} {g : Fin n → Ray} {i : Fin n} {s t v w : ℝ}

theorem oN_eq (hg : Rg p (around d.b.U (d.z i)) (g i)) (v : ℝ) : oN d g i v = off d.b.U (g i) v := by
  have h1 : oN d g i v = if d.b.U = ⊤ then Request.index (n := n) ⟨i, .cut v, true⟩ d.b.U d.z g else 0 := by
    unfold oN Request.origin
    by_cases hU : d.b.U = ⊤ <;> simp [hU]
  rw [h1]
  unfold off
  rw [request_index (t := v) rfl ⟨⟨(hg.adm 0).good.1, (hg.adm 0).good.2.1⟩, (hg.cons 0).1.2.2⟩]

theorem good_eN (hg : Rg p (around d.b.U (d.z i)) (g i)) (N : ℤ) (t : ℝ) : (eN g i N t).2.2.2 ∈ GoodR := fun k =>
  good_addIndex (good_absolute (hg.adm k).good t) (-N)

/-- **Earlier entries are read from a later one.** -/
theorem eN_eq (hg : Rg p (around d.b.U (d.z i)) (g i)) (hv : v ≤ t) (hw : w ≤ t) :
    rM d.b.U i ((eN g i (oN d g i s) t).2.2.2, v, w) = eN g i (oN d g i v) w := by
  unfold rM
  rw [ite_eq_left (show ((eN g i (oN d g i s) t).2.2.2, v, w).1 ∈ GoodR from good_eN hg _ _)]
  have h1 : off d.b.U (eN g i (oN d g i s) t).2.2.2 v = oN d g i v - oN d g i s := by
    by_cases hU : d.b.U = ⊤
    · have hG := (good_eN (i := i) (d := d) hg (oN d g i s) t) 0
      have h2 : oN d g i v = idxv ((g i 0).U v) := by
        rw [oN_eq hg]
        unfold off evalU
        rw [ite_eq_left hU, ite_eq_left (show Cont (g i 0) from ⟨(hg.adm 0).good.1, (hg.adm 0).good.2.1⟩)]
      rw [h2]
      unfold off evalU
      rw [ite_eq_left hU, ite_eq_left (show Cont ((eN g i (oN d g i s) t).2.2.2 0) from ⟨hG.1, hG.2.1⟩)]
      show idxv ((g i 0).U (min t v) + ((-oN d g i s : ℤ) : ℝ) * fullTurn) = _
      rw [idxv_add_int, min_eq_right hv]
      ring
    · rw [oN_eq hg, oN_eq hg]
      unfold off
      rw [ite_eq_right hU, ite_eq_right hU, ite_eq_right hU, sub_zero]
  unfold rE
  rw [h1]
  refine congrArg (fun a : Ray => (i, RayCut.cut w, true, a)) (funext fun k => ?_)
  show ((((g i k).absolute t).addIndex (-oN d g i s)).absolute w).addIndex (-(oN d g i v - oN d g i s)) =
    ((g i k).absolute w).addIndex (-oN d g i v)
  have h2 : ∀ u, min t (min w u) = min w u := fun u => min_eq_right ((min_le_left _ _).trans hw)
  unfold PlaneRay.addIndex PlaneRay.absolute
  congr 1
  · funext u
    simp only [Function.comp, h2]
    push_cast; ring
  · funext u; simp only [Function.comp, h2]
  · funext u; simp only [Function.comp, h2]

end IGBlueprint.Lib.N30_4FinCur
