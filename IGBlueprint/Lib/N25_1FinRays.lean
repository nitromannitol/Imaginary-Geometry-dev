import IGBlueprint.Lib.N25_1FinCom
import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N22_1FinMax

/-!
# Node 25.1: consistent sequences of stopped rays

`Rg p V g`: the terms of `g` are admissible rays stopped at the exhausting windows, and agree.
Then `Ray.stop V W g` may be read from any level (`Rg.stop_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin

variable {p : Seed} {V W W' : Window} {g : Ray}

/-- Regular sequences of stopped rays. -/
structure Rg (p : Seed) (V : Window) (g : Ray) : Prop where
  ex : Exhausts V (exhauster V)
  adm : ∀ n, Adm p (exhauster V n) (g n)
  cons : Ray.consistent (exhauster V) g

theorem exitRay_addIndex (e : PlaneRay) (W : Window) (i : ℤ) :
    (e.addIndex i).exitRay W = (e.exitRay W).addIndex i := rfl

theorem exitRay_exitRay {e : PlaneRay} {O : Window} (h0 : (0 : ℂ) ∈ points W)
    (hWO : points W ⊆ points O) (hO : Adm p W' e) (hOW : points O ⊆ points W') :
    (e.exitRay O).exitRay W = e.exitRay W :=
  congrArg Prod.fst (exitRestrict_exitRestrict (U := W) (x := (e, 0)) h0 hWO hO hOW (hWO h0))

theorem exists_level (hV : Exhausts V (exhauster V)) (hW : insideCompactly W V) :
    ∃ n, closure (points W) ⊆ points (exhauster V n) := by
  have hcov : closure (points W) ⊆ ⋃ k, points (exhauster V k) := by rw [hV.2]; exact hW.2
  exact hW.1.elim_directed_cover (fun k => points (exhauster V k))
    (fun k => (exhauster V k).isOpen) hcov (directed_of_isDirected_le (exhausts_mono hV))

namespace Rg

theorem addIndex (h : Rg p V g) (i : ℤ) : Rg p V (Ray.addIndex g i) := by
  refine ⟨h.ex, fun n => N26_1Fin.adm_addIndex (h.adm n) i, fun n =>
    ⟨(N26_1Fin.adm_addIndex (h.adm n) i).1, ?_⟩⟩
  show ((g (n + 1)).addIndex i).exitRay _ = (g n).addIndex i
  rw [exitRay_addIndex, (h.cons n).2]

theorem exit_const (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) {i n : ℕ} (hin : i ≤ n)
    (hi : points W ⊆ points (exhauster V i)) : (g n).exitRay W = (g i).exitRay W := by
  rw [← consistent_read h.ex h.cons h.adm hin,
    exitRay_exitRay h0 hi (h.adm n) (exhausts_mono h.ex hin)]

/-- The stopped ray may be read from any level containing the window. -/
theorem stop_eq (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {n : ℕ}
    (hn : points W ⊆ points (exhauster V n)) : Ray.stop V W g = (g n).exitRay W := by
  have hne : {j | insideCompactly W (exhauster V j)}.Nonempty := by
    obtain ⟨m, hm⟩ := exists_level h.ex hW
    exact ⟨m, hW.1, hm⟩
  have hi : points W ⊆ points (exhauster V (sInf {j | insideCompactly W (exhauster V j)})) :=
    subset_closure.trans (Nat.sInf_mem hne).2
  show (g (sInf {j | insideCompactly W (exhauster V j)})).exitRay W = _
  rcases le_total (sInf {j | insideCompactly W (exhauster V j)}) n with hl | hl
  · exact (h.exit_const h0 hl hi).symm
  · exact h.exit_const h0 hl hn

theorem adm_stop (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) :
    Adm p W (Ray.stop V W g) := by
  obtain ⟨n, hn⟩ := exists_level h.ex hW
  rw [h.stop_eq h0 hW (subset_closure.trans hn)]
  exact (h.adm n).restrict h0 (subset_closure.trans hn)

theorem stop_stop (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW' : insideCompactly W' V)
    (hWW : points W ⊆ points W') : (Ray.stop V W' g).exitRay W = Ray.stop V W g := by
  obtain ⟨n, hn⟩ := exists_level h.ex hW'
  have hn' := subset_closure.trans hn
  have hW : insideCompactly W V :=
    ⟨hW'.1.of_isClosed_subset isClosed_closure (closure_mono hWW), (closure_mono hWW).trans hW'.2⟩
  rw [h.stop_eq (hWW h0) hW' hn', h.stop_eq h0 hW (hWW.trans hn'),
    exitRay_exitRay h0 hWW (h.adm n) hn']

/-- A level inside the window is read from the stopped ray. -/
theorem level_eq (h : Rg p V g) (hW : insideCompactly W V) {n : ℕ}
    (hn : points (exhauster V n) ⊆ points W) : (Ray.stop V W g).exitRay (exhauster V n) = g n := by
  obtain ⟨m, hm⟩ := exists_level h.ex hW
  have hm' := subset_closure.trans hm
  have h0 := (h.ex.1 n).1.1
  rw [h.stop_eq (hn h0) hW hm', exitRay_exitRay h0 hn (h.adm m) hm']
  have hnm : n ≤ m ∨ m ≤ n := le_total n m
  rcases hnm with hl | hl
  · exact consistent_read h.ex h.cons h.adm hl
  · have e : (g n).exitRay (exhauster V n) = g n := (h.cons n).1.2.2
    rw [← h.exit_const h0 hl (hn.trans hm'), e]

end Rg

/-- A measurable version of the restriction to an exit. -/
def cutRay (W : Window) : PlaneRay → PlaneRay := onGood fun e => e.exitRay W

theorem measurable_cutRay (W : Window) : Measurable (cutRay W) :=
  measurable_onGood (measurable_exitRay W)

theorem cutRay_eq {e : PlaneRay} (h : e ∈ Good) : cutRay W e = e.exitRay W :=
  onGood_eq (f := fun e => e.exitRay W) h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → Ray}

/-- The stopped rays are almost everywhere measurable. -/
theorem aemeasurable_stop (hr : ∀ᵐ x ∂P, Rg p V (γ x))
    (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) :
    ∃ F : Ray → PlaneRay, Measurable F ∧ ∀ᵐ x ∂P, Ray.stop V W (γ x) = F (γ x) := by
  by_cases hV : Exhausts V (exhauster V)
  · obtain ⟨n, hn⟩ := exists_level hV hW
    refine ⟨fun g => cutRay W (g n), (measurable_cutRay W).comp (measurable_pi_apply n), ?_⟩
    filter_upwards [hr] with x hx
    rw [hx.stop_eq h0 hW (subset_closure.trans hn), cutRay_eq (hx.adm n).good]
  · exact ⟨fun _ => default, measurable_const, hr.mono fun x hx => absurd hx.ex hV⟩

end IGBlueprint.Lib.N25_1Fin
