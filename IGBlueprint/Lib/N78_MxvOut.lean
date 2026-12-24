import IGBlueprint.Lib.N78_MxvTwo
import IGBlueprint.Lib.N78_MxvMea

/-!
# Node 78.1, `WorldStep`: the record of the pieces outside the lens of the seeds

`out s y`: for the pair `y = (held path, moving path)` the list of the traversals of the lenses of the gap which hold the points of a dense sequence and do not
hold `s`. `out_aem`: it is a.e. measurable. `out_indep`: given the held path it is independent of the traversal of the lens of `s`. `out_read`: it knows the
traversals of all scaled lenses with another domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Classical

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_2Fin (core_of_ordered)
open IGBlueprint.Lib.N78_Mof (Hel measurable_pr)

attribute [-instance] IGBlueprint.curveTopology

/-- The traversal of the chosen gap lens at `s`, for the pair (held path, moving path). -/
def trv (s : ℂ) (y : DirectedPair) : Curve := (gapLens (heldLift y.1) s).traversal (relativeLift (heldLift y.1) y.2).packedLine

/-- The record outside the lens of `s`. -/
def out (s : ℂ) (y : DirectedPair) (i : ℕ) : Curve :=
  if Same y.1 (denseSeq ℂ i) (denseSeq ℂ i) ∧ ¬ Same y.1 s (denseSeq ℂ i) then trv (denseSeq ℂ i) y else Curve.const pole

/-- The pair with the held path in the first place. -/
def sj (j : Bool) (x : DirectedPair) : DirectedPair := (pr x j, pr x (!j))

theorem measurable_sj (j : Bool) : Measurable (sj j) := (measurable_pr j).prodMk (measurable_pr (!j))

theorem good_sj {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) : ∀ᵐ y ∂P.map (sj j), SeedM.Good y := by
  cases j
  · have e : sj false = id := rfl
    rw [e, Measure.map_id]; exact SeedM.ae_good p P hP
  · have he : MeasurableEmbedding (Prod.swap : DirectedPair → DirectedPair) := (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding
    exact he.ae_map_iff.2 (Msc.ae_good_swap p P hP)

theorem same_self {q : Curve} {s : ℂ} : Same q s s ↔ q ∈ Hel s := ⟨fun ⟨l, h, _⟩ => ⟨l, h⟩, fun ⟨l, h⟩ => ⟨l, h, h⟩⟩

theorem trv_aem (s : ℂ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, SeedM.Good x) : AEMeasurable (trv s) (μ.restrict {y | Same y.1 s s}) := by
  have h := N78_Mof.Gp.gap_aem s μ hμ
  have e : {y : DirectedPair | Same y.1 s s} = {x | ∃ l, gapLensProp (liftA x) s l} := Set.ext fun y => same_self
  rw [e]; exact h

/-- **The record is a.e. measurable.** -/
theorem out_aem (s : ℂ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, SeedM.Good x) : AEMeasurable (out s) μ := by
  refine aemeasurable_pi_iff.2 fun i => ?_
  set t := denseSeq ℂ i with ht
  have n1 := null_both t t μ hμ
  have n2 := null_both s t μ hμ
  have hN : NullMeasurableSet {y : DirectedPair | Same y.1 t t ∧ ¬ Same y.1 s t} μ := n1.inter n2.compl
  have h1 : AEMeasurable (trv t) (μ.restrict {y : DirectedPair | Same y.1 t t ∧ ¬ Same y.1 s t}) :=
    (trv_aem t μ hμ).mono_measure (Measure.restrict_mono (fun y hy => hy.1) le_rfl)
  obtain ⟨N', -, hN', hae⟩ := hN.exists_measurable_superset_ae_eq
  have h2 : AEMeasurable (trv t) (μ.restrict N') := by rwa [Measure.restrict_congr_set hae]
  refine ⟨fun y => if y ∈ N' then h2.mk _ y else Curve.const pole, Measurable.ite hN' h2.measurable_mk measurable_const, ?_⟩
  filter_upwards [hae, (ae_restrict_iff' hN').1 h2.ae_eq_mk] with y a1 a2
  have a1 : (y ∈ N') = (Same y.1 t t ∧ ¬ Same y.1 s t) := a1
  show (if Same y.1 t t ∧ ¬ Same y.1 s t then trv t y else Curve.const pole) = _
  by_cases hy : y ∈ N'
  · rw [ite_eq_left (a1 ▸ hy), ite_eq_left hy, a2 hy]
  · rw [ite_eq_right (a1 ▸ hy), ite_eq_right hy]

/-- Scaled lenses of the gap with one domain have the same traversals. -/
theorem trav_dom {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) {l l' : Lens} (hl : l.incident a (a.translate 1)) (hl' : l'.incident a (a.translate 1))
    (hs : l.scaled) (hs' : l'.scaled) (hd : l.dom = l'.dom) (c : Curve) : l.traversal c = l'.traversal c := by
  have hk := SeedM.core_of_ordered h
  obtain ⟨h0, h1⟩ := N78_Mlp.ends_same (c := a.translate 1) hk.lf (SeedM.proper_deck hk.lf 1) (hk.lo.trans hk.hi) hl hl' (by rw [hd])
  exact N78_Mlp.traversal_same (N78_Mlp.chart_same h hl hl' hs hs' hd) h0 h1 c

/-- **The record is independent of the traversal of the lens of `s`, given the held path.** -/
theorem out_indep {p : PairParameters} {q : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : pairComponents p q M) {s : ℂ} (hs : q ∈ Hel s) :
    AEMeasurable (fun B => out s (q, B)) M ∧ IndepFun (fun B => out s (q, B)) (fun B => trv s (q, B)) M := by
  obtain ⟨-, hlaw, hind, hae⟩ := h
  obtain ⟨B₀, hB₀, -⟩ := hae.exists
  set a := heldLift q with ha
  have gs : ∀ {t : ℂ}, q ∈ Hel t → gapLensProp a t (gapLens a t) := fun ht => Classical.epsilon_spec ht
  let D := {d : Opens ℂ // ∃ l : Lens, (l.incident a (a.translate 1) ∧ l.scaled) ∧ l.dom = d}
  choose l hl hd using fun d : D => d.2
  let f : D → Curve → Curve := fun d B => (l d).traversal (relativeLift a B).packedLine
  have hf : ∀ d, AEMeasurable (f d) M := fun d => (hlaw (l d) (hl d)).1
  have hi : ∀ (n : ℕ) (m : Fin n → D), Function.Injective m → iIndepFun (fun i => f (m i)) M := fun n m hm =>
    hind n (fun i => l (m i)) (fun i => hl _) fun i i' e => hm (Subtype.ext ((hd (m i)).symm.trans (e.trans (hd (m i')))))
  have dm : ∀ {t : ℂ}, q ∈ Hel t → ∃ d : D, d.1 = (gapLens a t).dom ∧ ∀ B, trv t (q, B) = f d B := fun {t} ht => by
    have g := gs ht
    let d : D := ⟨(gapLens a t).dom, gapLens a t, ⟨g.1, g.2.1⟩, rfl⟩
    exact ⟨d, rfl, fun B => trav_dom hB₀ g.1 (hl d).1 g.2.1 (hl d).2 (hd d).symm _⟩
  obtain ⟨d₀, e₀, h₀⟩ := dm hs
  have key := outside_indep (M := M) hf hi d₀ (O := fun B => out s (q, B)) fun i => by
    by_cases hc : Same q (denseSeq ℂ i) (denseSeq ℂ i) ∧ ¬ Same q s (denseSeq ℂ i)
    · left
      have ht := same_self.1 hc.1
      obtain ⟨d, e, h1⟩ := dm ht
      refine ⟨d, fun hdd => hc.2 ((same_iff hB₀).2 ⟨hs, ht, by rw [← ha, ← e₀, ← e, hdd]⟩), fun B => ?_⟩
      show (if Same q (denseSeq ℂ i) (denseSeq ℂ i) ∧ ¬ Same q s (denseSeq ℂ i) then trv (denseSeq ℂ i) (q, B) else Curve.const pole) = _
      rw [ite_eq_left hc]; exact h1 B
    · right
      exact ⟨Curve.const pole, fun B => ite_eq_right (h := inferInstance) hc⟩
  have e : (fun B => trv s (q, B)) = f d₀ := funext h₀
  rw [e]; exact key

/-- **The record knows the traversals of the other lenses.** -/
theorem out_read {q B B' : Curve} {s : ℂ} (h : orderedLifts (heldLift q) (relativeLift (heldLift q) B) (q, B))
    (e : out s (q, B) = out s (q, B')) {l : Lens} (hl : l.incident (heldLift q) ((heldLift q).translate 1)) (hsc : l.scaled)
    (hd : l.dom ≠ (gapLens (heldLift q) s).dom) :
    l.traversal (relativeLift (heldLift q) B).packedLine = l.traversal (relativeLift (heldLift q) B').packedLine := by
  have hc := core_of_ordered h
  obtain ⟨i, hi⟩ := N77_1Fin.exists_dense hc hl
  have gl : gapLensProp (heldLift q) (denseSeq ℂ i) l := ⟨hl, hsc, hi, (N77_1Fin.Lin.lift_ok hc hl).surj hi⟩
  have hH : q ∈ Hel (denseSeq ℂ i) := ⟨l, gl⟩
  have g : gapLensProp (heldLift q) (denseSeq ℂ i) (gapLens (heldLift q) (denseSeq ℂ i)) := Classical.epsilon_spec hH
  have hdd : l.dom = (gapLens (heldLift q) (denseSeq ℂ i)).dom := Opens.ext (lens_dom hl g.1 hi g.2.2.1)
  have hcnd : Same q (denseSeq ℂ i) (denseSeq ℂ i) ∧ ¬ Same q s (denseSeq ℂ i) :=
    ⟨same_self.2 hH, fun hn => hd (hdd.trans ((same_iff h).1 hn).2.2.symm)⟩
  have e1 := congrFun e i
  simp only [out, ite_eq_left hcnd] at e1
  have h1 := fun c => trav_dom h hl g.1 hsc g.2.1 hdd c
  rw [h1, h1]; exact e1

end IGBlueprint.Lib.N78_Mxv
