import IGBlueprint.Lib.N78_MxhTxt
import IGBlueprint.Lib.N78_MofGap
import IGBlueprint.Lib.N78_MufCor
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N78_TrlFin

/-!
# Node 78.1, `ChamberStep`: almost every pair is good

`ae_crd`: almost every chord is good. `ae_part`: so all chords of almost every pair are. **`gd_ae`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM)

attribute [-instance] IGBlueprint.curveTopology

theorem adj_sum {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    -2 < ∑ i, min ((Word.adjacent l r).ρL i) 0 ∧ -2 < ∑ i, min ((Word.adjacent l r).ρR i) 0 := by
  constructor
  · show -2 < ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]; exact lt_min hl (by norm_num)
  · show -2 < ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]; exact lt_min hr (by norm_num)

/-- A stage which is ready at the rational times is ready at all times. -/
theorem ready_all {w : Word} {a : Stage} (ha : a ∈ GoodSt) (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0)
    (h : ∀ q : ℚ, (a.reword w (q : ℝ).toNNReal).ready) (t : ℝ≥0) : (a.reword w t).ready := by
  rw [N15_1M.ready_reword_iff]
  refine ⟨?_, N15_2.not_threshold_of_neg hL hR _ _ _⟩
  have hc := StrongMarkov.continuous_imgSt w ha.2.2.1
  have cW : Continuous fun s : ℝ => a.W s.toNNReal := continuous_fst.comp hc
  have cL : ∀ i, Continuous fun s : ℝ => a.toDrive.left w i s.toNNReal := fun i => (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp hc))
  have cR : ∀ i, Continuous fun s : ℝ => a.toDrive.right w i s.toNNReal := fun i => (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp hc))
  have hq := fun q : ℚ => (N15_1M.ready_reword_iff.1 (h q)).1
  have ext : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ q : ℚ, f q ≤ g q) → f t ≤ g t := fun {f g} hf hg hfg => by
    have hC : IsClosed {s : ℝ | f s ≤ g s} := isClosed_le hf hg
    exact hC.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact hfg q) (Rat.denseRange_cast (t : ℝ))
  have e : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
  refine ⟨fun i k hik => ?_, fun i => ?_, fun i k hik => ?_, fun i => ?_⟩
  · have := ext ((cL k).sub cW) ((cL i).sub cW) fun q => (hq q).1 hik
    simpa only [Pi.sub_apply, e] using this
  · have := ext ((cL i).sub cW) continuous_const fun q => (hq q).2.1 i
    simpa only [Pi.sub_apply, e] using this
  · have := ext ((cR i).sub cW) ((cR k).sub cW) fun q => (hq q).2.2.1 hik
    simpa only [Pi.sub_apply, e] using this
  · have := ext continuous_const ((cR i).sub cW) fun q => (hq q).2.2.2 i
    simpa only [Pi.sub_apply, e] using this

theorem ae_crd {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ c ∂chordal k w, Crd w c := by
  have h1 := StrongMarkov.ae_goodSt hk.1 hw.1 hL hR
  have h2 := StrongMarkov.ae_wordM hk.1 hw.1 hL hR
  have h3 := ae_all_iff.2 fun q : ℚ => N15_1M.ae_ready_reword hk.1 hw.1 (q : ℝ).toNNReal
  have h4 : ∀ᵐ a ∂stageLaw k w, a ∈ GoodSt ∧ a ∈ wordM w ∧ ∀ t : ℝ≥0, (a.reword w t).ready := by
    filter_upwards [h1, h2, h3] with a a1 a2 a3
    exact ⟨a1, a2, ready_all a1 hL hR fun q => a3 q (by rw [a1.2.1]; exact ENNReal.coe_lt_top)⟩
  obtain ⟨r1, r2, r3, -⟩ := N8_1Fin.rdr_spec ⟨hk.1, hk.2.le⟩ hw
  rw [← r2] at h4
  have h5 := ae_of_ae_map r1.aemeasurable h4
  filter_upwards [ae_sees hk hw, h5, r3] with c a1 a2 a3 using ⟨a1, _, a2.1, a2.2.1, a2.2.2, a3.1⟩

/-! ### The chords of a pair -/

theorem gap_law {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) {S : Set Curve} (hS : ∀ᵐ c ∂chordal p.q p.word, c ∈ S) (z : ℂ) :
    ∀ᵐ x ∂P, (∃ l, gapLensProp (liftA x) z l) → (gapLens (liftA x) z).traversal (liftB x).packedLine ∈ S := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hprob : IsProbabilityMeasure P := hP.1
  have hgood : ∀ᵐ x ∂P, SeedM.Good x := N77_1Fin.lifts_ordered p P hP
  obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  set E : Set DirectedPair := {x | ∃ l, gapLensProp (liftA x) z l} with hE
  set T : DirectedPair → Curve := fun x => (gapLens (liftA x) z).traversal (liftB x).packedLine with hT
  have mE : NullMeasurableSet E P := (N78_Mof.Gp.null_hel z P hgood).preimage (measurable_fst.quasiMeasurePreserving P)
  have aT : AEMeasurable T (P.restrict E) := N78_Mof.Gp.gap_aem z P hgood
  have mQ : NullMeasurableSet {x | x ∈ E → T x ∉ t} P := by
    have e : {x | x ∈ E → T x ∉ t} = (T ⁻¹' t ∩ E)ᶜ := by ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage]; tauto
    rw [e]
    exact ((nullMeasurableSet_restrict mE).1 (aT.nullMeasurable h2)).compl
  obtain ⟨K, hK, hPK, hc⟩ := N78_Muf.held_law hP false
  have hμ : IsProbabilityMeasure (P.map fun x => pr x false) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have key := N78_Muf.from_fibre (τ := fun x : DirectedPair => (pr x false, pr x (!false))) (σ := id) measurable_id measurable_id (fun _ => rfl) hPK mQ (by
    filter_upwards [hc] with A hA
    have hA : pairComponents p A (K A) := hA
    by_cases hz : ∃ l, gapLensProp (heldLift A) z l
    · have hl : gapLensProp (heldLift A) z (gapLens (heldLift A) z) := Classical.epsilon_spec hz
      have hw := hA.2.1 (gapLens (heldLift A) z) ⟨hl.1, hl.2.1⟩
      have h4 : ∀ᵐ c ∂chordal p.q p.word, c ∉ t := by rw [ae_iff]; simpa using h3
      rw [← hw.2] at h4
      exact (ae_of_ae_map hw.1 h4).mono fun b hb _ => hb
    · exact Eventually.of_forall fun b hb => absurd hb hz)
  filter_upwards [key] with x hx hx1
  by_contra h
  exact hx hx1 (h1 h)

theorem part_first {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) {S : Set Curve} (hS : ∀ᵐ c ∂chordal p.q p.word, c ∈ S) :
    ∀ᵐ x ∂P, ∀ n ∈ lensIdx x.1, lensPart x.1 (lensAt x.1 n) x.2 ∈ S := by
  have hgood : ∀ᵐ x ∂P, SeedM.Good x := N77_1Fin.lifts_ordered p P hP
  filter_upwards [hgood, ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun k : ℤ =>
    gap_law hP hS (Complex.log (planeList n) + k * (2 * Real.pi * Complex.I))] with x hx h n hn
  have hx' : orderedLifts (liftA x) (liftB x) x := hx
  have hl := lensAt_spec hn
  obtain ⟨z, hz, e⟩ := hl.2.1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z = Complex.log (planeList n) + k * (2 * Real.pi * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [Complex.exp_log (by rw [← e]; exact Complex.exp_ne_zero _), e]
  obtain ⟨u, hu, eu⟩ := (N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered hx') hl.1.1).surj hz
  have hg : gapLensProp (liftA x) z (lensAt x.1 n) := ⟨hl.1.1, hl.1.2, hz, u, hu, eu⟩
  have h1 := h n k
  rw [← hk] at h1
  have h2 := h1 ⟨_, hg⟩
  have h3 := N78_Mof.Gp.gap_unique hx hg (Classical.epsilon_spec (p := gapLensProp (liftA x) z) ⟨_, hg⟩) (liftB x).packedLine
  show (lensAt x.1 n).traversal (liftB x).packedLine ∈ S
  rw [h3]; exact h2

theorem ae_part {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) :
    ∀ᵐ x ∂P, ∀ n ∈ lensIdx (pr x j), Crd (movingWord p j) (lensPart (pr x j) (lensAt (pr x j) n) (pr x (!j))) := by
  have key : ∀ {q : PairParameters}, q.good → ∀ᵐ c ∂chordal q.q q.word, c ∈ {c | Crd q.word c} := fun {q} hq => by
    have hl : 0 < lam q.q := N14_1.lam_pos' hq.1.1
    have h1 : -2 < q.left := by show -2 < (q.r - q.d) / lam q.q - 2; linarith [div_pos (sub_pos.2 hq.2.2) hl]
    have h2 : -2 < q.right := by show -2 < q.d / lam q.q - 2; linarith [div_pos hq.2.1 hl]
    exact ae_crd hq.1 (N37_3.adjacent_ready h1 h2) (adj_sum h1 h2).1 (adj_sum h1 h2).2
  cases j
  · exact part_first hP (key hp)
  · have hs : p.swap.good := ⟨hp.1, by show 0 < p.r - p.d; linarith [hp.2.2], by show p.r - p.d < p.r; linarith [hp.2.1]⟩
    exact ae_of_ae_map (f := Prod.swap) (p := fun x : DirectedPair => ∀ m ∈ lensIdx x.1, Crd p.swap.word (lensPart x.1 (lensAt x.1 m) x.2)) measurable_swap.aemeasurable
      (part_first (N78_Muf.resampling_exch hP) (key hs))

/-! ### All conditions -/

/-- The tip of the stub is not on the second path. -/
theorem tip_off {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {s : ℝ} (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) :
    ∀ᵐ x ∂P, (orderedPrefix x.1 s).finish ∉ x.2.trace := by
  have hm : Measurable fun A : Curve => pt (N77_5RayMeas.rayη A s) :=
    OnePoint.continuous_coe.measurable.comp ((continuous_eval_const s).measurable.comp N77_5RayMeas.measurable_rayη)
  have hgeo : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 := by
    filter_upwards [hP.2.1, N77_1Fin.lifts_ordered p P hP] with x a b
    exact ⟨a.1, (N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered b).1 b.1).1⟩
  have htip : ∀ᵐ x ∂P, x.1 ∈ properCurves → stubGeometry x.1 → (orderedPrefix x.1 s).finish = pt (N77_5RayMeas.rayη x.1 s) :=
    Eventually.of_forall fun x hA hg => by
      rw [N77_5RayMeas.rayη_eq hA hg]
      exact N27_1.PrefixState.finish_prefixTo hg.2.1 s
  have h := N77_5Tips.tip_notMem p hp P hP hm.aemeasurable (fun A => singleTip A s) (by
      filter_upwards [hgeo, htip] with x hx e hs
      obtain ⟨z, hz, hfin, htimes⟩ := N77_5Tips.tip_data hx.1.1 hx.2 hs
      have hmem : (coordinateRay x.1).capTime x.1 s ∈ x.1.times (pt z) := by rw [htimes]; rfl
      exact ⟨z, hz, (e hx.1 hx.2).symm.trans hfin, ⟨_, hmem.1, hmem.2⟩, N77_5Tips.once_of_times htimes⟩)
  filter_upwards [h, hgeo, htip, hs1] with x hx hg e hs
  rw [e hg.1 hg.2]
  exact hx hs

theorem whole_ae {p : PairParameters} {P : Measure DirectedPair} {F G : DirectedPair → Curve} (hF : Measurable F) (h : Conditional P F G (pairComponents p)) :
    ∀ᵐ x ∂P, Whole (F x) := by
  obtain ⟨K, -, h⟩ := h
  refine (ae_of_ae_map hF.aemeasurable h).mono fun x hx U hU => ?_
  obtain ⟨l, hl, e⟩ := hx.1 U hU
  exact ⟨l, hl, e⟩

/-- The order of the lifts gives all conditions on the moving path. -/
theorem moves_of {A B : Curve} (h : orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A, B)) : Moves A B := by
  obtain ⟨-, -, hp⟩ := N77_5Second.triple_of h
  exact ⟨h, fun l hl => hp.2.2.2.2.2.1 l hl.1, fun l i hl hi e => (hp.2.2.2.2.2.2 l i hl.1 hi.1 e).2⟩

/-- **Almost every pair is good.** -/
theorem gd_ae {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) (j : Bool) (k : ℕ) :
    ∀ᵐ x ∂P, Gd p (u - (k : ℝ)) j x := by
  have ht : ∀ᵐ x ∂P, singleTip x.1 (u - (k : ℝ)) := hu.mono fun x h => by
    have h1 := (h (-(k : ℚ))).1
    push_cast at h1
    simpa only [sub_eq_add_neg] using h1
  have hw : ∀ᵐ x ∂P, Whole (pr x j) := by
    cases j
    exacts [whole_ae measurable_fst hP.2.2.1, whole_ae measurable_snd hP.2.2.2]
  filter_upwards [hP.2.1, N77_1Fin.lifts_ordered p P hP, ht, tip_off hp hP ht, ae_safe hp hP, hw, N78_Muf.gates_double hp hP j, ae_part hp hP j]
    with x a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨a1.1, a1.2, a2, a3, a4, a5, a6, ?_, a7, a8⟩
  cases j
  · exact moves_of a2
  · exact moves_of (N77_5FinFst.ord_lifts (X := x.1) (Y := x.2) ((N77_1Fin.ordered_iff _).2 ⟨_, _, a2⟩))

end IGBlueprint.Lib.N78_Mxh
