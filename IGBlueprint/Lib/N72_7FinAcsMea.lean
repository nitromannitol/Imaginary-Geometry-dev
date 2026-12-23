import IGBlueprint.Lib.N72_7FinAcsTop
import IGBlueprint.Lib.N72_7FinAcnMob
import IGBlueprint.Lib.N65_1FinRfw
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N64_2FinMsA
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N51_3FinMec
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 72.7, `SwStep`: measurability

`ws_meas`: the word after the change is measurable in the word and the two numbers. `Rel`: the relation of `rel_iff` between the two chords; `rel_meas`: it is Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acs

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Acn (gp gp_pos gp_meas ws)

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The word -/

theorem dec_meas {P : ℝ × ℝ → Prop} (h : MeasurableSet {m | P m}) : Measurable fun m => decide (P m) :=
  measurable_to_bool (by convert h using 1; ext m; simp)

theorem filt_lo {l : Ω → Marks} (hl : Measurable l) {e : Ω → ℝ} (he : Measurable e) : Measurable fun ω => (l ω).filter fun m => decide (e ω < m.1) := by
  have h1 : Measurable fun ω => (l ω).map fun m => ((m.1 - e ω, m.2) : ℝ × ℝ) :=
    N7_3Fin.measurable_map hl (g := fun q => (q.2.1 - e q.1, q.2.2)) ((measurable_snd.fst.sub (he.comp measurable_fst)).prodMk measurable_snd.snd)
  have hp : Measurable fun m : ℝ × ℝ => decide (0 < m.1) := dec_meas (measurableSet_lt measurable_const measurable_fst)
  have h2 := N65_1Fin.measurable_filter h1 hp
  have h3 := N7_3Fin.measurable_map h2 (g := fun q : Ω × (ℝ × ℝ) => (q.2.1 + e q.1, q.2.2)) ((measurable_snd.fst.add (he.comp measurable_fst)).prodMk measurable_snd.snd)
  convert h3 using 2 with ω
  rw [List.filter_map, List.map_map]
  symm
  convert List.map_id _ using 2
  · funext m; simp
  · funext m; simp

theorem filt_hi {l : Ω → Marks} (hl : Measurable l) {e : Ω → ℝ} (he : Measurable e) : Measurable fun ω => (l ω).filter fun m => decide (m.1 < e ω) := by
  have h1 : Measurable fun ω => (l ω).map fun m => ((m.1 - e ω, m.2) : ℝ × ℝ) :=
    N7_3Fin.measurable_map hl (g := fun q => (q.2.1 - e q.1, q.2.2)) ((measurable_snd.fst.sub (he.comp measurable_fst)).prodMk measurable_snd.snd)
  have hp : Measurable fun m : ℝ × ℝ => decide (m.1 < 0) := dec_meas (measurableSet_lt measurable_fst measurable_const)
  have h2 := N65_1Fin.measurable_filter h1 hp
  have h3 := N7_3Fin.measurable_map h2 (g := fun q : Ω × (ℝ × ℝ) => (q.2.1 + e q.1, q.2.2)) ((measurable_snd.fst.add (he.comp measurable_fst)).prodMk measurable_snd.snd)
  convert h3 using 2 with ω
  rw [List.filter_map, List.map_map]
  symm
  convert List.map_id _ using 2
  · funext m; simp
  · funext m; simp

theorem target_meas (K : ℝ) {w : Ω → Word} (hw : Measurable w) {e : Ω → ℝ} (he : Measurable e) (hp : ∀ ω, 0 < e ω) :
    Measurable fun ω => (w ω).retarget K (e ω) := by
  have hL := N7_3Fin.measurable_left.comp hw
  have hR := N7_3Fin.measurable_right.comp hw
  have hg : Measurable fun q : Ω × (ℝ × ℝ) => ((e q.1 * q.2.1 / (e q.1 - q.2.1), q.2.2) : ℝ × ℝ) := by
    have h1 : Measurable fun q : Ω × (ℝ × ℝ) => e q.1 := he.comp measurable_fst
    exact ((h1.mul measurable_snd.fst).div (h1.sub measurable_snd.fst)).prodMk measurable_snd.snd
  have hb : Measurable fun ω => ([(-e ω, (w ω).balance K)] : Marks) :=
    N42_1Fin.measurable_cons (he.neg.prodMk ((N64_2Fin.meas_balance K).comp hw)) measurable_const
  have h1 := N7_3Fin.measurable_map hL hg
  have h2 := N7_3Fin.measurable_map (N42_1Fin.measurable_reverse (filt_lo hR he)) hg
  have h3 := N7_3Fin.measurable_map (filt_hi hR he) hg
  have h4 := N7_3Fin.measurable_word (N42_1Fin.measurable_append (N42_1Fin.measurable_append h1 hb) h2) h3
  convert h4 using 2 with ω
  unfold Word.retarget
  rw [ite_eq_left (hp ω)]
  unfold Word.positiveTarget
  simp only [Function.comp]

theorem ws_meas (K : ℝ) : Measurable fun q : Word × ℝ × ℝ => ws K (gp q.2.1) (gp q.2.2) q.1 := by
  have h1 := target_meas K (Ω := Word × ℝ × ℝ) measurable_fst (gp_meas.comp measurable_snd.fst) fun _ => gp_pos _
  have hg : Measurable fun q : (Word × ℝ × ℝ) × (ℝ × ℝ) => (((gp q.1.2.2)⁻¹ * q.2.1, q.2.2) : ℝ × ℝ) :=
    ((gp_meas.comp measurable_fst.snd.snd).inv.mul measurable_snd.fst).prodMk measurable_snd.snd
  exact N7_3Fin.measurable_word (N7_3Fin.measurable_map (N7_3Fin.measurable_left.comp h1) hg) (N7_3Fin.measurable_map (N7_3Fin.measurable_right.comp h1) hg)

/-! ### The relation -/

theorem dil_meas {N : Ω → Curve} (hN : Measurable N) {a : Ω → ℝ} (ha : Measurable a) (hp : ∀ ω, 0 < a ω) : Measurable fun ω => (N ω).map (dilation (a ω)) := by
  have h1 : Measurable fun ω => (-Real.log (a ω), N ω) := (Real.measurable_log.comp ha).neg.prodMk hN
  have h2 := Measurable.comp (g := fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1)))) ExtWangWuLevel.measurable_map_dilation_exp h1
  have e : (fun ω => (N ω).map (dilation (a ω))) = (fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1)))) ∘ fun ω => (-Real.log (a ω), N ω) := funext fun ω => by
    show _ = (N ω).map (dilation (Real.exp (- -Real.log (a ω))))
    rw [neg_neg, Real.exp_log (hp ω)]
  rw [e]; exact h2

/-- The relation of the old chord `C` and the new chord `N`. -/
def Rel (C N : Curve) (x c : ℝ) : Prop := N.run 1 = pole ∧ C.trace ⊆ closure half ∧ N.trace ⊆ closure half ∧
  (((N.map (dilation (c / x))).through (HS 1)).map (targetMap 1)).Prefix (C.map (dilation x⁻¹))

theorem rel_meas {C N : Ω → Curve} (hC : Measurable C) (hN : Measurable N) {x c : Ω → ℝ} (hx : Measurable x) (hc : Measurable c) (px : ∀ ω, 0 < x ω) (pc : ∀ ω, 0 < c ω) :
    MeasurableSet {ω | Rel (C ω) (N ω) (x ω) (c ω)} := by
  have h1 : MeasurableSet {A : Curve | A.trace ⊆ closure half} := (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have h2 := dil_meas hN (hc.div hx) fun ω => div_pos (pc ω) (px ω)
  have h3 := dil_meas hC hx.inv fun ω => inv_pos.2 (px ω)
  have h4 := N51_3Fin.meas_part h2 ((N37_3.measurable_firstTime (HS_closed 1)).comp h2)
  have h5 := (N61_1.measurable_cmap (N33_1Fin.continuous_targetMap one_ne_zero)).comp h4
  exact ((N1_1.measurable_run 1).comp hN (measurableSet_singleton pole)).inter ((hC h1).inter ((hN h1).inter (N64_3Fin.measurableSet_prefix.preimage (h5.prodMk h3))))

end IGBlueprint.Lib.N72_7Fin.Acs
