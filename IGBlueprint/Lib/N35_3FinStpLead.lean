import IGBlueprint.Lib.N35_3FinStpKer
import IGBlueprint.Lib.N35_3FinStpAut
import IGBlueprint.Lib.N35_3FinStpCurve
import IGBlueprint.Lib.N35_3FinZerLift

/-!
# Node 35.3: the second branch after a cut, up to the exit from a cap

* `reading35`: the path of the branch of the moved word in the pulled field, seen through the automorphism, a Borel
  function of the automorphism, the word and the field.
* `zero_exit35`: for a fixed word and a fixed automorphism it has the same piece up to the exit from every small cap
  at the tip as the branch of the word. This is `zeroLift35`.
* `exit_event35`: the same after the restart of the branch at a fixed time, with the automorphism read from the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The pulled field as a function of the automorphism and the field. -/
def movedField35 (σ : ℝ) (p : Aut35 × DiskField) : DiskField :=
  coordField dWin (mob35 p.1.1 p.1.2) (marg35 p.1.1 p.1.2) σ p.2

theorem measurable_movedField35 (σ : ℝ) : Measurable (movedField35 σ) := measurable_moved35 σ

/-- The word and the field of the second branch. -/
def readArg35 (K C : ℝ) (q : (Aut35 × CircleWord) × DiskField) : (ℝ × CircleWord) × DiskField :=
  ((C, pull35 q.1.1.1 q.1.1.2 q.1.2), movedField35 (chi K) (q.1.1, q.2))

theorem measurable_readArg35 (K C : ℝ) : Measurable (readArg35 K C) := by
  have h0 : Measurable fun q : (Aut35 × CircleWord) × DiskField => q.1.1 := measurable_fst.fst
  have h1 : Measurable fun q : (Aut35 × CircleWord) × DiskField => (q.1.1.2:ℂ) := measurable_subtype_coe.comp h0.snd
  have h2 : Measurable fun q : (Aut35 × CircleWord) × DiskField => pull35 q.1.1.1 q.1.1.2 q.1.2 :=
    measurable_pull35.comp ((h0.fst.prodMk h1).prodMk measurable_fst.snd)
  have h3 : Measurable fun q : (Aut35 × CircleWord) × DiskField => (q.1.1, q.2) := h0.prodMk measurable_snd
  exact (measurable_const.prodMk h2).prodMk ((measurable_movedField35 (chi K)).comp h3)

/-- The path of the moved word in the pulled field, seen through the automorphism. -/
def reading35 (K C : ℝ) (q : (Aut35 × CircleWord) × DiskField) : Curve :=
  mapY35 (q.1.1, pathM35 (jointDisk K 0 (readArg35 K C q)))

theorem measurable_reading35 {K : ℝ} (hK : 0 < K) (C : ℝ) :
    Measurable (reading35 K C) := by
  have h3 : Measurable fun q => jointDisk K 0 (readArg35 K C q) :=
    (jointDisk_spec K hK).1.comp (measurable_readArg35 K C)
  have h4 : Measurable fun q => pathM35 (jointDisk K 0 (readArg35 K C q)) := measurable_pathM35.comp h3
  have h5 : Measurable fun q : (Aut35 × CircleWord) × DiskField => q.1.1 := measurable_fst.fst
  have h6 : Measurable fun q : (Aut35 × CircleWord) × DiskField =>
      (q.1.1, pathM35 (jointDisk K 0 (readArg35 K C q))) := h5.prodMk h4
  have h7 := measurable_mapY35.comp h6
  exact h7

/-- On the path of a radial pair the extended action is the automorphism. -/
theorem mapY_eq35 {R : Radial} (hR : Fine35 R) (y : Aut35) :
    mapY35 (y, R.path) = R.path.map (sphT35 (mob35 y.1 y.2)) := by
  refine N5_2.ofFun_congr fun s hs => ?_
  have h1 : R.path.run s ∈ R.path.trace := ⟨s, hs, rfl⟩
  have h2 : R.path = Curve.ofFun (diskPath35 R) := rfl
  rw [h2, N5_2.trace_ofFun (continuousOn_diskPath35 R hR.2), ← h2] at h1
  obtain ⟨x, -, hx⟩ := h1
  have h3 : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ pt z = R.path.run s := by
    rw [← hx]
    unfold diskPath35
    split_ifs
    · exact ⟨_, N35_3Zer.norm_tip_le (hR.diskGen _), rfl⟩
    · exact ⟨0, by simp, rfl⟩
  obtain ⟨z, hz, he⟩ := h3
  show act35 y (R.path.run s) = sphT35 (mob35 y.1 y.2) (R.path.run s)
  rw [← he]
  show pt (mob35 y.1 y.2 (fold35 (pt z))) = pt (mob35 y.1 y.2 z)
  rw [fold_coe35 hz]

variable {K C : ℝ} {a : CircleWord}

/-- **For a fixed word and a fixed automorphism the two paths agree up to the exit from every small cap.** -/
theorem zero_exit35 (hK : 4 < K) (ha : a.legal) (hat : a.total = K-6) (C : ℝ) (y : Aut35) :
    ∀ᵐ x ∂diskK K 0 C a, ∀ (e : ℂ) (ρ : ℝ), ‖e‖ = 1 → ρ < 1 → ‖cis a.w - e‖ < ρ →
      ‖cis a.w - e‖ + ρ < (1-‖(y.2:ℂ)‖)/50 →
      (reading35 K C ((y, a), x.2)).through (out35 e ρ) = (pathM35 x.1).through (out35 e ρ) := by
  have hK0 : 0 < K := by linarith
  have hc : (y.2:ℂ) ∈ D := y.2.2
  have hleg := pull_legal35 (θ := y.1) hc ha
  have hF := (jointDisk_spec K hK0).2 C (pull35 y.1 y.2 a) hleg
  have h1 := zeroLift35 K hK a C y.1 y.2 hc ha hat _ hF
  have hp := pull_pair35 (θ := y.1) hK0 hc ha hat C hF
  have h2 : ∀ᵐ x ∂diskK K 0 C (pull35 y.1 y.2 a), Good35 x.1 :=
    ae_good35 hK0 hleg (by rw [pull_total35, hat]; linarith) C
  rw [← hp.2] at h2
  filter_upwards [h1, ae_of_ae_map hp.1 h2, ae_good35 hK0 ha (by rw [hat]; linarith) C,
    ae_fine35 hK0 ha (by rw [hat]; linarith) C] with x h3 h4 h5 h6 e ρ he hρ hd hadm
  have hf := h5.fine
  have hct : Continuous x.1.tip := continuous_tip35 hf.2
  obtain ⟨t, hbef, hmem, hcl⟩ := hit35 hf he hρ (by rw [h6.2.1]; exact hd)
  have hpos : 0 < t := by
    refine pos_iff_ne_zero.2 fun h7 => ?_
    rw [h7, hf.tip0, h6.2.1] at hmem
    linarith
  obtain ⟨s, hs, h8⟩ := h3 t fun d hd hdt => by
    have h9 := capdom35 (hf.diskGen t) he hρ hcl hd hdt
    have h10 := norm_add_le (d - e) (e - cis a.w)
    rw [sub_add_sub_cancel, norm_sub_rev e] at h10
    linarith
  obtain ⟨s0, hs0, h11⟩ := path_piece35 hf t
  have e1 : reading35 K C ((y, a), x.2) =
      ((jointDisk K 0 ((C, pull35 y.1 y.2 a), coordField dWin (mob35 y.1 y.2) (marg35 y.1 y.2) (chi K) x.2)).path.map
        (sphT35 (mob35 y.1 y.2))) := by
    exact (congrArg (fun P => mapY35 (y, P)) (pathM_eq35 h4.fine)).trans (mapY_eq35 h4.fine y)
  rw [e1, pathM_eq35 hf, through_of_part35 hct hpos hbef hmem hs h8,
    through_of_part35 hct hpos hbef hmem hs0 h11]

/-- Agreement up to the exit from the cap, for a record `q.1` and a branch and field `q.2` after it. -/
def ExitRel35 (K C : ℝ) (z : ℂ) (k : ℤ) (e : ℂ) (ρ : ℝ) (q : RMk.Rec × DiskPair) : Prop :=
  ‖cis q.1.2.2.w - e‖ < ρ → ‖cis q.1.2.2.w - e‖ + ρ < (1-‖((recAut35 z k q.1).2:ℂ)‖)/50 →
    (reading35 K C ((recAut35 z k q.1, q.1.2.2), q.2.2)).through (out35 e ρ) = (pathM35 q.2.1).through (out35 e ρ)

theorem measurableSet_exitRel35 {K : ℝ} (hK : 0 < K) (C : ℝ) (z : ℂ) (k : ℤ) (e : ℂ) (ρ : ℝ) :
    MeasurableSet {q | ExitRel35 K C z k e ρ q} := by
  have hY : Measurable fun q : RMk.Rec × DiskPair => recAut35 z k q.1 := (measurable_recAut35 z k).comp measurable_fst
  have hw : Measurable fun q : RMk.Rec × DiskPair => ‖cis q.1.2.2.w - e‖ :=
    ((continuous_cis35.measurable.comp (RMk.measurable_cw.comp measurable_recWord35)).sub_const e).norm
  have harg : Measurable fun q : RMk.Rec × DiskPair => ((recAut35 z k q.1, q.1.2.2), q.2.2) :=
    (hY.prodMk measurable_recWord35).prodMk measurable_snd.snd
  have hrd : Measurable fun q : RMk.Rec × DiskPair => reading35 K C ((recAut35 z k q.1, q.1.2.2), q.2.2) :=
    (measurable_reading35 hK C).comp harg
  have hthr := N2_9.measurable_through (isClosed_out35 e ρ)
  have hl : Measurable fun q : RMk.Rec × DiskPair =>
      (reading35 K C ((recAut35 z k q.1, q.1.2.2), q.2.2)).through (out35 e ρ) := hthr.comp hrd
  have hr : Measurable fun q : RMk.Rec × DiskPair => (pathM35 q.2.1).through (out35 e ρ) :=
    hthr.comp (measurable_pathM35.comp measurable_snd.fst)
  have hn : Measurable fun q : RMk.Rec × DiskPair => (1-‖((recAut35 z k q.1).2:ℂ)‖)/50 :=
    (measurable_const.sub (measurable_subtype_coe.comp hY.snd).norm).div_const 50
  exact MeasurableSet.imp (measurableSet_lt hw measurable_const) (MeasurableSet.imp
    (measurableSet_lt (hw.add_const ρ) hn) (measurableSet_curve_eq35 hl hr))

/-- **The two paths after a cut agree up to the exit from a small cap**, the automorphism read from the record. -/
theorem exit_event35 (hK : 4 < K) (ha : a.legal) (hat : a.total = K-6) (C : ℝ) (p : ℝ≥0) (z : ℂ) (k : ℤ)
    {e : ℂ} {ρ : ℝ} (he : ‖e‖ = 1) (hρ : ρ < 1) :
    ∀ᵐ x ∂diskK K 0 C a, ExitRel35 K C z k e ρ (x.1.record a p,
      (x.1.rest p, x.1.rechart (a.strength K) (chi K) 0 p x.2)) := by
  have hK0 : 0 < K := by linarith
  have ht : -2 < a.total := by rw [hat]; linarith
  refine restart_ae35 (C := C) (τ := fun _ => p) hK0 ha ht (N21_1Sealed.recordStop_const _ p)
    (measurableSet_exitRel35 hK0 C z k e ρ) ?_
  filter_upwards [ae_cut35 hK0 ha C] with x hx
  filter_upwards [zero_exit35 hK (hx p).1 ((hx p).2.trans hat) C (recAut35 z k (x.1.record a p))] with y hy
  exact fun h1 h2 => hy e ρ he hρ h1 h2

end IGBlueprint.Lib.N35_3
