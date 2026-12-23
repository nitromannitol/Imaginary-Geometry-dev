import IGBlueprint.Lib.N63_3FinEvo
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N4_6Lifted

/-!
# Node 63.3: `Cnt` for one good stage

`cnt_det`: a stage which is good in the sense of 62.8, for a legal word, whose restarts lie in the set of `launch_unique`, has the data of 4.6. So
the samples of 4.6 can be read from a Borel set of stages, also for random words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PrefixRead IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid StageGoodD)

/-- The driving history of a stage up to the time `t`. -/
def hst' (nL nR : ℕ) (a : Stage) (t : ℝ≥0) : DrivingHist nL nR := (t, fun q : ℚ≥0 => (a.W (min (q : ℝ≥0) t), fun _ => 0, fun _ => 0))

variable {nL nR : ℕ} {a : Stage} {t : ℝ≥0}

theorem hst_time : histTime (hst' nL nR a t) = t := rfl

theorem hst_drv (hW : Continuous a.W) (h0 : a.W 0 = 0) : histDrv (hst' nL nR a t) = fun r => a.W (min r t) :=
  funext fun r => histDrv_eq_of_continuousOn hW.continuousOn (fun _ => rfl) h0 r

theorem hst_chart (hW : Continuous a.W) (h0 : a.W 0 = 0) : histChart (hst' nL nR a t) = N37_3.lchart a.toDrive.realDriver t := by
  have hFc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  unfold histChart N37_3.lchart
  rw [hst_time, hst_drv hW h0]
  have hfc : Continuous (fun s : ℝ => a.W (min s.toNNReal t)) := hW.comp (continuous_real_toNNReal.min continuous_const)
  apply LocalExt.id_loewner_congr hfc.continuousOn hFc.continuousOn t.coe_nonneg (by linarith : (t:ℝ) < (t:ℝ)+1)
  intro s hs
  change a.W (min s.toNNReal t) = a.W s.toNNReal
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

theorem hst_prefix (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    histPrefix (hst' nL nR a t) = a.segment t := by
  set y : DrivingHist nL nR := hst' nL nR a t with hy
  have hη : IsGeneratingTrace a.W (t : ℝ≥0∞) a.η :=
    ⟨hg.1.1, hg.1.2.1.mono fun s hs => hs.trans ht.le, fun s hs => hg.1.2.2 s (hs.trans ht)⟩
  have hwe (s : ℝ≥0) (hs : (s : ℝ≥0∞) < t) : histDrv y s = a.W s := by
    rw [hst_drv hW h0]
    show a.W (min s t) = _
    rw [min_eq_left (ENNReal.coe_le_coe.1 hs.le)]
  have hD := LP.drivingTrace_eq hη hW.continuousOn h0 hwe
  have hAc := N2_5.continuous_eta_of_generated hg
  have htr : (histStage y).η = fun s => a.η (min s t) := by
    change StageLaw.creg (LP.drivingTrace ((histTime y : ℝ≥0∞), histDrv y)).2 = _
    rw [show histTime y = t from rfl, hD]
    simp only [← ENNReal.coe_min]
    exact StageLaw.creg_eq (hAc.comp (continuous_id.min continuous_const))
  have hst : histStage y = N6_3.frz t (fun s => a.η (min s t)) := by
    change StageLaw.creg (LP.drivingTrace ((histTime y : ℝ≥0∞), histDrv y)).2 = _ at htr
    unfold histStage N6_3.frz
    rw [htr, show histTime y = t from rfl]
  rw [histPrefix, hst, ← dseg_eq_before hg hW h0 ht0 ht]
  have he : N6_3.dTrace t (N6_3.kpath a) = fun s => a.η (min s t) := by
    unfold N6_3.dTrace
    have hval (s : ℝ≥0) : LP.traceAt (min s t) (N6_3.kpath a) = a.η (min s t) := by
      have hlt : ((min s t : ℝ≥0) : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt ht
      rw [LP.traceAt_congr (w' := a.W) (fun r hr => by
        simp [N6_3.kpath, (ENNReal.coe_le_coe.2 hr).trans_lt hlt])]
      exact LP.traceAt_eq_of_isGeneratingTrace hg.1 hW.continuousOn h0 hlt
    simp_rw [hval]
    exact StageLaw.creg_eq (hAc.comp (continuous_id.min continuous_const))
  rw [StrongMarkov.dseg, he]

/-- **One good stage of a legal word has the data of 4.6.** -/
theorem cnt_det {k v : ℝ} (hk : 0 < k) {S V : Set Sample} (hSV : S ⊆ V) {s : Side} {w : Word} {X : Stage} {g : HField} (H : StageGoodD k S w X g)
    (hw : w.legal) (hl : X.life = ⊤) (hs : X ∈ seedSet) : Cnt k V s v w X g := by
  refine ⟨H.gen, H.contW, H.zero, H.life, H.simple, evol_det hk hw H.moves.marks H.contW H.zero hl (seeds_of H.contW hs), fun t ht => ?_⟩
  obtain ⟨h1, h2, -⟩ := N4_6BoundaryFamily.exists_landing_stop_index H.gen ht
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := H.moves.restart s v t ht
  have h3 := N4_6Lifted.liftedFuture_eq H.gen b1 H.contW b2 H.zero b3 h1 h2 b4 b5
  refine ⟨hst' _ _ X t, b, hst_prefix H.gen H.contW H.zero h1 h2, hst_chart H.contW H.zero, b1, b2, b3, b4, b5, h3.symm, ?_⟩
  rw [← h3]
  exact hSV (H.landing s v t ht)

end IGBlueprint.Lib.N63_3Fin
