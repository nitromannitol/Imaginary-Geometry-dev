import IGBlueprint.Lib.N62_4RestartTest
import IGBlueprint.Lib.N62_4SimpleCapacity
import IGBlueprint.Lib.N62_4ActiveComponent

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open N4_6Gen N4_6BoundaryFamily

/-- The actual stage underlying a retained landing test is a generated
infinite simple restart. Its tip corresponds to the original physical
tip at every shifted capacity clock, including subsequent real visits. -/
theorem restart_geometry {k : ℝ} {w : Word} {a : Stage} {h : HField}
    {E : Set (Word × (Curve × HField))} (hp : (w,(a,h))∈restartCarrier k E)
    (htop : a.life=⊤) (hs : N2_8.SimpleStage a)
    {s : Side} {v : ℝ} {t : ℝ≥0} (ht : a.landingEnd w s v t) :
    let b := futureStage a t
    b.generated ∧ b.life=⊤ ∧ Continuous b.W ∧ b.W 0=0 ∧
      N2_8.SimpleStage b ∧
      (∀ u : ℝ≥0,a.zipChart t (pt (b.η u))=pt (a.η (t+u))) ∧
      a.future t=b.path.map (a.zipChart t) ∧
      (a.reword w t,(b.path,a.active k h t))∈E := by
  obtain ⟨ha,hTest⟩ := hp
  have hg := generated_of_mem ha
  obtain ⟨ht0,htL,j,hj⟩ := exists_landing_stop_index hg ht
  have he : landingCode (j.1:ℝ).toNNReal j.2 a=t :=
    (landingCode_eq ha.1.1.2.2 _ _).trans hj
  have hT := hTest j
  rw [he] at hT
  obtain ⟨hb,hE⟩ := hT ht0 htL
  let b := futureStage a t
  have hbg := generated_of_mem hb
  have hbtop : b.life=⊤ := by change a.life-(t:ℝ≥0∞)=⊤; rw [htop,ENNReal.top_sub_coe]
  have hW : ∀ u : ℝ≥0,(u:ℝ≥0∞)<b.life → b.W u=a.W (t+u)-a.W t := by
    intro u _
    simp [b,futureStage,futureDrive,StageLaw.reg_eq ha.1.1.1]
  have hl : b.life=a.life-t := rfl
  have htip (u : ℝ≥0) : a.zipChart t (pt (b.η u))=pt (a.η (t+u)) :=
    N4_6PathTip.tip_eq_all hg hbg ha.1.1.1 hb.1.1.1 ha.1.2.1 hb.1.2.1 ht0 htL hl hW u
  have hsi : Function.Injective b.η := by
    intro u v he
    have hh := (htip u).symm.trans ((congrArg (fun z=>a.zipChart t (pt z)) he).trans (htip v))
    have he' := hs.1 (show ((t+u:ℝ≥0):ℝ≥0∞)<a.life by rw [htop]; exact ENNReal.coe_lt_top)
      (show ((t+v:ℝ≥0):ℝ≥0∞)<a.life by rw [htop]; exact ENNReal.coe_lt_top)
      (OnePoint.coe_injective hh)
    exact add_left_cancel he'
  have hsimple := N2_8.simpleStage_of hbg.1 hb.1.1.1 hb.1.2.1 hsi.injOn
  have hmap := N4_6FutureMap.future_eq_map hg hbg ha.1.1.1 hb.1.1.1 ha.1.2.1 hb.1.2.1 ht0 htL hl hW
  have hpath := N4_6Lifted.liftedFuture_eq hg hbg ha.1.1.1 hb.1.1.1 ha.1.2.1 hb.1.2.1 ht0 htL hl hW
  have hE' := restartCarrier_landing (show (w,(a,h))∈restartCarrier k E from ⟨ha,hTest⟩) ht
  rw [hpath] at hE'
  exact ⟨hbg,hbtop,hb.1.1.1,hb.1.2.1,hsimple,htip,hmap,hE'⟩

/-- Positive lifted contacts are real exactly at physical real contacts.
A lifted real point cannot map to the earlier stopped trace because the
physical infinite curve is simple. -/
theorem restart_real_iff {a b : Stage} (hg : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) (htop : a.life=⊤)
    (hs : N2_8.SimpleStage a) {t : ℝ≥0} (ht0 : 0<t)
    (htip : ∀ u : ℝ≥0,a.zipChart t (pt (b.η u))=pt (a.η (t+u)))
    (hbtop : b.life=⊤) {u : ℝ≥0} (hu : 0<u) :
    (b.η u).im=0 ↔ (a.η (t+u)).im=0 := by
  have ht : (t:ℝ≥0∞)<a.life := by rw [htop]; exact ENNReal.coe_lt_top
  constructor
  · intro hreal
    have hh : b.η u=((b.η u).re:ℂ) := Complex.ext rfl (by simp [hreal])
    have h := htip u
    rw [hh] at h
    rcases zip_boundary_real_or_track hg hW h0 ht0 ht h with hR|⟨v,hv,he⟩
    · exact hR
    · have hlt : v<t+u := hv.2.trans_lt (lt_add_of_pos_right _ hu)
      have he' := hs.1 (by rw [htop]; exact ENNReal.coe_lt_top)
        (by rw [htop]; exact ENNReal.coe_lt_top) he
      exact (hlt.ne he').elim
  · intro hreal
    have hbim := hb.2.1 u (by rw [hbtop]; exact le_top)
    by_contra hn
    have hH : b.η u∈QuantumZipper.H := lt_of_le_of_ne hbim (Ne.symm hn)
    have hZ := (N4_6PostPhys.zipChart_geom hg hW h0 ht0 ht).2.2.1 (b.η u) hH
    have hEq := OnePoint.coe_injective ((htip u).symm.trans hZ)
    have hm := QuantumZipper.RS.fwdMapInv_mem_H (hW.comp continuous_real_toNNReal)
      (by simpa [Drive.realDriver] using h0) t.coe_nonneg hH
    change a.unzip t (b.η u)∈QuantumZipper.H at hm
    rw [←hEq] at hm
    exact (ne_of_gt (show 0<(a.η (t+u)).im from hm)) hreal

end IGBlueprint.Lib.N62_4
