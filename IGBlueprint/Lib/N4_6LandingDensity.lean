import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N2_8

/-! A positive excursion's landing ends approximate every noninitial real
contact from the incoming side. This also covers accumulation points of
contacts, since strict growth of capacity rules out intervals on the bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6LandingDensity

open IGBlueprint IGBlueprint.Lib.N2_8 IGBlueprint.Lib.N4_6LiftDense
open IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N4_5ZF (Alive tm par raw_lt Phi_dead raw_par)

/-- On a genuine bank interval every real contact of a simple generating
stage is approached from the left by actual landing ends on that same bank. -/
theorem exists_landingEnd_after {a : Stage} {w : Word} {s : Side} {v : ℝ}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hs : SimpleStage a)
    {u t : ℝ≥0} (hut : u < t) (ht : (t : ℝ≥0∞) < a.life) (hreal : (a.η t).im = 0)
    (hbank : ∀ r ∈ Ioc u t, (a.η r).im = 0 → (a.η r).re ∈ s.ray ∧
      (a.η r).re ∉ w.marks ∧ w.cum s |(a.η r).re| = v) :
    ∃ y ∈ Ioc u t, a.landingEnd w s v y := by
  obtain ⟨r,hr,hrH⟩ := exists_interior_between hg hW h0 hut ht
  have hη := N2_5.continuous_eta_of_generated hg
  let T := {y ∈ Icc r t | (a.η y).im = 0}
  have hT : IsClosed T := isClosed_Icc.inter (isClosed_singleton.preimage (Complex.continuous_im.comp hη))
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset hT fun _ h => h.1
  have htT : t ∈ T := ⟨⟨hr.2.le,le_rfl⟩,hreal⟩
  obtain ⟨y,hy,hmin⟩ := hTc.exists_isMinOn ⟨t,htT⟩ continuous_id.continuousOn
  have hyr : r < y := by
    rcases hy.1.1.eq_or_lt with he | he
    · exact absurd (he.symm ▸ hy.2) (ne_of_gt hrH)
    · exact he
  have hyt : y ∈ Ioc u t := ⟨hr.1.trans hyr,hy.1.2⟩
  have hyL : (y : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hyt.2).trans_lt ht
  obtain ⟨hys,hmark,hcum⟩ := hbank y hyt hy.2
  obtain ⟨s',hrec⟩ := hs.2.1 y (zero_le.trans_lt hyt.1) hyL hy.2
  have hss : s' = s := by
    have hs' := hrec.2.1
    cases s' <;> cases s <;> simp [Side.ray,Side.sign] at hs' hys ⊢ <;> linarith
  subst s'
  refine ⟨y,hyt,hyL,hrec,hmark,hcum,r,hyr,?_⟩
  intro x hx hzero
  have hxT : x ∈ T := ⟨⟨hx.1.le,hx.2.le.trans hyt.2⟩,hzero⟩
  exact (not_le_of_gt hx.2) (isMinOn_iff.1 hmin _ hxT)

/-- Every proper canonical curve parameter of a generating stage is attained
at an alive capacity time, even when the stage has a finite lifetime. -/
theorem exists_alive_time_of_run {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ τ : ℝ≥0, (τ : ℝ≥0∞) < a.life ∧ IGBlueprint.Lib.StrongMarkov.cl a τ = t ∧
      a.path.run t = pt (a.η τ) := by
  have hL := clock_raw_pos_alive hg hW h0 hl
  let q : unitInterval := ⟨t,ht.1,ht.2.le⟩
  obtain ⟨p,hp⟩ := Phi_surj (raw a) hL q
  have hpA : Alive a p := by
    by_contra hn
    have he := Phi_dead hg hL hn
    exact ht.2.ne (congrArg Subtype.val (hp.symm.trans he))
  refine ⟨tm p,hpA.2,?_,?_⟩
  · unfold IGBlueprint.Lib.StrongMarkov.cl IGBlueprint.Lib.StrongMarkov.phr
    have he : projIcc 0 1 zero_le_one ((tm p : ℝ) / (1 + tm p)) = par (tm p) := by
      exact projIcc_of_mem zero_le_one (par (tm p)).2
    rw [he,par_tm_of_lt hpA.1,hp]
  · rw [show t = (q : ℝ) from rfl,N1_2.run_eq_rep,path_eq_raw (good_of_generated hg),← hp,rep_ofRaw_Phi hL]
    exact raw_lt hg hpA.1

end IGBlueprint.Lib.N4_6LandingDensity
