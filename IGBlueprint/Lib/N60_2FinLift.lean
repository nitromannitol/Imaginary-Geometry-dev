import IGBlueprint.Lib.N60_2FinCov
import IGBlueprint.Lib.N49_3FinHlf

/-!
# Node 60.2: from the logarithm to the cover (`LiftStep`)

`old_eq`: the chosen lift `old d` is the curve of the logarithm `E` of the radial path which vanishes at `0`. `φ` is the change to its own
clock. The birth times are the images under `φ` of the times before the end at which the path is at its end point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N60_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (exists_lift toD_toH toH)
open IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N62_7Fin (up up_inj up_shift exists_clocked map_ofFun ofFun_congr)
open IGBlueprint.Lib.N47_2Fin (Whole arcF arc_def)

/-- The path in the disc on the unit clock. -/
def gam (d : Fusion) (t : ℝ) : ℂ := (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal

theorem toH_inj {u : ℂ} (hu : u ∈ H) {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) (h : toH u z = toH u z') : z = z' := by
  rw [← toD_toH hu hz, h, toD_toH hu hz']

/-- The logarithm of the path which vanishes at the start. -/
theorem exists_log {d : Fusion} (hW : Whole (Fusion.r d)) (h0 : (Fusion.r d).tip 0 = cis (2 * d.u.arg)) (hne : ∀ t, (Fusion.r d).tip t ≠ 0) :
    ∃ E : ℝ → ℂ, ContinuousOn E (Icc 0 1) ∧ E 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, cis (2 * d.u.arg) * Complex.exp (E t) = gam d t := by
  have hc : Continuous (gam d) := hW.tip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
  obtain ⟨θ, hθ, hθ'⟩ := exists_lift hc.continuousOn fun t _ => hne _
  have h1 : Complex.exp (θ 0) = cis (2 * d.u.arg) := by
    rw [hθ' 0 mem0, ← h0]; unfold gam; rw [mul_zero, Real.toNNReal_zero]
  refine ⟨fun t => θ t - θ 0, (hθ.sub continuous_const).continuousOn, sub_self _, fun t ht => ?_⟩
  rw [Complex.exp_sub, h1, hθ' t ht, mul_div_cancel₀ _ (cis_ne _)]

theorem liftStep : LiftStep := by
  intro d hu hW h0 hn hne hturn
  obtain ⟨E, hE, hE0, hexp⟩ := exists_log hW h0 hne
  have hgn : ∀ t, ‖gam d t‖ ≤ 1 := fun t => hn _
  -- the turn, in terms of `E`
  obtain ⟨hsame, p, hp, hpe, hpt⟩ : Turn (gam d) fun t => E t + (2 * d.u.arg : ℝ) * Complex.I :=
    hturn _ (hE.add continuousOn_const) fun t ht => by
      rw [Complex.exp_add, mul_comm]; exact hexp t ht
  have hsame' : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, gam d s = gam d s' → E s = E s' := fun s hs s' hs' e =>
    add_right_cancel (hsame s hs s' hs' e)
  have hpt' : E 1 = E p + (1 : ℤ) * (2 * π * Complex.I) ∨ E 1 = E p + (-1 : ℤ) * (2 * π * Complex.I) := by
    rcases hpt with h | h
    · left; push_cast at h ⊢; linear_combination h
    · right; push_cast at h ⊢; linear_combination h
  have hE1 : E p ≠ E 1 := fun e => by
    rcases hpt' with h | h
    · exact Complex.two_pi_I_ne_zero (by push_cast at h; linear_combination -h - e)
    · exact Complex.two_pi_I_ne_zero (by push_cast at h; linear_combination h + e)
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, (E s).re ≤ 0 := fun s hs => by
    have h1 := hgn s
    rw [← hexp s hs, norm_mul, show ‖cis (2 * d.u.arg)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp] at h1
    exact Real.exp_le_one_iff.1 h1
  -- the curves
  have harc : (Fusion.r d).arc (Fusion.time d) = Curve.ofFun fun s => pt (cis (2 * d.u.arg) * Complex.exp (E s)) := by
    rw [arc_def]
    exact ofFun_congr (contOn_base hE) fun s hs => by rw [hexp s hs]; rfl
  have hlift : (old d).liftsFrom d.u ((Fusion.r d).arc (Fusion.time d)) := by
    refine Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom d.u ((Fusion.r d).arc (Fusion.time d))) ⟨Curve.ofFun fun s => up (E s), ?_⟩
    rw [harc]; exact lift_is hE hE0 hre
  have hold : old d = Curve.ofFun fun s => up (E s) := lift_eq hE hE0 (harc ▸ hlift)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, coverIn d.u (up (E s)) = toH d.u (gam d s) := fun s hs => by
    show diskToHalf d.u (coverDisk d.u (up (E s))) = _
    rw [cover_up, hexp s hs]; rfl
  have hHc : ContinuousOn (fun s => toH d.u (gam d s)) (Icc 0 1) :=
    ((N49_3Fin.continuous_toH hu).comp
      (hW.tip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  have hpast : Fusion.past d = Curve.ofFun fun s => toH d.u (gam d s) := by
    show ((Fusion.r d).arc (Fusion.time d)).map (diskToHalf d.u) = _
    rw [arc_def]; exact map_ofFun (hW.cont_arc _) hHc
  have hfin : (Fusion.past d).finish = toH d.u (gam d 1) := by
    obtain ⟨ψ, hψ⟩ := exists_clocked hHc
    rw [hpast, hψ.finish]
  have hmap : (old d).map (coverIn d.u) = Fusion.past d := by
    rw [hold, hpast, map_ofFun (contOn_up hE) (hHc.congr hin)]
    exact ofFun_congr hHc fun s hs => (hin s hs).symm
  -- the clock of the lift
  obtain ⟨φ, hφ⟩ := exists_clocked (contOn_up hE)
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, (old d).run (φ v) = up (E v) := fun v hv => by rw [hold]; exact hφ.run v hv
  have hrun1 : (old d).run 1 = up (E 1) := by
    have h := hrun 1 mem1; rwa [hφ.one] at h
  have hsurj : ∀ t ∈ Ico (0 : ℝ) 1, ∃ v ∈ Ico (0 : ℝ) 1, φ v = t := fun t ht => by
    obtain ⟨v, hv, rfl⟩ := hφ.surj ⟨ht.1, ht.2.le⟩
    refine ⟨v, ⟨hv.1, lt_of_le_of_ne hv.2 ?_⟩, rfl⟩
    rintro rfl
    rw [hφ.one] at ht; exact lt_irrefl _ ht.2
  -- the birth times
  have hall : ∀ t ∈ birthTimes d, (old d).run t = up (E p) := by
    rintro t ⟨ht, h⟩
    obtain ⟨v, hv, rfl⟩ := hsurj t ht
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
    rw [hrun v hvI, hin v hvI, hfin] at h
    rw [hrun v hvI, hsame' v hv p hp ((toH_inj hu (hgn _) (hgn _) h).trans hpe.symm)]
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, (old d).run t = up (E p) → t ∈ birthTimes d := fun t ht h => by
    refine ⟨⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, ?_⟩
    · rintro rfl
      exact hE1 (up_inj (h.symm.trans hrun1))
    · rw [h, hin p hpI, hpe, hfin]
  have hmemp : φ p ∈ birthTimes d := hback _ (hφ.maps hpI) (hrun p hpI)
  have hbdd : BddAbove (birthTimes d) := ⟨1, fun t ht => ht.1.2.le⟩
  have hsup : sSup (birthTimes d) ∈ birthTimes d := by
    have h1 := csSup_mem_closure ⟨_, hmemp⟩ hbdd
    have h2 : IsClosed {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (old d).run t = up (E p)} :=
      isClosed_Icc.inter (isClosed_eq (continuous_run _) continuous_const)
    have h4 : birthTimes d ⊆ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (old d).run t = up (E p)} :=
      fun t ht => ⟨⟨ht.1.1, ht.1.2.le⟩, hall t ht⟩
    have h3 := closure_minimal h4 h2 h1
    exact hback _ h3.1 h3.2
  have hminus : rMinus d = up (E p) := hall _ hsup
  have hplus : rPlus d = up (E 1) := hrun1
  refine ⟨hlift, hmap, ⟨hsup, fun t ht => le_csSup hbdd ht⟩, hsup.1.2, ?_, ?_, ?_, ?_⟩
  · rw [hminus]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hall t ht
    · rintro _ rfl; exact ⟨_, hmemp, hrun p hpI⟩
  · rw [hplus]
    refine Subset.antisymm ?_ ?_
    · rintro t ⟨ht, h⟩
      by_contra h1
      obtain ⟨v, hv, rfl⟩ := hsurj t ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
      have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
      rw [hrun v hvI] at h
      have h2 : E v = E 1 := up_inj h
      have h3 : gam d v = gam d 1 := by rw [← hexp v hvI, ← hexp 1 mem1, h2]
      exact hE1 ((hsame' v hv p hp (h3.trans hpe.symm)).symm.trans h2)
    · rintro _ rfl; exact ⟨mem1, hrun1⟩
  · rw [hminus, hplus]; exact fun h => hE1 (up_inj h)
  · rw [hminus, hplus, up_shift, up_shift]
    exact hpt'.imp (fun h => by rw [h]) fun h => by rw [h]

end IGBlueprint.Lib.N60_2Fin
