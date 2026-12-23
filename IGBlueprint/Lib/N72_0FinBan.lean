import IGBlueprint.Lib.N72_3FinTop
import IGBlueprint.Lib.N57_2FinKap
import IGBlueprint.Lib.N72_0FinCar

/-!
# Node 72.0: the banks of the whole lifted path

`Up r`: at a dense set of times the lift of the path so far has a band. `exists_is`: then the whole lifted path of the disk has banks. This is
`N72_3Fin.Good.exists_band` for the infinite time; the target is a point of the path here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Ban

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_inj up_ne Clocked exists_clocked)
open IGBlueprint.Lib.N60_2Fin (lift_eq)
open IGBlueprint.Lib.N60_4Fin (toModel ofModel toModel_cont toModel_inj toModel_pole toModel_half Fresh limitStep modelStep one_disc one_cdisc cover_cont
  open_disc ofModel_pt ofModel_cont ofModel_inj ordered_homeo model of_to to_of fill_image half_fill open_half)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen Whole Emb disk_closed)
open IGBlueprint.Lib.N57_2Fin (liftC liftF lc wp wp_up wp_inj wp_ne Kap exists_kap lift_end lc_exp lc_cont lc_zero Is)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (LiftAt narrow5 cis_1 arg_1)

/-- **From the disc back to the cover**, also when the path meets zero. -/
theorem of_model {K : ℝ} {X : Curve} (hX : X.trace ⊆ closure half) {Z : BankPair} (hB : Z.bandLaw K (X.map toModel)) :
    (Z.projected ofModel).encloses X := by
  obtain ⟨hZ, hcl, hsub, -⟩ := hB
  have hop : ∀ C ∈ Z.disks, IsOpen C.U := fun C hC => by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1
  have hdisk : ∀ C ∈ Z.disks, C.U ⊆ disc := fun C hC => open_disc (hop C hC) ((subset_closure.trans (disk_closed hC)).trans hsub)
  have hne : ∀ C ∈ Z.disks, ∀ z, pt z ∈ C.U → 1 - z ≠ 0 := fun C hC z hz h => by
    have := hdisk C hC hz
    rw [show z = 1 by linear_combination -h] at this
    exact one_disc this
  have hE : Emb model.symm Z Z.disks := by
    refine ⟨ofModel_cont.continuousOn, ofModel_inj.injOn, fun C hC h => ?_, fun C hC z hz => ?_⟩
    · obtain ⟨z, -, e⟩ := hdisk C hC h; exact OnePoint.coe_ne_infty z e
    · have h1 := ofModel_pt (hne C hC z hz)
      refine ⟨by show ofModel (pt z) ≠ pole; rw [h1]; exact OnePoint.coe_ne_infty _, ?_⟩
      have h2 : DifferentiableAt ℂ (fun v : ℂ => Complex.I * v / (1 - v)) z :=
        (differentiableAt_id.const_mul _).div (differentiableAt_id.const_sub _) (hne C hC z hz)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne_fun (f := fun v : ℂ => 1 - v) (by fun_prop) continuous_const).mem_nhds (hne C hC z hz)] with v hv
      show value (ofModel (pt v)) = _
      rw [ofModel_pt hv]; rfl
  obtain ⟨h1, h2, h3⟩ := ordered_homeo model.symm hZ hE
  have hmm : (X.map toModel).map ofModel = X := by
    refine (N17_2Chart.map_map (h := toModel) isCompact_univ isCompact_univ (subset_univ _) toModel_cont.continuousOn (mapsTo_univ _ _)
      ofModel_cont.continuousOn).trans ?_
    rw [show ofModel ∘ toModel = id from funext of_to]
    show Curve.ofFun (id ∘ X.run) = X
    exact N62_7Fin.ofFun_run X
  have hcl' : (Z.projected ofModel).closed = coverFill X.trace := by
    refine h2.trans ?_
    rw [hcl]
    obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (c := X) toModel_cont.continuousOn toModel_inj.injOn
    rw [hτ.trace]; exact fill_image
  have hsub' : (Z.projected ofModel).closed ⊆ closure half := hcl' ▸ half_fill hX
  refine ⟨?_, hcl', hsub', fun C hC => ?_⟩
  · have := h1; rwa [show (X.map toModel).map model.symm = X from hmm] at this
  · refine open_half (by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1) ((subset_closure.trans (disk_closed hC)).trans hsub') fun h => ?_
    rw [show (Z.projected ofModel).disks = _ from h3] at hC
    obtain ⟨B, hB, rfl⟩ := hC
    obtain ⟨x, hx, e⟩ := h
    have : x = pt 1 := ofModel_inj ((show ofModel x = pole from e).trans (by rw [← toModel_pole, of_to]))
    exact one_disc (this ▸ hdisk B hB hx)

/-- Lifted bands at a dense set of times. -/
def Up (r : Radial) : Prop := ∀ s t : ℝ≥0, s < t → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt r v X ∧ W.encloses X

variable {r : Radial} {κ : ℝ≥0 → ℝ}

theorem kap_cont (k : Kap r κ) : Continuous fun x : ℝ => κ x.toNNReal := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : ContinuousAt Real.toNNReal x := continuous_real_toNNReal.continuousAt
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with h0 | h0
    · exact Eventually.of_forall fun y => h0.trans_le (by rw [← k.zero]; exact k.mono.monotone bot_le)
    · obtain ⟨c, hc1, hc2⟩ := exists_between hb
      obtain ⟨t, rfl⟩ := k.surj c ⟨h0.trans hc1.le, hc2.trans (k.lt _)⟩
      filter_upwards [hc.eventually_const_lt (k.mono.lt_iff_lt.1 hc2)] with y hy using hc1.trans (k.mono hy)
  · obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hb (k.lt x.toNNReal))
    obtain ⟨t, rfl⟩ := k.surj c ⟨le_trans (by rw [← k.zero]; exact k.mono.monotone bot_le) hc1.le, hc2.trans_le (min_le_right _ _)⟩
    filter_upwards [hc.eventually_lt_const (k.mono.lt_iff_lt.1 hc1)] with y hy using (k.mono hy).trans (hc2.trans_le (min_le_left _ _))

theorem arg_one : 2 * (1 : ℂ).arg = 0 := by rw [Complex.arg_one, mul_zero]

/-- The lift of the path so far is a beginning of the whole lift. -/
theorem part_of_lift (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (k : Kap r κ) {t : ℝ≥0} {X : Curve} (hX : LiftAt r t X) :
    X = (liftC r).part 0 (κ t) := by
  let E : ℝ → ℂ := fun s => Complex.I * lc r ((t : ℝ) * s).toNNReal
  have hE : ContinuousOn E (Icc 0 1) :=
    (continuous_const.mul ((lc_cont hA).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  have hE0 : E 0 = 0 := by show Complex.I * lc r ((t : ℝ) * 0).toNNReal = 0; rw [mul_zero, Real.toNNReal_zero, lc_zero hA, mul_zero]
  have hu : r.W 0 = 2 * (1 : ℂ).arg := by rw [h0, arg_one]
  have harc : r.arc t = Curve.ofFun fun s => pt (cis (2 * (1 : ℂ).arg) * Complex.exp (E s)) := by
    rw [N47_2Fin.arc_def]
    refine N1_2.ofFun_congr fun s hs => ?_
    show pt (r.tip _) = pt _
    rw [lc_exp hA 1 hu]
  have ht0 : r.tip 0 = 1 := by
    rw [← lc_exp hA 1 hu, lc_zero hA, mul_zero, Complex.exp_zero, mul_one, arg_one]; simp [cis]
  have h1 := hX.lifts (N72_3Fin.arc_one hw.tip_cont ht0 t)
  rw [harc] at h1
  rw [lift_eq hE hE0 h1]
  have h2 := N47_2Fin.part_of (d := liftC r) (G := fun s => wp (lc r ((t : ℝ) * s).toNNReal)) (σ := fun s => κ ((t : ℝ) * s).toNNReal) (a := 0) (b := 1) zero_le_one
    ((kap_cont k).comp (continuous_const.mul continuous_id)).continuousOn
    (fun x _ y _ hxy => k.mono.monotone (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hxy t.coe_nonneg))) fun s _ => k.run _
  simp only [mul_zero, Real.toNNReal_zero, mul_one, Real.toNNReal_coe, zero_add, sub_zero, one_mul] at h2
  rw [k.zero] at h2
  rw [h2]
  exact N1_2.ofFun_congr fun s _ => (wp_up _).symm

/-- **The banks of the whole lifted path.** -/
theorem exists_is (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hU : Up r) : ∃ Z, Is Z (liftC r) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  obtain ⟨σ, hσ⟩ := exists_seen (c := liftC r) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  have hst0 : (liftC r).start = pole := by
    show (liftC r).run 0 = pole
    rw [← k.zero, k.run, lc_zero hA, N57_2Fin.wp_zero]
  have hsub : (liftC r).trace ⊆ closure half := N72_0Fin.Car.lift_half hw hA
  have hst : ((liftC r).map toModel).start = pt 1 := by rw [hσ.start, hst0, toModel_pole]
  have i0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : Fresh 5 ((liftC r).map toModel) := by
    refine ⟨by rw [hst]; exact one_disc, by rw [hst]; exact one_cdisc, ?_, ?_, fun a b ha hab hb => ?_⟩
    · rw [hσ.trace, hst]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hp : x = pole
      · left; rw [hp, toModel_pole]
      · right; exact toModel_half (hsub hx) hp
    · have h1 := hσ.times (z := (liftC r).finish) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have h2 : (liftC r).times (liftC r).finish = {1} := by
        refine Subset.antisymm ?_ (by rintro _ rfl; exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)
        rintro x ⟨hx, e⟩
        by_contra hn
        obtain ⟨t, rfl⟩ := k.surj x ⟨hx.1, lt_of_le_of_ne hx.2 hn⟩
        rw [k.run, show (liftC r).finish = pt 0 from lift_end hA hw] at e
        exact wp_ne _ e
      rw [h2, image_singleton, hσ.one] at h1
      rw [hσ.finish]; exact h1
    · have hiv := intermediate_value_Icc zero_le_one hσ.cont.continuousOn
      simp only [hσ.zero, hσ.one] at hiv
      have hm : ∀ {v v' : ℝ}, v ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 → v ≤ v' → σ v ≤ σ v' := fun hv hv' hvv => hσ.mono.monotoneOn hv hv' hvv
      obtain ⟨t₁, h1, e1⟩ := hiv (show a + (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      obtain ⟨t₂, h2, e2⟩ := hiv (show a + 2 * (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      have h12 : t₁ < t₂ := by
        by_contra hn
        have := hm h2 h1 (not_lt.1 hn)
        rw [e1, e2] at this; linarith
      have h21 : t₂ < 1 := lt_of_le_of_ne h2.2 fun e => by rw [e, hσ.one] at e2; linarith
      obtain ⟨u₁, rfl⟩ := k.surj t₁ ⟨h1.1, h12.trans h21⟩
      obtain ⟨u₂, rfl⟩ := k.surj t₂ ⟨h2.1, h21⟩
      obtain ⟨v, hv, X, W, hX, hW⟩ := hU u₁ u₂ (k.mono.lt_iff_lt.1 h12)
      have hvI : κ v ∈ Icc (0 : ℝ) 1 := ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, (k.lt v).le⟩
      have h3 := hm h1 hvI (k.mono hv.1).le
      have h4 := hm hvI h2 (k.mono hv.2).le
      rw [e1] at h3
      rw [e2] at h4
      refine ⟨σ (κ v), ⟨by linarith, by linarith⟩, W.projected toModel, ?_⟩
      have h5 := hσ.part i0' hvI hvI.1
      rw [hσ.zero] at h5
      rw [h5, ← part_of_lift hw hA h0 k hX]
      exact (modelStep 5 X narrow5 hX.sub hX.zero).1 W hW
  obtain ⟨Z, hZ⟩ := limitStep 5 _ narrow5 hF
  obtain ⟨h1, -, h3, h4⟩ := of_model hsub hZ
  exact ⟨_, h1, h3, h4⟩

end IGBlueprint.Lib.N72_0Fin.Ban
