import IGBlueprint.Lib.N32_3FinKeRec

/-!
# Node 32.3, step `KernelStep`: the kernel in the normalization of the first ray

`Fam.ground_aem`, `Fam.kap_aem`: the integers are measurable. `field_eq`: the grounded field is the field of the run moved by
`kap` periods. `Fam.ker`: the marked kernel of node 30.5 (`N30_5Fin.markedOn`) for the grounded field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N30_2Meas (idxv measurable_idxv index_eq_idxv)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open LQGMetric (ZBAdmissible)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {N : ℕ} {u : Fin N → ℂ} {θ : Fin N → ℝ}
  {S : Fin N → PlaneField → Ray}

theorem seq_U (e : PlaneRay) (j : ℤ) (n : ℕ) (t : ℝ) :
    ((e.addIndex j).sequence n).U t = (e.addIndex j).U (min (e.exitTime (exhauster ⊤ n)) t) := rfl

/-- **The ground index is measurable.** -/
theorem Fam.ground_aem (H : Fam k F u θ S) (i : Fin N) : AEMeasurable (fun h => (S i h).groundIndex) (plaw (sd k)) := by
  have hm : ∀ n : ℕ, AEMeasurable (fun h => -idxv ((S i h n).U 0)) (plaw (sd k)) := fun n =>
    ((measurable_of_countable (fun j : ℤ => -j)).comp (measurable_idxv.comp ((N30_2Rec.measurable_rayU 0).comp
      ((measurable_pi_apply n).comp (H.meas i))))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop hm ?_
  filter_upwards [H.nice] with h h1
  obtain ⟨h2, h3⟩ := h1 i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2.exit_tendsto.eventually_ge_atTop 0] with n hn
  have h4 : (S i h n).U 0 = ((ray F (θ i) (u i) h).addIndex (-(S i h).groundIndex)).U 0 := by
    conv_lhs => rw [h3]
    rw [seq_U, min_eq_right hn]
  rw [h4, ← index_eq_idxv, N26_1Fin.index_addIndex, N29_7Fin.index_zero h2.full.can.1, zero_add, neg_neg]

variable [NeZero N]

/-- The difference of the two integers is measurable. -/
theorem Fam.kap_aem (H : Fam k F u θ S) : AEMeasurable (fun h => kap (ray F (θ 0) (u 0) h)) (plaw (sd k)) := by
  have hm : ∀ n : ℕ, AEMeasurable (fun h => idxv ((S 0 h 0).U n) + (S 0 h).groundIndex) (plaw (sd k)) := fun n =>
    (measurable_idxv.comp ((N30_2Rec.measurable_rayU n).comp ((measurable_pi_apply 0).comp (H.meas 0)))).aemeasurable.add
      (H.ground_aem 0)
  refine aemeasurable_of_tendsto_metrizable_ae atTop hm ?_
  filter_upwards [H.nice] with h h1
  obtain ⟨h2, h3⟩ := h1 0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((ray F (θ 0) (u 0) h).exitTime (exhauster ⊤ 0))]
    with n hn
  have h4 : (S 0 h 0).U n = ((ray F (θ 0) (u 0) h).addIndex (-(S 0 h).groundIndex)).U
      ((ray F (θ 0) (u 0) h).exitTime (exhauster ⊤ 0)) := by
    conv_lhs => rw [h3]
    rw [seq_U, min_eq_left hn]
  rw [h4, ← index_eq_idxv, N26_1Fin.index_addIndex]
  unfold kap
  ring

theorem Fam.kap_read (H : Fam k F u θ S) :
    Recovers (plaw (sd k)) (run k u θ S).R fun h => kap (ray F (θ 0) (u 0) h) :=
  H.read measurable_id measurable_id H.kap_aem (ae_of_all _ fun _ => rfl) fun x y _ _ h => by rw [(h 0).1]

/-- **The grounded field** is the field of the run moved by an integer which is read from the record. -/
theorem field_eq {h : PlaneField} (hD : Dat k F u θ S h) :
    gfld k (S 0) h = shift ((run k u θ S).field h) (kap (ray F (θ 0) (u 0) h) * (sd k).r) := by
  show shift h _ = shift (shift h (-((run k u θ S).origin h : ℝ) * (sd k).r)) _
  rw [N25_2Pin.shift_shift, hD.ori]
  congr 1
  push_cast
  ring

theorem field_app {h : PlaneField} (hD : Dat k F u θ S h) (φ : PlaneTest) : gfld k (S 0) h φ =
    (run k u θ S).field h φ + kap (ray F (θ 0) (u 0) h) * (sd k).r * mass φ :=
  (congrArg (fun g : PlaneField => g φ) (field_eq hD)).trans (N25_2Pin.shift_apply _ _ _)

theorem Fam.gfld_aem (H : Fam k F u θ S) : AEMeasurable (gfld k (S 0)) (plaw (sd k)) := by
  have h1 : AEMeasurable (fun h => ((S 0 h).groundIndex : ℝ) * (sd k).r) (plaw (sd k)) :=
    (measurable_of_countable (fun j : ℤ => (j : ℝ) * (sd k).r)).comp_aemeasurable (H.ground_aem 0)
  exact N25_1Fin.measurable_shift.comp_aemeasurable (aemeasurable_id.prodMk h1)

/-- The open set off the rays. -/
def offs (F : WPField (sd k).r → PlaneRay) (u : Fin N → ℂ) (θ : Fin N → ℝ) (h : PlaneField) : Window :=
  win (⋃ i, tr (pos (ray F (θ i) (u i) h) (u i)) (u i))ᶜ

/-- **The marked kernel for the grounded field.** -/
theorem Fam.ker (H : Fam k F u θ S) : ∃ M : PlaneField → PlaneField,
    Ker (plaw (sd k)) (run k u θ S).R (gfld k (S 0)) M (offs F u θ) ∧
      ∀ᵐ h ∂plaw (sd k), HarmonicDist (M h) (points (offs F u θ h)) := by
  set P := plaw (sd k) with hPd
  set r := run k u θ S with hr
  have hP : IsProbabilityMeasure P := isProb_plaw (good H.flow)
  have hs : (srv k u θ).samples P r.h r.γ := H.samples
  have ha := H.adapted
  have hpos : r.positive = univ := eq_univ_of_forall fun h => ⟨0, by show RayCut.full ≠ .seed; simp⟩
  obtain ⟨M, h1, h2, h3⟩ := N30_5Fin.markedOn (srv k u θ) N P r hs ha
  rw [hpos, Measure.restrict_univ] at h1 h2 h3
  have hesc : ∀ h, h ∈ N30_5Fin.esc r := fun h => Or.inl rfl
  have hO : ∀ᵐ h ∂P, r.complement h = offs F u θ h := H.outside
  set c : PlaneField → ℝ := fun h => kap (ray F (θ 0) (u 0) h) * (sd k).r with hc
  have hcr : Recovers P r.R c := by
    obtain ⟨a, f, hf, hfe⟩ := H.kap_read
    exact ⟨a, fun L => (f L : ℝ) * (sd k).r, (measurable_of_countable fun j : ℤ => (j : ℝ) * (sd k).r).comp hf,
      hfe.mono fun x hx => by show (f _ : ℝ) * _ = _; rw [hx]⟩
  have hM : Recovers P r.R fun h => shift (M h) (c h) :=
    Recovers.trans (Recovers.pair h1 hcr) ⟨(Recovers.pair h1 hcr).2.elim fun f hf =>
      (hf.1.comp_aemeasurable h1.1).congr hf.2, fun q => shift q.1 q.2, N25_1Fin.measurable_shift, ae_of_all _ fun _ => rfl⟩
  refine ⟨fun h => shift (M h) (c h), ⟨hM, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨h1.1, N30_2Cpl.readWin (srv k u θ).b.U (srv k u θ).z, N30_2Cpl.measurable_readWin _ _, ?_⟩
    filter_upwards [(N30_2FinG.ae_rays hs).2, N25_1Fin.ae_valid ha, hO] with x a1 a2 a3
    rw [← a3]
    exact (N25_1Fin.outside_eq_readWin' .all a2 a1).symm
  · filter_upwards [N30_5FinMkCov.ae_adm hs, hO] with x a1 a2
    rw [← a2]
    exact a1 N (r.s x) (hpos ▸ mem_univ x : x ∈ r.positive)
  · obtain ⟨g1, g2⟩ := N30_5Fin.known_of_recovers hM
    refine ⟨g1, g2, fun φ => ?_⟩
    obtain ⟨hR, f, hf, hfe⟩ := hcr
    -- a version of the integer which is measurable for the record
    set κ : PlaneField → ℝ := fun h => f (hR.mk r.R h) with hκ
    have hκm : Measurable[readSigma P r.R] κ := hf.comp (N30_2Ker.measurable_mk_readSigma hR)
    have hκe : ∀ᵐ x ∂P, κ x = c x := by
      filter_upwards [hfe, hR.ae_eq_mk] with x a1 a2
      show f _ = _
      rw [← a2, a1]
    have hu : Measurable[readSigma P r.R] fun x => cis (κ x * mass φ) :=
      N30_5FinMk.measurable_cis.comp (hκm.mul_const _)
    have hFm : AEMeasurable (fun x => r.field x φ) P := by
      have h5 : AEMeasurable (fun x => gfld k (S 0) x φ - c x * mass φ) P :=
        ((N30_2Ker.measurable_eval_fld φ).comp_aemeasurable H.gfld_aem).sub ((hf.comp_aemeasurable hR).congr hfe |>.mul_const _)
      refine h5.congr ?_
      filter_upwards [H.dat] with x hx
      show gfld k (S 0) x φ - c x * mass φ = _
      rw [field_app hx]
      exact add_sub_cancel_right _ _
    have hb : ∀ x : ℝ, ‖cis x‖ ≤ 1 := fun x => by rw [cis, Complex.norm_exp_ofReal_mul_I]
    have hi : Integrable (fun x => cis (r.field x φ)) P :=
      Integrable.of_bound (N30_5FinMk.measurable_cis.comp_aemeasurable hFm).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
    have hi' : Integrable (fun x => cis (κ x * mass φ) * cis (r.field x φ)) P :=
      hi.bdd_mul (hu.mono (N30_2Ker.readSigma_le _) le_rfl).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
    have e1 : (fun x => cis (gfld k (S 0) x φ)) =ᵐ[P] fun x => cis (κ x * mass φ) * cis (r.field x φ) := by
      filter_upwards [H.dat, hκe] with x hx h5
      show cis (gfld k (S 0) x φ) = _
      rw [field_app hx, ← N30_2Ker.cis_add, h5, add_comm]
    have e2 : P[fun x => cis (κ x * mass φ) * cis (r.field x φ) | readSigma P r.R] =ᵐ[P]
        fun x => cis (κ x * mass φ) * P[fun y => cis (r.field y φ) | readSigma P r.R] x :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu.aestronglyMeasurable hi' hi
    refine (condExp_congr_ae e1).trans (e2.trans ?_)
    filter_upwards [h3 φ, hκe, hO] with x a1 a2 a3
    show cis _ * _ = _
    have a4 : (shift (M x) (c x) : PlaneField) φ = (M x : PlaneField) φ + c x * mass φ := N25_2Pin.shift_apply _ _ _
    have a5 : ∀ m v t : ℝ, cis t * charGaussian m v = charGaussian (m + t) v := fun m v t => by
      rw [N30_5FinMk.cg_eq, N30_5FinMk.cg_eq, N30_2Ker.cis_add]; ring
    rw [a1 (hesc x), a2, a3]
    exact (a5 _ _ _).trans (congrArg (fun t => charGaussian t (greenCov (points (offs F u θ x)) φ φ)) a4.symm)
  · filter_upwards [h2, hO] with x a1 a2
    rw [← a2]
    exact N30_2Ker.harmonicDist_shift (a1 (hesc x)) _

end IGBlueprint.Lib.N32_3Fin
