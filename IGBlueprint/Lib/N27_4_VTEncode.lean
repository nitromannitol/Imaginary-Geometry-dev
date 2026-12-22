import IGBlueprint.Lib.N27_4_VTCode
import IGBlueprint.Lib.N27_4_Transition

/-! A valid cap with the facts of card 46 passes the measurable tests (Node 27.4, card 138). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem vt_encode {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col} {k : ℝ} {e : Side}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    (ha : ContinuousOn (fun u => value ((Ψ w).1.run u)) (Icc 0 1))
    (hb : ContinuousOn (fun u => value ((Ψ w).2.run u)) (Icc 0 1))
    (hc : CapReads k e Ψ j w) (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime) :
    w ∈ vtEvent q r e Ψ j := by
  obtain ⟨hqt, ht1, hs0, hs1, hsu, hu1, htl, hl1, -⟩ := hw
  have ht0 : 0 < localRec_tRec Ψ j w := j.hq_inc.1.trans hqt
  obtain ⟨hval, hcont, hdis, hfront⟩ := hc
  obtain ⟨-, -, -, -, -, ⟨x, y, hreal, -⟩, hmaps, -, hback, hcapb, hfin⟩ := hval
  obtain ⟨-, -, hinj, -, -, hVa, hVb, hx0, hy0, hxe, hye⟩ := hreal
  -- the model data of the sample
  set d : VTData := (⟨_, continuousOn_iff_continuous_domRestrict.1 hcont⟩,
    ⟨_, continuousOn_iff_continuous_domRestrict.1 ha⟩,
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hb⟩, localRec_sRec Ψ j w, localRec_uEx Ψ j w,
    localRec_tRec Ψ j w, localRec_tFin Ψ j w) with hd
  have hF3 : ∀ z ∈ closure (halfDisk 3), vtF d z = localRec_Fext Ψ j w z := fun z hz => dif_pos hz
  have hF : ∀ z ∈ closure (halfDisk 2), vtF d z = localRec_Fext Ψ j w z := fun z hz =>
    hF3 z (vtCap_subset two_pos (by norm_num) hz)
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, vtA d u = value ((Ψ w).1.run u) := fun u hu => by
    unfold vtA
    rw [projIcc_of_mem zero_le_one hu]
    rfl
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, vtB d u = value ((Ψ w).2.run u) := fun u hu => by
    unfold vtB
    rw [projIcc_of_mem zero_le_one hu]
    rfl
  have hsI : localRec_sRec Ψ j w ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have htI : localRec_tRec Ψ j w ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hlI : localRec_tFin Ψ j w ∈ Icc (0 : ℝ) 1 := ⟨(ht0.trans htl).le, hl1.le⟩
  have h2sub : halfDisk 2 ⊆ closure (halfDisk 2) := subset_closure
  have hdisk2 : closure H ∩ closedBall (0 : ℂ) 1 ⊆ closure (halfDisk 2) :=
    vt_ball_subset (by norm_num)
  refine ⟨d, ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · -- the cap is injective
    intro z hz z' hz' he
    rw [hF z hz, hF z' hz'] at he
    exact hinj hz hz' he
  · intro z hz
    rw [hF z hz]
    exact hmaps hz
  · rw [hF 0 (vt_zero_mem two_pos)]
    exact hVa.trans (hA _ hsI).symm
  · rw [hF 0 (vt_zero_mem two_pos)]
    exact hVb.trans (hB _ htI).symm
  · -- the open cap misses both shores
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hmem
    refine Set.disjoint_left.1 hdis ⟨z, hz, (hF z (h2sub hz)).symm⟩ ?_
    rcases hmem with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · have hu' : u ∈ Icc (0 : ℝ) (localRec_uEx Ψ j w) := hu
      exact Or.inl ⟨u, hu', (hA u ⟨hu'.1, hu'.2.trans hu1.le⟩).symm.trans he⟩
    · have hu' : u ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w) := hu
      exact Or.inr ⟨u, hu', (hB u ⟨hu'.1, hu'.2.trans ht1.le⟩).symm.trans he⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv2 : (v : ℂ) ∈ closure (halfDisk 2) := vt_real_mem two_pos (abs_le.2 hv.2)
    obtain ⟨u, hu, he⟩ := hfront ⟨(v : ℂ), ⟨v, hv, rfl⟩, rfl⟩
    have hu' : u ∈ Ioc (localRec_sRec Ψ j w) (localRec_uEx Ψ j w) := hu
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨(hs0.trans hu'.1).le, hu'.2.trans hu1.le⟩
    exact ⟨u, ⟨⟨hu'.1.le, hu'.2⟩, huI⟩, (hA u huI).trans (he.trans (hF _ hv2).symm)⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv2 : (v : ℂ) ∈ closure (halfDisk 2) := vt_real_mem two_pos (abs_le.2 hv.2)
    obtain ⟨u, hu, he⟩ := hback ⟨(v : ℂ), ⟨v, hv, rfl⟩, rfl⟩
    have hu' : u ∈ Ico (0 : ℝ) (localRec_tRec Ψ j w) := hu
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu'.1, hu'.2.le.trans ht1.le⟩
    exact ⟨u, ⟨⟨hu'.1, hu'.2.le⟩, huI⟩, (hB u huI).trans (he.trans (hF _ hv2).symm)⟩
  · -- the receiver just after the landing
    have h1 : ∀ᶠ u in 𝓝[>] (localRec_sRec Ψ j w), x u ∈ Icc (-1 : ℝ) 1 :=
      hx0.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    change ∀ᶠ v in 𝓝[>] (localRec_sRec Ψ j w), vtA d v ∈ vtF d '' vtRay e.opp
    filter_upwards [h1, hxe, Ioo_mem_nhdsGT hs1] with u hu1' hu2 hu3
    have hsg : 0 < e.opp.sign * x u := hu2.1
    refine ⟨(x u : ℂ), ⟨x u, ⟨hu1', hsg.le⟩, rfl⟩, ?_⟩
    rw [hF _ (vt_real_mem two_pos ((abs_le.2 hu1').trans (by norm_num))),
      hA u ⟨(hs0.trans hu3.1).le, hu3.2.le⟩]
    exact hu2.2
  · have h1 : ∀ᶠ u in 𝓝[<] (localRec_tRec Ψ j w), y u ∈ Icc (-1 : ℝ) 1 :=
      hy0.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    change ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), vtB d v ∈ vtF d '' vtRay e
    filter_upwards [h1, hye, Ioo_mem_nhdsLT ht0] with u hu1' hu2 hu3
    have hsg : 0 < e.sign * y u := hu2.1
    refine ⟨(y u : ℂ), ⟨y u, ⟨hu1', hsg.le⟩, rfl⟩, ?_⟩
    rw [hF _ (vt_real_mem two_pos ((abs_le.2 hu1').trans (by norm_num))),
      hB u ⟨hu3.1.le, (hu3.2.trans ht1).le⟩]
    exact hu2.2
  · -- the incoming curve stays in the open unit cap until the finish
    intro v hv
    have hv' : v ∈ Ioo (localRec_tRec Ψ j w) (localRec_tFin Ψ j w) := hv
    obtain ⟨z, hz, he⟩ := hcapb v ⟨hv'.1.le, hv'.2⟩
    have hz1 : z ∈ closure H ∩ closedBall (0 : ℂ) 1 := ⟨hz.1, ball_subset_closedBall hz.2⟩
    refine ⟨z, hz1, ?_⟩
    rw [hF z (hdisk2 hz1), hB v ⟨(ht0.trans hv'.1).le, (hv'.2.trans hl1).le⟩]
    exact he
  · rintro v hv ⟨z', hz', he'⟩
    have hv' : v ∈ Ioo (localRec_tRec Ψ j w) (localRec_tFin Ψ j w) := hv
    obtain ⟨z, hz, he⟩ := hcapb v ⟨hv'.1.le, hv'.2⟩
    have hz1 : z ∈ closure H ∩ closedBall (0 : ℂ) 1 := ⟨hz.1, ball_subset_closedBall hz.2⟩
    have hz2 := hdisk2 (vt_circle_subset hz')
    rw [hF z' hz2, hB v ⟨(ht0.trans hv'.1).le, (hv'.2.trans hl1).le⟩] at he'
    have h1 : z = z' := hinj (hdisk2 hz1) hz2 (he.trans he'.symm)
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.2
    have h3 : ‖z'‖ = 1 := mem_sphere_zero_iff_norm.1 hz'.2
    rw [h1, h3] at h2
    exact lt_irrefl _ h2
  · obtain ⟨z, hz, he⟩ := hfin
    refine ⟨z, hz, ?_⟩
    rw [hF z (hdisk2 (vt_circle_subset hz))]
    exact he.trans (hB _ hlI).symm
  · -- the code
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) rfl))
    · exact (hF3 _ (subset_closure (q i).2)).trans (if_pos (q i).2.1)
    · exact hA _ (r i).2
    · exact hB _ (r i).2

end IGBlueprint.Lib.N27_4
