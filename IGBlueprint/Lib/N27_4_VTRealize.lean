import IGBlueprint.Lib.N27_4_VTCode
import IGBlueprint.Lib.N27_4_VTCal

/-! A visible field which passes the measurable tests has a valid cap (Node 27.4, cards 139, 141). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- Card 139: real parameters of a path which follows one ray of the cap. -/
theorem vt_param {E : ℂ → ℂ} {e : Side} {l : Filter ℝ} [l.NeBot] {γ : ℝ → ℂ}
    (hc : ContinuousOn E (closure (halfDisk 2))) (hi : InjOn E (closure (halfDisk 2)))
    (hg : Tendsto γ l (𝓝 (E 0))) (hne : ∀ᶠ t in l, γ t ≠ E 0)
    (hm : ∀ᶠ t in l, γ t ∈ E '' vtRay e) :
    ∃ x : ℝ → ℝ, Tendsto x l (𝓝 0) ∧
      ∀ᶠ t in l, x t ∈ Icc (-1 : ℝ) 1 ∧ 0 < e.sign * x t ∧ E (x t) = γ t := by
  have hex : ∀ᶠ t in l, ∃ x ∈ Icc (-1 : ℝ) 1, 0 < e.sign * x ∧ E (x : ℂ) = γ t := by
    filter_upwards [hm, hne] with t ht hnt
    obtain ⟨_, ⟨x, ⟨hx1, hx2⟩, rfl⟩, he⟩ := ht
    refine ⟨x, hx1, lt_of_le_of_ne hx2 fun h0 => hnt ?_, he⟩
    have h1 : x = 0 := by
      cases e <;> simpa [Side.sign] using h0.symm
    rw [← he, h1, Complex.ofReal_zero]
  let x : ℝ → ℝ := fun t =>
    if ht : ∃ x ∈ Icc (-1 : ℝ) 1, 0 < e.sign * x ∧ E (x : ℂ) = γ t then ht.choose else 0
  have hx : ∀ᶠ t in l, x t ∈ Icc (-1 : ℝ) 1 ∧ 0 < e.sign * x t ∧ E (x t) = γ t := by
    filter_upwards [hex] with t ht
    have h1 : x t = ht.choose := dif_pos ht
    rw [h1]
    exact ht.choose_spec
  refine ⟨x, ?_, hx⟩
  have hmem : ∀ᶠ t in l, ((x t : ℝ) : ℂ) ∈ closure (halfDisk 2) := hx.mono fun t ht =>
    vt_real_mem two_pos ((abs_le.2 ht.1).trans (by norm_num))
  obtain ⟨p, hp, hpz, ht⟩ := N27_4CapBoundary.tendsto_of_comp (isCompact_vtCap two_pos) hc hi hmem
    (hg.congr' (hx.mono fun t ht => ht.2.2.symm))
  rw [hi hp (vt_zero_mem two_pos) hpz] at ht
  have h1 := (Complex.continuous_re.tendsto 0).comp ht
  rw [Complex.zero_re] at h1
  exact h1.congr fun t => Complex.ofReal_re _

/-- Card 141. -/
theorem vt_realize {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col} {k : ℝ} {e : Side}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    (ha : ContinuousOn (fun u => value ((Ψ w).1.run u)) (Icc 0 1))
    (hb : ContinuousOn (fun u => value ((Ψ w).2.run u)) (Icc 0 1))
    (hsa : (Ψ w).1.Simple) (hsb : (Ψ w).2.Simple)
    (hfa : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).1.run t ≠ pole)
    (hfb : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole)
    (h0 : (value ((Ψ w).2.run 0)).im = 0)
    (hA : MapsTo (fun t => value ((Ψ w).1.run t)) (Ioc 0 1) H)
    (hB : MapsTo (fun t => value ((Ψ w).2.run t)) (Ioc 0 1) H)
    {d : VTData} (hd : d ∈ vtOK e) (he : vtAgrees Ψ j w d) :
    (localRec_Robs Ψ j w).valid e (boundaryPassage k g.α (Ψ w).1)
      (boundaryPassage k g.β (Ψ w).2) := by
  have hw' := hw
  obtain ⟨hqt, ht1, hs0, hs1, hsu, hu1, htl, hl1, -⟩ := hw'
  have ht0 : 0 < localRec_tRec Ψ j w := j.hq_inc.1.trans hqt
  obtain ⟨hF, hAe, hBe, hs, hu, ht, hl⟩ := he
  obtain ⟨⟨hci, hcm, hca, hcb⟩, ⟨hdis, hfront, hback⟩, ⟨hna, hnb⟩, hst1, hst2, hst3⟩ := hd
  rw [hs] at hca hna hfront
  rw [hu] at hdis hfront
  rw [ht] at hcb hnb hdis hback hst1 hst2
  rw [hl] at hst1 hst2 hst3
  have hsI : localRec_sRec Ψ j w ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have htI : localRec_tRec Ψ j w ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hlI : localRec_tFin Ψ j w ∈ Icc (0 : ℝ) 1 := ⟨(ht0.trans htl).le, hl1.le⟩
  have h02 : (0 : ℂ) ∈ closure (halfDisk 2) := vt_zero_mem two_pos
  have hdisk2 : closure H ∩ closedBall (0 : ℂ) 1 ⊆ closure (halfDisk 2) :=
    vt_ball_subset (by norm_num)
  -- the cap in terms of the visible field
  have hEc : ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 2)) :=
    ((vtF_continuousOn d).mono (vtCap_subset two_pos (by norm_num))).congr fun z hz => (hF hz).symm
  have hEi : InjOn (localRec_Fext Ψ j w) (closure (halfDisk 2)) := fun z hz z' hz' h =>
    hci hz hz' ((hF hz).trans (h.trans (hF hz').symm))
  have hE0a : localRec_Fext Ψ j w 0 = value ((Ψ w).1.run (localRec_sRec Ψ j w)) :=
    (hF h02).symm.trans (hca.trans (hAe hsI))
  have hE0b : localRec_Fext Ψ j w 0 = value ((Ψ w).2.run (localRec_tRec Ψ j w)) :=
    (hF h02).symm.trans (hcb.trans (hBe htI))
  -- the paths are injective
  have hia := injOn_boundaryPassage_pos (k := k) (θ := g.α) hsa hfa
  have hib := injOn_boundaryPassage_pos (k := k) (θ := g.β) hsb hfb
  have hia' : ∀ u ∈ Ico (0 : ℝ) 1, value ((Ψ w).1.run u) = localRec_Fext Ψ j w 0 →
      u = localRec_sRec Ψ j w := fun u hu h => hia hu ⟨hs0.le, hs1⟩ (h.trans hE0a)
  have hib' : ∀ u ∈ Ico (0 : ℝ) 1, value ((Ψ w).2.run u) = localRec_Fext Ψ j w 0 →
      u = localRec_tRec Ψ j w := fun u hu h => hib hu ⟨ht0.le, ht1⟩ (h.trans hE0b)
  -- the parameters on the two rays
  have hpx := vt_param (e := e.opp) (l := 𝓝[>] (localRec_sRec Ψ j w))
    (γ := fun u => value ((Ψ w).1.run u)) hEc hEi
    (by
      rw [hE0a]
      exact ((ha.continuousAt (Icc_mem_nhds hs0 hs1)).tendsto).mono_left nhdsWithin_le_nhds)
    (by
      filter_upwards [Ioo_mem_nhdsGT hs1] with u hu h
      exact hu.1.ne' (hia' u ⟨(hs0.trans hu.1).le, hu.2⟩ h))
    (by
      filter_upwards [hna, Ioo_mem_nhdsGT hs1] with u hu hu1'
      obtain ⟨z, hz, hz'⟩ := hu
      exact ⟨z, hz, (hF (vtRay_subset _ (by norm_num) hz)).symm.trans
        (hz'.trans (hAe ⟨(hs0.trans hu1'.1).le, hu1'.2.le⟩))⟩)
  have hpy := vt_param (e := e) (l := 𝓝[<] (localRec_tRec Ψ j w))
    (γ := fun u => value ((Ψ w).2.run u)) hEc hEi
    (by
      rw [hE0b]
      exact ((hb.continuousAt (Icc_mem_nhds ht0 ht1)).tendsto).mono_left nhdsWithin_le_nhds)
    (by
      filter_upwards [Ioo_mem_nhdsLT ht0] with u hu h
      exact hu.2.ne (hib' u ⟨hu.1.le, hu.2.trans ht1⟩ h))
    (by
      filter_upwards [hnb, Ioo_mem_nhdsLT ht0] with u hu hu1'
      obtain ⟨z, hz, hz'⟩ := hu
      exact ⟨z, hz, (hF (vtRay_subset _ (by norm_num) hz)).symm.trans
        (hz'.trans (hBe ⟨hu1'.1.le, (hu1'.2.trans ht1).le⟩))⟩)
  have hcl := closure_halfDisk_eq two_pos
  obtain ⟨hlift, hreal⟩ := vt_cal (k := k) hw (hcl ▸ hEc) (hcl ▸ hEi) hE0a hE0b hpx hpy
    ⟨ht0, ht1⟩ (fun t ht' => hB (Ioo_subset_Ioc_self ht')) hsb h0 hfb
  have hga : ∀ s : ℝ, 0 < s → s < 1 → (boundaryPassage k g.α (Ψ w).1).gateArc s := fun s h1 h2 =>
    ⟨h1, h2, hia.mono (fun u (hu : u ∈ Icc (0 : ℝ) s) =>
      (⟨hu.1, hu.2.trans_lt h2⟩ : u ∈ Ico (0 : ℝ) 1)),
      fun u hu => hA ⟨hu.1, hu.2.trans h2.le⟩⟩
  have hgb : (boundaryPassage k g.β (Ψ w).2).gateArc (localRec_tFin Ψ j w) :=
    ⟨ht0.trans htl, hl1, hib.mono (fun u (hu : u ∈ Icc (0 : ℝ) (localRec_tFin Ψ j w)) =>
      (⟨hu.1, hu.2.trans_lt hl1⟩ : u ∈ Ico (0 : ℝ) 1)),
      fun u hu => hB ⟨hu.1, hu.2.trans hl1.le⟩⟩
  -- a point of an open ray is not the landing
  have hray : ∀ (s : Side) (v : ℝ), v ∈ s.ray ∩ Icc (-2) 2 →
      (v : ℂ) ∈ closure (halfDisk 2) ∧ localRec_Fext Ψ j w v ≠ localRec_Fext Ψ j w 0 := by
    intro s v hv
    have hv2 : (v : ℂ) ∈ closure (halfDisk 2) := vt_real_mem two_pos (abs_le.2 hv.2)
    refine ⟨hv2, fun h => ?_⟩
    have h1 : v = 0 := Complex.ofReal_injective ((hEi hv2 h02 h).trans Complex.ofReal_zero.symm)
    have h2 : 0 < s.sign * v := hv.1
    rw [h1, mul_zero] at h2
    exact lt_irrefl _ h2
  refine ⟨rfl, hlift, hga _ hs0 hs1, hgb, ⟨ht0, htl⟩, hreal, ?_,
    ⟨localRec_uEx Ψ j w, hsu, hga _ (hs0.trans hsu) hu1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    have h1 : vtF d z ∈ H := hcm hz
    rw [hF hz] at h1
    exact h1
  · -- the two shores
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hmem
    refine Set.disjoint_left.1 hdis ⟨z, hz, hF (subset_closure hz)⟩ ?_
    rcases hmem with ⟨u, hu', h⟩ | ⟨u, hu', h⟩
    · exact Or.inl ⟨u, hu', (hAe ⟨hu'.1, hu'.2.trans hu1.le⟩).trans h⟩
    · have hu2 : u ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w) := hu'
      exact Or.inr ⟨u, hu2, (hBe ⟨hu2.1, hu2.2.trans ht1.le⟩).trans h⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨hv2, hv0⟩ := hray _ v hv
    obtain ⟨u, ⟨hu', huI⟩, h⟩ := hfront ⟨(v : ℂ), ⟨v, hv, rfl⟩, rfl⟩
    have h1 : value ((Ψ w).1.run u) = localRec_Fext Ψ j w v :=
      (hAe huI).symm.trans (h.trans (hF hv2))
    refine ⟨u, ⟨lt_of_le_of_ne hu'.1 fun h2 => hv0 ?_, hu'.2⟩, h1⟩
    rw [← h1, ← h2, hE0a]
    rfl
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨hv2, hv0⟩ := hray _ v hv
    obtain ⟨u, ⟨hu', huI⟩, h⟩ := hback ⟨(v : ℂ), ⟨v, hv, rfl⟩, rfl⟩
    have h1 : value ((Ψ w).2.run u) = localRec_Fext Ψ j w v :=
      (hBe huI).symm.trans (h.trans (hF hv2))
    refine ⟨u, ⟨hu'.1, lt_of_le_of_ne hu'.2 fun h2 => hv0 ?_⟩, h1⟩
    rw [← h1, h2, hE0b]
    rfl
  · -- the open unit cap
    intro v hv
    have hv' : v ∈ Ico (localRec_tRec Ψ j w) (localRec_tFin Ψ j w) := hv
    rcases hv'.1.eq_or_lt with h | h
    · refine ⟨0, ⟨?_, mem_ball_self one_pos⟩, ?_⟩
      · have h1 : closure H = QuantumZipper.Hbar := InteractingSLE.closure_H
        rw [h1]
        change (0 : ℝ) ≤ (0 : ℂ).im
        simp
      · rw [← h]
        exact hE0b
    · have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨(ht0.trans h).le, (hv'.2.trans hl1).le⟩
      obtain ⟨z, hz, hz'⟩ := hst1 v ⟨h, hv'.2⟩
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.2
      refine ⟨z, ⟨hz.1, mem_ball_zero_iff.2 (lt_of_le_of_ne hzn fun h1 => ?_)⟩,
        (hF (hdisk2 hz)).symm.trans (hz'.trans (hBe hvI))⟩
      exact hst2 v ⟨h, hv'.2⟩ ⟨z, ⟨hz.1, mem_sphere_zero_iff_norm.2 h1⟩, hz'⟩
  · obtain ⟨z, hz, hz'⟩ := hst3
    exact ⟨z, hz, (hF (hdisk2 (vt_circle_subset hz))).symm.trans (hz'.trans (hBe hlI))⟩

end IGBlueprint.Lib.N27_4
