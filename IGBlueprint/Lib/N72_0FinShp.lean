import IGBlueprint.Lib.N72_0FinOcc
import IGBlueprint.Lib.N72_0FinCtc
import IGBlueprint.Lib.N72_3FinRfl

/-!
# Node 72.0: the shape of the banks

`occ_low`: a deep band on which the cover is injective occupies the cover in the sense of the corrected text; the contacts near the target are only asked for `K < 8`.
`shape_of`: the banks of the whole lifted path have the shape of the profile. `near_of`: the contacts near the target, from the germs and the lines which meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Ban

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole Pre pre_of_ordered disk_closed front_rim rim_trace first_run walk_closed)
open IGBlueprint.Lib.N50_2Fin (Deep deep_cont rim_occ half_of_wc)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp wp_ne wp_wc wc_wp Is cov_open cov_disc cov_zero cov_ne cov_cont comp_of near_int near_con disk_open disk_conn disk_rim
  half_ne fmem lift_end)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N22_1Fin (RayPath)
open Bornology
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (occupied shape)

variable {Z : BankPair} {X : Curve} {r : Radial}

/-- **A band occupies the cover.** -/
theorem occ_low (p : ConeProfile) (hZ : Is Z X) (hf : X.finish = pt 0) (hinj : InjOn (coverDisk Complex.I) Z.occupied) (hd : Deep Z.closed)
    (hl : p.K < 8 → ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty) : occupied p Z X := by
  set v := Complex.I
  have hP := pre_of_ordered hZ.ord
  have hs := fun s => (hP.walk s).1
  have hst : ∀ s, (Z s).start = pt 0 := fun s => (hP.walk s).2.1.trans hf
  have hcont : ContinuousOn (coverDisk v) Z.closed := deep_cont hd
  refine ⟨⟨hZ.ord, hZ.fill, hZ.sub, hZ.disk⟩, hcont, hinj, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, hl⟩
  · have hU := disk_open hC
    have hUh := hZ.disk C hC
    refine comp_of ((disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))) (cov_open v hU hUh) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨cov_disc v (hUh hx), ?_⟩
      rintro ⟨q, hq, e⟩
      by_cases hq0 : q = pt 0
      · rw [hq0, cov_zero] at e; exact cov_ne v (half_ne (hUh hx)) e.symm
      have hne : q ≠ x := fun h => disjoint_left.1 (disk_rim hZ.ord hC) hx (h ▸ hq)
      obtain ⟨O₁, O₂, h1, h2, h3, h4, h5⟩ := t2_separation hne
      have h6 : IsOpen (coverDisk v '' (O₂ ∩ C.U)) := cov_open v (h2.inter hU) (inter_subset_right.trans hUh)
      have h7 : coverDisk v ⁻¹' (coverDisk v '' (O₂ ∩ C.U)) ∈ 𝓝 q :=
        cov_cont v hq0 (h6.mem_nhds (by rw [e]; exact ⟨x, ⟨h4, hx⟩, rfl⟩))
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff_nhds.1 (rim_occ hP hq) _ (inter_mem (h1.mem_nhds h3) h7)
      obtain ⟨y', ⟨h8, h9⟩, e'⟩ := hy2
      have h10 := hinj (mem_iUnion₂.2 ⟨C, hC, h9⟩) hy3 e'
      exact disjoint_left.1 h5 hy1 (h10 ▸ h8)
    · have hcl := disk_closed hC
      have h1 : closure (coverDisk v '' C.U) ⊆ coverDisk v '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed
      refine h1.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · obtain ⟨u, hu⟩ := encard_eq_one.1 (hP.once z hz)
    have h1 : X.firstTime {z} ∈ X.times z := ⟨fmem _ _, first_run (rim_trace hP (Or.inl hz.1))⟩
    rw [hu] at h1 ⊢; rw [mem_singleton_iff.1 h1]
  · obtain ⟨O, hO, h0, h1⟩ := hd 0
    rw [near_int (hs s), hst]
    exact ⟨O, hO, h0, fun w hw hwO hw0 => half_of_wc hw0 (h1 w (walk_closed s hw) hwO hw0)⟩

/-- **The banks of the whole path have the shape of the profile.** -/
theorem shape_of (p : ConeProfile) (g : DiskField) (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hD : Dns r) (hZ : Is Z (liftC r))
    (hl : p.K < 8 → ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty) : shape p (r, g) Z ∧ p.lift (r, g) = liftC r := by
  obtain ⟨h1, h2, h3⟩ := N72_3Fin.lift_spec hw hA h0 p g
  have e : p.lift (r, g) = liftC r := by
    refine (h3 _ (N72_3Fin.lifts_iff.2 (N57_2Fin.lift_ok hw hA 1 (by rw [h0, arg_one])).1)).symm
  refine ⟨⟨h1, h2, ?_⟩, e⟩
  rw [e]
  refine occ_low p hZ (lift_end hA hw) (fun x hx y hy h => ?_) (deep_closed hw hA h0 hZ) hl
  have hsub : ∀ x ∈ Z.occupied, x ∈ Z.closed \ {pt 0} := fun x hx => by
    obtain ⟨C, hC, h⟩ := mem_iUnion₂.1 hx
    exact ⟨Or.inl hx, half_ne (hZ.disk C hC h)⟩
  exact inj_closed hw hA h0 hD hZ (hsub x hx) (hsub y hy) (congrArg (dilation (-1)) h)

/-- Far to the left the points are near the target. -/
theorem far_left {N : Set Sph} (hN : N ∈ 𝓝 (pt 0)) (c : ℝ) : ∃ R : ℝ, ∀ v : ℂ, v.re < R → wp (-Complex.I * v - c) ∈ N := by
  have h1 : exchange ⁻¹' N ∈ 𝓝 pole := N17_2Rev.continuous_exchange.continuousAt (by rw [N33_1Fin.exchange_pole]; exact hN)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℂ, M < ‖z‖ → pt z ∈ exchange ⁻¹' N := by
    have h2 : pt ⁻¹' (exchange ⁻¹' N) ∈ cocompact ℂ := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty h1
    obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 (by rwa [cobounded_eq_cocompact])
    exact ⟨M, fun z hz => hM (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hz)⟩
  refine ⟨-|M|, fun v hv => hM _ ?_⟩
  have h2 := Complex.abs_im_le_norm (-Complex.I * v - c)
  have h3 : (-Complex.I * v - c).im = -v.re := by simp
  rw [h3] at h2
  linarith [le_abs_self M, le_abs_self (-v.re)]

/-- **Contacts near the target.** -/
theorem near_of (hw : Whole r) (hA : AllGen r.W) (hZ : Is Z (liftC r)) {V O : Window} {c : Side → Fld O → RayPath} {φ : DiskField} (hG : Vis.Germ V O c r φ)
    (hm : Vis.Meets c V (restrictField O φ)) : ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty := by
  have hP := pre_of_ordered hZ.ord
  rw [near_con (hP.walk .left).1 (S := Z.contacts) inter_subset_left, (hP.walk .left).2.1.trans (lift_end hA hw)]
  intro N hN hN0
  obtain ⟨R₁, h1⟩ := hG Z hZ .left
  obtain ⟨R₂, h2⟩ := hG Z hZ .right
  obtain ⟨R₃, h3⟩ := far_left (hN.mem_nhds hN0) (r.W 0)
  obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := hm (min R₃ (min R₁ R₂))
  have k1 := (h1 v (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2 hv1
  have k2 := (h2 v (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2 hv2
  exact ⟨_, ⟨k1, k2⟩, h3 v (hv.trans_le (min_le_left _ _)), wp_ne _⟩

end IGBlueprint.Lib.N72_0Fin.Ban
