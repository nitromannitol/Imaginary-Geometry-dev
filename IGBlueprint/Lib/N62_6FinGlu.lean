import IGBlueprint.Lib.N62_6FinDefsB
import IGBlueprint.Lib.N62_4OrderedSubarc
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N62_4CorStep
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 62.6: glueing the two arcs at the landing point, and charts of smaller radius

`joint_glue`: if a curve ends, and another one starts, along a simple curve `Y` at its time `τ`, then `Y` runs through their joint.
`sector_mono`, `pull_mono`: a chart of a corner on a smaller half-disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology

/-! ### Curves -/

theorem run_c (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem trace_compact (c : Curve) : IsCompact c.trace := isCompact_Icc.image (run_c c)

theorem trace_map' {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : (c.map F).trace = F '' c.trace :=
  N4_1.trace_map_compact (trace_compact c) Subset.rfl hF

theorem start_map' {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : (c.map F).start = F c.start := by
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := F ∘ c.run) (hF.comp (run_c c).continuousOn fun u hu => ⟨u, hu, rfl⟩)
  have h := hκ.run 0 ⟨le_rfl, zero_le_one⟩
  rw [hκ.zero] at h
  exact h

theorem finish_map' {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : (c.map F).finish = F c.finish := by
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := F ∘ c.run) (hF.comp (run_c c).continuousOn fun u hu => ⟨u, hu, rfl⟩)
  have h := hκ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hκ.one] at h
  exact h

/-- Near its end a curve is off a compact set without the end. -/
theorem off_end {c : Curve} {K : Set Sph} (hK : IsCompact K) (h : c.finish ∉ K) : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc s 1, c.run u ∉ K := by
  have h1 : ∀ᶠ u in 𝓝 (1 : ℝ), c.run u ∈ Kᶜ := (run_c c).continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max (1/2) (1-ε/2), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩, fun u hu => h2 ?_⟩
  have := (le_max_right (1/2) (1-ε/2)).trans hu.1
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2]

theorem off_start {c : Curve} {K : Set Sph} (hK : IsCompact K) (h : c.start ∉ K) : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc 0 s, c.run u ∉ K := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), c.run u ∈ Kᶜ := (run_c c).continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (1/2) (ε/2), ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩, fun u hu => h2 ?_⟩
  have := hu.2.trans (min_le_right (1/2) (ε/2))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1]

theorem suffix_glue {A Y : Curve} (hY : Y.Simple) (hA : A.Simple) {t τ : ℝ} (h0 : 0 ≤ t) (h1 : τ ≤ 1) (hf : A.finish = Y.run τ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : ∀ u ∈ Icc s 1, A.run u ∈ Y.run '' Icc t τ) :
    ∃ t' ∈ Ico t τ, A.part s 1 = Y.part t' τ := by
  obtain ⟨t', ht', he⟩ := h s ⟨le_rfl, hs.2.le⟩
  have hne : t' ≠ τ := fun h2 => hs.2.ne (hA ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (by rw [← he, h2]; exact hf.symm))
  have hlt := lt_of_le_of_ne ht'.2 hne
  refine ⟨t', ⟨ht'.1, hlt⟩, (N62_4.ordered_subarc_of_trace hY (N62_4Cor.part_simple hs.1.le hs.2 le_rfl
    (hA.mono (Icc_subset_Icc_left hs.1.le))) ?_ (h0.trans ht'.1) hlt h1 ?_ ?_).symm⟩
  · rw [N15_1.trace_part A hs.1.le hs.2.le le_rfl]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, h3⟩ := h u hu
    exact ⟨w, ⟨h0.trans hw.1, hw.2.trans h1⟩, h3⟩
  · rw [N1_1J.part_start]; exact he
  · rw [N1_1J.part_finish]; exact hf.symm

theorem prefix_glue {B Y : Curve} (hY : Y.Simple) (hB : B.Simple) {t τ : ℝ} (h0 : 0 ≤ τ) (h1 : t ≤ 1) (hf : B.start = Y.run τ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : ∀ u ∈ Icc 0 s, B.run u ∈ Y.run '' Icc τ t) :
    ∃ t' ∈ Ioc τ t, B.part 0 s = Y.part τ t' := by
  obtain ⟨t', ht', he⟩ := h s ⟨hs.1.le, le_rfl⟩
  have hne : τ ≠ t' := fun h2 => hs.1.ne (hB ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ (by rw [← he, ← h2]; exact hf))
  have hlt := lt_of_le_of_ne ht'.1 hne
  refine ⟨t', ⟨hlt, ht'.2⟩, (N62_4.ordered_subarc_of_trace hY (N62_4Cor.part_simple le_rfl hs.1 hs.2.le
    (hB.mono (Icc_subset_Icc_right hs.2.le))) ?_ h0 hlt (ht'.2.trans h1) ?_ ?_).symm⟩
  · rw [N15_1.trace_part B le_rfl hs.1.le hs.2.le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, h3⟩ := h u hu
    exact ⟨w, ⟨h0.trans hw.1, hw.2.trans h1⟩, h3⟩
  · rw [N1_1J.part_start]; exact hf.symm
  · rw [N1_1J.part_finish]; exact he

/-- **The joint.** -/
theorem joint_glue {A B Y : Curve} (hY : Y.Simple) (hA : A.Simple) (hB : B.Simple) {t τ t' : ℝ} (h0 : 0 ≤ t) (h1 : t' ≤ 1)
    (ht : t < τ) (ht' : τ < t') (hf : A.finish = Y.run τ) (hs : B.start = Y.run τ)
    (hAe : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc s 1, A.run u ∈ Y.run '' Icc t τ)
    (hBe : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc 0 s, B.run u ∈ Y.run '' Icc τ t') : throughJoint A B Y := by
  obtain ⟨s, hs1, h2⟩ := hAe
  obtain ⟨s', hs2, h3⟩ := hBe
  obtain ⟨p, hp, e1⟩ := suffix_glue hY hA h0 (ht'.le.trans h1) hf hs1 h2
  obtain ⟨q, hq, e2⟩ := prefix_glue hY hB (h0.trans ht.le) h1 hs hs2 h3
  refine ⟨hf.trans hs.symm, s, hs1, s', hs2, p, ⟨h0.trans hp.1, hp.2.le.trans (ht'.le.trans h1)⟩, q,
    ⟨hp.2.le.trans hq.1.le, hq.2.trans h1⟩, ?_⟩
  rw [e1, e2, N60_4Fin.join_adj Y hp.2.le hq.1.le]

/-- The late part of an image is the image of the late part. -/
theorem late_image {A : Curve} {Φ : SphereMap} {t m : ℝ} (hA : A.Simple) (ht : 0 ≤ t) (hc : ContinuousOn Φ (A.run '' Icc t 1))
    (hi : InjOn Φ (A.run '' Icc t 1)) (hm : m ∈ Ico t 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc s 1, ((A.part t 1).map Φ).run u ∈ Φ '' (A.run '' Icc m 1) := by
  have h1 : (A.part t 1).trace = A.run '' Icc t 1 := N15_1.trace_part A ht (hm.1.trans hm.2.le) le_rfl
  have hsub : A.run '' Icc t m ⊆ A.run '' Icc t 1 := image_mono (Icc_subset_Icc_right hm.2.le)
  have hK : IsCompact (Φ '' (A.run '' Icc t m)) := (isCompact_Icc.image (run_c A)).image_of_continuousOn (hc.mono hsub)
  have h1t : (1 : ℝ) ∈ Icc t 1 := ⟨hm.1.trans hm.2.le, le_rfl⟩
  obtain ⟨s, hs, h⟩ := off_end (c := (A.part t 1).map Φ) hK (by
    rw [finish_map' (h1 ▸ hc), N1_1J.part_finish]
    rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
    have h2 := hA ⟨ht.trans hu.1, hu.2.trans hm.2.le⟩ ⟨zero_le_one, le_rfl⟩ (hi (hsub ⟨u, hu, rfl⟩) ⟨1, h1t, rfl⟩ he)
    exact absurd hu.2 (not_le.2 (h2 ▸ hm.2)))
  refine ⟨s, hs, fun u hu => ?_⟩
  have h2 : ((A.part t 1).map Φ).run u ∈ Φ '' (A.run '' Icc t 1) := by
    rw [← h1, ← trace_map' (h1 ▸ hc)]; exact ⟨u, ⟨hs.1.le.trans hu.1, hu.2⟩, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := h2
  refine ⟨_, ⟨w, ⟨?_, hw.2⟩, rfl⟩, h3⟩
  by_contra! h4
  exact h u hu ⟨_, ⟨w, ⟨hw.1, h4.le⟩, rfl⟩, h3⟩

theorem early_image {A : Curve} {Φ : SphereMap} {t m : ℝ} (hA : A.Simple) (ht : t ≤ 1) (hc : ContinuousOn Φ (A.run '' Icc 0 t))
    (hi : InjOn Φ (A.run '' Icc 0 t)) (hm : m ∈ Ioc 0 t) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc 0 s, ((A.part 0 t).map Φ).run u ∈ Φ '' (A.run '' Icc 0 m) := by
  have h1 : (A.part 0 t).trace = A.run '' Icc 0 t := N15_1.trace_part A le_rfl (hm.1.le.trans hm.2) ht
  have hsub : A.run '' Icc m t ⊆ A.run '' Icc 0 t := image_mono (Icc_subset_Icc_left hm.1.le)
  have hK : IsCompact (Φ '' (A.run '' Icc m t)) := (isCompact_Icc.image (run_c A)).image_of_continuousOn (hc.mono hsub)
  have h1t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, hm.1.le.trans hm.2⟩
  obtain ⟨s, hs, h⟩ := off_start (c := (A.part 0 t).map Φ) hK (by
    rw [start_map' (h1 ▸ hc), N1_1J.part_start]
    rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
    have h2 := hA ⟨hm.1.le.trans hu.1, hu.2.trans ht⟩ ⟨le_rfl, zero_le_one⟩ (hi (hsub ⟨u, hu, rfl⟩) ⟨0, h1t, rfl⟩ he)
    exact absurd hu.1 (not_le.2 (h2 ▸ hm.1)))
  refine ⟨s, hs, fun u hu => ?_⟩
  have h2 : ((A.part 0 t).map Φ).run u ∈ Φ '' (A.run '' Icc 0 t) := by
    rw [← h1, ← trace_map' (h1 ▸ hc)]; exact ⟨u, ⟨hu.1, hu.2.trans hs.2.le⟩, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := h2
  refine ⟨_, ⟨w, ⟨hw.1, ?_⟩, rfl⟩, h3⟩
  by_contra! h4
  exact h u hu ⟨_, ⟨w, ⟨h4.le, hw.2⟩, rfl⟩, h3⟩

/-- Two curves with a common end: the end of the first one lies on any given end of the second one. -/
theorem late_match {A D : Curve} {iA iD : SphereMap} {u w t₀ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (h0 : t₀ < 1)
    (hcA : ContinuousOn iA (A.run '' Icc u 1)) (hcD : ContinuousOn iD (D.run '' Icc w 1)) (hiD : InjOn iD (D.run '' Icc w 1))
    (hD : D.Simple) (he : (A.part u 1).map iA = (D.part w 1).map iD) :
    iA (A.run 1) = iD (D.run 1) ∧ ∃ m ∈ Ico u 1, ∀ s ∈ Icc m 1, iA (A.run s) ∈ iD '' (D.run '' Icc t₀ 1) := by
  have a1 : (A.part u 1).trace = A.run '' Icc u 1 := N15_1.trace_part A hu.1.le hu.2.le le_rfl
  have a2 : (D.part w 1).trace = D.run '' Icc w 1 := N15_1.trace_part D hw.1.le hw.2.le le_rfl
  have b1 : iA (A.run 1) = iD (D.run 1) := by
    have h := congrArg Curve.finish he
    rwa [finish_map' (a1 ▸ hcA), finish_map' (a2 ▸ hcD), N1_1J.part_finish, N1_1J.part_finish] at h
  have b2 : iA '' (A.run '' Icc u 1) = iD '' (D.run '' Icc w 1) := by
    have h := congrArg Curve.trace he
    rwa [trace_map' (a1 ▸ hcA), trace_map' (a2 ▸ hcD), a1, a2] at h
  refine ⟨b1, ?_⟩
  have hsub : D.run '' (Icc w 1 ∩ Icc w t₀) ⊆ D.run '' Icc w 1 := image_mono inter_subset_left
  have hK : IsCompact (iD '' (D.run '' (Icc w 1 ∩ Icc w t₀))) :=
    ((isCompact_Icc.inter isCompact_Icc).image (run_c D)).image_of_continuousOn (hcD.mono hsub)
  have hn : iA (A.run 1) ∉ iD '' (D.run '' (Icc w 1 ∩ Icc w t₀)) := by
    rw [b1]
    rintro ⟨_, ⟨s, hs, rfl⟩, h2⟩
    have h3 := hD ⟨hw.1.le.trans hs.1.1, hs.1.2⟩ ⟨zero_le_one, le_rfl⟩ (hiD (hsub ⟨s, hs, rfl⟩) ⟨1, ⟨hw.2.le, le_rfl⟩, rfl⟩ h2)
    exact absurd hs.2.2 (not_le.2 (h3 ▸ h0))
  have hcc : ContinuousWithinAt (fun s => iA (A.run s)) (Icc u 1) 1 :=
    (hcA.comp (run_c A).continuousOn fun s hs => ⟨s, hs, rfl⟩) 1 ⟨hu.2.le, le_rfl⟩
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hcc (hK.isClosed.isOpen_compl.mem_nhds hn))
  refine ⟨max u (1-ε/2), ⟨le_max_left _ _, max_lt hu.2 (by linarith)⟩, fun s hs => ?_⟩
  have hsu : s ∈ Icc u 1 := ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  have h3 : iA (A.run s) ∉ iD '' (D.run '' (Icc w 1 ∩ Icc w t₀)) := h2 ⟨by
    have := (le_max_right u (1-ε/2)).trans hs.1
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2], hsu⟩
  obtain ⟨_, ⟨s', hs', rfl⟩, h4⟩ : iA (A.run s) ∈ iD '' (D.run '' Icc w 1) := b2 ▸ ⟨_, ⟨s, hsu, rfl⟩, rfl⟩
  refine ⟨_, ⟨s', ⟨?_, hs'.2⟩, rfl⟩, h4⟩
  by_contra! h5
  exact h3 ⟨_, ⟨s', ⟨hs', hs'.1, h5.le⟩, rfl⟩, h4⟩

/-! ### Charts of corners -/

theorem base_compact (r : ℝ) : IsCompact (EndChart.base r) :=
  ((isBounded_ball.subset inter_subset_right).isCompact_closure).image OnePoint.continuous_coe

theorem base_mono {r r' : ℝ} (h : r' ≤ r) : EndChart.base r' ⊆ EndChart.base r :=
  image_mono (closure_mono (inter_subset_inter_right _ (ball_subset_ball h)))

theorem disk_mono {r r' : ℝ} (h : r' ≤ r) : halfDisk r' ⊆ halfDisk r := inter_subset_inter_right _ (ball_subset_ball h)

theorem zero_base {r : ℝ} (h : 0 < r) : pt 0 ∈ EndChart.base r := by
  refine ⟨0, ?_, rfl⟩
  have h1 : (0 : ℂ) ∈ closure H := by rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp
  unfold halfDisk
  rw [inter_comm]
  exact isOpen_ball.inter_closure ⟨mem_ball_self h, h1⟩

/-- A point of the closed half-plane near `0` is in the base. -/
theorem mem_base {r : ℝ} {z : ℂ} (h : z ∈ closure H) (hz : ‖z‖ < r) : pt z ∈ EndChart.base r := by
  refine ⟨z, ?_, rfl⟩
  unfold halfDisk
  rw [inter_comm]
  exact isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 hz, h⟩

theorem inv_of {F : EndChart} {r : ℝ} (hi : InjOn F.f (EndChart.base r)) {p : Sph} (hp : p ∈ EndChart.base r) : F.inv r (F.f p) = p := by
  have h := Classical.epsilon_spec (p := fun x => x ∈ EndChart.base r ∧ F.f x = F.f p) ⟨p, hp, rfl⟩
  exact hi h.1 hp h.2

theorem cont_inv {F : EndChart} {r : ℝ} (hc : ContinuousOn F.f (EndChart.base r)) (hi : InjOn F.f (EndChart.base r)) :
    ContinuousOn (F.inv r) (F.f '' EndChart.base r) := by
  have hcl : ∀ S ⊆ EndChart.base r, IsClosed S → IsClosed (F.f '' S) := fun S hS hSc =>
    (((base_compact r).of_isClosed_subset hSc hS).image_of_continuousOn (hc.mono hS)).isClosed
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨F.f '' (S ∩ EndChart.base r), hcl _ inter_subset_right (hS.inter (base_compact r).isClosed), ?_⟩
  ext y
  constructor
  · rintro ⟨h1, p, hp, rfl⟩
    exact ⟨⟨p, ⟨by rwa [mem_preimage, inv_of hi hp] at h1, hp⟩, rfl⟩, p, hp, rfl⟩
  · rintro ⟨⟨p, ⟨h1, hp⟩, rfl⟩, h2⟩
    exact ⟨by rwa [mem_preimage, inv_of hi hp], h2⟩

theorem sector_mono {F : EndChart} {r r' : ℝ} {s : Side} {y : Sph} (h : F.sector r s y) (h0 : 0 < r') (hr : r' ≤ r) : F.sector r' s y := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h0, h2, h3.mono (base_mono hr), h4.mono (base_mono hr), ?_, h6.mono (disk_mono hr),
    h7.mono_left (image_mono (disk_mono hr)), ⟨h8.1.mono (disk_mono hr), fun z hz => h8.2 z (disk_mono hr hz)⟩, fun v hv => ?_⟩
  · set K := EndChart.base r \ pt '' ball (0 : ℂ) r'
    have hKc : IsCompact K := (base_compact r).diff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    have hK : IsClosed (F.f '' K) := (hKc.image_of_continuousOn (h3.mono sdiff_subset)).isClosed
    have hy : y ∉ F.f '' K := by
      rintro ⟨p, hp, he⟩
      have := h4 hp.1 (zero_base (h0.trans_le hr)) (he.trans h2.symm)
      exact hp.2 ⟨0, mem_ball_self h0, this.symm⟩
    filter_upwards [h5, mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hy)] with q hq hq'
    obtain ⟨p, hp, rfl⟩ := hq
    have hpb : p ∈ pt '' ball (0 : ℂ) r' := by
      by_contra hc; exact hq' ⟨p, ⟨hp, hc⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hpb
    obtain ⟨w, hw, he⟩ := hp
    have : w = z := OnePoint.coe_injective he
    subst this
    exact ⟨_, mem_base (closure_mono inter_subset_left hw) (mem_ball_zero_iff.1 hz), rfl⟩
  · obtain ⟨a1, a2, a3⟩ := h9 v ⟨hv.1, hv.2.trans_le hr⟩
    exact ⟨a1, a2, a3.mono_left (nhdsWithin_mono _ (disk_mono hr))⟩

theorem cap_pts' (r : ℝ) : points (hCap r) = halfDisk r :=
  (N27_1Fin.isOpen_H.inter isOpen_ball).interior_eq

theorem cap_le {r r' : ℝ} (hr : r' ≤ r) : hCap r' ≤ hCap r := fun z hz => by
  have h : z ∈ points (hCap r') := hz
  rw [cap_pts'] at h
  show z ∈ points (hCap r)
  rw [cap_pts']; exact disk_mono hr h

theorem pull_mono {F : EndChart} {r r' : ℝ} {s : Side} {y : Sph} (h : F.sector r s y) (hr : r' ≤ r) (k : ℝ) (g : HField) :
    F.pull k r' g = restrictField (hCap r') (F.pull k r g) := by
  obtain ⟨-, -, -, h4, -, h6, h7, h8, -⟩ := h
  have hv : ∀ z ∈ halfDisk r, F.f (pt z) = pt (F.coord z) ∧ F.coord z ∈ H := fun z hz => by
    obtain ⟨w, hw, he⟩ := h7 ⟨z, hz, rfl⟩
    have h1 : F.coord z = w := by show value (F.f (pt z)) = w; rw [← he]; rfl
    exact ⟨by rw [h1, he], h1 ▸ hw⟩
  refine (N21_2.restrictField_pullAdd (cap_le hr) ?_ ?_ ?_ ?_ g).symm <;> rw [cap_pts']
  · exact h6
  · intro z hz w hw he
    have h1 := h4 ⟨z, subset_closure hz, rfl⟩ ⟨w, subset_closure hw, rfl⟩ (by rw [(hv z hz).1, (hv w hw).1, he])
    exact OnePoint.coe_injective h1
  · exact fun z hz => (hv z hz).2
  · exact continuousOn_const.mul h8.1

theorem move_mono {r r' : ℝ} (hr : r' ≤ r) (y : ℝ) (g : HField) :
    moveField (hCap r') y 0 g = restrictField (hCap r') (moveField (hCap r) y 0 g) := by
  refine (N21_2.restrictField_pullAdd (cap_le hr) ?_ ?_ ?_ ?_ g).symm
  · fun_prop
  · exact fun z _ w _ he => add_right_cancel he
  · intro z hz
    rw [cap_pts'] at hz
    have h1 : 0 < z.im := hz.1
    show 0 < (z + (y : ℂ)).im
    simpa using h1
  · exact continuousOn_const

end IGBlueprint.Lib.N62_6Fin
