import IGBlueprint.Lib.N11_4SqcNic
import IGBlueprint.Lib.N11_4SqcTop
import IGBlueprint.Lib.N11_4ScwDef

/-!
# Node 11.4: `RunStep`, a path off the gate is a path of the new chord

`Two.move`: a nice path off the gate stays in the common part, and its picture in the other chart is nice. `Two.stage`: so it is the path of a `Fine`
stage of the other word. `runStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqc

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N17_3Fin (Clocked)
open IGBlueprint.Lib.N11_1FinFin (half_compact)
open QuantumZipper (H Hbar)

variable {P Q : Partition 1} {y : Curve}

theorem Two.zero (h : Two P Q) : P.core (pt 0) = pt 0 := by
  obtain ⟨N, B, δ, h0, h1, -⟩ := h.ex
  exact h1.2.2.2.2.1.1.2.1

theorem zero_shut : (pt 0 : Sph) ∈ closure half := N4_5.pt_mem_closure_half le_rfl

theorem Two.zero_mem (h : Two P Q) : pt 0 ∈ closure P.common := by
  obtain ⟨N, B, δ, h0, h1, -⟩ := h.ex
  have := N11_4.core_mapsTo_closure h1 zero_shut
  rwa [h.zero] at this

/-- **What is joined to the common part off the wall is in its closure.** -/
theorem Two.stay (h : Two P Q) {E : Set Sph} (hE : IsPreconnected E) (hEc : E ⊆ closure half) (hd : Disjoint E P.wall) {p : Sph} (hp : p ∈ E)
    (hpc : p ∈ closure P.common) : E ⊆ closure P.common := by
  obtain ⟨N, B, δ, h0, h1, -⟩ := h.ex
  have hwc := N11_1Wid.wall_closed (valid_wid h0 h1)
  have hW : ∀ q ∈ E, ∃ W ⊆ P.wallᶜ, W ∈ 𝓝[half] q ∧ IsPreconnected W ∧ W ⊆ half := fun q hq =>
    N11_4.half_local (mem_nhdsWithin_of_mem_nhds (hwc.isOpen_compl.mem_nhds (disjoint_left.1 hd hq)))
  choose! W w1 w2 w3 w4 using hW
  have hS := N11_4F.preconnected_collar hE hEc W w2 w3 w4
  obtain ⟨O, hO, hpO, hOW⟩ := mem_nhdsWithin.1 (w2 p hp)
  obtain ⟨x, hxO, hxc⟩ := mem_closure_iff.1 hpc O hO hpO
  have hxS : x ∈ ⋃ q ∈ E, W q := mem_iUnion₂.2 ⟨p, hp, hOW ⟨hxO, N11_4.common_subset_half h1 hxc⟩⟩
  have hsub : (⋃ q ∈ E, W q) ⊆ P.common := by
    obtain ⟨c, -, ec⟩ := h1.2.2.2.2.2.1
    rw [ec] at hxc ⊢
    rw [connectedComponentIn_eq hxc]
    refine hS.subset_connectedComponentIn hxS fun z hz => ?_
    obtain ⟨q, hq, hz⟩ := mem_iUnion₂.1 hz
    exact ⟨w4 q hq hz, w1 q hq hz⟩
  intro q hq
  have hnb : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq)
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU) (w2 q hq))
  exact ⟨z, hz.1, hsub (mem_iUnion₂.2 ⟨q, hq, hz.2⟩)⟩

/-- The picture of a point is not the pole. -/
theorem Two.fin (h : Two P Q) {p : Sph} (hp : p ∈ closure P.common) (hn : p ≠ pole) : pass P Q p ≠ pole := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  intro e
  rcases h.far with ⟨z, hz, z1, z2⟩ | ⟨-, hcap⟩
  · obtain ⟨v, hv, rfl⟩ := h.lift hp
    rw [h.pass_core hv] at e
    exact hn (N11_1Wid.core_inj (valid_wid h0 h2) hv hz (e.trans z2.symm) ▸ z1)
  · have hf1 := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hcap⟩)
    have hr1 : (1 + rCenter : ℂ) ∈ rect := by rw [N11_4Rus.far_eq]; exact N11_4Rus.half_rect (Or.inl rfl)
    have hge : (0 : ℝ) ≤ (1 + rCenter : ℂ).re := by rw [N11_4Rus.far_eq]; norm_num
    exact N11_4Rus.apart_common h2 isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (disjoint_left.2 fun q hq => (connectedComponentIn_subset _ _ hq).2) hcap (e ▸ h.pass_maps hp) hr1 hge hf1

theorem run_shut (hy : Nice y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : y.run u ∈ closure half := by
  rw [← pt_pth hy.fin hu]
  exact N4_5.pt_mem_closure_half (hy.maps hu)

theorem trace_conn (y : Curve) : IsPreconnected y.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run y).continuousOn

theorem trace_shut (hy : Nice y) : y.trace ⊆ closure half := by
  rintro _ ⟨u, hu, rfl⟩
  exact run_shut hy hu

theorem Two.in_common (h : Two P Q) (hy : Nice y) (hd : Disjoint y.trace P.excluded) : y.trace ⊆ closure P.common :=
  h.stay (trace_conn y) (trace_shut hy) (hd.mono_right wall_excl) ⟨0, ⟨le_rfl, zero_le_one⟩, hy.start⟩ h.zero_mem

theorem pt_past (hy : Nice y) {s : ℝ} (hs : s ≤ 1) : pt '' past y s = y.run '' Icc 0 s := by
  unfold past
  rw [image_image]
  exact image_congr fun u hu => pt_pth hy.fin ⟨hu.1, hu.2.trans hs⟩

theorem past_compact (hf : pole ∉ y.trace) {s : ℝ} (hs : s ≤ 1) : IsCompact (past y s) :=
  isCompact_Icc.image_of_continuousOn ((pth_cont hf).mono (Icc_subset_Icc_right hs))

theorem shut_pt {S : Set ℂ} {z : ℂ} : pt z ∈ closure (pt '' S) ↔ z ∈ closure S := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image S]; rfl

/-- **The picture of a nice path off the gate is nice.** -/
theorem Two.move (h : Two P Q) (hy : Nice y) (hd : Disjoint y.trace P.excluded) : Nice (y.map (pass P Q)) ∧ (y.map (pass P Q)).trace = pass P Q '' y.trace ∧
    ∃ φ, Clocked (y.map (pass P Q)) (pass P Q ∘ y.run) φ ∧ InjOn φ (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, pt '' past (y.map (pass P Q)) (φ r) = pass P Q '' (pt '' past y r) := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  have hc := h.in_common hy hd
  have hrc : ∀ r ∈ Icc (0 : ℝ) 1, y.run r ∈ closure P.common := fun r hr => hc ⟨r, hr, rfl⟩
  have hq : ContinuousOn (pass P Q ∘ y.run) (Icc 0 1) := h.pass_cont.comp (N17_2Window.continuous_run y).continuousOn hrc
  have hqi : InjOn (pass P Q ∘ y.run) (Icc 0 1) := fun a ha b hb e => hy.simple ha hb (h.pass_inj (hrc a ha) (hrc b hb) e)
  obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (y.map (pass P Q)) (pass P Q ∘ y.run) φ := N17_3Fin.clocked_fun hq
  have hs : (y.map (pass P Q)).Simple := N79_1PosLan.simple_ofFun hq hqi
  have hφi : InjOn φ (Icc 0 1) := fun a ha b hb e => hqi ha hb (by rw [← hφ.run a ha, ← hφ.run b hb, e])
  have hφm : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, φ a ≤ φ b → a ≤ b := fun a ha b hb e => by
    by_contra hn
    exact hn (hφi ha hb (le_antisymm e (hφ.mono hb ha (not_le.1 hn).le))).le
  have htr : (y.map (pass P Q)).trace = pass P Q '' y.trace := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hφ.surj hu
      exact ⟨_, ⟨r, hr, rfl⟩, (hφ.run r hr).symm⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨φ r, hφ.maps hr, hφ.run r hr⟩
  have hfin : pole ∉ (y.map (pass P Q)).trace := by
    rw [htr]
    rintro ⟨p, hp, e⟩
    exact h.fin (hc hp) (fun e' => hy.fin (e' ▸ hp)) e
  have hpv : ∀ r ∈ Icc (0 : ℝ) 1, pt (pth (y.map (pass P Q)) (φ r)) = pass P Q (y.run r) := fun r hr =>
    (pt_pth hfin (hφ.maps hr)).trans (hφ.run r hr)
  have hpast : ∀ r ∈ Icc (0 : ℝ) 1, pt '' past (y.map (pass P Q)) (φ r) = pass P Q '' (pt '' past y r) := by
    intro r hr
    rw [pt_past hy hr.2]
    ext p
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨s, hs', rfl⟩ := hφ.surj ⟨hu.1, hu.2.trans (hφ.maps hr).2⟩
      exact ⟨_, ⟨s, ⟨hs'.1, hφm s hs' r hr hu.2⟩, rfl⟩, (hpv s hs').symm⟩
    · rintro ⟨_, ⟨s, hs', rfl⟩, rfl⟩
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans hr.2⟩
      exact ⟨_, ⟨φ s, ⟨(hφ.maps hs1).1, hφ.mono hs1 hr hs'.2⟩, rfl⟩, hpv s hs1⟩
  refine ⟨⟨hs, ?_, hfin, ?_, ?_, ?_⟩, htr, φ, hφ, hφi, hpast⟩
  · rw [hφ.ends.1]
    show pass P Q y.start = pt 0
    rw [hy.start, ← h.zero, h.pass_core zero_shut, h.symm.zero]
    exact h.zero.symm
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := hφ.surj hu
    have hm : pt (pth (y.map (pass P Q)) (φ r)) ∈ closure half := by
      rw [hpv r hr]; exact closure_mono (N11_4.common_subset_half h2) (h.pass_maps (hrc r hr))
    exact N10_7.im_nonneg_of_mem_closure_half hm
  · intro s hs' u hu
    obtain ⟨r, hr, rfl⟩ := hφ.surj hs'
    obtain ⟨x, hx, rfl⟩ := hφ.surj ⟨hs'.1.trans hu.1, hu.2⟩
    have hrx := hφm r hr x hx hu.1
    have k1 := hy.out r hr x ⟨hrx, hx.2⟩
    have hxw : pt (pth y x) ∉ P.wall := by
      rw [pt_pth hy.fin hx]; exact fun hw => disjoint_left.1 hd ⟨x, hx, rfl⟩ (wall_excl hw)
    have hxc : pt (pth y x) ∈ closure P.common := by rw [pt_pth hy.fin hx]; exact hrc x hx
    obtain ⟨ε, hε, hb⟩ := N11_1Wid.near_common (valid_wid h0 h1) hxw hxc
    have k2 : pt (pth y x) ∈ closure (free (past y r) ∩ P.common) := by
      have k3 := Metric.isOpen_ball.inter_closure (show pth y x ∈ Metric.ball (pth y x) ε ∩ _ from ⟨Metric.mem_ball_self hε, k1⟩)
      refine closure_mono ?_ (shut_pt.2 k3)
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨⟨z, hz2, rfl⟩, hb z hz1 hz2.1⟩
    have k4 := ((h.pass_cont _ hxc).mono (inter_subset_right.trans subset_closure : free (past y r) ∩ P.common ⊆ _)).mem_closure_image k2
    have k5 : pass P Q (pt (pth y x)) ∈ closure (free (past (y.map (pass P Q)) (φ r))) := by
      refine closure_mono ?_ k4
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (N11_1Wid.core_bij (valid_wid h0 h1)).surjOn hp2
      rw [h.pass_core (subset_closure hw)]
      refine h.free_go (past_compact hy.fin hr.2) (past_compact hfin (hφ.maps hr).2) ?_ ?_ (hpast r hr) hw hp1
      · rw [pt_past hy hr.2]; exact (image_mono (Icc_subset_Icc_right hr.2)).trans hc
      · rw [pt_past hy hr.2]; exact hd.mono_left (image_mono (Icc_subset_Icc_right hr.2))
    rw [pt_pth hy.fin hx, ← hpv x hx] at k5
    exact shut_pt.1 k5
  · intro s t hs' hst ht
    obtain ⟨r, hr, rfl⟩ := hφ.surj ⟨hs', hst.le.trans ht⟩
    obtain ⟨x, hx, rfl⟩ := hφ.surj ⟨hs'.trans hst.le, ht⟩
    have hrx : r < x := lt_of_not_ge fun hn => not_lt.2 (hφ.mono hx hr hn) hst
    obtain ⟨u, hu, huH⟩ := hy.thin r x hr.1 hrx hx.2
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hu.1, hu.2.trans hx.2⟩
    refine ⟨φ u, ⟨hφ.mono hr huI hu.1, hφ.mono huI hx hu.2⟩, ?_⟩
    have huc : y.run u ∈ P.common := by
      refine N11_4.mem_common_of_closure h1 (hrc u huI) ?_ fun hw => disjoint_left.1 hd ⟨u, huI, rfl⟩ (wall_excl hw)
      rw [← pt_pth hy.fin huI]; exact ⟨_, huH, rfl⟩
    obtain ⟨w, hw, e⟩ := (N11_1Wid.core_bij (valid_wid h0 h1)).surjOn huc
    have : pt (pth (y.map (pass P Q)) (φ u)) ∈ half := by
      rw [hpv u huI, ← e, h.pass_core (subset_closure hw)]
      exact N11_4.common_subset_half h2 ((N11_1Wid.core_bij (valid_wid h0 h2)).mapsTo hw)
    obtain ⟨v, hv, e'⟩ := this
    rw [← OnePoint.coe_injective e']; exact hv

/-- The two charts have the same picture on the closed common part. -/
theorem Two.pic (h : Two P Q) {p : Sph} (hp : p ∈ closure P.common) : Q.d.f (pass P Q p) = P.d.f p := by
  obtain ⟨z, hz, rfl⟩ := h.lift hp
  rw [h.pass_core hz]
  exact (h.same.1 hz).symm

theorem Two.shut (h : Two P Q) : closure P.common ⊆ closure half := by
  obtain ⟨N, B, δ, h0, h1, -⟩ := h.ex
  exact closure_mono (N11_4.common_subset_half h1)

theorem Two.map_eq (h : Two P Q) (hy : Nice y) (hd : Disjoint y.trace P.excluded) : (y.map (pass P Q)).map Q.d.f = y.map P.d.f := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  have hc := h.in_common hy hd
  rw [N17_2Chart.map_map (K := closure P.common) (L := closure half) isClosed_closure.isCompact isClosed_closure.isCompact hc h.pass_cont
    (h.pass_maps.mono_right h.symm.shut) h2.1.2.1.2]
  exact N6_3.ofFun_congr fun u hu => h.pic (hc ⟨u, hu, rfl⟩)

/-- **The path of a stage off the gate is, in the other chart, the path of a stage of the other word.** -/
theorem Two.stage (h : Two P Q) {a : Stage} {t : ℝ≥0} (ha : N11_1FinDefs.Fine P.d.w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hs : (a.segment t).Simple)
    (hd : Disjoint (a.segment t).trace P.excluded) : ∃ (b : Stage) (T : ℝ≥0), N11_1FinDefs.Fine Q.d.w b ∧ 0 < T ∧ b.life = T ∧
      b.segment T = (a.segment t).map (pass P Q) := by
  obtain ⟨N, B, δ, -, -, h2⟩ := h.ex
  obtain ⟨b, T, b1, b2, b3, b4⟩ := fine_of_nice (w := Q.d.w) h2.1.1.1 (h.move (nice_of_fine ha h0 ht hs) hd).1
  exact ⟨b, T, b1, b2, b3, b4.symm⟩

theorem trace_pic {f : SphereMap} (hc : ContinuousOn f (closure half)) (hy : y.trace ⊆ closure half) : (y.map f).trace = f '' y.trace := by
  have h1 : ContinuousOn (f ∘ y.run) unitInterval := hc.comp (N17_2Window.continuous_run y).continuousOn fun s hs => hy ⟨s, hs, rfl⟩
  show (Curve.ofFun (f ∘ y.run)).trace = _
  rw [N5_2.trace_ofFun h1, image_comp]; rfl

/-- A path whose picture misses the long gate misses the closed gate. -/
theorem off_gate {far : Bool} {δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} (hS : N11_4Scw.Shut far δ g E) (hy : y.trace ⊆ closure half) (hc : ContinuousOn E.before.d.f (closure half))
    (hd : Disjoint (y.map E.before.d.f).trace (g '' N11_4Scw.long)) : Disjoint y.trace E.before.excluded := by
  rw [disjoint_left, excl_one]
  rintro p hp ⟨z, hz, rfl⟩
  refine disjoint_left.1 hd ?_ ⟨z, ⟨hz.1.le, hz.2⟩, rfl⟩
  rw [trace_pic hc hy]
  exact ⟨_, hp, hS.place false hz⟩

/-- A path of the chord off the gate, in the two charts. -/
theorem run_pass {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} (hδ : 0 < δ) (hv : N11_4.Comparison.validW E N B δ) (hS : N11_4Scw.Shut far δ g E)
    {a : Stage} {t : ℝ≥0} (ha : N11_1FinDefs.Fine E.before.d.w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hs : ((a.segment t).map E.before.d.f).Simple)
    (hd : Disjoint ((a.segment t).map E.before.d.f).trace (g '' N11_4Scw.long)) : Nice (a.segment t) ∧ Disjoint (a.segment t).trace E.before.excluded := by
  have hg := (hv.2.2.2.1 false).1.2.1
  have h1 := nice_of_fine ha h0 ht (simple_of_map ha h0 ht hg.2 hg.1.2.2.1.injOn hs)
  exact ⟨h1, off_gate hS (trace_shut h1) hg.2 hd⟩

/-- **S3. A path off the gate is a path of the new chord.** -/
theorem runStep : N11_4Scw.RunStep := by
  intro k N B δ far g E _ hδ hv hS σ hσ hd
  rcases hσ with rfl | ⟨s1, s2, a, t, ha, h0, ht, rfl⟩
  · exact Or.inl (by rw [hS.launch])
  · obtain ⟨n, d⟩ := run_pass hδ hv hS ha h0 ht s1 hd
    have h2 := two_of hδ hv
    obtain ⟨b, T, b1, b2, b3, b4⟩ := h2.stage ha h0 ht n.simple d
    exact Or.inr ⟨s1, s2.trans hS.launch.symm, b, T, b1, b2, b3.ge, by rw [b4]; exact h2.map_eq n d⟩

end IGBlueprint.Lib.N11_4Sqc

end
