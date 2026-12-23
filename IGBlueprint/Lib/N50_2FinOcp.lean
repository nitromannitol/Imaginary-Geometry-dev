import IGBlueprint.Lib.N50_2FinHol
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 50.2: a band occupies the cover

`occ_band`: a band in the closed half-plane occupies the cover (`occupiedAt`), if the covering map is injective on its open disks, if it is deep in
the half-plane near the target, and if no disk leaves at the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (Is cov_open cov_disc cov_zero cov_ne cov_cont comp_of near_int near_con disk_open disk_conn disk_rim of_rim half_ne wp_wc cover_wp fmem)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {Z : BankPair} {G : Set Chamber} {X : Curve} {v : ℂ}

theorem half_of_wc {x : Sph} (hx : x ≠ pt 0) (h : 0 < (wc x).im) : x ∈ half := by
  rw [← N60_2Fin.up_wc hx]
  exact N62_7Fin.up_half (by simpa using h)

/-- The rim of a band is in the closure of its disks. -/
theorem rim_occ (hP : Pre Z Z.disks X) {q : Sph} (hq : q ∈ Z.rim) : q ∈ closure Z.occupied := by
  obtain ⟨s, hs⟩ := of_rim hq
  refine closure_minimal (fun w hw => ?_) isClosed_closure (free_dense hP hs)
  obtain ⟨C, ⟨hC, h1⟩, -⟩ := hP.edge s w hw
  exact closure_mono (fun y hy => mem_iUnion₂.2 ⟨C, hC, hy⟩) (((across_open hC).trans frontier_subset_closure) h1)

/-- **Deep near the target**: the logarithmic coordinate of the points near `0` is large. -/
def Deep (K : Set Sph) : Prop := ∀ N : ℝ, ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ ∀ x ∈ K, x ∈ O → x ≠ pt 0 → N < (wc x).im

theorem deep_cont {K : Set Sph} (h : Deep K) : ContinuousOn (coverDisk v) K := by
  intro x hx
  by_cases hx0 : x = pt 0
  · subst hx0
    intro N hN
    rw [cov_zero] at hN
    have h1 : (OnePoint.some : ℂ → Sph) ⁻¹' N ∈ 𝓝 (0:ℂ) := OnePoint.continuous_coe.continuousAt hN
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨O, hO, h0, hd⟩ := h (-Real.log ε)
    show coverDisk v ⁻¹' N ∈ 𝓝[K] (pt 0)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds h0)] with y hy hyO
    by_cases hy0 : y = pt 0
    · rw [hy0]; show coverDisk v (pt 0) ∈ N; rw [cov_zero]; exact mem_of_mem_nhds hN
    · have h2 := hd y hy hyO hy0
      show coverDisk v y ∈ N
      rw [← wp_wc hy0, cover_wp]
      refine hb ?_
      rw [mem_ball_zero_iff, norm_mul, N23_1Fin.norm_exp_I_mul,
        show ‖cis (2 * v.arg)‖ = 1 by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * v.arg), one_mul, ← Real.lt_log_iff_exp_lt hε]
      linarith
  · exact (cov_cont v hx0).continuousWithinAt

/-- **A band occupies the cover.** -/
theorem occ_band (hZ : Is Z X) (hf : X.finish = pt 0) (hinj : InjOn (coverDisk v) Z.occupied) (hd : Deep Z.closed)
    (hl : ∀ C ∈ Z.disks, C.leave ≠ pt 0) : Z.occupiedAt v X := by
  have hP := pre_of_ordered hZ.ord
  have hs := fun s => (hP.walk s).1
  have hst : ∀ s, (Z s).start = pt 0 := fun s => (hP.walk s).2.1.trans hf
  have hcont : ContinuousOn (coverDisk v) Z.closed := deep_cont hd
  refine ⟨⟨hZ.ord, hZ.fill, hZ.sub, hZ.disk⟩, hcont, hinj, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, ?_⟩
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
  · rw [near_con (hs .left) (S := Z.contacts) inter_subset_left, hst]
    intro O hO h0
    have h1 : X.run ⁻¹' O ∈ 𝓝 (1:ℝ) := (N17_2Window.continuous_run X).continuousAt (hO.mem_nhds (by rw [show X.run 1 = pt 0 from hf]; exact h0))
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨C, hC, t, ht, ht'⟩ := hP.tiled.2.2 (max 0 (1 - δ)) 1 (le_max_left _ _) (max_lt one_pos (by linarith)) le_rfl
    have ht' : t ∈ Ioo (C.first X) (C.last X) := ht'
    have h2 : C.leave ∈ X.trace := (hP.tiled.1 C hC).2.2.1
    refine ⟨C.leave, hC.2.1, ?_, hl C hC⟩
    have h3 : X.run (C.last X) = C.leave := first_run h2
    rw [← h3]
    refine hb ?_
    have h4 := (fmem X C.leave).2
    have h5 : C.last X ≤ 1 := h4
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (1 - δ)).trans_lt ht.1, ht'.2], by linarith⟩

end IGBlueprint.Lib.N50_2Fin
