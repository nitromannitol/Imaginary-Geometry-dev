import IGBlueprint.Lib.N11_4TgeSet
import IGBlueprint.Lib.N11_4TgeFlk
import IGBlueprint.Lib.N11_4RdpAgr

/-! # Node 11.4, `HullStep`: the hull is connected

`core J`: the levels beyond `6L` and the line up to `-9/2 L`, a star round the end. `to_line`: a way, from any of its points in the closed half plane, comes to the line or to its end
inside the closed half plane. `hull_conn`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tga (wayBack)
open IGBlueprint.Lib.N11_4Tfa (rad farPt endPt mem_near rad_shrink cl_shrink star_conn)

local notation "I" => unitInterval

variable {J : Junction}

def core (J : Junction) : Set Sph := closure half ∩ J.e.near (6 * J.L) ∪ (closure half \ half) ∩ J.e.near (-(9 / 2 * J.L))

theorem end_core (J : Junction) : endPt J ∈ core J := Or.inl ⟨N11_4Tfa.end_cl _, end_near _ _⟩

theorem line_ray {p : Sph} (h : p ∈ closure half \ half) : ∃ t : Side, p ∈ closure t.physicalRay := by
  rcases N11_4Rdp.ray_of h with rfl | rfl | ⟨s, hs⟩
  · exact ⟨.left, N14_1.pole_mem_closure_ray _⟩
  · exact ⟨.left, N14_1.zero_mem_closure_ray _⟩
  · exact ⟨s, subset_closure hs⟩

theorem near_shrink {d : ℝ} {p : Sph} (h : p ∈ J.e.near d) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) ∈ J.e.near d := by
  have h1 := (mem_near J).1 h
  refine (mem_near J).2 ⟨(rad_shrink J p hr.1).2, ?_⟩
  rw [(rad_shrink J p hr.1).1]
  have h0 : 0 ≤ rad J p := norm_nonneg _
  exact (mul_le_of_le_one_left h0 hr.2.le).trans_lt h1.2

theorem core_conn (J : Junction) : IsPreconnected (core J) := by
  refine star_conn J (fun p hp => ?_) (end_core J)
  rcases hp with hp | hp
  · have hf := ((mem_near J).1 hp.2).1
    exact ⟨hf, fun r hr => Or.inl ⟨cl_shrink J hp.1 hf hr.1, near_shrink hp.2 hr⟩⟩
  · have hf := ((mem_near J).1 hp.2).1
    obtain ⟨t, ht⟩ := line_ray hp.1
    refine ⟨hf, fun r hr => Or.inr ⟨?_, near_shrink hp.2 hr⟩⟩
    have h1 := N11_4Tfa.ray_shrink J ht hf hr.1
    exact ⟨N5_2Fin.ray_closure_half t h1, fun k => N11_4Tfa.half_no_ray k h1⟩

/-- **From a point of a curve in the closed half plane** one comes along the curve to the line or to its end. -/
theorem to_line (r : Curve) {u : ℝ} (hu : u ∈ I) (h : r.run u ∈ closure half) :
    ∃ v ∈ Icc u 1, (∀ w ∈ Icc u v, r.run w ∈ closure half) ∧ (r.run v ∉ half ∨ v = 1) := by
  by_cases k : ∀ w ∈ Icc u 1, r.run w ∈ closure half
  · exact ⟨1, ⟨hu.2, le_rfl⟩, k, Or.inr rfl⟩
  · push Not at k
    obtain ⟨w₀, hw₀, k⟩ := k
    have hc := N11_3Fin.run_cont r
    set A : Set ℝ := {w | w ∈ Icc u 1 ∧ r.run w ∉ closure half} with hA
    have hAb : BddBelow A := ⟨u, fun w hw => hw.1.1⟩
    have hAn : A.Nonempty := ⟨w₀, hw₀, k⟩
    set v := sInf A with hv
    have h1 : u ≤ v := le_csInf hAn fun w hw => hw.1.1
    have h2 : v ≤ 1 := (csInf_le hAb ⟨hw₀, k⟩).trans hw₀.2
    have bef : ∀ w ∈ Ico u v, r.run w ∈ closure half := fun w hw => by
      by_contra q
      exact absurd (csInf_le hAb ⟨⟨hw.1, hw.2.le.trans h2⟩, q⟩) (not_le.2 hw.2)
    have hvI : v ∈ I := ⟨hu.1.trans h1, h2⟩
    have hvc : r.run v ∈ closure half := by
      rcases h1.eq_or_lt with e | e
      · rw [← e]; exact h
      · have hw : ContinuousWithinAt r.run (Ico u v) v := (hc v hvI).mono fun w hw => ⟨hu.1.trans hw.1, hw.2.le.trans h2⟩
        have hs : r.run '' Ico u v ⊆ closure half := by rintro _ ⟨w, hw, rfl⟩; exact bef w hw
        refine closure_minimal hs isClosed_closure (hw.mem_closure_image ?_)
        rw [closure_Ico e.ne]; exact ⟨h1, le_rfl⟩
    refine ⟨v, ⟨h1, h2⟩, fun w hw => ?_, Or.inl fun q => ?_⟩
    · rcases hw.2.eq_or_lt with rfl | h'
      · exact hvc
      · exact bef w ⟨hw.1, h'⟩
    · have hn : r.run ⁻¹' half ∈ 𝓝[I] v := hc v hvI (half_open.mem_nhds q)
      obtain ⟨ε, e0, hε⟩ := Metric.mem_nhdsWithin_iff.1 hn
      obtain ⟨w, hw, hwε⟩ := exists_lt_of_csInf_lt hAn (show sInf A < v + ε by rw [← hv]; linarith)
      have hvw : v ≤ w := csInf_le hAb hw
      refine hw.2 (subset_closure (hε ⟨?_, ⟨hu.1.trans hw.1.1, hw.1.2⟩⟩))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith

/-- The ways through a tube, in base coordinates. -/
def wys (J : Junction) (A : ArcLabel) (m : ℝ) : Set Sph :=
  dl J.e m '' (closure half ∩ ⋃ r ∈ {r : Curve | r.start ∈ A.B.v ∧ A.broad.follows r ∧ A.B.exterior r.rev}, r.trace)

theorem wys_conn (hJ : J.OK) {A : ArcLabel} {n m : ℝ} (hT : Through A.broad J.e J.L n) (hn : 6 * J.L ≤ (n - 1) * J.L + m) (hm : 0 ≤ m) :
    IsPreconnected (core J ∪ wys J A m) := by
  have hL := hJ.pos
  refine isPreconnected_of_forall (endPt J) fun p hp => ?_
  rcases hp with hp | ⟨q, ⟨hq, h⟩, rfl⟩
  · exact ⟨core J, subset_union_left, end_core J, hp, core_conn J⟩
  · obtain ⟨r, hr, u, hu, rfl⟩ := mem_iUnion₂.1 h
    obtain ⟨v, hv, h1, h2⟩ := to_line r hu hq
    have hvI : v ∈ I := ⟨hu.1.trans hv.1, hv.2⟩
    have hvc : dl J.e m (r.run v) ∈ core J := by
      have hc := h1 v ⟨hv.1, le_rfl⟩
      rcases h2 with h2 | rfl
      · obtain ⟨k, hk, h3⟩ := follows_mem hr.2.1 (mem_image_of_mem r.run hvI)
        exact Or.inr ⟨⟨dl_cl.2 hc, fun k => h2 (dl_half.1 k)⟩, dl_near.2 (N11_4Rdn.near_mono (by linarith) (hT.banks k hk ⟨h3, hc⟩))⟩
      · obtain ⟨t, ht, -, h3⟩ := hT.ends.2.2.2 r hr.2.1
        exact Or.inl ⟨dl_cl.2 hc, dl_near.2 (N11_4Rdn.near_mono (by linarith) (h3 (mem_image_of_mem _ ⟨ht.2, le_rfl⟩)))⟩
    have hs : dl J.e m '' (r.run '' Icc u v) ⊆ wys J A m := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact mem_image_of_mem _ ⟨h1 w hw, mem_iUnion₂.2 ⟨r, hr, w, ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩, rfl⟩⟩
    refine ⟨core J ∪ dl J.e m '' (r.run '' Icc u v), union_subset_union_right _ hs, Or.inl (end_core J), Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl, hv.1⟩)), ?_⟩
    exact (core_conn J).union _ hvc (mem_image_of_mem _ (mem_image_of_mem _ ⟨hv.1, le_rfl⟩))
      ((N11_4Sra.run_conn r hu.1 hv.2).image _ (dl_cont _ _).continuousOn)

theorem vmid_conn {B : EndBox} (hB : B.valid) : IsPreconnected (vMid B) := by
  have hc : Convex ℝ {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} := by
    intro z hz w hw a b ha hb hab
    obtain ⟨-, z4, z5⟩ := hz
    obtain ⟨-, w4, w5⟩ := hw
    rw [abs_le] at z5 w5
    have e1 : (a • z + b • w).re = 0 := by simp [z4, w4]
    have e2 : (a • z + b • w).im = a * z.im + b * w.im := by simp
    have e3 : |(a • z + b • w).im| ≤ 1 := by rw [e2, abs_le]; constructor <;> nlinarith
    exact ⟨⟨⟨by rw [e1]; norm_num, by rw [e1]; norm_num⟩, e3.trans (by norm_num)⟩, e1, e3⟩
  exact hc.isPreconnected.image _ (hB.1.mono fun _ h => h.1)

/-- With the middle of `v`, when a way begins there. -/
theorem back_conn (hJ : J.OK) {A : ArcLabel} (hB : A.B.valid) {n m : ℝ} (hT : Through A.broad J.e J.L n) (hn : 6 * J.L ≤ (n - 1) * J.L + m) (hm : 0 ≤ m)
    (hw : ∃ r : Curve, r.start ∈ vMid A.B ∧ A.broad.follows r ∧ A.B.exterior r.rev) :
    IsPreconnected (core J ∪ dl J.e m '' (vMid A.B ∪ closure half ∩ ⋃ r ∈ {r : Curve | r.start ∈ A.B.v ∧ A.broad.follows r ∧ A.B.exterior r.rev}, r.trace)) := by
  obtain ⟨r, h1, h2, h3⟩ := hw
  have h4 : r.start ∈ A.B.v := by
    obtain ⟨z, hz, e⟩ := h1
    exact ⟨z, ⟨hz.1, hz.2.1⟩, e⟩
  have h5 : r.start ∈ closure half := subset_closure (hB.2.2 (image_mono (fun _ h => h.1) h1))
  have h6 : dl J.e m r.start ∈ wys J A m := mem_image_of_mem _ ⟨h5, mem_biUnion (show r ∈ {r : Curve | r.start ∈ A.B.v ∧ A.broad.follows r ∧ A.B.exterior r.rev} from ⟨h4, h2, h3⟩) (mem_image_of_mem r.run (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ I))⟩
  have := (wys_conn hJ hT hn hm).union (dl J.e m r.start) (Or.inr h6) (mem_image_of_mem _ h1) ((vmid_conn hB).image _ (dl_cont J.e m).continuousOn)
  convert this using 1
  rw [image_union, union_comm (dl J.e m '' vMid A.B), ← union_assoc]; rfl

/-- The routes of the middle. -/
theorem mid_start (hJ : J.OK) {x : Curve} (hx : x ∈ (J.mid J.i).K) (hy : ∀ t, Act J t → ((J.edge J.h t).K).Nonempty) :
    ∃ r : Curve, r.start ∈ vMid (J.A.mid J.i).B ∧ (J.A.mid J.i).broad.follows r ∧ (J.A.mid J.i).B.exterior r.rev := by
  classical
  have hb := hJ.models.midBox J.i
  let y : Side → Curve := fun t => if h : Act J t then (hy t h).choose else x
  obtain ⟨r, -, R, -⟩ := hJ.models.routed J.i J.h J.j J.a J.b hJ.fits x hx y fun t ht => by
    show (dite _ _ _ : Curve) ∈ _
    rw [dite_eq_left (show Act J t from ht)]; exact (hy t ht).choose_spec
  obtain ⟨-, c1, -, c3⟩ := hb.valid.2.2.2.2.2.2.2.1 x hx
  have hst : x.start ∈ vMid (J.A.mid J.i).B := by
    rw [← hb.box]
    obtain ⟨z, ⟨hz, z0⟩, e⟩ := c1
    obtain ⟨w, hw, e'⟩ := c3 (mem_image_of_mem x.run (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ I))
    have := hb.valid.1.2.1 hz hw.1.1 (e.trans e'.symm)
    exact ⟨z, ⟨hz, z0, by rw [this]; exact (le_of_lt hw.1.2)⟩, e⟩
  have hin : r.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | h0
    · have : r.run 0 = x.start := R.start
      rw [this]
      exact subset_closure ((hJ.valid.1 J.i).1.2.2 (image_mono (fun _ h => h.1) hst))
    · rcases hu.2.eq_or_lt with rfl | h1
      · have : r.run 1 = J.e.turn (pt 0) := R.finish
        rw [this]; exact N11_4Tfa.end_cl _
      · exact subset_closure (R.inside ⟨u, ⟨h0, h1⟩, rfl⟩)
  refine ⟨r, R.start ▸ hst, hJ.models.narrower J.i r ?_, R.out⟩
  obtain ⟨a, h1, h2⟩ := R.room
  have δ0 := hJ.models.pos
  refine ⟨a, h1, fun i hi z hz => h2 i hi z hz ⟨?_, hin (N46_1.part_trace_subset r _ _ hz)⟩⟩
  show sdist z z < J.δ
  rw [N1_2.sdist_self]; exact δ0

/-- **The hull is connected.** -/
theorem hull_conn (hJ : J.OK) {x : Curve} (hx : x ∈ (J.mid J.i).K) (hy : ∀ t, Act J t → ((J.edge J.h t).K).Nonempty) (hg : ∀ t, Act J t → N11_4Tfa.Go J t) :
    IsPreconnected (Hu J) := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  obtain ⟨a0, a1⟩ := aa_mem hJ
  have h1 : IsPreconnected (core J ∪ wayBack J (J.box .redraw)) :=
    back_conn hJ (hJ.valid.1 J.i).1 (hJ.models.midThrough J.i).1 (m := J.a * J.L) (by linarith) a0 (mid_start hJ hx hy)
  have h2 : ∀ t, Act J t → IsPreconnected (core J ∪ wayBack J (J.edgePiece t)) := fun t ht => by
    obtain ⟨r, hr, hs⟩ := hg t ht
    exact back_conn hJ (hJ.valid.2.1 J.h t ht).1 (hJ.models.edgeThrough J.h t ht) (m := mm J) (by linarith) m0 ⟨r, hs, hr.2.2.2.1, hr.2.2.2.2⟩
  have e : (closure half ∩ J.e.near (6 * J.L) ∪ (closure half \ half) ∩ J.e.near (-(9 / 2 * J.L)) ∪ wayBack J (J.box .redraw) ∪
      ⋃ t, ⋃ Q ∈ J.flank .redraw t, wayBack J Q) = ⋃₀ insert (core J ∪ wayBack J (J.box .redraw)) {T | ∃ t, Act J t ∧ T = core J ∪ wayBack J (J.edgePiece t)} := by
    ext q
    constructor
    · rintro (h | h)
      · exact ⟨_, Or.inl rfl, h⟩
      · obtain ⟨t, h⟩ := mem_iUnion.1 h
        obtain ⟨Q, hQ, h⟩ := mem_iUnion₂.1 h
        by_cases ht : Act J t
        · rw [N11_4Tfa.flank_some ht] at hQ
          obtain rfl := Option.some_injective _ hQ
          exact ⟨_, Or.inr ⟨t, ht, rfl⟩, Or.inr h⟩
        · rw [N11_4Tfa.flank_none (not_not.1 ht)] at hQ
          exact absurd hQ (Option.some_ne_none Q).symm
    · rintro ⟨_, rfl | ⟨t, ht, rfl⟩, h⟩
      · exact Or.inl h
      · rcases h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨_, N11_4Tfa.flank_some ht, h⟩⟩)
  refine IsPreconnected.closure ?_
  rw [e]
  refine isPreconnected_sUnion (endPt J) _ ?_ ?_
  · rintro _ (rfl | ⟨t, -, rfl⟩) <;> exact Or.inl (end_core J)
  · rintro _ (rfl | ⟨t, ht, rfl⟩)
    exacts [h1, h2 t ht]

end IGBlueprint.Lib.N11_4Tge
