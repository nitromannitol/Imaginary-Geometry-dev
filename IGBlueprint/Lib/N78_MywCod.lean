import IGBlueprint.Lib.N78_MywCap

/-!
# Node 78.1, `HeadStep`: the code of the capacity stop

`code`: the curves for which `K` reaches the capacity `s` at their end, not before, are a code. `mem_code`: a curve `y` whose initial pieces, with `c₀`, are the
initial pieces of a ray `B`, is in the code when its end is at the capacity time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N78_Myw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N77_5RayCode (cap measurable_cap cap_eq capacity_mono)

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

variable {f : Sph → Sph} {c₀ : Curve} (h : Fits f c₀)
include h

/-- `K y` has a point other than `0`. -/
def NT (y : Curve) : Prop := (∃ z ∈ (K₀ h : Set ℂ), z ≠ 0) ∨ ∃ n, value (f (y.run (qq n))) ≠ 0

theorem nt_iff {y : Curve} (hy : Ok f y) : NT h y ↔ ∃ z ∈ (Kf h y : Set ℂ), z ≠ 0 := by
  rw [Kf_coe h hy]
  constructor
  · rintro (⟨z, hz, h0⟩ | ⟨n, hn⟩)
    · exact ⟨z, Or.inl hz, h0⟩
    · exact ⟨_, Or.inr ⟨_, qq_mem n, rfl⟩, hn⟩
  · rintro ⟨z, hz | ⟨t, ht, rfl⟩, h0⟩
    · exact Or.inl ⟨z, hz, h0⟩
    · by_contra hc
      rw [NT, not_or] at hc
      exact h0 (qq_closed (ok_cont h hy) (isClosed_singleton (x := (0 : ℂ))) (fun n => not_not.1 fun k => hc.2 ⟨n, k⟩) t ht)

theorem nt_meas : MeasurableSet {y | NT h y} := by
  have e : {y | NT h y} = {_y | ∃ z ∈ (K₀ h : Set ℂ), z ≠ 0} ∪ ⋃ n, {y : Curve | value (f (y.run (qq n))) ≠ 0} := by
    ext y; simp [NT]
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun n => ?_)
  exact (N1_1.measurable_value.comp (h.meas.comp (N10_9Fin.measurable_run (qq n)))) (measurableSet_singleton _).compl

theorem zero_mem {y : Curve} (hy : Ok f y) : (0 : ℂ) ∈ (Kf h y : Set ℂ) := by
  rw [Kf_coe h hy]
  refine Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  show value (c₀.start) = 0
  rw [h.start]; rfl

theorem hull {y : Curve} (hy : Ok f y) (h0 : y.run 0 = pt 0) (hn : NT h y) : Kf h y ∈ N23_1.ExteriorHull := by
  obtain ⟨h1, -⟩ := (ok_iff h).1 hy
  obtain ⟨z, hz, hz0⟩ := (nt_iff h hy).1 hn
  refine hull_of_paths (G := c₀.run) (G' := fun t => f (y.run t)) (N17_2Window.continuous_run c₀).continuousOn
    (h.cont.comp (N17_2Window.continuous_run y).continuousOn fun t ht => h1 ⟨t, ht, rfl⟩) ?_ ?_ (zero_mem h hy)
    ⟨pt 0, ⟨0, zero_mem h hy, rfl⟩, pt z, ⟨z, hz, rfl⟩, fun e => hz0 (OnePoint.coe_injective e).symm⟩
  · show c₀.finish = f (y.run 0)
    rw [h0, h.fin]
  · rw [Kf_pt h hy, Curve.trace, Curve.trace, image_image]

/-- The curves for which the capacity `s` is reached at the end, not before. -/
def Dc (s : ℝ) : Set (Unit × Curve) :=
  {z | Ok f z.2 ∧ z.2.run 0 = pt 0 ∧ 0 < N1_1.Lc z.2 ∧ NT h z.2 ∧ s ≤ cap (Kf h z.2) ∧ ∀ n, qq n ∈ Ioo (0 : ℝ) 1 → cap (Kf h (z.2.part 0 (qq n))) < s}

omit h in
theorem part_run0 {y : Curve} {r : ℝ} : (y.part 0 r).run 0 = y.run 0 := N60_4Fin.part_start y 0 r

omit h in
theorem part_sub {y : Curve} {r : ℝ} (hr : r ∈ I) : (y.part 0 r).trace = y.run '' Icc 0 r := N15_1.trace_part _ le_rfl hr.1 hr.2

theorem ok_part {y : Curve} (hy : Ok f y) {r : ℝ} (hr : r ∈ I) : Ok f (y.part 0 r) := by
  obtain ⟨h1, h2⟩ := (ok_iff h).1 hy
  have hs : (y.part 0 r).trace ⊆ y.trace := by rw [part_sub hr]; exact image_mono (Icc_subset_Icc_right hr.2)
  exact (ok_iff h).2 ⟨hs.trans h1, fun hp => h2 (image_mono hs hp)⟩

theorem Kf_mono {y y' : Curve} (hy : Ok f y) (hy' : Ok f y') (hs : y.trace ⊆ y'.trace) : (Kf h y : Set ℂ) ⊆ Kf h y' := by
  rw [← image_subset_image_iff (f := pt) OnePoint.coe_injective, Kf_pt h hy, Kf_pt h hy']
  exact union_subset_union_right _ (image_mono hs)

theorem code (s : ℝ) : Code (Dc h s) := by
  refine ⟨?_, fun z hz => hz.2.2.1, ?_⟩
  · have m : MeasurableSet {y : Curve | Ok f y ∧ y.run 0 = pt 0 ∧ 0 < N1_1.Lc y ∧ NT h y ∧ s ≤ cap (Kf h y) ∧
        ∀ n, qq n ∈ Ioo (0 : ℝ) 1 → cap (Kf h (y.part 0 (qq n))) < s} := by
      have mk : Measurable fun y => cap (Kf h y) := measurable_cap.comp (Kf_meas h)
      have m1 : MeasurableSet {y : Curve | ∀ n, qq n ∈ Ioo (0 : ℝ) 1 → cap (Kf h (y.part 0 (qq n))) < s} := by
        rw [show {y : Curve | ∀ n, qq n ∈ Ioo (0 : ℝ) 1 → cap (Kf h (y.part 0 (qq n))) < s} =
          ⋂ n, ⋂ _ : qq n ∈ Ioo (0 : ℝ) 1, {y : Curve | cap (Kf h (y.part 0 (qq n))) < s} by ext y; simp only [mem_iInter]; rfl]
        refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
        have m2 : Measurable fun y : Curve => y.part 0 (qq n) :=
          CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
        exact measurableSet_lt (mk.comp m2) measurable_const
      exact (ok_meas h.meas).inter (((N10_9Fin.measurable_run 0) (measurableSet_singleton _)).inter
        ((measurableSet_lt measurable_const N1_1.measurable_Lc).inter ((nt_meas h).inter ((measurableSet_le measurable_const mk).inter m1))))
    exact measurable_snd m
  · rintro u y y' ⟨a1, a2, a3, a4, a5, -⟩ ⟨b1, b2, b3, b4, -, b6⟩ ⟨t, ht, rfl⟩
    by_contra hne
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne ht.2 fun e => hne ?_
      subst e
      exact N60_4Fin.part_all y'
    obtain ⟨n, hn⟩ := qq_dense (isOpen_Ioo (a := t) (b := (1 : ℝ))) (by
      refine ⟨(t + 1) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith [ht.1], by linarith⟩⟩)
    have hnI := qq_mem n
    have c1 := ok_part h b1 hnI
    have hs : (y'.part 0 t).trace ⊆ (y'.part 0 (qq n)).trace := by
      rw [part_sub ht, part_sub hnI]; exact image_mono (Icc_subset_Icc_right hn.1.le)
    have c2 := Kf_mono h a1 c1 hs
    have c3 : NT h (y'.part 0 (qq n)) := by
      obtain ⟨z, hz, h0⟩ := (nt_iff h a1).1 a4
      exact (nt_iff h c1).2 ⟨z, c2 hz, h0⟩
    have e1 := hull h a1 a2 a4
    have e2 := hull h c1 (part_run0.trans b2) c3
    have h3 := b6 n ⟨ht.1.trans_lt hn.1, hn.2⟩
    have h4 := capacity_mono e1 e2 c2
    rw [← cap_eq e1, ← cap_eq e2] at h4
    linarith

/-- The capacity of a piece of a ray. -/
theorem cap_piece {B : Curve} (hp : B ∈ properCurves) (hg : stubGeometry B) {y : Curve} (hy : Ok f y) {s : ℝ}
    (e : c₀.trace ∪ f '' y.trace = (B.part 0 ((coordinateRay B).capTime B s)).trace) : cap (Kf h y) = s := by
  obtain ⟨h1, h2⟩ := cap_prefix hp hg (K := Kf h y) (by rw [Kf_pt h hy, e])
  rw [cap_eq h1, h2]

omit h in
/-- Every inner time is a capacity time. -/
theorem time_cap {B : Curve} (hg : stubGeometry B) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ s, (coordinateRay B).capTime B s = t := by
  obtain ⟨-, -, -, -, hcont, hbot, htop, -⟩ := hg
  obtain ⟨s1, h2⟩ := ((hbot.eventually (gt_mem_nhds ht.1)).exists)
  obtain ⟨s2, h3⟩ := ((htop.eventually (lt_mem_nhds ht.2)).exists)
  obtain ⟨s', -, hs'⟩ := intermediate_value_uIcc (a := s1) (b := s2) hcont.continuousOn (Icc_subset_uIcc ⟨h2.le, h3.le⟩)
  exact ⟨s', hs'⟩

theorem mem_code {B : Curve} (hp : B ∈ properCurves) (hg : stubGeometry B) {y : Curve} {s : ℝ} (h0 : y.run 0 = pt 0) (hL : 0 < N1_1.Lc y)
    (hh : y.trace ⊆ closure half) {θ : ℝ → ℝ} (hθ : ∀ r ∈ Ioc (0 : ℝ) 1, θ r ∈ Ioo (0 : ℝ) 1 ∧ c₀.trace ∪ f '' (y.run '' Icc 0 r) = (B.part 0 (θ r)).trace)
    (hm : ∀ r ∈ Ioo (0 : ℝ) 1, θ r < θ 1) (h1 : θ 1 = (coordinateRay B).capTime B s) : ((), y) ∈ Dc h s := by
  obtain ⟨t1, e1⟩ := hθ 1 ⟨zero_lt_one, le_rfl⟩
  have tr : (B.part 0 (θ 1)).trace = B.run '' Icc 0 (θ 1) := part_sub (Ioo_subset_Icc_self t1)
  have hpole : pole ∉ (B.part 0 (θ 1)).trace := by
    rw [tr]
    rintro ⟨t, ht, e⟩
    rcases ht.1.eq_or_lt with rfl | h2
    · exact OnePoint.coe_ne_infty (0 : ℂ) (hp.1.symm.trans e)
    · exact (proper_open hp ⟨h2, ht.2.trans_lt t1.2⟩).1 e
  have hy : Ok f y := (ok_iff h).2 ⟨hh, fun k => hpole (e1 ▸ Or.inr k)⟩
  have hc : cap (Kf h y) = s := cap_piece h hp hg hy (by rw [← h1]; exact e1)
  refine ⟨hy, h0, hL, (nt_iff h hy).2 ?_, hc.ge, fun n hn => ?_⟩
  · have hm1 : B.run (θ 1) ∈ pt '' (Kf h y : Set ℂ) := by
      rw [Kf_pt h hy, show y.trace = y.run '' Icc 0 1 from rfl, e1, tr]; exact ⟨_, ⟨t1.1.le, le_rfl⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := hm1
    exact ⟨z, hz, fun h2 => (proper_open hp t1).2 (by rw [← e, h2])⟩
  · obtain ⟨t2, e2⟩ := hθ (qq n) ⟨hn.1, hn.2.le⟩
    obtain ⟨s', hs'⟩ := time_cap hg t2
    have hr := Ioo_subset_Icc_self hn
    rw [cap_piece h hp hg (ok_part h hy hr) (s := s') (by rw [hs', part_sub hr]; exact e2)]
    have h3 := hm _ hn
    rw [← hs', h1] at h3
    exact hg.2.2.2.1.lt_iff_lt.1 h3

end IGBlueprint.Lib.N78_Myw
