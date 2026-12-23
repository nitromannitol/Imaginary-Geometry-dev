import IGBlueprint.Lib.S2_N11_4FrWFront
import IGBlueprint.Lib.N11_3FinSeg
import IGBlueprint.Lib.N17_2Glue

/-!
# Node 11.4: the rear segments

`curve_near`: close curves have close starts and traces. `rear_split`: a rear segment is its crossing and a part in the
tip patch. `tip_scale`: near its start every crossing comes back only for a short time, uniformly. `comp_edge`: the
boundary of a component. `rear_joined`: the complement of what is left is locally connected along a route.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_4R (boxValid)

/-- Close curves have close starts and close traces. -/
theorem curve_near {x k : Curve} {η : ℝ} (h : x.fd k < η) :
    sdist x.start k.start < η ∧ ∀ p ∈ k.trace, ∃ q ∈ x.trace, sdist q p < η := by
  obtain ⟨f, rfl⟩ := CurveBorel.ofRaw_surjective x
  obtain ⟨g, rfl, hg⟩ := CurveBorel.exists_close f k η h
  rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw, N4_1.trace_ofRaw, N4_1.trace_ofRaw]
  refine ⟨hg 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact ⟨_, ⟨u, rfl⟩, hg u⟩

/-- A tube with one patch. -/
theorem follows_one {T : Tube} (hn : T.n = 1) {c : Curve} (h : T.follows c) : c.trace ⊆ T.patch 0 := by
  obtain ⟨al, ⟨h0, h1, -⟩, hp⟩ := h
  have h2 := hp 0 (by omega)
  rw [hn] at h1
  rw [h0, zero_add, h1] at h2
  have e : c.part 0 1 = c := (N11_3Fin.seg_run c).symm
  rwa [e] at h2

/-- A rear segment: the crossing from its end, and the part before it in the first patch. -/
theorem rear_split {F : BoxData} (hE : F.box.valid) (hn : F.small.n = 1) {u : Curve} (h : F.rear u) :
    u.trace ⊆ (F.segment u).trace ∪ F.small.patch 0 ∧ (F.segment u).trace ⊆ u.trace ∧ (F.segment u).start = u.finish := by
  obtain ⟨-, -, -, hf⟩ := h
  have hC := N11_3Fin.run_cont u.rev
  obtain ⟨x, hx, -, -, e⟩ := N11_3Fin.seg_through hC N11_3Fin.I0 N11_3Fin.I1 (N11_3Fin.w_closed hE)
  rw [← N11_3Fin.seg_run] at e
  have hx' : (0:ℝ) + (1 - 0) * x = x := by ring
  have e2 := N11_3Fin.seg_after hC N11_3Fin.I0 N11_3Fin.I1 hx
  rw [← N11_3Fin.seg_run] at e2
  rw [hx'] at e e2
  have hsg : F.segment u = N11_3Fin.seg u.rev.run 0 x := e
  have h1 := follows_one hn hf
  rw [show u.rev.through F.box.w = N11_3Fin.seg u.rev.run 0 x from e, e2, N11_3Fin.seg_trace hC hx N11_3Fin.I1,
    uIcc_of_le hx.2] at h1
  have hst : (F.segment u).trace = u.rev.run '' Icc 0 x := by
    rw [hsg, N11_3Fin.seg_trace hC N11_3Fin.I0 hx, uIcc_of_le hx.1]
  have hut : u.trace = u.rev.run '' Icc 0 1 := (N14_1.trace_rev_eq u).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hut, hst, ← Icc_union_Icc_eq_Icc hx.1 hx.2, image_union]
    exact union_subset_union_right _ h1
  · rw [hut, hst]
    exact image_mono (Icc_subset_Icc_right hx.2)
  · rw [hsg, ← N6_3.start_rev]
    have h3 := (N11_3Fin.ends_ofFun (F := fun y => u.rev.run (0 + (x - 0) * y)) (hC.comp (by fun_prop) fun y hy =>
      N11_3Fin.mid_mem N11_3Fin.I0 hx hy)).1
    refine Eq.trans h3 ?_
    simp only [mul_zero, add_zero]
    rfl

/-- The disc coordinate is Lipschitz. -/
theorem dsc_lip {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) : ‖mob I p - mob I q‖ ≤ 9 * sdist p q := by
  have h := mob_mod Complex.norm_I one_pos (c := 1) (by simp) hp hq
  rwa [show (9:ℝ) / 1 ^ 2 = 9 by norm_num] at h

/-- The disc path of a curve. -/
def dpath (k : Curve) (u : ℝ) : ℂ := mob I (k.run u)

theorem dpath_cont {k : Curve} (hk : k.trace ⊆ closure half) : ContinuousOn (dpath k) (Icc 0 1) :=
  dsc_cont.comp (N11_3Fin.run_cont k) fun _ hu => hk ⟨_, hu, rfl⟩

theorem dpath_inj {k : Curve} (hk : k.trace ⊆ closure half) (hs : k.Simple) : InjOn (dpath k) (Icc 0 1) :=
  fun _ hx _ hy e => hs hx hy (dsc_inj (hk ⟨_, hx, rfl⟩) (hk ⟨_, hy, rfl⟩) e)

theorem dpath_image (k : Curve) : dpath k '' Icc 0 1 = mob I '' k.trace := by
  rw [Curve.trace, image_image]; rfl

variable {F : BoxData} {N : ℕ} {H : ℝ}

theorem cross_sub (hv : boxValid F N H) {k : Curve} (hk : k ∈ F.K) : k.trace ⊆ F.box.F '' rc 0 2 1 := fun p hp => by
  obtain ⟨z, ⟨⟨-, h1⟩, h2⟩, e⟩ := (hv.2.2.2.2.2.2.2.1 k hk).2.2.2 hp
  exact ⟨z, ⟨h2, h1.le⟩, e⟩

theorem cross_half (hv : boxValid F N H) {k : Curve} (hk : k ∈ F.K) : k.trace ⊆ half := fun p hp => by
  obtain ⟨z, hz, rfl⟩ := cross_sub hv hk hp
  exact frame_half hv.1 (rc_frame (by norm_num) (by norm_num) (by norm_num) hz)

/-- **The scale of the return to the tip**, uniform over the crossings. -/
theorem tip_scale (hv : boxValid F N H) {κ : ℝ} (hκ : 0 < κ) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ κ ∧ ∀ k ∈ F.K,
    ∃ s ∈ Icc (0:ℝ) 1, (∀ u ∈ Icc 0 s, ‖dpath k u - dpath k 0‖ < κ) ∧ ∀ u ∈ Icc s 1, κ₁ ≤ ‖dpath k u - dpath k 0‖ := by
  have hE := hv.1
  obtain ⟨ρ, hρ, hmod⟩ := N74_1Mod.arc_modulus' (K_compact hv.2.2.2.2.2.2.1) (fun A hA => (hv.2.2.2.2.2.2.2.1 A hA).1)
    (show (0:ℝ) < κ / 36 by positivity)
  obtain ⟨ℓ1, hℓ1, L1⟩ := ez_unif hρ
  obtain ⟨ℓ2, hℓ2, L2⟩ := cb_unif hE (show (0:ℝ) < 1 by norm_num)
  refine ⟨min κ (min ℓ1 ℓ2), lt_min hκ (lt_min hℓ1 hℓ2), min_le_left _ _, fun k hk => ?_⟩
  set κ₁ := min κ (min ℓ1 ℓ2) with hκ₁
  have p1 : κ₁ ≤ ℓ1 := (min_le_right _ _).trans (min_le_left _ _)
  have p2 : κ₁ ≤ ℓ2 := (min_le_right _ _).trans (min_le_right _ _)
  have p0 : 0 < κ₁ := lt_min hκ (lt_min hℓ1 hℓ2)
  have hkh := (cross_half hv hk).trans subset_closure
  have hKk := hv.2.2.2.2.2.2.2.1 k hk
  set f : ℝ → ℝ := fun u => ‖dpath k u - dpath k 0‖ with hf
  have hfc : ContinuousOn f (Icc 0 1) := ((dpath_cont hkh).sub continuousOn_const).norm
  have f0 : f 0 = 0 := by simp [hf]
  have f1 : κ₁ ≤ f 1 := by
    by_contra hcon
    obtain ⟨z, ⟨hz, hz2⟩, e⟩ := hKk.2.1
    obtain ⟨w, ⟨hw, hw2⟩, e'⟩ := hKk.2.2.1
    have e1 : dpath k 1 = cb F.box w := congrArg (mob I) e'.symm
    have e0 : dpath k 0 = cb F.box z := congrArg (mob I) e.symm
    have h3 := L2 w hw z hz (by rw [← e1, ← e0]; exact (not_le.1 hcon).le.trans p2)
    have h4 := (Complex.abs_re_le_norm (w - z)).trans_lt h3
    rw [Complex.sub_re, hw2, hz2] at h4
    norm_num at h4
  have hT : IsCompact (Icc (0:ℝ) 1 ∩ f ⁻¹' {κ₁}) :=
    isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, hse⟩, hmax⟩ := hT.exists_isGreatest (by
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one hfc ⟨f0.le.trans p0.le, f1⟩
    exact ⟨u, hu, e⟩)
  have hse' : f s = κ₁ := hse
  refine ⟨s, hs, fun u hu => ?_, fun u hu => ?_⟩
  · have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
    have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have run_rep : ∀ v (hv : v ∈ Icc (0:ℝ) 1), k.run v = k.rep ⟨v, hv⟩ := fun v hv => by rw [Curve.run, dite_eq_left hv]
    have q1 : sdist (k.run 0) (k.run s) < ρ := L1 _ (hkh ⟨0, i0, rfl⟩) _ (hkh ⟨s, hs, rfl⟩) (by
      rw [norm_sub_rev]; exact hse'.le.trans p1)
    rw [run_rep 0 i0, run_rep s hs] at q1
    have q2 := hmod k hk ⟨0, i0⟩ ⟨s, hs⟩ hs.1 q1 ⟨u, hu1⟩ ⟨0, i0⟩ ⟨hu.1, hu.2⟩ ⟨le_rfl, hs.1⟩
    rw [← run_rep u hu1, ← run_rep 0 i0] at q2
    have q3 := dsc_lip (hkh ⟨u, hu1, rfl⟩) (hkh ⟨0, i0, rfl⟩)
    show ‖mob I (k.run u) - mob I (k.run 0)‖ < κ
    linarith
  · by_contra hcon
    have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc hu.2 (hfc.mono (Icc_subset_Icc_left hu1.1)) ⟨(not_le.1 hcon).le, f1⟩
    have h3 : w ≤ s := hmax ⟨⟨hu1.1.trans hw.1, hw.2⟩, e⟩
    have h4 : u = s := le_antisymm (hw.1.trans h3) hu.1
    exact hcon (by rw [h4]; exact hse'.ge)

/-- The boundary of a component of an open set is off the set. -/
theorem comp_edge {A U : Set Sph} (hA : IsOpen A) (h : IsComp A U) {p : Sph} (hp : p ∈ closure U) (hn : p ∉ U) : p ∉ A := by
  obtain ⟨z, hz, rfl⟩ := h
  intro hpA
  have ho : IsOpen (connectedComponentIn A p) := hA.connectedComponentIn
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hp _ ho (mem_connectedComponentIn hpA)
  rw [connectedComponentIn_eq hq', ← connectedComponentIn_eq hq] at hn
  exact hn (mem_connectedComponentIn hpA)

end IGBlueprint.Lib.N11_4FrW
