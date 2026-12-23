import IGBlueprint.Lib.N56_8FinPla
import IGBlueprint.Lib.N56_8FinArcB
import IGBlueprint.Lib.N40_3FinRetPln
import IGBlueprint.Lib.N28_4FinDimD

/-!
# Node 56.8: contacts of two rays of one plane field

`planeStep`: at each common point of two rays of one plane field, at variance two, `Ans` holds. The contact rule comes from 27.5, the
gate pairs from `fresh_gboxes`, the dimension of a common arc from `ae_arc_ge`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {k θ φ : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **The rule and small gate pairs at fresh contacts of two samples.** After `N40_3Fin.ae_fresh_box`. -/
theorem ae_fresh_gbox (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ φ : ℝ) {z w : ℂ} {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence)
    (hT : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) w φ id T)
    (hT' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F φ w h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t,
      (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t →
        ∃ (O : Window) (H : Fld O), LocalRule k (fun _ => univ) H
          (Passage.fromRay ⊤ z (S h) (sd k) θ 0) (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t ∧
            GBoxRule k (gateTest k) (Passage.fromRay ⊤ z (S h) (sd k) θ 0)
              (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ h ∂plaw (sd k),
      let q := TopologicalSpace.denseSeq ℂ m
      z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) → w ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := Passage.fromRay ⊤ z (S h) (sd k) θ 0
        let B := Passage.fromRay ⊤ w (T h) (sd k) φ 0
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked ⊤ (S h) s 0 → (discSheet w q M).marked ⊤ (T h) t 0 →
          LocalRule k (fun _ => univ) (restrictField (ballWin q (1 / ((n : ℝ) + 1))) h) A B s t ∧
            GBoxRule k (gateTest k) A B s t := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hz : z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) ∧ w ∉ Metric.ball q (1 / ((n : ℝ) + 1))
    · have ha : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ id S (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet z q N) := ⟨good hk, rfl, fits_plane hk, hid, hS, le_top,
            discSheet_over hρ hz.1 N⟩
      have hb : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) φ id T (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet w q M) := ⟨good hk, rfl, fits_plane hk, hid, hT, le_top,
            discSheet_over hρ hz.2 M⟩
      have h1 := N29_12Fin.frozen27_5 (plaw (sd k)) k (ballWin q (1 / ((n : ℝ) + 1))) (.plane (sd k).r)
        (.plane (sd k).r) (sd k) (sd k) (discSheet z q N) (discSheet w q M) θ φ id id S T hk hprob
        ha hb (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial)
      have h2 := fresh_gboxes hk (plaw (sd k)) (ballWin q (1 / ((n : ℝ) + 1))) (.plane (sd k).r)
        (.plane (sd k).r) (sd k) (sd k) (discSheet z q N) (discSheet w q M) θ φ id id S T hprob
        ha hb _ (typical_gateTest hk)
      filter_upwards [h1, h2] with h h1 h7
      intro q' _ _ s t A B h2 h3 h4 h5
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) (sd k) (id h : PlaneField) =
          restrictField (ballWin q (1 / ((n : ℝ) + 1))) h := fun l => flow_field hk.1 l _ h
      have h6 := h1 ((e1 _).trans (e1 _).symm) 0 0 s t h2 h3 h4 h5
      exact ⟨(congrArg (fun H => LocalRule k (fun _ => univ) H A B s t) (e1 _)).mp h6,
        h7 ((e1 _).trans (e1 _).symm) 0 0 s t h2 h3 h4 h5⟩
    · exact ae_of_all _ fun h h1 h2 => absurd ⟨h1, h2⟩ hz
  simp only [← ae_all_iff] at key
  filter_upwards [key, hS', hT', ae_ray hk hF θ z, ae_ray hk hF φ w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy
    s t hfr
  have hst : ln F θ z h s = ln F φ w h t := by
    have e1 : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos s = ln F θ z h s := by
      rw [hi]; exact hx.pos_eq s
    have e2 : (Passage.fromRay ⊤ w (T h) (sd k) φ 0).pos t = ln F φ w h t := by
      rw [hj]; exact hy.pos_eq t
    rw [← e1, ← e2]; exact hfr.2.2
  set v := ln F θ z h s with hv
  have hvz : v ≠ z := hx.ne_seed s
  have hvw : v ≠ w := by rw [hst]; exact hy.ne_seed t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (dist v z) (dist v w) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvq : v ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_comm]; exact hq
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
      u ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h2 h3 => by
    rw [Metric.mem_ball] at h3 hvq
    have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
    linarith
  have hzb := hfar z (hn.trans_le (by linarith [min_le_left (dist v z) (dist v w)]))
  have hwb := hfar w (hn.trans_le (by linarith [min_le_right (dist v z) (dist v w)]))
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = ln F θ z h r := fun r => by
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ w (T h) (sd k) φ 0).pos r = ln F φ w h r := fun r => by
    rw [hj]; exact hy.pos_eq r
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) := by
    rw [ballWin, N25_2.points_ballWin]; exact hvq
  obtain ⟨N, hN⟩ := exists_marked hρ hzb hfx hsA
    (by rw [hfx.atPoint_eq (p := sd k) (θ := θ) (j := 0) hsA, hpa]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hfy htA
    (by rw [hfy.atPoint_eq (p := sd k) (θ := φ) (j := 0) htA, hpb, ← hst]; exact hmem) 0
  exact ⟨_, _, h1 m n N M hzb hwb s t hfr (by rw [hpa]; exact hmem) hN hM⟩


/-- **Contacts of two plane rays.** -/
theorem planeStep : PlaneStep := by
  intro F hF θ φ z w
  have hk := flowing_two
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF φ w
  have harc : ∀ᵐ y ∂entrance (sd 2), (∀ s s' : ℝ, s < s' → ENNReal.ofReal (1 + (sd 2).q / 8) ≤ dimH (y.1.η '' Icc s s')) ∧
      dimH (range y.1.η) ≤ ENNReal.ofReal (1 + (sd 2).q / 8) := by
    have hq : (sd 2).q < 4 := by show (2 : ℝ) < 4; norm_num
    have h1 := (ae_arc_ge (good hk) hq).and (ae_dimH_range (good hk) hq)
    rw [← N24_5.Closed.map_fst_entrance (good hk)] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  filter_upwards [ae_fresh_gbox hk hF θ φ hS hS' hT hT', hS', hT', ae_ray hk hF θ z,
    ae_ray hk hF φ w, ae_injective hk (by norm_num) hF θ z, ae_injective hk (by norm_num) hF φ w,
    ae_read (good hk) hF z (θ * (sd 2).σ) harc] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy i1 i2 ⟨a1, a2⟩ s t hst
  have hs : Fr (ln F θ z h) s := fr_of_ridge (hx.ridge z) (hx.ne_seed s) fun r hr => fun he => hr.ne (i1 he)
  have ht : Fr (ln F φ w h) t := fr_of_ridge (hy.ridge w) (hy.ne_seed t) fun r hr => fun he => hr.ne (i2 he)
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ z (S h) (sd 2) θ 0).pos r = ln F θ z h r := fun r => by
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ w (T h) (sd 2) φ 0).pos r = ln F φ w h r := fun r => by
    rw [hj]; exact hy.pos_eq r
  have hst' : (Passage.fromRay ⊤ z (S h) (sd 2) θ 0).pos s = (Passage.fromRay ⊤ w (T h) (sd 2) φ 0).pos t := by
    rw [hpa, hpb]; exact hst
  have hfr : (Passage.fromRay ⊤ z (S h) (sd 2) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd 2) φ 0) s t := by
    refine ⟨?_, ?_, hst'⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
  obtain ⟨O, H, hrule, hbox⟩ := h1 s t hfr
  have e1 : (Passage.fromRay ⊤ z (S h) (sd 2) θ 0).pos = ln F θ z h := funext hpa
  have e2 : (Passage.fromRay ⊤ w (T h) (sd 2) φ 0).pos = ln F φ w h := funext hpb
  have e3 : (Passage.fromRay ⊤ w (T h) (sd 2) φ 0).offset -
      (Passage.fromRay ⊤ z (S h) (sd 2) θ 0).offset = (θ - φ) * chi 2 := by
    change (-φ * chi 2 - (0 : ℤ) * (sd 2).r) - (-θ * chi 2 - (0 : ℤ) * (sd 2).r) = _
    push_cast; ring
  by_cases h0 : twoDistance (θ - φ) = 0
  · have hco := out_of_rule hfx.isPath hfy.isPath hsA htA hrule e3 h0
    rw [e1, e2] at hco
    refine ⟨by rw [h0]; exact lam_two_pos, ?_⟩
    rw [h0, N56_6Fin.contact_zero hk]
    have hd : ∀ A : Set ℝ, dimH (ln F θ z h '' A) = dimH ((ray F θ z h).η '' A) := fun A => by
      have : ln F θ z h '' A = (fun u : ℂ => u + z) '' ((ray F θ z h).η '' A) := by rw [image_image]; rfl
      rw [this]; exact (isometry_add_right z).dimH_image _
    refine ⟨⟨univ, univ_mem, univ, univ_mem, ?_⟩, fun I hI J hJ => ?_⟩
    · refine (dimH_mono inter_subset_left).trans ?_
      rw [hd, image_univ]; exact a2
    · obtain ⟨u, hu, σ, h2, h3⟩ := hco
      have hc : Tendsto σ (𝓝[≥] s) (𝓝 t) := by
        have h4 := h3.cont s ⟨le_rfl, hu.le⟩
        rw [ContinuousWithinAt, h2] at h4
        exact h4.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGE hu))
      have hN : I ∩ σ ⁻¹' J ∩ Icc s u ∈ 𝓝[≥] s := inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hI) (hc hJ)) (Icc_mem_nhdsGE hu)
      obtain ⟨s', hs', hN'⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hN
      refine (a1 s s' hs').trans ?_
      refine (hd (Icc s s')).symm.le.trans (dimH_mono ?_)
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨⟨m1, m2⟩, m3⟩ := hN' hr
      exact ⟨⟨r, m1, rfl⟩, σ r, m2, h3.pos r m3⟩
  · have h3 := ans_of_rule (fun _ => Subset.rfl) hfx.isPath hfy.isPath hsA htA hrule hbox e3 h0 hst'
    rwa [e1, e2] at h3

end IGBlueprint.Lib.N56_8Fin
