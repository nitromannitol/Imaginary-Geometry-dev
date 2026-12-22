import IGBlueprint.Lib.N40_3FinRetBox
import IGBlueprint.Lib.N29_11FinContact

/-!
# Node 40.3: common points of two rays of one plane field

`ae_bd`: at every common point of two ordinary rays whose angles differ by less than `π` the second ray crosses the first one,
or near this point the common points have at most the dimension of Miller and Wu. At fresh visits by 27.5 and the small gate
pairs of 52.1 (`ae_fresh_box`, after `N29_11Fin.ae_fresh_local2`); at repeated visits by fresh helpers (28.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N52_1Fin (BoxRule fineTest fresh_boxes typical_fine fineGates)

variable {k θ φ : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **The rule and small gate pairs at fresh contacts of two samples.** -/
theorem ae_fresh_box (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ φ : ℝ) {z w : ℂ} {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence)
    (hT : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) w φ id T)
    (hT' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F φ w h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t,
      (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t →
        ∃ (O : Window) (H : Fld O), LocalRule k (fun _ => univ) H
          (Passage.fromRay ⊤ z (S h) (sd k) θ 0) (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t ∧
            BoxRule k (fineTest k) (Passage.fromRay ⊤ z (S h) (sd k) θ 0)
              (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  -- all small sheets
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ h ∂plaw (sd k),
      let q := TopologicalSpace.denseSeq ℂ m
      z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) → w ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := Passage.fromRay ⊤ z (S h) (sd k) θ 0
        let B := Passage.fromRay ⊤ w (T h) (sd k) φ 0
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked ⊤ (S h) s 0 → (discSheet w q M).marked ⊤ (T h) t 0 →
          LocalRule k (fun _ => univ) (restrictField (ballWin q (1 / ((n : ℝ) + 1))) h) A B s t ∧
            BoxRule k (fineTest k) A B s t := by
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
      have h2 := fresh_boxes hk (plaw (sd k)) (ballWin q (1 / ((n : ℝ) + 1))) (.plane (sd k).r)
        (.plane (sd k).r) (sd k) (sd k) (discSheet z q N) (discSheet w q M) θ φ id id S T hprob
        ha hb _ (typical_fine (fineGates hk))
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
  -- a small disc around the contact point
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


/-- The number for two lines of angles `θ`, `φ`. -/
theorem abs_hd (hk : flowing k) : |hd k θ φ| = |θ - φ| * chi k := by
  unfold hd; rw [abs_mul, abs_of_pos (chi_pos' hk)]

/-- **The dichotomy at fresh contacts, in positions.** -/
theorem ae_fresh_bd (hk : flowing k) (hF : PlaneVersion (sd k) F)
    (h0 : 0 < |θ - φ|) (hπ : |θ - φ| < π) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, Fr (ln F θ z h) s → Fr (ln F φ w h) t →
      ln F θ z h s = ln F φ w h t → Bd (gd k (|θ - φ| * chi k)) (ln F θ z h) (ln F φ w h) s t := by
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF φ w
  filter_upwards [ae_fresh_box hk hF θ φ hS hS' hT hT', hS', hT', ae_ray hk hF θ z,
    ae_ray hk hF φ w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy s t hs ht hst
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
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule, hbox⟩ := h1 s t hfr
  have e1 : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h := funext hpa
  have e2 : (Passage.fromRay ⊤ w (T h) (sd k) φ 0).pos = ln F φ w h := funext hpb
  have e3 : (Passage.fromRay ⊤ w (T h) (sd k) φ 0).offset -
      (Passage.fromRay ⊤ z (S h) (sd k) θ 0).offset = hd k θ φ := by
    change (-φ * chi k - (0 : ℤ) * (sd k).r) - (-θ * chi k - (0 : ℤ) * (sd k).r) = _
    unfold hd; push_cast; ring
  have hχ := chi_pos' hk
  have h3 := bd_of_box (D := hd k θ φ) (fun _ => Subset.rfl) hk hfx.isPath hfy.isPath hsA htA hrule hbox e3
    (by rw [abs_hd hk]; positivity) (by rw [abs_hd hk]; exact mul_lt_mul_of_pos_right hπ hχ)
  rwa [e1, e2, abs_hd hk] at h3

/-- **The dichotomy at all common points.** -/
theorem ae_bd (hk : flowing k) (hF : PlaneVersion (sd k) F) (h0 : 0 < |θ - φ|) (hπ : |θ - φ| < π) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, ln F θ z h s = ln F φ w h t →
      Bd (gd k (|θ - φ| * chi k)) (ln F θ z h) (ln F φ w h) s t := by
  have h27 : N28_4Fin.Frozen27_5 := N29_12Fin.frozen27_5
  have h28 : N28_4Fin.Frozen28_2 := N28_2Proof.n28_2
  rcases le_or_gt k (8/3) with hk' | hk'
  · filter_upwards [ae_fresh_bd hk hF h0 hπ z w, ae_injective hk hk' hF θ z,
      ae_injective hk hk' hF φ w, ae_ray hk hF θ z, ae_ray hk hF φ w] with h h1 h2 h3 h4 h5 s t hst
    exact h1 s t (fr_of_ridge (h4.ridge z) (h4.ne_seed s) fun r hr => fun he => hr.ne (h2 he))
      (fr_of_ridge (h5.ridge w) (h5.ne_seed t) fun r hr => fun he => hr.ne (h3 he)) hst
  · have hc : (sd k).ρ < avoid (sd k).q := by
      rw [rho_flow]
      show 2 - k < k / 2 - 2
      linarith
    have hG := (graph28_3 h27 h28 hk).1
    have hrep := (h28 (sd k) (good hk) hk.2 hc).1
    have hden := TopologicalSpace.denseRange_denseSeq ℂ
    have h1 : ∀ᵐ h ∂plaw (sd k), ∀ i j s t,
        Fr (ln F θ (TopologicalSpace.denseSeq ℂ i + z) h) s →
        Fr (ln F φ (TopologicalSpace.denseSeq ℂ j + w) h) t →
        ln F θ (TopologicalSpace.denseSeq ℂ i + z) h s =
          ln F φ (TopologicalSpace.denseSeq ℂ j + w) h t →
        Bd (gd k (|θ - φ| * chi k)) (ln F θ (TopologicalSpace.denseSeq ℂ i + z) h)
          (ln F φ (TopologicalSpace.denseSeq ℂ j + w) h) s t := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      exact ae_fresh_bd hk hF h0 hπ _ _
    filter_upwards [h1, ae_twin hk hG hF hrep θ hden z, ae_twin hk hG hF hrep φ hden w]
      with h h1 h2 h3 s t hst
    obtain ⟨i, u, hu, gu⟩ := h2 s
    obtain ⟨j, v, hv, gv⟩ := h3 t
    exact Bd.germ gu gv (h1 i j u v hu hv (by rw [gu.pos, gv.pos, hst]))

end IGBlueprint.Lib.N40_3Fin
