import IGBlueprint.Lib.N27_5ChtRead
import IGBlueprint.Lib.N27_5FinHR

/-!
# Node 27.5, the conic side: from the exits of stopped rays to the fresh intervals of a passage

`conicHitsQ_of`: if the arcs of almost every stopped plane ray after a new tip are represented given the field, then
the fresh arcs of a ray of an arbitrary seed, in every background, are represented given the field on the sheet.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5FinHR (rc ae_rg1)
open IGBlueprint.Lib.N25_1Fin (mem_around exists_wins)
open IGBlueprint.Lib.N43_1Fin (Basis)

/-- The seed of a sheet is outside its window. -/
theorem seed_notMem {l : Sheet} {O : Window} (hl : l.over O) : l.z ∉ points O := fun h => by
  have h1 := hl.2 _ h
  rw [sub_self] at h1
  exact Complex.exp_ne_zero _ h1

/-- **From the exits of a stopped ray to the fresh intervals of a passage.** -/
theorem conicHitsQ_of {k : ℝ} (hk : flowing k) (hE : ExitHits k) : ConicHitsQ k := by
  intro Ω _ P b p θ h γ O l _ hS V q ι _ w hOV hq hw m φ hφ
  obtain ⟨hp, rfl, hb, -, hs, hO, hl⟩ := hS
  have hp4 : p.q < 4 := hk.2
  obtain ⟨W, hW⟩ := exists_wins hs.1
  have hob : ∀ j, ∃ O₁, N27_3K8.Ob b l.z (W j) O₁ := fun j => by
    obtain ⟨O₁, R, -, h1, -⟩ := N27_3K8.exists_windows (b := b) (z := fun _ => l.z) (V := fun _ => W j)
      (fun _ => hW.zero j) (fun _ => hW.conn j) (fun _ => hW.cpt j) fun _ => hW.sub j
    exact ⟨O₁, h1 0⟩
  choose O₁ hO₁ using hob
  have h1 : ∀ᵐ x ∂P, ∀ (j : ℕ) (s : ℚ) (d : ℚ × ℚ × ℚ), ball (rc d) (d.2.2 : ℝ) ⊆ points O →
      closure (ball (rc d - l.z) (d.2.2 : ℝ)) ⊆ points (W j) →
        CRel p.q p (W j) l m q w s (rc d) (d.2.2 : ℝ) (N27_3K8.seen b p l.z θ (O₁ j) (h x))
          (Ray.stop (around b.U l.z) (W j) (γ x)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ae_all_iff.2 fun d => ?_
    by_cases h2 : ball (rc d) (d.2.2 : ℝ) ⊆ points O
    · by_cases h3 : closure (ball (rc d - l.z) (d.2.2 : ℝ)) ⊆ points (W j)
      · have h4 : (0 : ℂ) ∉ ball (rc d - l.z) (d.2.2 : ℝ) := fun h5 => seed_notMem hl (h2 (by
          rw [mem_ball_iff_norm] at h5 ⊢
          rwa [show l.z - rc d = 0 - (rc d - l.z) by ring]))
        have h5 : l.over (ballWin (rc d) (d.2.2 : ℝ)) :=
          over_mono (fun y hy => h2 (by have : y ∈ points (ballWin (rc d) (d.2.2 : ℝ)) := hy; rwa [points_disc] at this)) hl
        exact (N27_3K8.upper hp hb hs (hO₁ j) (hE hp rfl l (hW.zero j) (hW.conn j) (hO₁ j).inO
          (N27_5FinLR.inside_around (hO₁ j).inU l.z).1 q w hq hw m s (rc d) (d.2.2 : ℝ) (h2.trans hOV) h3 h4 h5)).mono
            fun x hx _ _ => hx
      · exact ae_of_all _ fun x _ h4 => absurd h4 h3
    · exact ae_of_all _ fun x h4 => absurd h4 h2
  filter_upwards [h1, ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hp4 hb hs, ae_rg1 hp hb hs] with x x1 hF hg
  intro c ρ hc α β a hαβ hI hpos hmk r v hr hv hfr O' D hO' hD hr' hA hDc
  have pa : IsPath a := hF.isPath
  have hrv : (r : ℝ) < v := hfr.1
  -- a rational time shortly before `r`
  obtain ⟨p', q', e1, e2, e3, -, e4⟩ := exists_freshInterval pa (hfr.2.2 r ⟨le_rfl, hrv.le⟩) hr hrv
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn e2
  have hfs : ∀ y ∈ Icc (s : ℝ) v, a.fresh y := fun y hy => by
    rcases le_total y r with h2 | h2
    · exact e4.2.2 y ⟨s1.le.trans hy.1, h2.trans e3.le⟩
    · exact hfr.2.2 y ⟨h2, hy.2⟩
  have hsub : Icc (s : ℝ) v ⊆ Icc α β := Icc_subset_Icc (e1.trans s1).le hv.le
  -- a rational disc around the arc
  have hK : IsCompact (a.pos '' Icc (s : ℝ) v) := isCompact_Icc.image_of_continuousOn (pa.cont.mono (hsub.trans hI))
  have hsv : (s : ℝ) ≤ v := (s2.trans hrv).le
  obtain ⟨d, d1, d2⟩ := exists_disc hK ⟨_, mem_image_of_mem _ ⟨le_rfl, hsv⟩⟩ ((image_mono hsub).trans hpos)
  have hdO : ball (rc d) (d.2.2 : ℝ) ⊆ points O := subset_closure.trans (d2.trans hc)
  -- a window with the disc and the past
  obtain ⟨n, hn⟩ := hI (hsub ⟨hsv, le_rfl⟩)
  have hmem : (γ x n).η s ∈ ball (rc d - l.z) (d.2.2 : ℝ) := by
    have h2 : a.pos s ∈ ball (rc d) (d.2.2 : ℝ) := d1 ⟨s, ⟨le_rfl, hsv⟩, rfl⟩
    rw [N27_5FinHR.ray_pos hF hn hsv, mem_ball_iff_norm] at h2
    rw [mem_ball_iff_norm, show (γ x n).η s - (rc d - l.z) = (γ x n).η s + l.z - rc d by ring]; exact h2
  obtain ⟨j, j1, j2⟩ := exists_window hF hg hW hn (d2.trans (hc.trans hO)) hsv hmem
  have hin : insideCompactly (W j) (around b.U l.z) := ⟨hW.cpt j, fun y hy => mem_around.2 (hW.sub j y hy)⟩
  refine hits_of_rel hF hg hO hl (subset_closure.trans (hO₁ j).inU.2) (fun y hy => ?_) (fun y hy => ?_) (hW.zero j) hin
    hn j2 hφ (x1 j s d hdO j1) s2 hrv hfs (fun y hy => d1 ⟨y, hy, rfl⟩) (hmk s (hsub ⟨le_rfl, hsv⟩)) hO' hD hr' hA
  · have h2 : y ∈ points (ballWin (rc d) (d.2.2 : ℝ)) := hy
    rw [points_disc] at h2; exact hdO h2
  · have h2 : y ∈ points (ballWin (rc d) (d.2.2 : ℝ)) := hy
    rw [points_disc] at h2
    have h3 : y - l.z ∈ ball (rc d - l.z) (d.2.2 : ℝ) := by
      rw [mem_ball_iff_norm] at h2 ⊢
      rwa [show y - l.z - (rc d - l.z) = y - rc d by ring]
    have h4 := mem_around.1 ((hO₁ j).inO.2 (subset_closure (j1 (subset_closure h3))))
    rwa [sub_add_cancel] at h4

end IGBlueprint.Lib.N27_5Fin
