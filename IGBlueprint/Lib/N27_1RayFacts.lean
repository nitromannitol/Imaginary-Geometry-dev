import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N27_1_ReadLogStage
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N30_1SelectedCut
import IGBlueprint.Lib.N25_1RecordMeas

/-!
Facts on a regular ray used by the matching pieces 12j–12p of node 27.1: the positions of its
passage stay in the window, the range bound bounds them, and a tail close to a point is short.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

namespace Transfer

variable {U : Window} {z : ℂ} {v : Ray}

/-- The clock reading of a regular ray at a time before the end of stage `n`. -/
theorem atPoint_stage (h : regular U z v) {n : ℕ} {t : ℝ}
    (ht : t ≤ Ray.endTime (around U z) v n) : Ray.atPoint U z v t = (v n).η t + z := by
  obtain ⟨hex, hc, hr, -, -⟩ := h
  have hread := (ReadLogStage (fun m => StageOrder hex hc hr m) (n := n) (t := t) ht).2
  show (Ray.atClock (around U z) v t).η t + z = _
  rw [hread]
  show (v n).η (min t t) + z = _
  rw [min_self]

theorem passage_pos (h : regular U z v) {k θ : ℝ} {t : ℝ}
    (ht : t ∈ (Passage.ray U z v k θ).I) :
    (Passage.ray U z v k θ).pos t = Ray.atPoint U z v t :=
  (ArcSample h.2.2.2.2 k θ).2 t ht

/-- The positions of a regular ray stay in its window. -/
theorem passage_mem (h : regular U z v) {k θ : ℝ} {t : ℝ}
    (ht : t ∈ (Passage.ray U z v k θ).I) :
    (Passage.ray U z v k θ).pos t ∈ points U := by
  rw [passage_pos h ht]
  obtain ⟨n, hn⟩ : Ray.live (around U z) v t := ht
  have h' := h
  obtain ⟨hex, hc, hr, -, -⟩ := h'
  have hlt : t < Ray.endTime (around U z) v (n+1) := hn.trans_lt (StageOrder hex hc hr n).1
  rw [atPoint_stage h hlt.le]
  have hin : (v (n+1)).η t ∈ points (exhauster (around U z) (n+1)) :=
    (hc (n+1)).1.2.1 t hlt
  have hsub : points (exhauster (around U z) (n+1)) ⊆ points (around U z) := by
    rw [← hex.2]
    exact subset_iUnion (fun i => points (exhauster (around U z) i)) (n+1)
  exact N30_1SelectedCut.mem_around_iff.1 (hsub hin)

/-- A range bound bounds every position. -/
theorem passage_norm_lt (h : regular U z v) {k θ R : ℝ}
    (hR : Ray.rangeAt U z v ⊆ ball 0 R) {t : ℝ} (ht : t ∈ (Passage.ray U z v k θ).I) :
    ‖(Passage.ray U z v k θ).pos t‖ < R := by
  rw [passage_pos h ht]
  obtain ⟨n, hn⟩ : Ray.live (around U z) v t := ht
  have hr := h.2.2.1 n
  have hF : (Ray.geometry U z v n).finiteTrace =
      insert z ((fun s => (v n).η s + z) '' Iic (Ray.endTime (around U z) v n)) :=
    N25_1.finiteTrace_prefixTo_map_of_cont hr.1.1.2 hr.2 z
  have hmem : Ray.atPoint U z v t ∈ (Ray.geometry U z v n).finiteTrace := by
    rw [hF, atPoint_stage h hn]
    exact mem_insert_of_mem _ ⟨t, hn, rfl⟩
  have h1 := hR (mem_iUnion.2 ⟨n, hmem⟩)
  simpa [Metric.mem_ball, dist_zero_right] using h1

/-- A set close to a point different from `q` is short seen from `q`. -/
theorem smallTail_of_near {p q : ℂ} (hpq : p ≠ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Set ℂ, S ⊆ ball p ε → smallTail q S := by
  have hd : 0 < dist p q := dist_pos.2 hpq
  set ε := dist p q / 100 with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  refine ⟨ε, hε0, fun S hS => ?_⟩
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show p.re - ε/4 < p.re + ε/4 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show p.im - ε/4 < p.im + ε/4 by linarith)
  have ha : |p.re - a| < ε/2 := by rw [abs_lt]; constructor <;> linarith
  have hb : |p.im - b| < ε/2 := by rw [abs_lt]; constructor <;> linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show 2*ε < 3*ε by linarith)
  set c : ℂ := (a:ℂ) + (b:ℂ)*Complex.I with hc
  have hcp : dist p c < ε := by
    have h1 : ‖p - c‖ ≤ |(p - c).re| + |(p - c).im| := Complex.norm_le_abs_re_add_abs_im _
    have h2 : (p - c).re = p.re - a := by simp [hc]
    have h3 : (p - c).im = p.im - b := by simp [hc]
    rw [h2, h3] at h1
    rw [dist_eq_norm]
    linarith
  refine ⟨a, b, r, ?_, ?_, ?_⟩
  · have : (0:ℝ) < r := lt_trans (by positivity) hr1
    exact_mod_cast this
  · show 10*(r:ℝ) < dist c q
    have h1 : dist p q ≤ dist p c + dist c q := dist_triangle _ _ _
    have h2 : dist p q = 100*ε := by rw [hε]; ring
    linarith
  · refine hS.trans fun w hw => ?_
    show dist w c < (r:ℝ)
    have h1 : dist w c ≤ dist w p + dist p c := dist_triangle _ _ _
    rw [mem_ball] at hw
    linarith

/-- Chordal closeness of bounded points is Euclidean closeness. -/
theorem norm_sub_le_of_sdist {p x : ℂ} (hp : ‖p‖ ≤ 2) (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : ε ≤ 1)
    (h : sdist (pt p) (pt x) < ε) : ‖p - x‖ ≤ 2*ε := by
  have h' : 2 * Real.arcsin (‖p - x‖ / (√(1 + ‖p‖^2) * √(1 + ‖x‖^2))) < ε := h
  set y := ‖p - x‖ / (√(1 + ‖p‖^2) * √(1 + ‖x‖^2)) with hy
  have hg : 0 < √(1 + ‖p‖^2) * √(1 + ‖x‖^2) := by positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by
    by_contra hc
    rw [Real.arcsin_of_one_le (le_of_lt (not_le.1 hc))] at h'
    linarith [Real.pi_gt_three]
  have hsin : y ≤ Real.arcsin y := by
    have h1 := Real.sin_le (Real.arcsin_nonneg.2 hy0)
    rwa [Real.sin_arcsin (by linarith) hy1] at h1
  have hyε : y < ε/2 := by linarith
  have h5 : √(1 + ‖p‖^2) * √(1 + ‖x‖^2) ≤ 4 := by
    have h1 : √(1 + ‖p‖^2) ≤ 5/2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [norm_nonneg p]
    have h2 : √(1 + ‖x‖^2) ≤ 8/5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [norm_nonneg x]
    calc √(1 + ‖p‖^2) * √(1 + ‖x‖^2) ≤ (5/2) * (8/5) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have h6 : ‖p - x‖ = y * (√(1 + ‖p‖^2) * √(1 + ‖x‖^2)) := by
    rw [hy, div_mul_cancel₀ _ hg.ne']
  rw [h6]
  calc y * (√(1 + ‖p‖^2) * √(1 + ‖x‖^2)) ≤ (ε/2) * 4 :=
        mul_le_mul hyε.le h5 hg.le (by linarith)
    _ = 2*ε := by ring

/-- The positions of a regular ray up to a live time, with the seed, are compact. -/
theorem compact_past (h : regular U z v) {k θ : ℝ} {u : ℝ}
    (hu : u ∈ (Passage.ray U z v k θ).I) :
    IsCompact (insert z ((Passage.ray U z v k θ).pos '' Iic u)) := by
  obtain ⟨hl, -⟩ := ArcSample h.2.2.2.2 k θ
  obtain ⟨-, -, hIic, hc, hlim, -⟩ := hl
  have hsub : Iic u ⊆ (Passage.ray U z v k θ).I := hIic u hu
  set a := Passage.ray U z v k θ with ha
  rw [isCompact_iff_finite_subcover]
  intro ι O hO hcov
  obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert z _))
  have hev : ∀ᶠ s in atBot, a.pos s ∈ O i0 := hlim ((hO i0).mem_nhds hi0)
  obtain ⟨s0, hs0⟩ := eventually_atBot.1 hev
  have hK : IsCompact (a.pos '' Icc s0 u) :=
    isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Iic_self.trans hsub))
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover O hO
    ((image_mono (Icc_subset_Iic_self)).trans ((subset_insert _ _).trans hcov))
  refine ⟨insert i0 F, ?_⟩
  rintro w (rfl | ⟨s, hs, rfl⟩)
  · exact mem_biUnion (Finset.mem_insert_self _ _) hi0
  · rcases le_total s s0 with hss | hss
    · exact mem_biUnion (Finset.mem_insert_self _ _) (hs0 s hss)
    · obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 (hF ⟨s, ⟨hss, hs⟩, rfl⟩)
      exact mem_biUnion (Finset.mem_insert_of_mem hj) hwj

/-- First exits of a nest around a set containing the passage are cofinal in live time. -/
theorem exit_cofinal (h : regular U z v) {k θ : ℝ} {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ContinuousOn f S) (hzS : z ∈ S) {V : ℕ → Window} {c : ℂ} (hn : nestAt V c (f '' S))
    (hS : ∀ t ∈ (Passage.ray U z v k θ).I, (Passage.ray U z v k θ).pos t ∈ S)
    {u : ℝ} (hu : u ∈ (Passage.ray U z v k θ).I) :
    ∃ m0, ∀ i, m0 ≤ i → ∀ τ ∈ (Passage.ray U z v k θ).I,
      f ((Passage.ray U z v k θ).pos τ) ∉ points (V i) → u < τ := by
  obtain ⟨hl, -⟩ := ArcSample h.2.2.2.2 k θ
  obtain ⟨-, -, hIic, -⟩ := hl
  set a := Passage.ray U z v k θ with ha
  set K := insert z (a.pos '' Iic u) with hK
  have hKS : K ⊆ S := by
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact hzS
    · exact hS s (hIic u hu hs)
  have hcpt : IsCompact (f '' K) := (compact_past h hu).image_of_continuousOn (hf.mono hKS)
  have hmono : Monotone fun m => points (V m) :=
    monotone_nat_of_le_succ fun m => subset_closure.trans (hn.1 m).2.2.2.2
  have hcov : f '' K ⊆ ⋃ m, points (V m) := by
    rw [hn.2]; exact image_mono hKS
  obtain ⟨m0, hm0⟩ := hcpt.elim_directed_cover (fun m => points (V m))
    (fun m => (V m).isOpen) hcov hmono.directed_le
  refine ⟨m0, fun i hi τ _ hτ => ?_⟩
  by_contra hc
  exact hτ (hmono hi (hm0 ⟨a.pos τ, mem_insert_of_mem _ ⟨τ, not_lt.1 hc, rfl⟩, rfl⟩))

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
