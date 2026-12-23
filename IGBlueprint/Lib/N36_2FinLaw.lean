import IGBlueprint.Lib.N36_2FinLwa
import IGBlueprint.Lib.N36_2FinRea

/-!
# Node 36.2, step `LawStep`: the law of the field of a disk

`ae_fit`: an almost sure property of the field of the half-plane holds for the field of every scaled disk. `lawStep`: the step. The point
`w` is in the future with positive probability. The walls are independent of the field of the disk which contains `w`, so an almost sure
property of the lens and of the field holds for almost every field with one fixed lens.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5FinPrj (chartAt_pt points_window)
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- Some point is in the future of a mark. -/
theorem fut_ex {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {u : ℂ} (S : Sites q u) (G : Geo k q L R c) (i : ℕ) :
    ∃ w, w ∈ points (c.openSide (q i) .right) := by
  obtain ⟨e, e', -, F, -, -⟩ := G.world
  obtain ⟨_, h1, v, hv, rfl⟩ := F.thru.dense.inter_open_nonempty _ isOpen_Ioi ⟨_, lt_add_one (c.through (q i))⟩
  exact ⟨v, (G.prj_act (u := v) ⟨S.dense, S.dy, hv⟩ i).1 h1⟩

/-- The law of the field with the plain heights is the law of minus the field of the half-plane. -/
theorem plain_neg (K : ℝ) : (J K).map (fun T : HField => -T) = (plainHeights K).law := by
  have hn := N34_5FinDsk.meas_neg
  rw [← Fie.law_neg K, Measure.map_map hn hn]
  have h1 : ((fun T : HField => -T) ∘ fun T : HField => -T) = id := funext fun T => neg_neg T
  rw [h1, Measure.map_id]

variable {K : ℝ} {z : ℂ} {L R : PlaneField → Ray}

/-- **The field of every scaled disk.** -/
theorem ae_fit (h3 : Open34_3) (h4 : Open34_4) (hK : 4 < K) (T : Two (dual K) z L R) {Φ : HField → Prop} (h : ∀ᵐ g ∂J K, Φ g) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h) (R h) l → Φ (fld (dual K) z L l h) := by
  have hk := flw hK
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
  have h0 : ∀ᵐ g ∂(plainHeights (dual (dual K))).law, Φ (-g) := by
    rw [dd hK]
    rw [← Fie.law_neg K] at h
    exact ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ n : ℕ, h ∈ inR (dual K) (q i) (denseSeq ℂ n) →
      Φ (-(rwa' (dual K) (q i) (denseSeq ℂ n) (L' i) (R' i) h)) := ae_all_iff.2 fun n =>
    (ae_restrict_iff'₀ (inR_null hk T _)).1 ((cel_of h3 h4 hk T (denseSeq ℂ n)).ae hk h0)
  filter_upwards [h1, geo_ae h3 h4 hk S T'] with h g1 G l hl
  obtain ⟨n, hn, hw⟩ := exists_dsa (i := i) (L := (L' · h)) (R := (R' · h)) G hl
  have hd := (disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hn).1
  have e1 := uns_same (i := i) (L := (L' · h)) (R := (R' · h)) hk G hl hd hw (wallSection (dual K) (L' i) id h)
  show Φ (-(l.unsigned (dual K) (q i) (wallSection (dual K) (L' i) id h)))
  rw [e1]
  exact g1 n hn

/-- **Step `LawStep`.** -/
theorem lawStep : LawStep := by
  intro h3 h4 K hK z L R T
  refine ⟨fun Φ h => ae_fit h3 h4 hK T h, ?_⟩
  have hk := flw hK
  have hP := isProb_plaw (good hk)
  have hpl := N34_5FinDsk.prob_plain (dual K)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
  have hG := geo_ae h3 h4 hk S T'
  -- a point which is in the future with positive probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, plaw (sd (dual K)) (inR (dual K) (q i) (denseSeq ℂ n)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ n : ℕ, h ∉ inR (dual K) (q i) (denseSeq ℂ n) :=
      ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hcon n)
    obtain ⟨h, g1, G⟩ := (h1.and hG).exists
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open (Opens.isOpen _) (fut_ex S G i)
    exact g1 n hn
  set w := denseSeq ℂ n with hw
  have hC := cel_of h3 h4 hk T w
  obtain ⟨-, ⟨-, T₀, hT₀, hTe⟩, -⟩ := cell_law h3 h4 hk T w
  have hnull := inR_null hk T w
  have : IsFiniteMeasure (lawR (dual K) (q i) w) := by unfold lawR; infer_instance
  -- every scaled disk which contains the point is the chosen disk
  have key : ∀ h, Geo (dual K) q (L' · h) (R' · h) (ctr (dual K) h) → ∀ l, Fit (dual K) (L' i h) (R' i h) l → w - q i ∈ l.physical →
      h ∈ inR (dual K) (q i) w ∧ l.window (q i) = (dsa (dual K) (q i) w (L' i h) (R' i h)).window (q i) := fun h G l hl hp =>
    same_window (i := i) (L := (L' · h)) (R := (R' · h)) G hl (by rw [points_window]; exact ⟨_, hp, sub_add_cancel _ _⟩)
  refine ⟨w, ⟨fun p => T₀ (p.1, -p.2), hT₀.comp (measurable_fst.prodMk (N34_5FinDsk.meas_neg.comp measurable_snd)), ?_⟩, ?_⟩
  · filter_upwards [hG, (ae_restrict_iff'₀ hnull).1 hTe] with h G h1 l hl hp
    obtain ⟨hin, he⟩ := key h G l hl hp
    have hd := (disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hin).1
    have e1 := uns_same (i := i) (L := (L' · h)) (R := (R' · h)) hk G hl hd he (wallSection (dual K) (L' i) id h)
    have e2 := lens_code (i := i) (L := (L' · h)) (R := (R' · h)) G hl hd he
    have e3 := trv_move (i := i) (L := (L' · h)) (R := (R' · h)) G hl hd he ((ctr (dual K) h).side (q i) .right)
    show l.traversalOf (q i) _ = T₀ (l.chartCode, - -(l.unsigned (dual K) (q i) (wallSection (dual K) (L' i) id h)))
    rw [neg_neg, e1, e2, e3]
    exact (h1 hin).symm
  · intro Φ hΦ
    have hstd : StdAe (lawR (dual K) (q i) w) := by
      obtain ⟨S, i1, i2, c, d, a1, a2, a3⟩ := N32_3Fin.std_plaw (dual K)
      exact ⟨S, i1, i2, c, d, a1, a2, ae_restrict_of_ae a3⟩
    have hG' : ∀ᵐ h ∂lawR (dual K) (q i) w, Geo (dual K) q (L' · h) (R' · h) (ctr (dual K) h) := ae_restrict_of_ae hG
    have h1 : ∀ᵐ h ∂lawR (dual K) (q i) w,
        Φ (diskAt (dual K) (wls (L' i h) (R' i h)) .right (w - q i)) (-(rwa' (dual K) (q i) w (L' i) (R' i) h)) := by
      filter_upwards [hG', ae_restrict_of_ae hΦ, ae_restrict_mem₀ hnull] with h G h1 hin
      obtain ⟨hd, hp⟩ := disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hin
      refine h1 _ hd ?_
      rw [points_window] at hp
      obtain ⟨x, hx, he⟩ := hp
      have he' : x = w - q i := eq_sub_of_add_eq he
      rwa [he'] at hx
    have h2 := wal_ae hstd hC.given.1 hC.given.2.1 (hG'.mono fun h G => walls_codd (L := (L' · h)) (R := (R' · h)) G i)
      (p := fun a => Φ (diskAt (dual K) a.1 .right (w - q i)) (-a.2)) h1
    rw [law_const hC.given] at h2
    have hne : (lawR (dual K) (q i) w).map (fun h => wls (L' i h) (R' i h)) ≠ 0 := by
      rw [Ne, Measure.map_eq_zero_iff hC.given.1]
      unfold lawR
      rwa [Measure.restrict_eq_zero]
    have := ae_neBot.2 hne
    obtain ⟨W, hW⟩ := (Measure.ae_ae_of_ae_prod h2).exists
    refine ⟨diskAt (dual K) W .right (w - q i), ?_⟩
    have h4 : ∀ᵐ g ∂(plainHeights K).law, Φ (diskAt (dual K) W .right (w - q i)) (-g) := by
      have := hW
      rwa [dd hK] at this
    rw [← plain_neg K] at h4
    filter_upwards [ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h4] with g hg
    rwa [neg_neg] at hg

end IGBlueprint.Lib.N36_2Fin
