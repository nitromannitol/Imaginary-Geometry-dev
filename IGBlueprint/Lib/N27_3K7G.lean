import IGBlueprint.Lib.N27_3K7GArc
import IGBlueprint.Lib.N27_3K7GCut
import IGBlueprint.Lib.N27_5FinIn

/-!
# Node 27.3, piece K7G: equal codes of the futures give persistence

`matchedOut_of_codes`: two rays which are matched before a fresh contact are cut just before it (`exists_cuts`). By
the codes the second ray comes close to every later point of a short arc of the first ray while it stays near this
arc. Hence it runs through the arc (`arc_reach`, `fol_of_reach`), and the heights, which agree before the contact,
agree along the arc (`track_along`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7G

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K7
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

/-- The time of a cut is a visit of the disc before the last time of the level: the second curve reaches the end of
the arc inside the arc. -/
theorem reach_of_codes {U : Window} {z : Fin 2 → ℂ} {γ : Fin 2 → Ray} (hf : ∀ i, Fine (around U (z i)) (γ i))
    (hC : Codes U z γ) {n : ℕ} {c d : ℚ × ℚ × ℚ} {Q : Fin 2 → ℚ} {T : Fin 2 → ℝ}
    (h : Cuts U z n c d Q (fun i => γ i n) T) {r : ℝ} (hr : T 0 < r)
    (hoff : ∀ t ∈ Ioc (T 0) r, crv (z 0) (γ 0 n) t ∈ rb d \ (fun w => w + z 0) '' (γ 0 n).trace (T 0)) :
    ∃ x ∈ Icc (T 1) (Ray.endTime (around U (z 1)) (γ 1) n), crv (z 1) (γ 1 n) x = crv (z 0) (γ 0 n) r ∧
      ∀ y ∈ Icc (T 1) x, crv (z 1) (γ 1 n) y ∈ crv (z 0) (γ 0 n) '' Icc (T 0) r := by
  have hc0 := crv_cont (hf 0) n
  have hc1 := crv_cont (hf 1) n
  set A := crv (z 0) (γ 0 n) '' Icc (T 0) r with hAd
  have hA : IsCompact A := isCompact_Icc.image hc0
  have hAsub : A ⊆ rb d := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact h.mem
    · exact (hoff t ⟨h1, ht.2⟩).1
  have hrA : crv (z 0) (γ 0 n) r ∈ A := ⟨r, ⟨hr.le, le_rfl⟩, rfl⟩
  obtain ⟨ε, hε, hQ⟩ := hC n c d Q T h r hr hoff
  refine arc_reach hA hc1.continuousOn fun δ hδ => ?_
  -- a rational neighbourhood of the arc
  obtain ⟨F, hF1, hF2⟩ := exists_Bq hA ((isOpen_thickening (δ := min ε δ) (E := A)).inter isOpen_ball)
    (subset_inter (self_subset_thickening (lt_min hε hδ) A) hAsub)
  have hF3 : points (Bq F) ⊆ thickening (min ε δ) A ∩ rb d := subset_closure.trans hF2
  have hcod := hQ F hF1 fun x hx => thickening_mono (min_le_left _ _) A (hF3 hx).1
  obtain ⟨c', h1, h2⟩ := exists_rb (isOpen_ball (x := crv (z 0) (γ 0 n) r) (ε := δ)) (mem_ball_self hδ)
  have h3 : cod (crv (z 0) (γ 0 n)) (T 0) (points (Bq F)) c' :=
    ⟨r, hr.le, h1, fun s hs => hF1 ⟨s, hs, rfl⟩⟩
  rw [hcod] at h3
  obtain ⟨x, hx1, hx2, hx3⟩ := h3
  refine ⟨x, ⟨hx1, ?_⟩, h2 (subset_closure hx2), fun y hy => thickening_mono (min_le_right _ _) A (hF3 (hx3 y hy)).1⟩
  by_contra hlt
  have h4 := (hF3 (hx3 x ⟨hx1, le_rfl⟩)).2
  exact exit_off (hf 1) (not_le.1 hlt).le (h.win 1 _ (subset_closure h4))

/-- **Equal codes of the futures give persistence.** -/
theorem matchedOut_of_codes {k : ℝ} {U : Window} (hU : U ≠ ⊤) {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {γ : Fin 2 → Ray}
    (hz : ∀ i, z i ∈ points U) (hf : ∀ i, Fine (around U (z i)) (γ i)) (hC : Codes U z γ) :
    let a := fun i => Passage.ray U (z i) (γ i) k (θ i)
    ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t → (a 0).matchedOut (a 1) k s t := by
  intro a s t hst hin
  have pa : IsPath (a 0) := (hf 0).isPath
  have pb : IsPath (a 1) := (hf 1).isPath
  obtain ⟨fs, ft, -⟩ := hst
  have hsI := N27_5Fin.fresh_mem fs
  have htI := N27_5Fin.fresh_mem ft
  -- the common piece, inside fresh intervals
  obtain ⟨u₀, hu₀, ρ, rfl, tr⟩ := (N28_2Fin.matchedIn_iff pa pb hsI htI).1 hin
  obtain ⟨p, q, k1, k2, k3, -, fa⟩ := N27_5Fin.exists_freshInterval pa fs hu₀ (lt_add_one s)
  obtain ⟨p', q', -, l2, l3, -, fb⟩ := N27_5Fin.exists_freshInterval pb ft (sub_one_lt (ρ s)) (lt_add_one (ρ s))
  obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u₁ ∈ Ioo p s, p' < ρ u₁ := by
    have h1 : ContinuousWithinAt ρ (Icc u₀ s) s := tr.cont s ⟨hu₀.le, le_rfl⟩
    have h2 : ∀ᶠ y in 𝓝[<] s, p' < ρ y := by
      have h3 : 𝓝[<] s ≤ 𝓝[Icc u₀ s] s := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hu₀]; exact nhdsWithin_mono _ Ico_subset_Icc_self
      exact (h1.mono_left h3).eventually (lt_mem_nhds l2)
    obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT k2)).exists
    exact ⟨y, h4, h3⟩
  have tr₁ := tr.mono' (k1.trans hu₁.1).le le_rfl
  obtain ⟨n, c, d, Q, T, hcut, hT0, hT1, hn, hTd⟩ := exists_cuts (k := k) hf rfl rfl fa fb hu₁.1 hu₁.2 k3 hu₁' l3
    ⟨tr₁.cont, tr₁.mono, tr₁.pos⟩
  have tr₂ := tr₁.mono' hT0.1.le le_rfl
  have ia := N28_2Fin.injOn_fresh fa
  -- a time after the contact
  obtain ⟨r, hsr, hrq, hrn, hrd⟩ : ∃ r > s, r < q ∧ r < Ray.endTime (around U (z 0)) (γ 0) n ∧
      ∀ y ∈ Icc s r, (a 0).pos y ∈ rb d := by
    have h1 : ContinuousAt (a 0).pos s := N28_2Fin.localArc_cont (pa.arc s hsI)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (isOpen_ball.mem_nhds
      (hTd s ⟨hT0.2.le, le_rfl⟩)))
    obtain ⟨r, h3, h4⟩ := exists_between (show s < min (min q (Ray.endTime (around U (z 0)) (γ 0) n)) (s + ε) from
      lt_min (lt_min k3 hn) (by linarith))
    have h5 := h4.trans_le (min_le_left _ _)
    refine ⟨r, h3, h5.trans_le (min_le_left _ _), h5.trans_le (min_le_right _ _), fun y hy => h2 ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, h4.trans_le (min_le_right _ _)]
  have hTr : T 0 < r := hT0.2.trans hsr
  have hIa : Icc (T 0) r ⊆ Icc p q := Icc_subset_Icc (hu₁.1.trans hT0.1).le hrq.le
  have hrI : r ∈ (a 0).I := ⟨n, hrn.le⟩
  have ea : ∀ y ≤ r, crv (z 0) (γ 0 n) y = (a 0).pos y := fun y hy => crv_eq (hf 0) (hy.trans hrn.le)
  -- the codes
  obtain ⟨x, hx, hxr, hxA⟩ := reach_of_codes hf hC hcut hTr fun y hy => by
    rw [ea y hy.2]
    refine ⟨?_, ?_⟩
    · rcases le_total y s with h1 | h1
      · exact hTd y ⟨hy.1.le, h1⟩
      · exact hrd y ⟨h1, hy.2⟩
    · rw [trace_eq (k := k) (θ := θ 0) (hf 0) (hTr.trans hrn).le]
      rintro (h1 | ⟨w, hw, h1⟩)
      · exact pos_ne (hf 0) ⟨n, hy.2.trans hrn.le⟩ h1
      · exact fresh_new (fa.2.2 y (hIa ⟨hy.1.le, hy.2⟩)) ⟨n, (le_trans hw hTr.le).trans hrn.le⟩
          (lt_of_le_of_lt hw hy.1) h1
  have eb : ∀ y ≤ x, crv (z 1) (γ 1 n) y = (a 1).pos y := fun y hy => crv_eq (hf 1) (hy.trans hx.2)
  have hbI : ∀ y ≤ x, y ∈ (a 1).I := fun y hy => ⟨n, hy.trans hx.2⟩
  rw [eb x le_rfl, ea r le_rfl] at hxr
  have ia' : InjOn (a 0).pos (Icc (T 0) r) := ia.mono hIa
  have hin' : ∀ y ∈ Icc (T 1) x, (a 1).pos y ∈ (a 0).pos '' Icc (T 0) r := fun y hy => by
    obtain ⟨w, hw, h1⟩ := hxA y hy
    exact ⟨w, hw, by rw [← ea w hw.2, h1, eb y hy.2]⟩
  -- the second ray follows the arc
  obtain ⟨ib, σ, hσ0, hσ1, hF⟩ := fol_of_reach hTr (pa.contIcc (fa.2.1 (hIa ⟨le_rfl, hTr.le⟩)) hrI) ia' hx.1
    (pb.contIcc (hbI _ hx.1) (hbI _ le_rfl)) (fun y hy => by
      obtain ⟨e, he, -, -, hi, -⟩ := pb.arc y (hbI y hy.2)
      exact ⟨e, he, hi⟩) (by rw [hT1, tr₂.pos _ ⟨le_rfl, hT0.2.le⟩]) hxr hin'
  -- the two clocks agree before the contact
  have hTs : T 0 ≤ s := hT0.2.le
  have hρx : ρ s ≤ x := by
    by_contra hlt
    obtain ⟨w, hw, h1⟩ := intermediate_value_Icc hTs tr₂.cont ⟨by rw [← hT1]; exact hx.1, (not_le.1 hlt).le⟩
    have h2 : (a 0).pos w = (a 0).pos r := by rw [← tr₂.pos w hw, h1, hxr]
    have h3 := ia' ⟨hw.1, hw.2.trans hsr.le⟩ ⟨hTr.le, le_rfl⟩ h2
    linarith [hw.2]
  have heq : EqOn σ ρ (Icc (T 0) s) := fun y hy => by
    have hy' : y ∈ Icc (T 0) r := ⟨hy.1, hy.2.trans hsr.le⟩
    have h1 := tr₂.maps hy
    rw [← hT1] at h1
    refine ib ⟨?_, ?_⟩ ⟨h1.1, h1.2.trans hρx⟩ (by rw [hF.pos y hy', tr₂.pos y hy])
    · rw [← hσ0]; exact hF.mono.monotoneOn ⟨le_rfl, hTr.le⟩ hy' hy.1
    · rw [← hσ1]; exact hF.mono.monotoneOn hy' ⟨hTr.le, le_rfl⟩ hy'.2
  have hfin := N27_5Fin.track_along (k := k) pa pb hTr ((hIa).trans fa.2.1) (fun y hy => hbI _ (by
    rw [← hσ1]; exact hF.mono.monotoneOn hy ⟨hTr.le, le_rfl⟩ hy.2)) hF ⟨hT0.2, hsr.le⟩ (tr₂.congr heq)
  exact (N28_2Fin.matchedOut_iff pa pb hsI htI).2 ⟨r, hsr, σ, heq ⟨hTs, le_rfl⟩, hfin.mono' hTs le_rfl⟩

end IGBlueprint.Lib.N27_3K7G
