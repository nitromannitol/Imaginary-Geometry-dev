import IGBlueprint.Lib.N78_MykPrs

/-!
# Node 78.1, `CoverStep`: a region between the held line and the bank is a pocket

`pocket_of`: a marked region whose boundary is one piece of the bank, off both lifts of the held line, and one piece of a lift is a `Pocket`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N78_Myk

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb closure_pt preconn_pt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N78_Mua (lift pocket_iff)

variable {I : AnnularCut} {A E : Curve} {e M Y s₁ p q p' q' : ℝ} {K : Set ℝ} {L : ℝ → ℂ} {D : Chamber} {r : Bool} {Γ : Set ℂ}

theorem mem_trace (P : Arm E e M Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pt (ext E t) ∈ E.trace :=
  ⟨t, ht, by rw [Arm.ext_mid ht]; exact P.run_pt ht⟩

theorem first_ext (P : Arm E e M Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : E.firstTime {pt (ext E t)} = t := by
  rw [Arm.ext_mid ht, ← P.run_pt ht]; exact N15_1.firstTime_run P.simple ht

theorem trace_range (P : Arm E e M Y) {z : ℂ} (h : pt z ∈ E.trace) : z ∈ range (ext E) := P.range_iff.2 (Or.inr (Or.inl h))

theorem pocket_of (P : Arm (lift A r) e I.modulus Y) (hJ : LQGMetric.JordanMap.IsJordanCurve Γ)
    (hΓ : Γ = L '' Icc p q ∪ ext (lift A r) '' Icc p' q') (hU : D.U = pt '' jordanIn Γ) (hm : D.marked)
    (h1 : D.enter = pt (L p)) (h2 : D.leave = pt (L q)) (hpq : p < q)
    (b1 : ∀ ξ : ℝ, 0 < ξ → ∃ t ∈ Ioo p q, D.chart (realPt (if r then ξ else -ξ)) = pt (L t))
    (b2 : ∀ ξ : ℝ, 0 < ξ → ∃ t ∈ Ioo p' q', D.chart (realPt (if r then -ξ else ξ)) = pt (ext (lift A r) t))
    (hbank : ∀ t ∈ Icc p q, ∃ y ∈ K, L t = (y : ℂ) * Complex.I)
    (hfree : ∀ t ∈ Ioo p q, pt (L t) ∉ A.trace ∪ (AnnularCut.liftShift A (-1)).trace)
    (e1 : ext (lift A r) p' = L p) (e2 : ext (lift A r) q' = L q) (hlt : p' < q') (hG : jordanIn Γ ⊆ I.gap A false)
    (sidesG : ∀ z ∈ jordanIn Γ, z ∉ range (ext (lift A r))) :
    E3.Pocket I A r D := by
  have hM := P.wide
  have hre : ∀ t ∈ Icc p q, (L t).re = 0 := fun t ht => by obtain ⟨y, -, h⟩ := hbank t ht; rw [h]; simp
  have ip := on_unit P (e1 ▸ hre p ⟨le_rfl, hpq.le⟩)
  have iq := on_unit P (e2 ▸ hre q ⟨hpq.le, le_rfl⟩)
  have hI : ∀ t ∈ Icc p' q', t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ip.1.trans ht.1, ht.2.trans iq.2.le⟩
  have hΓre : ∀ z ∈ Γ, z.re ∈ Ico 0 I.modulus := by
    rw [hΓ]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rw [hre t ht]; exact ⟨le_rfl, hM⟩
    · exact ⟨P.re_nonneg (hI t ht).1, P.re_lt (ht.2.trans_lt iq.2)⟩
  have hin : ∀ z ∈ jordanIn Γ, z.re ∈ Ioo 0 I.modulus := fun z hz =>
    N79_1RulHld.inside_strip hJ (fun w hw => ⟨(hΓre w hw).1, (hΓre w hw).2.le⟩) hz
  refine pocket_iff.2 ⟨?_, hm, hU ▸ image_mono hG, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun ξ hξ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · -- a component
    obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
    have hsub : pt '' jordanIn Γ ⊆ I.strip \ (lift A r).trace := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hin z hz, rfl⟩, fun h => sidesG z hz (trace_range P h)⟩
    refine ⟨pt z₀, hsub ⟨z₀, hz₀, rfl⟩, hU.trans (Subset.antisymm ?_ ?_)⟩
    · exact (preconn_pt.2 (InteractingSLE.WangWu.isPreconnected_jordanIn hJ)).subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ hsub
    · set V := connectedComponentIn (I.strip \ (lift A r).trace) (pt z₀) with hV
      have hVs : V ⊆ I.strip \ (lift A r).trace := connectedComponentIn_subset _ _
      have eV : V = pt '' (pt ⁻¹' V) := (image_preimage_eq_of_subset fun x hx => by
        obtain ⟨w, -, h⟩ := (hVs hx).1; exact ⟨w, h⟩).symm
      rw [eV]
      refine image_mono (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ ?_ (Set.disjoint_left.2 fun w hw hwJ => ?_)
        ⟨z₀, mem_connectedComponentIn (hsub ⟨z₀, hz₀, rfl⟩), hz₀⟩)
      · rw [← preconn_pt, ← eV]; exact isPreconnected_connectedComponentIn
      · obtain ⟨⟨u, hu, hu'⟩, hw2⟩ := hVs hw
        rw [pt_emb.injective hu'] at hu
        rw [hΓ] at hwJ
        rcases hwJ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact hu.1.ne' (hre t ht)
        · exact hw2 (mem_trace P (hI t ht))
  · -- off the outer edge
    have hcomp : IsCompact (closure (jordanIn Γ)) := (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
    have hclU : closure D.U ⊆ pt '' closure (jordanIn Γ) := by
      rw [hU]; exact closure_minimal (image_mono subset_closure) (hcomp.image pt_emb.continuous).isClosed
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨z, hz, rfl⟩ := hclU hx
    obtain ⟨w, hw, h⟩ := hx'
    have hw : w.re = I.modulus := hw
    rw [pt_emb.injective h] at hw
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at hz
    rcases hz with hz | hz
    · exact (hin z hz).2.ne hw
    · exact (hΓre z hz).2.ne hw
  · rw [h1, ← e1]; exact mem_trace P (hI _ ⟨le_rfl, hlt.le⟩)
  · rw [h1]; exact ⟨_, hre p ⟨le_rfl, hpq.le⟩, rfl⟩
  · rw [h2, ← e2]; exact mem_trace P (hI _ ⟨hlt.le, le_rfl⟩)
  · rw [h2]; exact ⟨_, hre q ⟨hpq.le, le_rfl⟩, rfl⟩
  · rw [h1, h2, ← e1, ← e2, first_ext P (hI _ ⟨le_rfl, hlt.le⟩), first_ext P (hI _ ⟨hlt.le, le_rfl⟩)]; exact hlt
  · obtain ⟨t, ht, h⟩ := b1 ξ hξ
    rw [h]; exact ⟨_, hre t ⟨ht.1.le, ht.2.le⟩, rfl⟩
  · obtain ⟨t, ht, h⟩ := b1 ξ hξ
    rw [h]; exact hfree t ht
  · obtain ⟨t, ht, h⟩ := b2 ξ hξ
    rw [h]; exact mem_trace P (hI t ⟨ht.1.le, ht.2.le⟩)

end IGBlueprint.Lib.N78_Myk
