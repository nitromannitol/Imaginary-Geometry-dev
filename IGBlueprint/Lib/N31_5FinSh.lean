import IGBlueprint.Lib.N31_5FinDefs
import IGBlueprint.Lib.N4_5B

/-!
# Node 31.5, step `Share`: a shared stretch contains a simple common arc

`share : Share`: two equal pieces follow each other near their first points; both rays are simple near these points, so a
short initial arc is simple for both. A stretch run backwards by the second ray is read with the reversed time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine IsPath LocArc locArc_of fol_of_arc arc arc_eq arc_of_fol arc_back arc_start
  piece_arc neg contOn_neg)

theorem short_arc {α β : ℝ → ℂ} {s u t v : ℝ} (ha : LocArc α s) (hb : LocArc β t) (hsu : s < u) (htv : t < v)
    (ca : ContinuousOn α (Icc s u)) (cb : ContinuousOn β (Icc t v)) (h : arc α s u = arc β t v) :
    ∃ u' ∈ Ioc s u, ∃ v' ∈ Ioc t v, arc α s u' = arc β t v' ∧ InjOn α (Icc s u') ∧ InjOn β (Icc t v') ∧
      ∃ i ∈ Ioo s u', ∃ j ∈ Ioo t v', α i = β j := by
  obtain ⟨u₁, hu₁, σ, rfl, hv, hF⟩ := fol_of_arc ha hb (arc_start hsu.le htv.le ca cb h) hsu htv ca cb h
  obtain ⟨d, hd, -, hi⟩ := ha
  obtain ⟨d', hd', -, hi'⟩ := hb
  obtain ⟨u₂, hu₂, h1, h2⟩ := hF.short hu₁.1 (ε := min d d') (lt_min hd hd')
  have m1 := min_le_left d d'
  have m2 := min_le_right d d'
  have hG := hF.mono' le_rfl hu₂.2
  have l0 : s ∈ Icc s u₂ := ⟨le_rfl, hu₂.1.le⟩
  have l1 : u₂ ∈ Icc s u₂ := ⟨hu₂.1.le, le_rfl⟩
  have hlt : σ s < σ u₂ := hG.mono l0 l1 hu₂.1
  have huu : u₂ ≤ u := hu₂.2.trans hu₁.2
  have hvv : σ u₂ ≤ v := (hF.mono.monotoneOn ⟨hu₂.1.le, hu₂.2⟩ ⟨hu₁.1.le, le_rfl⟩ hu₂.2).trans hv
  have hm : (s + u₂) / 2 ∈ Ioo s u₂ := ⟨by linarith [hu₂.1], by linarith [hu₂.1]⟩
  have hmc := Ioo_subset_Icc_self hm
  refine ⟨u₂, ⟨hu₂.1, huu⟩, σ u₂, ⟨hlt, hvv⟩, arc_of_fol hu₂.1 (ca.mono (Icc_subset_Icc le_rfl huu))
    (cb.mono (Icc_subset_Icc le_rfl hvv)) hG, hi.mono (Icc_subset_Icc (by linarith) (by linarith)),
    hi'.mono (Icc_subset_Icc (by linarith) (by linarith)), _, hm, σ ((s + u₂) / 2),
    ⟨hG.mono l0 hmc hm.1, hG.mono hmc l1 hm.2⟩, (hG.pos _ hmc).symm⟩

theorem arc_simple {α : ℝ → ℂ} {s u : ℝ} (hsu : s < u) (ca : ContinuousOn α (Icc s u)) (hi : InjOn α (Icc s u)) :
    (arc α s u).Simple := by
  rw [arc_eq hsu.le ca]
  exact IGBlueprint.Lib.N4_5B.simple_ofRaw (N27_3Fin.arcRaw_injective hsu ca hi)

/-- **Step 3.** -/
theorem share : Share := by
  intro U U' z z' γ γ' k θ θ' hF hF' a b ⟨s, hs, u, hu, t, ht, v, hv, hsu, htv, he⟩
  have hPa : IsPath a := hF.isPath
  have hPb : IsPath b := hF'.isPath
  have ca := hPa.contIcc hs hu
  have la := locArc_of (hPa.arc s hs)
  have lb := locArc_of (hPb.arc t ht)
  rcases lt_or_gt_of_ne htv with h | h
  · obtain ⟨u', hu', v', hv', h1, h2, h3, i, hi, j, hj, hij⟩ := short_arc la lb hsu h ca (hPb.contIcc ht hv) he
    have hU : uIcc t v' = Icc t v' := uIcc_of_le hv'.1.le
    refine ⟨s, u', t, v', ⟨hu'.1, hv'.1.ne, (Icc_subset_Icc le_rfl hu'.2).trans (hPa.ord.out hs hu), ?_,
      arc_simple hu'.1 (ca.mono (Icc_subset_Icc le_rfl hu'.2)) h2, h1, h2, ?_⟩, i, hi, j, ?_, hij⟩
    · rw [hU]; exact (Icc_subset_Icc le_rfl hv'.2).trans (hPb.ord.out ht hv)
    · rw [hU]; exact h3
    · rw [uIoo_of_lt hv'.1]; exact hj
  · have he' : arc a.pos s u = arc (neg b.pos) (-t) (-v) := he.trans arc_back
    obtain ⟨u', hu', v', hv', h1, h2, h3, i, hi, j, hj, hij⟩ := short_arc la lb.neg hsu (neg_lt_neg h) ca
      (contOn_neg (hPb.contIcc hv ht)) he'
    have hlt : -v' < t := by linarith [hv'.1]
    have hle : v ≤ -v' := by linarith [hv'.2]
    have hU : uIcc t (-v') = Icc (-v') t := uIcc_of_ge hlt.le
    refine ⟨s, u', t, -v', ⟨hu'.1, hlt.ne', (Icc_subset_Icc le_rfl hu'.2).trans (hPa.ord.out hs hu), ?_,
      arc_simple hu'.1 (ca.mono (Icc_subset_Icc le_rfl hu'.2)) h2, ?_, h2, ?_⟩, i, hi, -j, ?_, hij⟩
    · rw [hU]; exact (Icc_subset_Icc hle le_rfl).trans (hPb.ord.out hv ht)
    · refine h1.trans ?_
      show _ = arc b.pos t (-v')
      rw [arc_back (α := b.pos), neg_neg]
    · rw [hU]
      intro x hx y hy hxy
      refine neg_injective (h3 ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ ?_)
      show b.pos (- -x) = b.pos (- -y)
      rw [neg_neg, neg_neg]; exact hxy
    · rw [uIoo_of_gt hlt]; exact ⟨by linarith [hj.2], by linarith [hj.1]⟩

end IGBlueprint.Lib.N31_5Fin
