import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N24_3ActualCollar
import IGBlueprint.Lib.N24_3TraceKernelContinuity
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N27_1DiskCongr

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

/-- 7.03: an isolated non-root point of the old line lies inside a clean rational slit. -/
theorem cutSlit {U : Window} {b : PlaneRay} {T s : ℝ} (h : ExitReg U b T)
    (hs : s < T) (hi : (oldLine b T).isolatedIn (Iic T) s)
    (hn : (oldLine b T).pos s ≠ 0) :
    ∃ d q : ℚ, CleanSlit b T s d q := by
  obtain ⟨had,-,-,-,-,hexp,-,-,-,hX⟩ := h
  have hg := had.1
  have hpos : ∀ t ≤ T, (oldLine b T).pos t = b.η t := fun t ht => by
    change Complex.exp (b.tipLog t) + 0 = b.η t
    rw [add_zero, hexp t ht]
  obtain ⟨⟨r, hr, hsub, -, hinj, -⟩, -, hiso⟩ := hi
  have hrT : s + r ≤ T := hsub (right_mem_Icc.2 (by linarith))
  have hηs : b.η s ≠ 0 := by rwa [hpos s hs.le] at hn
  have hN : Ioo (s-r) (s+r) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have h1 := hiso _ hN
  rw [Metric.mem_closure_iff] at h1
  push Not at h1
  obtain ⟨ε, hε, hfar⟩ := h1
  have hfar' : ∀ t ≤ T, t ∉ Ioo (s-r) (s+r) → ε ≤ dist (b.η s) (b.η t) := by
    intro t ht htN
    have := hfar _ ⟨t, ⟨ht, htN⟩, rfl⟩
    rwa [hpos s hs.le, hpos t ht] at this
  set ε' := min ε ‖b.η s‖ with hε'
  have hε'0 : 0 < ε' := lt_min hε (norm_pos_iff.2 hηs)
  obtain ⟨δ₀, hδ₀, hδc⟩ := Metric.continuousAt_iff.1
    (hg.2.2.1.continuousAt (Iic_mem_nhds hs)) ε' hε'0
  set δ := min δ₀ r with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hr
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show s - δ < s by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < min (s+δ) T from lt_min (by linarith) hs)
  have hqδ : (q:ℝ) < s + δ := hq2.trans_le (min_le_left _ _)
  have hqT : (q:ℝ) < T := hq2.trans_le (min_le_right _ _)
  have hdT : (d:ℝ) ≤ T := by linarith
  have near : ∀ t ∈ Icc (d:ℝ) q,
      dist (b.η t) (b.η s) < ε' ∧ t ∈ Icc (s-r) (s+r) := by
    intro t ht
    have hts : |t - s| < δ := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    refine ⟨hδc ?_, ?_⟩
    · rw [Real.dist_eq]; exact hts.trans_le (min_le_left _ _)
    · have := abs_lt.1 (hts.trans_le (min_le_right _ _))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have sep : ∀ t ∈ Icc (d:ℝ) q, ∀ u ≤ T, b.η u = b.η t → u = t := by
    intro t ht u hu he
    by_cases hN : u ∈ Ioo (s-r) (s+r)
    · have htr := (near t ht).2
      have htT : t ≤ T := ht.2.trans hqT.le
      refine hinj (Ioo_subset_Icc_self hN) htr ?_
      rw [hpos u hu, hpos t htT, he]
    · have h2 := hfar' u hu hN
      rw [he, dist_comm] at h2
      exact absurd (h2.trans_lt ((near t ht).1.trans_le (min_le_left _ _))) (lt_irrefl _)
  have hnot : ∀ t ∈ Ioc (d:ℝ) q, b.η t ∉ b.trace d := by
    intro t ht htr
    have htI : t ∈ Icc (d:ℝ) q := Ioc_subset_Icc_self ht
    rcases htr with h0 | ⟨u, hu, he⟩
    · have h2 := (near t htI).1.trans_le (min_le_right _ _)
      rw [show b.η t = 0 from h0, dist_comm, dist_zero_right] at h2
      exact lt_irrefl _ h2
    · have := sep t htI u (le_trans hu hdT) he
      exact absurd (this ▸ hu : t ∈ Iic (d:ℝ)) (not_le.2 ht.1)
  refine ⟨d, q, hd2, hq1, hqT, fun x hx y hy hxy => sep y hy x (hx.2.trans hqT.le) hxy,
    ?_, ?_, ?_, hX d hdT, hX q hqT.le⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h2
    exact hnot t ht h2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
    have := sep t ⟨ht.1, ht.2.le⟩ u hu.2 he
    linarith [ht.2, hu.1]
  · intro t ht
    have htT : t ≤ T := ht.2.trans hqT.le
    set u : ℝ≥0 := (t - d).toNNReal with hu
    have hdu : (d:ℝ) + u = t := by
      rw [hu, Real.coe_toNNReal _ (by linarith [ht.1])]; ring
    obtain ⟨hgen, hmap, -⟩ := (hg.2.2.2 d hdT).2.2.2 u (by rw [hdu]; exact htT)
    rw [hdu] at hmap
    have hU : ContinuousOn b.U (Iic T) := hg.2.1
    set W' : Angle := fun v => (b.inward d).W (min v u) with hWdef
    have hW' : Continuous W' := by
      have hc : Continuous fun v : ℝ≥0 => b.U ((d:ℝ) + ((min v u : ℝ≥0) : ℝ)) := by
        refine hU.comp_continuous (by fun_prop) fun v => ?_
        have : ((min v u : ℝ≥0) : ℝ) ≤ u := by exact_mod_cast min_le_right v u
        exact show (d:ℝ) + ((min v u : ℝ≥0) : ℝ) ≤ T by linarith
      exact continuous_const.sub (hc.sub continuous_const)
    have hEq : EqOn (b.inward d).W W' (Iic u) := fun v hv => by
      show (b.inward d).W v = (b.inward d).W (min v u)
      rw [min_eq_left (show v ≤ u from hv)]
    have hcl := RadSew.tip_mem_closure hW' (DiskCongr.diskGenerated_congr hEq hgen)
    rw [← DiskCongr.radialTip_congr hEq le_rfl] at hcl
    change (b.inward d).tip u ∈ closure D at hcl
    have hat : Extended (b.inv d) disc (unboundedComp (b.trace d)) := (hg.2.2.2 d hdT).2.1.1.1
    change pt (b.η t) ∈ unboundedComp (b.trace d)
    by_cases hD : (b.inward d).tip u ∈ D
    · have := hat.1.2.2.1.mapsTo (show pt ((b.inward d).tip u) ∈ disc from mem_image_of_mem pt hD)
      rwa [hmap] at this
    · have hc : (b.inward d).tip u ∈ circle := by
        have hle : dist ((b.inward d).tip u) 0 ≤ 1 := by
          rw [D, closure_ball (0:ℂ) one_ne_zero] at hcl; exact hcl
        exact le_antisymm hle (not_lt.1 hD)
      have h2 := ArcNonconstancy.mapsTo_frontier hat
        (show pt ((b.inward d).tip u) ∈ unitCircle from mem_image_of_mem pt hc)
      rw [hmap] at h2
      have hK : IsCompact (b.trace d) :=
        N24_3.compact_trace_of_continuous_prefix hg.1 hg.2.2.1 hdT
      obtain ⟨z, hz, he⟩ := N24_3.exterior_frontier_subset_trace hK h2
      rw [OnePoint.coe_injective he] at hz
      exact absurd hz (hnot t ht)

end Items

end IGBlueprint.Lib.N27_1.Q025
