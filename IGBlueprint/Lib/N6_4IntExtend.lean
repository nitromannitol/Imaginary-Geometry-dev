import IGBlueprint.Lib.N6_4IntCompare
import IGBlueprint.Lib.N6_4IntAnchor
import IGBlueprint.Lib.N6_4IntObs
import IGBlueprint.Lib.N6_4IntTail

/-! Node 6.4, interior tips. The per-sample interior extension. Two samples
with interior receiving carriers at the first visits of the images of closed
rational disks, read from equal fields through a matched chart, whose stage
segments correspond through the chart up to an interior stop, have equal
bank pieces from that stop until some later time. The proof cuts both
samples freshly at a closed rational disk near the stop, compares the
interior pieces after the cut, and splits off the common contact. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_6ClosedHit IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6PhysicalRun
open IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6CommonPrefix IGBlueprint.Lib.N2_8
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts IGBlueprint.Lib.N4_6ReceiverSample

/-- The matched chart is continuous and injective on its closed domain. -/
theorem matchChart_Φ_on {v w : Word} (M : MatchChart v w) :
    ContinuousOn M.Φ ((fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I)) ∧
      InjOn M.Φ ((fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I)) := by
  constructor
  · refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff
      (g := M.Φ) (s := points M.W ∪ Complex.ofReal '' M.I)).2 ?_
    exact (OnePoint.continuous_coe.comp_continuousOn M.cont).congr fun z hz => M.Φ_pt z hz
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨z',hz',rfl⟩ he
    have he' : M.Φ (pt z) = M.Φ (pt z') := he
    rw [M.Φ_pt z hz,M.Φ_pt z' hz'] at he'
    rw [M.inj hz hz' (OnePoint.coe_injective he')]

/-- **Per-sample interior extension.** -/
theorem int_extend {v w : Word} (hv : v.ordered) (hvr : v.ready) (hw : w.ready)
    {M : MatchChart v w} (hI : Ioi 0 ⊆ M.I) {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ}
    (hfit : CapFitsOn M s C x ρ) {k : ℝ}
    (D : ∀ i : IntDiskIndex C, IntDiskCharts C (bankA v x ρ) i)
    (D' : ∀ i : IntDiskIndex C, IntDiskCharts C (bankB M x ρ) i)
    (R : ∀ i : IntChartIndex C, IntReceiverCharts C (bankA v x ρ) (bankA v x ρ).w i (D i.1))
    (S : ∀ i : IntChartIndex C, IntReceiverCharts C (bankB M x ρ) (bankB M x ρ).w i (D' i.1))
    (G : ReferenceGraphs) {κ : Type} (Sa Sb : κ → PrefixStop)
    (hSab : ∀ c : ℚ × ℚ, ∀ r : ℚ, 0 < r →
      closedBall (WangWu.ratPt c.1 c.2) (r : ℝ) ⊆ points C.inside →
      ∃ j, Sa j = closedHit ((bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))) ∧
        Sb j = closedHit ((bankB M x ρ).f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))))
    {a b : Stage} {h h' : HField}
    (hsa : IntSample Sa R G k s a h) (hsb : IntSample Sb S G k s b h')
    (hfield : (bankA v x ρ).read C k h = (bankB M x ρ).read C k h')
    {t q : ℝ≥0} (ht0 : 0 < t) (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hsub : ∀ u ≤ t, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I)
    (hseg : (a.segment t).map M.Φ = b.segment q)
    {p : ℂ} (hp : p ∈ points C.inside) (htip : pt (a.η t) = (bankA v x ρ).f (pt p)) :
    ∃ d e, cl a t < d ∧ d ≤ 1 ∧ cl b q < e ∧ e ≤ 1 ∧
      a.path.run '' Icc (cl a t) d ⊆ (bankA v x ρ).neighborhood C ∧
      b.path.run '' Icc (cl b q) e ⊆ (bankB M x ρ).neighborhood C ∧
      (bankA v x ρ).piece C a.path (cl a t) d = (bankB M x ρ).piece C b.path (cl b q) e ∧
      ((bankA v x ρ).piece C a.path (cl a t) d).Nontrivial := by
  obtain ⟨hga,hWa,ha0,hla,hSA,⟨Ba,hpa⟩,hcutA⟩ := hsa
  obtain ⟨hgb,hWb,hb0,hlb,hSB,⟨Bb,hpb⟩,hcutB⟩ := hsb
  have hA := bankA_good_on hvr hC hfit.pos hfit.ray hfit.free
  have hB := bankB_good_on hv hw hC hfit
  have hK (z : ℂ) (hz : z ∈ points C.inside) : pt z ∈ closure (onSphere C.inside) :=
    subset_closure ⟨z,hz,rfl⟩
  have hLa := clock_raw_pos_alive hga hWa ha0 hla
  have hLb := clock_raw_pos_alive hgb hWb hb0 hlb
  -- a rational disk window around the stop
  obtain ⟨r₀,hr₀,hr₀C⟩ := Metric.isOpen_iff.1 C.inside.isOpen p hp
  obtain ⟨rw,hrw1,hrw2⟩ := exists_rat_btwn (show r₀/4 < r₀/2 by linarith)
  obtain ⟨cw₁,cw₂,hcw⟩ := WangWu.exists_ratPt_dist_lt p (show (0 : ℝ) < r₀/4 by positivity)
  have hrw0 : (0 : ℚ) < rw := by
    have : (0 : ℝ) < rw := by linarith
    exact_mod_cast this
  have hwin : ratDisk ((cw₁,cw₂),rw) ⊆ points C.inside := by
    intro z hz
    apply hr₀C
    rw [Metric.mem_ball]
    have h1 : dist z (WangWu.ratPt cw₁ cw₂) < rw := hz
    have := dist_triangle z (WangWu.ratPt cw₁ cw₂) p
    linarith
  let j : IntWindowIndex C := ⟨((cw₁,cw₂),rw),hrw0,hwin⟩
  have hpj : p ∈ ratDisk j.1 := by
    show dist p (WangWu.ratPt cw₁ cw₂) < (rw : ℝ)
    rw [dist_comm]
    linarith
  -- the fresh cut of the first sample
  obtain ⟨cE,rE,hrE,hpE,hEsub,T,hTt,hT0,hTL,hTseg,⟨p₀,hp₀E,hTtip⟩,hobsA'⟩ :=
    exists_int_fresh_cut hA hga hWa ha0 hSA ht0 htL hp htip (ratDisk_open j.1) hpj
  have hEC : closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆ points C.inside := fun z hz => (hEsub hz).2
  have hEj : closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆ ratDisk j.1 := fun z hz => (hEsub hz).1
  have hp₀C : p₀ ∈ points C.inside := hEC hp₀E
  -- the matched chart on a compact set containing the trace and the closed cap
  obtain ⟨hΦcP,hΦiP⟩ := matchChart_Φ_on M
  have hclP : (bankA v x ρ).f '' closure (onSphere C.inside) ⊆
      (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨q',rfl,-⟩ := cap_closure_pt hC hy
    exact ⟨aff x ρ q',hfit.aff_closure hC hy,rfl⟩
  have htrP : (a.segment t).trace ⊆ (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) := by
    rw [trace_segment_generated hga]
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨a.η u,hsub u hu.2,rfl⟩
  have hK₀ : IsCompact ((a.segment t).trace ∪ (bankA v x ρ).f '' closure (onSphere C.inside)) :=
    (N37_3.isCompact_trace _).union (isClosed_closure.isCompact.image_of_continuousOn hA.2.1)
  have hK₀P := union_subset htrP hclP
  have hΦc := hΦcP.mono hK₀P
  have hΦi := hΦiP.mono hK₀P
  have htK : (a.segment t).trace ⊆ (a.segment t).trace ∪ (bankA v x ρ).f '' closure (onSphere C.inside) :=
    subset_union_left
  -- the closed target
  have hEcl : (fun z : ℂ => pt z) '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆
      closure (onSphere C.inside) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hK z (hEC hz)
  have hFK : (bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) ⊆
      (a.segment t).trace ∪ (bankA v x ρ).f '' closure (onSphere C.inside) :=
    (image_mono hEcl).trans subset_union_right
  have hFc : IsClosed ((bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ))) :=
    (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn
      (hA.2.1.mono hEcl)).isClosed
  have htF : pt (a.η t) ∈ (bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) := by
    rw [htip]
    exact ⟨pt p,⟨p,hpE,rfl⟩,rfl⟩
  have hTF : pt (a.η T) ∈ (bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) := by
    rw [hTtip]
    exact ⟨pt p₀,⟨p₀,hp₀E,rfl⟩,rfl⟩
  -- the first cut tip is interior
  have haT : a.η T = aff x ρ p₀ := OnePoint.coe_injective hTtip
  have himT : (aff x ρ p₀).im = ρ * p₀.im := by simp [aff]
  have hHa : a.η T ∈ QuantumZipper.H := by
    show (0 : ℝ) < (a.η T).im
    rw [haT,himT]
    exact mul_pos hfit.pos (inside_im_pos hC hp₀C)
  have hTtr : (a.segment T).trace ⊆ (a.segment t).trace := by
    rw [trace_segment_generated hga,trace_segment_generated hga]
    exact image_mono (image_mono (Icc_subset_Icc_right hTt))
  have hTne : ¬ (a.segment T).trace.Subsingleton := by
    intro hs
    have h1 : pt (a.η 0) ∈ (a.segment T).trace := by
      rw [trace_segment_generated hga]
      exact ⟨_,⟨0,⟨le_rfl,bot_le⟩,rfl⟩,rfl⟩
    have h2 : pt (a.η T) ∈ (a.segment T).trace := by
      rw [trace_segment_generated hga]
      exact ⟨_,⟨T,⟨bot_le,le_rfl⟩,rfl⟩,rfl⟩
    have h3 := OnePoint.coe_injective (hs h1 h2)
    have h4 : (0 : ℝ) < (a.η T).im := hHa
    rw [← h3,hga.1.1] at h4
    simp at h4
  have hne_t : ¬ (a.segment t).trace.Subsingleton := fun h => hTne (h.anti hTtr)
  -- the matched cut of the second sample
  obtain ⟨Q,hQq,hQL,hQseg,hsegT,hQtip⟩ := exists_matched_cut hK₀ hΦc hΦi hga hWa ha0 hgb hWb hb0 hSB
    htL hqL htK hseg hFc hFK htF hTt hTseg hTne
  have hBF : M.Φ '' ((bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ))) =
      (bankB M x ρ).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) :=
    image_image _ _ _
  have hBq : pt (b.η Q) = (bankB M x ρ).f (pt p₀) := hQtip.trans (congrArg M.Φ hTtip)
  have hbQ : b.η Q = M.f (aff x ρ p₀) :=
    OnePoint.coe_injective (hBq.trans (hfit.Φ_aff hC (hK p₀ hp₀C)))
  have hHb : b.η Q ∈ QuantumZipper.H := by
    rw [hbQ]
    exact M.maps (hfit.disk p₀ (hK p₀ hp₀C) (inside_im_pos hC hp₀C))
  have hQ0 : 0 < Q := by
    refine pos_iff_ne_zero.2 fun hQ => ?_
    have h4 : (0 : ℝ) < (b.η Q).im := hHb
    rw [hQ,hgb.1.1] at h4
    simp at h4
  -- the receiving carriers at the two cuts
  obtain ⟨jS,hSa,hSb⟩ := hSab cE rE hrE hEC
  have hhitA : a.path ∈ (Sa jS).hits := by
    rw [hSa]
    show ¬ Disjoint a.path.trace _
    exact not_disjoint_iff.2 ⟨_,(mem_image_of_mem a.path.run (cl_mem a T) : a.path.run (cl a T) ∈ a.path.trace),by rw [run_cl_eq hga hLa]; exact hTF⟩
  obtain ⟨Ka,a',hKa⟩ := hcutA jS T hT0 hTL hhitA (by rw [hSa]; exact hTseg)
  have hhitB : b.path ∈ (Sb jS).hits := by
    rw [hSb]
    show ¬ Disjoint b.path.trace _
    exact not_disjoint_iff.2 ⟨_,(mem_image_of_mem b.path.run (cl_mem b Q) : b.path.run (cl b Q) ∈ b.path.trace),
      by rw [run_cl_eq hgb hLb,hBq]; exact ⟨pt p₀,⟨p₀,hp₀E,rfl⟩,rfl⟩⟩
  obtain ⟨Jb,b',hJb⟩ := hcutB jS Q hQ0 hQL hhitB (by rw [hSb]; show b.segment Q = b.path.through _; rw [hQseg,hBF])
  -- equal pasts on the window
  have htrQ : (b.segment Q).trace = M.Φ '' (a.segment T).trace := by
    rw [← hsegT]
    exact trace_map_of_injOn hK₀ (hTtr.trans htK) hΦc hΦi hTne
  have hpast : ∀ z ∈ ratDisk j.1, (bankA v x ρ).f (pt z) ∈ (a.segment T).trace ↔
      (bankB M x ρ).f (pt z) ∈ (b.segment Q).trace := by
    intro z hz
    have hzK : (bankA v x ρ).f (pt z) ∈
        (a.segment t).trace ∪ (bankA v x ρ).f '' closure (onSphere C.inside) :=
      Or.inr ⟨pt z,hK z (hwin hz),rfl⟩
    rw [htrQ]
    exact (hΦi.mem_image_iff (hTtr.trans htK) hzK).symm
  -- the comparison map at the cuts
  have hsubT : ∀ u ≤ T, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I := fun u hu => hsub u (hu.trans hTt)
  have heqT : M.f '' (a.η '' Iic T) = b.η '' Iic Q := by
    have e1 : (fun z : ℂ => pt z) '' (b.η '' Icc 0 Q) =
        M.Φ '' ((fun z : ℂ => pt z) '' (a.η '' Icc 0 T)) := by
      have := htrQ
      rwa [trace_segment_generated hgb,trace_segment_generated hga] at this
    ext z
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      have hm : M.Φ (pt (a.η u)) ∈ (fun z : ℂ => pt z) '' (b.η '' Icc 0 Q) := by
        rw [e1]
        exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ⟨bot_le,hu⟩))
      rw [M.Φ_pt _ (hsubT u hu)] at hm
      obtain ⟨_,⟨u',hu',rfl⟩,he⟩ := hm
      exact ⟨u',hu'.2,OnePoint.coe_injective he⟩
    · rintro ⟨u,hu,rfl⟩
      have hm : pt (b.η u) ∈ M.Φ '' ((fun z : ℂ => pt z) '' (a.η '' Icc 0 T)) := by
        rw [← e1]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨bot_le,hu⟩)
      obtain ⟨_,⟨_,⟨u',hu',rfl⟩,rfl⟩,he⟩ := hm
      rw [M.Φ_pt _ (hsubT u' hu'.2)] at he
      exact ⟨a.η u',⟨u',hu'.2,rfl⟩,OnePoint.coe_injective he⟩
  have htips : M.f (a.η T) = b.η Q := by rw [haT,hbQ]
  have hfresh : b.η Q ∉ b.η '' Iio Q := by
    rintro ⟨u,hu,he⟩
    have huL : (u : ℝ≥0∞) < b.life := lt_of_le_of_lt (by exact_mod_cast (le_of_lt hu)) hQL
    exact absurd (hSB.1 huL hQL he) (ne_of_lt hu)
  obtain ⟨y,hy,hyI,hya,hyb⟩ := exists_int_anchor M hI hga hWa ha0 hgb hWb hb0 hTL hQL hsubT heqT
  obtain ⟨χ,hχ,hχe,hμ⟩ := int_stage_bridge hv hvr hw hC hfit hga hWa ha0 hgb hWb hb0 hT0 hQ0 hTL hQL
    hsubT heqT hy hyI hya hyb htips hHb hfresh hp₀C hTtip
  -- observation windows on both sides
  obtain ⟨d,hd,hd1,hobsA⟩ := exists_int_observation hA hga hWa ha0 hSA hTt htL (ratDisk_open j.1) hwin
    (fun u hu => by obtain ⟨p',hp',he⟩ := hobsA' u hu; exact ⟨p',hp'.1,he⟩)
  have hobsB' : ∀ u ∈ Icc Q q, ∃ p' ∈ ratDisk j.1, pt (b.η u) = (bankB M x ρ).f (pt p') := by
    intro u hu
    obtain ⟨u',hu',he⟩ := matched_track hK₀ hΦc hΦi hga hgb hSB hTt hQq hqL htK hTne hsegT hseg hQtip u hu
    obtain ⟨p',hp',he'⟩ := hobsA' u' hu'
    exact ⟨p',hp'.1,he.trans (congrArg M.Φ he')⟩
  obtain ⟨e,he,he1,hobsB⟩ := exists_int_observation hB hgb hWb hb0 hSB hQq hqL (ratDisk_open j.1) hwin hobsB'
  have hclT : cl a T ≤ cl a t := cl_mono a hTt
  have hclQ : cl b Q ≤ cl b q := cl_mono b hQq
  -- the interior piece comparison after the cuts
  obtain ⟨d',hd',e',he',hrunA,hrunB,hpiece⟩ := compare_interior_pieces hC hA hB D D' R S G
    hga hWa ha0 hSA hpa hgb hWb hb0 hSB hpb hfield j (hEj hp₀E) hT0 hQ0 hTL hQL hHa hHb hTtip hBq
    hpast hχ hχe hμ hKa hJb (hclT.trans_lt hd) hd1 (hclQ.trans_lt he) he1 hobsA hobsB
  -- split off the common contact at the stop
  have hct : a.path.run (cl a t) = (bankA v x ρ).f (pt p) := by rw [run_cl_eq hga hLa]; exact htip
  have hbq : pt (b.η q) = M.Φ (pt (a.η t)) := by
    rw [← segment_finish hgb hWb hb0 hlb q,← hseg,map_finish_of_injOn hK₀ htK hΦc hΦi hne_t,
      segment_finish hga hWa ha0 hla t]
  have hdq : b.path.run (cl b q) = (bankB M x ρ).f (pt p) :=
    (run_cl_eq hgb hLb q).trans (hbq.trans (congrArg M.Φ htip))
  have hic : InjOn a.path.run (Ico (cl a T) d') :=
    (injOn_run_before_end hga hWa ha0 hla hSA).mono fun z (hz : z ∈ Ico (cl a T) d') =>
      (⟨(cl_mem a T).1.trans hz.1,hz.2.trans_le hd'.2⟩ : z ∈ Ico (0 : ℝ) 1)
  have hid : InjOn b.path.run (Ico (cl b Q) e') :=
    (injOn_run_before_end hgb hWb hb0 hlb hSB).mono fun z (hz : z ∈ Ico (cl b Q) e') =>
      (⟨(cl_mem b Q).1.trans hz.1,hz.2.trans_le he'.2⟩ : z ∈ Ico (0 : ℝ) 1)
  obtain ⟨hpiece',hnon⟩ := equal_tail_after_contact hA hB (hK p hp) (cl_mem a T).1 hclT
    (hd.trans_le hd'.1) hd'.2 (cl_mem b Q).1 hclQ (he.trans_le he'.1) he'.2 hrunA hrunB hic hid hct hdq hpiece
  exact ⟨d',e',hd.trans_le hd'.1,hd'.2,he.trans_le he'.1,he'.2,
    (image_mono (Icc_subset_Icc_left hclT)).trans hrunA,(image_mono (Icc_subset_Icc_left hclQ)).trans hrunB,
    hpiece',hnon⟩

end IGBlueprint.Lib.N6_4
