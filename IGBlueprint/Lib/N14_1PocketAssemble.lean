import IGBlueprint.Lib.N14_1PocketContinue
import IGBlueprint.Lib.N14_1PocketRoot
import IGBlueprint.Lib.N14_1PocketFieldLaw
import IGBlueprint.S04Local
import IGBlueprint.Lib.N27_4_PocketLaw
import IGBlueprint.Lib.N5_3ExteriorWord

/-!
# Node 14.1, existence at four: assembly

IG.tex 6775-6792. The samples of node 7.4 for the global flow line are drawn under the
conditional field law, those of the pocket flow line from the pocket field law, and the
continuation step joins them. What is left is the launch agreement: a proper piece of the pocket
line is carried by the pocket chart onto a proper piece of the global line.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- An almost sure property of the law of `U ∘ G` holds under the conditional laws of `G`. -/
theorem ae_kernel_of_ae {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hK : Given P F G K) {U : Y → Z} (hU : Measurable U) {Q : Z → Prop}
    (hQ : ∀ᵐ z ∂P.map (fun ω => U (G ω)), Q z) :
    ∀ᵐ c ∂P.map F, ∀ᵐ y ∂K c, Q (U y) := by
  obtain ⟨N, hsub, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have hUG : AEMeasurable (fun ω => U (G ω)) P := hU.comp_aemeasurable hK.2.1
  have he := hK.2.2.2.2 univ (U ⁻¹' N) MeasurableSet.univ (hU hN)
  have h0 : P {ω | F ω ∈ (univ : Set X) ∧ G ω ∈ U ⁻¹' N} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hUG hN] at hz
    exact measure_mono_null (fun ω h => h.2) hz
  rw [h0, preimage_univ, Measure.restrict_univ] at he
  have hm : AEMeasurable (fun c => K c (U ⁻¹' N)) (P.map F) :=
    (Measure.measurable_coe (hU hN)).comp_aemeasurable hK.2.2.1
  rw [← lintegral_map' hm hK.1] at he
  filter_upwards [(lintegral_eq_zero_iff' hm).1 he.symm] with c hc
  rw [ae_iff]
  exact measure_mono_null (fun y hy => hsub hy) hc

theorem ae_field_of_chordal {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) {Q : Curve → Prop}
    (hQ : ∀ᵐ c ∂chordal k v, Q c) : ∀ᵐ h ∂v.field k, Q (graphPath k v h) := by
  have hpl := pathOf_graphPath hk hv (hasLawOn_id (v.field k))
  have hm : (v.field k).map (graphPath k v) = chordal k v := by
    rw [← N15_6.paired_fst hk hv, ← hpl.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpl.1]
    rfl
  exact ae_of_ae_map (N15_6.fieldGraph_graphPath hk hv).1.aemeasurable (hm.symm ▸ hQ)

theorem ae_field_of_paired {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered)
    {Q : Curve × HField → Prop} (hQ : ∀ᵐ z ∂paired k v, Q z) :
    ∀ᵐ h ∂v.field k, Q (graphPath k v h, h) := by
  have hpl := pathOf_graphPath hk hv (hasLawOn_id (v.field k))
  exact ae_of_ae_map hpl.1 (hpl.2.symm ▸ hQ)

theorem halfChord_of_good {c : Curve} (hc : N4_5I.Good c) : halfChord c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [N7_4.curve_start_eq_run_zero]; exact hc.2.1
  · rw [N7_4.curve_finish_eq_run_one]; exact hc.2.2.1
  · exact hc.2.2.2.1

/-- **The pocket line is the global line**, under the conditional field law, once the two agree
at the start. `T` turns the conditioned field into the field of the global line. -/
theorem ae_map_of_launch {k : ℝ} (hk : ordinary k) {w₀ : Word} (hw₀ : w₀.legal) (s : Side)
    (Sel : Curve → Pocket → Prop)
    {μ : Measure Curve} {K : Curve → Measure HField} {T : HField → HField}
    (hpush : ∀ Q : HField → Prop, (∀ᵐ h ∂w₀.field k, Q h) → ∀ᵐ c ∂μ, ∀ᵐ H ∂K c, Q (T H))
    (hcurve : ∀ᵐ c ∂μ, N4_5I.Good c ∧ Disjoint c.realTrace s.ray)
    (hfield : ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = s →
      (pocketWord w₀ p.chart s).legal ∧
        HasLawOn (K c) (fun H => p.inPocket k (T H)) ((pocketWord w₀ p.chart s).field k))
    (hlaunch : ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = s → Sel c p → ∀ᵐ H ∂K c,
      ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
        ((graphPath k (pocketWord w₀ p.chart s) (p.inPocket k (T H))).part 0 t₀).map p.chart =
          (graphPath k w₀ (T H)).part 0 s₀) :
    ∀ᵐ c ∂μ, ∀ p : Pocket, p.ofChord c → p.side = s → Sel c p → ∀ᵐ H ∂K c,
      graphPath k w₀ (T H) =
        (graphPath k (pocketWord w₀ p.chart s) (p.inPocket k (T H))).map p.chart := by
  have h41 : N4_6.Launch41 k := (n4_1 k hk.1).1
  have hw₀r : w₀.ready := N5_2.ready_of_legal hw₀
  choose G_int hGint_m hGint using
    N4_6ReceiverCharts.exists_receiver_graphs hk.1 (v := 0) (by norm_num) h41 s
  choose G_real hGreal_m hGreal using fun q : N7_4.SideRealCapIndex w₀ s =>
    N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2.2 h41 s
  have D_poly := fun cs : N7_4.GoodPolyIndex w₀ s => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
    Classical.choice (N6_4.exists_int_disk_charts N6_4.stdCap_valid cs.2.choose_spec i)
  have R_poly := fun cs : N7_4.GoodPolyIndex w₀ s => fun i : N6_4.IntChartIndex N6_4.stdCap =>
    Classical.choice (N6_4.exists_int_receiver_charts N6_4.stdCap_valid cs.2.choose_spec w₀ i
      (D_poly cs i.1))
  have D_real := fun qr : N7_4.SideRealCapIndex w₀ s =>
    fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
    Classical.choice (N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid
      (N6_4.bankA_good hw₀r qr.2.1 qr.2.2.1 qr.2.2.2.1) i)
  have R_real := fun qr : N7_4.SideRealCapIndex w₀ s =>
    fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
    Classical.choice (N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid
      (N6_4.bankA_good hw₀r qr.2.1 qr.2.2.1 qr.2.2.2.1) w₀ i (D_real qr i.1))
  have hcum : ∀ r : ℝ, 0 ≤ r → -2 < w₀.cum s r := hw₀.2 s
  have hchord : ∀ᵐ c ∂chordal k w₀, halfChord c ∧
      (∀ x ∈ s.ray, x ∈ w₀.marks → x ∉ c.realTrace) := by
    filter_upwards [N4_5I.C3a k _ hk hw₀r hw₀, N7_4.ae_avoid_side_marks_chord hk hw₀r s]
      with c hc hm
    refine ⟨halfChord_of_good hc, fun x hx hxm => hm x hxm hx ?_⟩
    have h1 := hcum |x| (abs_nonneg x)
    have h2 := hk.2
    unfold crit
    linarith
  have hglob : ∀ᵐ h ∂w₀.field k, ∃ a : Stage, a.path = graphPath k w₀ h ∧
      N7_4.FixedPolySamples k w₀ s G_int G_real D_poly R_poly D_real R_real a h ∧
      halfChord a.path ∧ (∀ x ∈ s.ray, x ∈ w₀.marks → x ∉ a.path.realTrace) := by
    filter_upwards [ae_field_of_paired hk.1 hw₀.1 (N7_4.ae_fixedPolySamples hk hw₀r s G_int
      hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real),
      ae_field_of_chordal hk.1 hw₀.1 hchord] with h ha hc
    obtain ⟨a, hap, hsa⟩ := ha
    exact ⟨a, hap, hsa, hap ▸ hc.1, hap ▸ hc.2⟩
  filter_upwards [hpush _ hglob, hcurve, hfield, hlaunch] with c hg hc hf hl p hp hs hsel
  obtain ⟨hv, hlaw⟩ := hf p hp hs
  have hvr : (pocketWord w₀ p.chart s).ready := N5_2.ready_of_legal hv
  have D_polyB := fun (cs : N7_4.GoodPolyIndex w₀ s)
      (hgd : (N7_4.polyBankB (pocketWord w₀ p.chart s) p cs.1).good N6_4.stdCap
        (N7_4.polyBankVal w₀ s cs.1) s)
      (i : N6_4.IntDiskIndex N6_4.stdCap) =>
    Classical.choice (N6_4.exists_int_disk_charts N6_4.stdCap_valid hgd i)
  have R_polyB := fun (cs : N7_4.GoodPolyIndex w₀ s)
      (hgd : (N7_4.polyBankB (pocketWord w₀ p.chart s) p cs.1).good N6_4.stdCap
        (N7_4.polyBankVal w₀ s cs.1) s)
      (i : N6_4.IntChartIndex N6_4.stdCap) =>
    Classical.choice (N6_4.exists_int_receiver_charts N6_4.stdCap_valid hgd
      (pocketWord w₀ p.chart s) i (D_polyB cs hgd i.1))
  have D_realB := fun (qr : N7_4.SideRealCapIndex w₀ s)
      (hgd : (N7_4.bankB_inv (pocketWord w₀ p.chart s) p qr.1.1 qr.1.2).good N6_4.stdCap
        (w₀.cum s |(qr.1.1 : ℝ) - qr.1.2|) s)
      (i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap) =>
    Classical.choice (N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid hgd i)
  have R_realB := fun (qr : N7_4.SideRealCapIndex w₀ s)
      (hgd : (N7_4.bankB_inv (pocketWord w₀ p.chart s) p qr.1.1 qr.1.2).good N6_4.stdCap
        (w₀.cum s |(qr.1.1 : ℝ) - qr.1.2|) s)
      (i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap) =>
    Classical.choice (N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid hgd
      (pocketWord w₀ p.chart s) i (D_realB qr hgd i.1))
  have hopp : ∀ r : ℝ, 0 ≤ r → 0 ≤ (pocketWord w₀ p.chart s).cum s.opp r := by
    intro r _
    rw [cum_list']
    cases s <;> simp [pocketWord, Word.atSide, Side.opp, Side.select]
  have hpchord : ∀ᵐ c ∂chordal k (pocketWord w₀ p.chart s),
      halfChord c ∧ Disjoint c.realTrace s.opp.ray := by
    filter_upwards [N4_5I.C3a k _ hk hvr hv, ae_avoid_full hk hv s.opp hopp] with c hc ho
    exact ⟨halfChord_of_good hc, ho⟩
  have hpoc : ∀ᵐ f ∂(pocketWord w₀ p.chart s).field k, ∃ b : Stage,
      b.path = graphPath k (pocketWord w₀ p.chart s) f ∧
      N7_4.PocketPolySamples k w₀ (pocketWord w₀ p.chart s) s p G_int G_real D_polyB R_polyB
        D_realB R_realB b f ∧
      halfChord b.path ∧ Disjoint b.path.realTrace s.opp.ray := by
    filter_upwards [ae_field_of_paired hk.1 hv.1 (N7_4.ae_pocketPolySamples hk hvr s p G_int
      hGint_m hGint G_real hGreal_m hGreal D_polyB R_polyB D_realB R_realB),
      ae_field_of_chordal hk.1 hv.1 hpchord] with f hb hc'
    obtain ⟨b, hbp, hsb⟩ := hb
    exact ⟨b, hbp, hsb, hbp ▸ hc'.1, hbp ▸ hc'.2⟩
  filter_upwards [hg, ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hpoc), hl p hp hs hsel] with H ha hb hstart
  obtain ⟨a, hap, hsa, hac, ham⟩ := ha
  obtain ⟨b, hbp, hsb, hbc, hbo⟩ := hb
  rw [← hap, ← hbp] at hstart ⊢
  exact (map_eq_of_launch hw₀r hcum hc.1 hc.2 hp hs hvr hsa hsb hac hbc ham hbo hstart).symm

theorem same_word_data {k : ℝ} (hk : 0 < k) {v u : Word} (hv : v.ordered) (hu : u.ordered)
    (hc : ∀ s r, 0 ≤ r → v.cum s r = u.cum s r) :
    v.field k = u.field k ∧ graphPath k v = graphPath k u := by
  refine ⟨N5_3.word_field_eq_of_cum hv hu hc, ?_⟩
  have h := N27_4.paired_eq_of_cum hk hv hu hc
  unfold graphPath
  congr 1
  funext G
  unfold FieldGraph
  rw [h]

/-- The pocket word of `w.more 2 0` on the right is the recharted right word of `w`, up to a
mark of weight zero. -/
theorem pocketWord_more_right {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {c : Curve}
    (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.right.ray) {p : Pocket}
    (hp : p.ofChord c) (hs : p.side = .right) :
    (pocketWord (w.more 2 0) p.chart .right).legal ∧
      (pocketWord (w.more 2 0) p.chart .right).field k =
        (⟨[], w.rechart p.chart .right⟩ : Word).field k ∧
      graphPath k (pocketWord (w.more 2 0) p.chart .right) =
        graphPath k (⟨[], w.rechart p.chart .right⟩ : Word) := by
  have hl : (pocketWord (w.more 2 0) p.chart .right).legal :=
    (right_pocket_word (legal_more' hw zero_le_two le_rfl) hc hav hp hs).1
  have hv := (right_pocket_word hw hc hav hp hs).1
  refine ⟨hl, same_word_data hk hl.1 hv.1 fun s r hr => ?_⟩
  cases s
  · rfl
  · have e : (pocketWord (w.more 2 0) p.chart .right).cum .right r =
        ((⟨[], w.rechart p.chart .right⟩ : Word).more 0 0).cum .right r := by
      rw [cum_list', cum_list']
      simp [pocketWord, Word.rechart, Word.more, Word.atSide, Side.select]
    rw [e, cum_more' _ 0 0 .right hr]
    simp [Side.select]

theorem pocketWord_more_left {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {c : Curve}
    (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray) {p : Pocket}
    (hp : p.ofChord c) (hs : p.side = .left) :
    (pocketWord (w.more 0 2) p.chart .left).legal ∧
      (pocketWord (w.more 0 2) p.chart .left).field k =
        (⟨w.rechart p.chart .left, []⟩ : Word).field k ∧
      graphPath k (pocketWord (w.more 0 2) p.chart .left) =
        graphPath k (⟨w.rechart p.chart .left, []⟩ : Word) := by
  have hl : (pocketWord (w.more 0 2) p.chart .left).legal :=
    (left_pocket_word (legal_more' hw le_rfl zero_le_two) hc hav hp hs).1
  have hv := (left_pocket_word hw hc hav hp hs).1
  refine ⟨hl, same_word_data hk hl.1 hv.1 fun s r hr => ?_⟩
  cases s
  · have e : (pocketWord (w.more 0 2) p.chart .left).cum .left r =
        ((⟨w.rechart p.chart .left, []⟩ : Word).more 0 0).cum .left r := by
      rw [cum_list', cum_list']
      simp [pocketWord, Word.rechart, Word.more, Word.atSide, Side.select]
    rw [e, cum_more' _ 0 0 .left hr]
    simp [Side.select]
  · rfl

end IGBlueprint.Lib.N14_1
