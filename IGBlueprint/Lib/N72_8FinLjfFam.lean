import IGBlueprint.Lib.N72_8FinLjfFld
import IGBlueprint.Lib.N72_8FinLjnDefs

/-!
# Node 72.8: `CutFam`

`pg k W g`: the path of the sample of the field `g`, and `g`. `null_prod`: Fubini for a null measurable set. `ae_pts`: for a point `ζ` of the past, almost surely for the product
law the path of `g` has the same rest as the line of `g` from each rational point. No statement for a fixed start is moved to a random one: the set of the bad pairs (start, field) is null
measurable (`Fla.pt_null`). **`cutFam : CutFam`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Rec used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (gap fut rad rcd TestFamily)
open IGBlueprint.Lib.N72_4Fin.Mg.Fla (Pt fw Dat pt_null ae_pt)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Lst (wgt wrd pfl)

variable {p : ConeProfile} {s : Side} {j : ℕ}

/-- The path of the sample of the field, with the field. -/
def pg (k : ℝ) (W : Word) (g : HField) : Curve × HField := ((sampleStage (k, W, g)).path, g)

theorem pg_ae {k : ℝ} (hk : flowing k) {W : Word} (hW : W.ready) : AEMeasurable (pg k W) (W.field k) := by
  have h := N37_3.aemeasurable_pathPair hk.1 hW.1
  rw [← N40_1Fin.sample_law hk hW] at h
  exact h.comp_measurable (Frh.meas_smp k W)

theorem pg_map {k : ℝ} (hk : flowing k) {W : Word} (hW : W.ready) : (W.field k).map (pg k W) = paired k W := by
  have h := N37_3.aemeasurable_pathPair hk.1 hW.1
  rw [← N40_1Fin.sample_law hk hW] at h
  unfold paired
  rw [← N40_1Fin.sample_law hk hW, AEMeasurable.map_map_of_aemeasurable h (Frh.meas_smp k W).aemeasurable]
  rfl

/-- An almost sure property of a sample, for the field. -/
theorem pg_all {k : ℝ} (hk : flowing k) {W : Word} (hW : W.ready) {Q : Curve × HField → Prop} (h : ∀ᵐ u ∂paired k W, Q u) : ∀ᵐ g ∂W.field k, Q (pg k W g) := by
  rw [← pg_map hk hW] at h
  exact ae_of_ae_map (pg_ae hk hW) h

/-- **Fubini for a null measurable set.** -/
theorem null_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν] {S : Set (α × β)} (hS : NullMeasurableSet S (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' S) = 0) : μ.prod ν S = 0 := by
  obtain ⟨t, ht, htm, hte⟩ := hS.exists_measurable_subset_ae_eq
  rw [← measure_congr hte]
  exact Measure.measure_prod_null_of_ae_null htm (h.mono fun a ha => measure_mono_null (fun b hb => ht hb) ha)

/-- **The lines of the field from the rational points**, seen from a point which depends on the past. -/
theorem ae_pts {k h : ℝ} (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} (hU : MarkSet k U) {X : Type} [MeasurableSpace X] {l : Measure X} [IsFiniteMeasure l]
    {ζ : X → ℝ} (hζ : Measurable ζ) (q : ℝ) : ∀ᵐ v ∂l.prod ((fw h).field k), q ≠ ζ v.1 → Pt k h U (q - ζ v.1) (pg k (fw h) v.2) := by
  have hW : (fw h).ready := N5_2.ready_of_legal (N72_4Fin.Mg.Fla.fw_legal h1 h2)
  have hpW : IsProbabilityMeasure ((fw h).field k) := N7_1F.isProb_word _ _
  have hF : AEMeasurable (fun v : X × HField => ((pg k (fw h) v.2, q - ζ v.1) : Dat)) (l.prod ((fw h).field k)) :=
    ((pg_ae hk hW).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).prodMk (measurable_const.sub (hζ.comp measurable_fst)).aemeasurable
  have hS : NullMeasurableSet {z : Dat | ¬ Pt k h U z.2 z.1} ((l.prod ((fw h).field k)).map fun v : X × HField => ((pg k (fw h) v.2, q - ζ v.1) : Dat)) := pt_null hU.car.1 _
  have hS' : NullMeasurableSet ((fun v : X × HField => ((pg k (fw h) v.2, q - ζ v.1) : Dat)) ⁻¹' {z : Dat | ¬ Pt k h U z.2 z.1}) (l.prod ((fw h).field k)) := by
    rw [Measure.map_congr hF.ae_eq_mk] at hS
    refine (hS.preimage (hF.measurable_mk.measurePreserving _).quasiMeasurePreserving).congr ?_
    filter_upwards [hF.ae_eq_mk] with v hv
    refine propext ?_
    show hF.mk _ v ∈ {z : Dat | ¬ Pt k h U z.2 z.1} ↔ ((pg k (fw h) v.2, q - ζ v.1) : Dat) ∈ {z : Dat | ¬ Pt k h U z.2 z.1}
    rw [← hv]
  have mN : MeasurableSet {v : X × HField | q ≠ ζ v.1} := (measurableSet_eq_fun measurable_const (hζ.comp measurable_fst)).compl
  have key := null_prod (hS'.inter mN.nullMeasurableSet) (ae_of_all _ fun r => ?_)
  · refine ae_iff.2 (measure_mono_null (fun v hv => ?_) key)
    obtain ⟨a, b⟩ := Classical.not_imp.1 hv
    exact ⟨b, a⟩
  · by_cases hr : q = ζ r
    · exact measure_mono_null (fun g hg => (hg.2 hr).elim) measure_empty
    · exact measure_mono_null (fun g hg => hg.1) (ae_iff.1 (pg_all hk hW (ae_pt hk h1 h2 hU (sub_ne_zero.2 hr))))

theorem wgt_mem (hp : Fit p) (hg : 0 < gap p s j) (hr : (wrd p s j).ready) : -2 < wgt p s j ∧ wgt p s j < 0 := by
  have h1 := div_pos hg (N17_1Fin.lam_pos (N72_4Fin.flow hp).1)
  have h2 : -2 < -2 - wgt p s j := by
    have h3 : -2 < (Word.adjacent (wgt p s j) (-2 - wgt p s j)).cum .right 0 := (N42_1Fin.ready_iff.1 hr).2 .right
    rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at h3
  refine ⟨?_, by linarith⟩
  unfold wgt; linarith

theorem rad_meas : Measurable rad := by
  unfold N72_4Fin.rad
  exact (measurable_fract.min (measurable_const.sub measurable_fract)).div_const 2

/-- The records for which the cut `Z` is in the lap and leaves the radius `R`. -/
def Evt (Z : Rec → ℝ) (j : ℕ) (R : ℝ) : Set Rec := {r | Z r ∈ Ioo (-1 : ℝ) 0 ∧ R < rad (Z r + j)}

theorem evt_meas {Z : Rec → ℝ} (hZ : Measurable Z) (j : ℕ) (R : ℝ) : MeasurableSet (Evt Z j R) :=
  (hZ measurableSet_Ioo).inter (measurableSet_lt measurable_const (rad_meas.comp (hZ.add_const _)))

/-- **One index of the family.** -/
theorem one_idx (hp : Fit p) {U : TestFamily} (hU : MarkSet (dual p.K) U) {Z : Rec → ℝ} (hZ : Measurable Z) (s : Side) (j : ℕ) (R : ℚ) :
    ∃ (w : Word) (P : Measure (DiskPair × HField)), (IsFiniteMeasure P ∧ P.map Prod.fst ≪ markedLaw p ∧ heldLaw (dual p.K) P fun y => heldS (dual p.K) (w, 0) y.2) ∧
      ∀ G : Set (DiskPair × HField), (∀ᵐ y ∂P, y ∈ G) → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → 1 ≤ j → 0 < gap p s j → (wrd p s j).ready →
        Z (rcd p x) ∈ Ioo (-1 : ℝ) 0 → (0 : ℝ) < R → (R : ℝ) < rad (Z (rcd p x) + j) → ∃ g, (x, g) ∈ G ∧ w = wrd p s j ∧ Ljn.Near p U x s j (Z (rcd p x) + j) R g := by
  have hk := N72_4Fin.flow hp
  by_cases hC : 0 < gap p s j ∧ (wrd p s j).ready ∧ (0 : ℝ) < R
  swap
  · refine ⟨.bare, 0, ⟨inferInstance, by rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _, Lst.held_const hk N1_3.bare_ready (by
      rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _)⟩, fun G _ => ae_of_all _ fun x _ _ a b _ c _ => absurd ⟨a, b, c⟩ hC⟩
  obtain ⟨hg, hr, hR⟩ := hC
  obtain ⟨w1, w2⟩ := wgt_mem hp hg hr
  have hpW : IsProbabilityMeasure ((wrd p s j).field (dual p.K)) := N7_1F.isProb_word _ _
  obtain ⟨P, l, ρ, hP, hl, mρ, eρ, hfst, hac, hG⟩ := past_stage (s := s) (j := j) hp hR (hZ.add_const (j : ℝ)) (evt_meas hZ j R) fun r hr => by
    refine ⟨⟨?_, ?_⟩, hr.2.le⟩
    · linarith [hr.1.1]
    · linarith [hr.1.2]
  have mm : Measurable fun y : DiskPair × HField => (ρ y.1, y.2) := (mρ.comp measurable_fst).prodMk measurable_snd
  have hsnd : P.map Prod.snd ≪ (wrd p s j).field (dual p.K) := by
    have h1 := (hac.map measurable_snd).trans (Measure.quasiMeasurePreserving_snd (μ := l) (ν := (wrd p s j).field (dual p.K))).absolutelyContinuous
    rwa [Measure.map_map measurable_snd mm] at h1
  refine ⟨wrd p s j, P, ⟨hP, hfst, Lst.held_const hk hr hsnd⟩, fun G hGG => ?_⟩
  -- the properties of the pair of the past and the field
  have a1 : ∀ᵐ v ∂l.prod ((wrd p s j).field (dual p.K)), (wrd p s j, pg (dual p.K) (wrd p s j) v.2) ∈ U :=
    Measure.quasiMeasurePreserving_snd.ae (pg_all hk hr (hU.car.2.2 _ hr))
  have a2 : ∀ᵐ v ∂l.prod ((wrd p s j).field (dual p.K)), ∀ q : ℚ, (q : ℝ) ≠ Z v.1 + j → Pt (dual p.K) (wgt p s j) U (q - (Z v.1 + j)) (pg (dual p.K) (wrd p s j) v.2) :=
    ae_all_iff.2 fun q => ae_pts hk w1 w2 hU (hZ.add_const (j : ℝ)) q
  have a3 := ae_of_ae_map mm.aemeasurable (hac.ae_le (a1.and a2))
  have a4 : ∀ᵐ y ∂P, ρ y.1 = rcd p y.1 := ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le eρ)
  filter_upwards [hG (G ∩ {y | ((wrd p s j, pg (dual p.K) (wrd p s j) y.2) ∈ U ∧ ∀ q : ℚ, (q : ℝ) ≠ Z (ρ y.1) + j →
    Pt (dual p.K) (wgt p s j) U (q - (Z (ρ y.1) + j)) (pg (dual p.K) (wrd p s j) y.2)) ∧ ρ y.1 = rcd p y.1}) (hGG.and (a3.and a4))] with x hx hf _ _ _ h1 _ h2
  obtain ⟨g, ⟨g1, ⟨g2, g3⟩, g4⟩, g5⟩ := hx hf ⟨h1, h2⟩
  refine ⟨g, g1, rfl, g2, g5, ?_⟩
  have g4' : ρ x = rcd p x := g4
  intro q hq
  have h3 := g3 q
  simp only [g4'] at h3
  exact h3 hq

/-- **`CutFam`: the fibre law at points which depend on the past.** -/
theorem _root_.IGBlueprint.Lib.N72_8Fin.cutFam : Ljn.CutFam := by
  intro p hp U hU Z hZ
  have := N62_8Fin.countable_side
  have : Nonempty (ℕ × Side × ℕ × ℚ) := ⟨(0, .left, 0, 0)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Side × ℕ × ℚ)
  choose w P h1 h2 using fun i : ℕ × Side × ℕ × ℚ => one_idx hp hU (hZ i.1) i.2.1 i.2.2.1 i.2.2.2
  refine ⟨fun n => w (e n), fun n => P (e n), ⟨fun n => (h1 _).1, fun n => (h1 _).2.1, fun n => (h1 _).2.2⟩, fun G hG => ?_⟩
  filter_upwards [ae_all_iff.2 fun n => h2 (e n) (G n) (hG n)] with x hx hf m s j R hj hg hr hm hR hR'
  obtain ⟨n, hn⟩ := he (m, s, j, R)
  have h3 := hx n hf
  rw [hn] at h3
  obtain ⟨g, g1, g2, g3⟩ := h3 hj hg hr hm hR hR'
  exact ⟨n, g, g1, by rw [hn]; exact g2, g3⟩

end IGBlueprint.Lib.N72_8Fin.Ljf
