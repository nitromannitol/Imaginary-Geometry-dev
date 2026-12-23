import IGBlueprint.Lib.N72_8FinLjfFam
import IGBlueprint.Lib.N72_8FinLjfBad

/-!
# Node 72.8: `LandAcc`

`ae_miss`: almost surely for the product law no landing after a jump of the path of `g` is over the circle; the event is measurable by `N61_1.measurable_jump_test`. **`landAcc`**: the probe from
a rational point near the end of an excursion runs with the wall through the end; the path of the field `g` of the common lemma runs with the probe (`Lst.follow`), so it lands there
after a jump.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Rec Good shape banks used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (gap fut rad rcd TestFamily Merge excursionRecord)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open Lst (wgt wrd pfl Prs Tok)

variable {p : ConeProfile} {s : Side} {j : ℕ}

/-- **No landing after a jump over the circle.** -/
theorem ae_miss {k h : ℝ} (hk : flowing k) (hW : (Word.adjacent h (-2-h)).ready) {l : Measure Rec} [IsFiniteMeasure l] (q : ℝ) :
    ∀ᵐ v ∂l.prod ((Word.adjacent h (-2-h)).field k), ∀ s t y, N61_1.skips (pg k (.adjacent h (-2-h)) v.2).1 s t y → (v.1, y + q) ∉ Bad := by
  have hpW : IsProbabilityMeasure ((Word.adjacent h (-2-h)).field k) := N7_1F.isProb_word _ _
  have mE : MeasurableSet {v : Rec × ℝ | (v.1, v.2 + q) ∈ Bad} := (measurable_fst.prodMk (measurable_snd.add_const q)) bad_meas
  have mJ := N61_1.measurable_jump_test mE (U := ∅) isClosed_empty
  have hF : AEMeasurable (fun v : Rec × HField => (v.1, (pg k (.adjacent h (-2-h)) v.2).1)) (l.prod ((Word.adjacent h (-2-h)).field k)) :=
    measurable_fst.aemeasurable.prodMk (measurable_fst.comp_aemeasurable ((pg_ae hk hW).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hone : ∀ C : Curve, C.firstTime ∅ = 1 := fun C => by unfold Curve.firstTime; simp
  have key := null_prod (hF.nullMeasurableSet_preimage mJ) (ae_of_all _ fun r => ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 key] with v hv s t y hs hy
    exact hv ⟨s, t, y, hs, by rw [hone]; exact hs.1.2, hy⟩
  · have hN : volume {y : ℝ | (r, y + q) ∈ Bad} = 0 := by
      have h1 := bad_sec r
      rw [← measure_preimage_add_right volume q] at h1; exact h1
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 (pg_all hk hW (N72_4Fin.Lnd.ae_lands hk.1 hW hN)))
    obtain ⟨s, t, y, hs, -, hy⟩ := hg
    exact fun h2 => h2.miss s t y hs hy

/-- What the path of the field `g` near the rational point `q` has. -/
structure Lnds (p : ConeProfile) (Q : Set Sample) (x : DiskPair) (s : Side) (j : ℕ) (q : ℝ) (g : HField) : Prop where
  mem : (wrd p s j, pg (dual p.K) (wrd p s j) g) ∈ Q
  simple : (pg (dual p.K) (wrd p s j) g).1.Simple
  off : N72_4Fin.Lnd.LandsOff ∅ (pg (dual p.K) (wrd p s j) g).1
  miss : ∀ s' t y, N61_1.skips (pg (dual p.K) (wrd p s j) g).1 s' t y → (rcd p x, y + q) ∉ Bad
  fld : restrictField (hCap (rad q)) g = coordField (hCap (rad q)) (fun y => y + (q : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s q)

/-- **Almost surely there is such a field near each rational point.** -/
theorem ae_lnds (hp : Fit p) {Q : Set Sample} (hQ : N62_8Fin.Carrier (dual p.K) Q) (s : Side) (j : ℕ) (hr : (wrd p s j).ready) {q : ℝ} (hq : q ∈ Ioo ((j : ℝ) - 1) j) (hq0 : 0 < rad q) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∃ g, Lnds p Q x s j q g := by
  have hk := N72_4Fin.flow hp
  have hpW : IsProbabilityMeasure ((wrd p s j).field (dual p.K)) := N7_1F.isProb_word _ _
  obtain ⟨P, l, ρ, hP, hl, mρ, eρ, hfst, hac, hG⟩ := past_stage (s := s) (j := j) hp hq0 (ζ := fun _ => q) measurable_const (E := univ) MeasurableSet.univ fun _ _ => ⟨hq, le_rfl⟩
  have mm : Measurable fun y : DiskPair × HField => (ρ y.1, y.2) := (mρ.comp measurable_fst).prodMk measurable_snd
  obtain ⟨S₁, b1, b2⟩ := N62_8Fin.exists_path_carrier (k := dual p.K) ⟨hk.1, hk.2.le⟩
  have a0 : ∀ᵐ u ∂paired (dual p.K) (wrd p s j), ((wrd p s j, u) ∈ Q ∧ u.1.Simple) ∧ N72_4Fin.Lnd.LandsOff ∅ u.1 :=
    ((hQ.2.2 _ hr).and ((b1.2.2 _ hr).mono fun u hu => (b2 _ hu).simple)).and (N72_4Fin.Lnd.ae_lands hk.1 hr measure_empty)
  have a1 : ∀ᵐ v ∂l.prod ((wrd p s j).field (dual p.K)), ((wrd p s j, pg (dual p.K) (wrd p s j) v.2) ∈ Q ∧ (pg (dual p.K) (wrd p s j) v.2).1.Simple) ∧
      N72_4Fin.Lnd.LandsOff ∅ (pg (dual p.K) (wrd p s j) v.2).1 := Measure.quasiMeasurePreserving_snd.ae (pg_all hk hr a0)
  have a2 : ∀ᵐ v ∂l.prod ((wrd p s j).field (dual p.K)), ∀ s' t y, N61_1.skips (pg (dual p.K) (wrd p s j) v.2).1 s' t y → (v.1, y + q) ∉ Bad := ae_miss hk hr q
  have a3 := ae_of_ae_map mm.aemeasurable (hac.ae_le (a1.and a2))
  have a4 : ∀ᵐ y ∂P, ρ y.1 = rcd p y.1 := ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le eρ)
  filter_upwards [hG {y | (((wrd p s j, pg (dual p.K) (wrd p s j) y.2) ∈ Q ∧ (pg (dual p.K) (wrd p s j) y.2).1.Simple) ∧
    N72_4Fin.Lnd.LandsOff ∅ (pg (dual p.K) (wrd p s j) y.2).1) ∧ ∀ s' t u, N61_1.skips (pg (dual p.K) (wrd p s j) y.2).1 s' t u → (rcd p y.1, u + q) ∉ Bad} (by
      filter_upwards [a3, a4] with y c1 c2
      exact ⟨c1.1, fun s' t u h => c2 ▸ c1.2 s' t u h⟩)] with x hx hf
  obtain ⟨g, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hx hf (mem_univ _)
  exact ⟨g, c1, c2, c3, c4, c5⟩

/-- **`LandAcc`: no excursion of a wall ends over the circle.** -/
theorem _root_.IGBlueprint.Lib.N72_8Fin.landAcc (hM : Merge) : Ljn.LandAcc := by
  intro p hp S _
  have hk := N72_4Fin.flow hp
  obtain ⟨Q, hQ⟩ := exists_rig hk
  obtain ⟨c', hc', hfine⟩ := N72_4Fin.rst
  obtain ⟨𝒯, t1, t2⟩ := Lst.exists_tok hp hQ hfine (B := fun _ _ _ => ∅) fun _ _ _ _ => ae_of_all _ fun _ => notMem_empty _
  have := N62_8Fin.countable_side
  have key : ∀ᵐ x ∂markedLaw p, ∀ (s : Side) (j : ℕ) (q : ℚ), (wrd p s j).ready → (q : ℝ) ∈ Ioo ((j : ℝ) - 1) j → 0 < rad q →
      x.1.fullFusion (markedWord p) (T p x.1) → ∃ g, Lnds p Q x s j q g := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun q => ?_
    by_cases h : (wrd p s j).ready ∧ (q : ℝ) ∈ Ioo ((j : ℝ) - 1) j ∧ 0 < rad q
    · filter_upwards [ae_lnds hp hQ.carrier s j h.1 h.2.1 h.2.2] with x hx _ _ _ using hx
    · exact ae_of_all _ fun x a b c => absurd ⟨a, b, c⟩ h
  filter_upwards [key, Lst.merge_cur hM hp t1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x k1 k2 k3 hf hs d hd s j t hj he
  have hg := k3 hf
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root (u := fut p x) rfl rfl rfl
  have hgap := N72_4Fin.Lnd.gap_exc hp hF hj he
  obtain ⟨-, ρ, hρ, hq⟩ := Lst.probe_at hc' t2 hF hj hgap (k2 hf d hd.rcd hd.root s j · hj hgap) he.1
  have hcell := N72_4Fin.Prb.cell he.1
  have hft := hd.root.foot
  set y := d.reading s t with hy
  obtain ⟨q, hqm, hqr, C, G, Z, v, b, c₁, c₂, θ, hJ, hrdy, hmem⟩ := hq (j - y) (by linarith [hcell.2, hft.2])
  have hRq : 0 < rad q := hρ.trans_le hqr
  obtain ⟨g, hL⟩ := k1 s j q hrdy ⟨by linarith [hqm.1, hcell.1], by linarith [hqm.2]⟩ hRq hf
  obtain ⟨ω, hω⟩ := Lst.follow hQ.rigid hc' hRq hJ (t2 s j _ hrdy hmem).2.1 hL.mem (hL.fld.trans hJ.field.symm)
  -- the end of the excursion on the path of `g`
  have hv := N72_4Fin.visit_real he.1
  obtain ⟨ht, a, hat, ha, ho, -⟩ := he
  have tm : t ∈ Icc v b := ⟨hJ.vt.le, hJ.tb.le⟩
  set a' := max a v with ha'
  have hat' : a' < t := max_lt hat hJ.vt
  have am : a' ∈ Icc v b := ⟨le_max_right _ _, hat'.le.trans hJ.tb.le⟩
  have hXt : (pg (dual p.K) (wrd p s j) g).1.run (ω t) = realPt (y - q) := N5_2L.translate_injective ((q : ℝ) : ℂ) (by
    rw [N5_2Fin.translate_realPt, sub_add_cancel]; exact (hω.run t tm).trans hv)
  have hsk := exc_skip hL.simple hL.off (hω.maps am).1.le (hω.mono am tm hat') (hω.maps tm).2.le (by linarith [hqm.1]) hXt fun u hu => by
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo hat'.le (hω.cont.mono (Icc_subset_Icc am.1 tm.2)) hu
    refine N72_4Fin.Prb.tr_half (z := q) ?_
    have h1 : (d.walls s).run r ∈ half := N72_4Fin.Lnd.open_mem (hd.root.walls s).2.1 ha.1 hat ht.1.2.le ho ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
    rw [← hω.run r ⟨am.1.trans hr.1.le, hr.2.le.trans tm.2⟩] at h1; exact h1
  have h2 := hL.miss _ _ _ hsk
  rw [sub_add_cancel] at h2
  obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ := hd.lap
  exact off_bad hg hd.rcd hN h2

end IGBlueprint.Lib.N72_8Fin.Ljf
