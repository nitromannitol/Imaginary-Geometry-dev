import IGBlueprint.Lib.N69_2FinOwn
import IGBlueprint.Lib.N59_1FinTrkTst
import IGBlueprint.Lib.N62_6FinQRd
import IGBlueprint.Lib.N9_4FinMirA
import IGBlueprint.Lib.N63_4FinEst

/-!
# Node 69.2: the first strand of the marked continuation

`exists_both`: a carrier which contains with each sample also its mirror image. `Rdm.strand`: for random boundary data the first strand of the walk with the angle `0` is
almost surely a tested sample. `single_rdm`: the data and the field of the marked continuation at the chosen corner are random boundary data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW turnW_heights turnW_marks)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Tested exists_tested)
open IGBlueprint.Lib.N62_7Fin (Slit Rnd viewed viewed_valid slit_valid)
open IGBlueprint.Lib.N62_5Fin (viewOf)

variable {k K : ℝ} {w : Word} {u : ℂ} {C : Set Sample}

/-- The samples of `C` whose mirror images are in `C`. -/
def bothOf (C : Set Sample) : Set Sample := {p | p ∈ C ∧ (p.1.swap, N62_6Fin.twin p.2) ∈ C}

theorem meas_optMap {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {g : α → β} (hg : Measurable g) : Measurable (Option.map g) := by
  refine measurable_generateFrom fun A hA => ?_
  rcases hA with rfl | ⟨A, hA, rfl⟩
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl (by ext o; cases o <;> simp))
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hg hA, by ext o; cases o <;> simp⟩)

theorem meas_swap : Measurable Word.swap := by
  have hg : Measurable fun p : ℝ × ℝ => (-p.1, p.2) := measurable_fst.neg.prodMk measurable_snd
  have key : ∀ s : Side, Measurable fun w : Word => (w.atSide s).map fun p : ℝ × ℝ => (-p.1, p.2) := fun s =>
    StageLaw.measurable_of_comap <| measurable_pi_iff.2 fun i => by
      simp only [Function.comp_apply, List.getElem?_map]
      exact (meas_optMap hg).comp (((measurable_pi_apply i).comp (comap_measurable _)).comp (N42_1Fin.measurable_atSide measurable_id s))
  exact N42_1Fin.measurable_word (key .right) (key .left)

theorem both_carrier (hk : 0 < k) (hC : Carrier k C) : Carrier k (bothOf C) := by
  have hm : Measurable fun p : Sample => (p.1.swap, N62_6Fin.twin p.2) := (meas_swap.comp measurable_fst).prodMk (N62_6Fin.meas_twin.comp measurable_snd)
  refine ⟨hC.1.inter (hm hC.1), fun p hp => hC.2.1 p hp.1, fun w hw => ?_⟩
  have h1 := hC.2.2 w.swap (N9_4Fin.ready_swap.2 hw)
  rw [← N62_6Fin.paired_mir hk hw.1] at h1
  filter_upwards [hC.2.2 w hw, ae_of_ae_map N62_6Fin.meas_twin.aemeasurable h1] with z a b using ⟨a, b⟩

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField}

/-- **The first strand of random data is tested.** -/
theorem Rdm.strand (h : Rdm P k old κ B f) (hk : flowing k) (hC : Carrier k C) : ∀ᵐ g ∂P, (turnW k ((B g).word k 0 0) 0).ready →
    Tested k C (turnW k ((B g).word k 0 0) 0) (sampleStage (k, turnW k ((B g).word k 0 0) 0, f g)) (f g) := by
  obtain ⟨E, hE, h1, h2⟩ := exists_tested hk hC
  have hS := N42_1Fin.sampler
  have hW : AEMeasurable (fun g => turnW k ((B g).word k 0 0) 0) P :=
    (N42_1Fin.measurable_turnW (V := fun w : Word => w) measurable_id k (δ := fun _ => 0) measurable_const).comp_aemeasurable h.word
  have hall : AEMeasurable (fun g => (turnW k ((B g).word k 0 0) 0, (sampleStage (k, turnW k ((B g).word k 0 0) 0, f g), f g))) P :=
    hW.prodMk ((hS.1.comp_aemeasurable (aemeasurable_const.prodMk (hW.prodMk h.fld))).prodMk h.fld)
  have h3 := h.transfer (G := fun _ => True) (q := fun b ω => (turnW k (b.word k 0 0) 0).ready →
      (turnW k (b.word k 0 0) 0, (sampleStage (k, turnW k (b.word k 0 0) 0, ω), ω)) ∈ E) (ae_of_all _ fun _ => trivial) (fun b hb _ => ?_) ?_
  · exact h3.mono fun g a b => h2 _ _ _ (a b)
  · by_cases hr : (turnW k (b.word k 0 0) 0).ready
    swap; · exact ae_of_all _ fun _ a => absurd a hr
    set W := turnW k (b.word k 0 0) 0 with hWd
    have e1 : W.field k = b.law := by
      rw [← N42_1Fin.field_word hk.1 hb, ← N4_1.paired_snd' hk.1 hr.1, ← N4_1.paired_snd' hk.1 (N5_2.word_ordered b k 0 0),
        N33_1FinBd.paired_eq_of_heights hk.1 hr.1 (N5_2.word_ordered b k 0 0) (finite_singleton 0) fun y hy => ?_]
      rw [hWd, turnW_heights hk.1 _ _ hy, zero_mul, add_zero]
    have hm : Measurable fun ω : HField => (W, (sampleStage (k, W, ω), ω)) :=
      measurable_const.prodMk ((hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id)
    have h4 : ∀ᵐ p ∂coupled k W, (W, (sampleStage (k, W, p.2), p.2)) ∈ E := by
      filter_upwards [h1 W hr, hS.2 k ⟨hk.1, hk.2.le⟩ W hr] with p a a'
      rw [a']; exact a
    have h5 : ∀ᵐ ω ∂(coupled k W).map Prod.snd, (W, (sampleStage (k, W, ω), ω)) ∈ E := (ae_map_iff measurable_snd.aemeasurable (hm hE)).2 h4
    rw [N37_3.coupled_snd hk.1 hr.1, e1] at h5
    exact h5.mono fun _ a _ => a
  · have hr : NullMeasurableSet {g | (turnW k ((B g).word k 0 0) 0).ready} P :=
      hW.nullMeasurableSet_preimage (s := {w : Word | w.ready}) (N42_1Fin.measurableSet_ready measurable_id)
    have := hr.compl.union (hall.nullMeasurableSet_preimage hE)
    convert this using 1
    ext g; exact imp_iff_not_or

/-! ### The marked continuation at the chosen corner -/

/-- The data of the marked continuation. -/
def sngD (a : Arrival) : Steps := a.singleData a.chosen
/-- The field of the marked continuation, from the field of the slit. -/
def sngU (a : Arrival) (T : HField) : HField := shift (viewOf a a.chosen T) (a.chosen.sign * a.cornerShift a.chosen)

theorem sng_same {a a' : Arrival} (h : SameRecord.sameSetting a a') : sngD a = sngD a' := by
  unfold sngD Arrival.singleData; rw [SameRecord.chosen_eq h, SameRecord.viewedData_eq h, SameRecord.cornerShift_eq h]

theorem sngU_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (T : HField) : sngU a T = sngU a' T := by
  unfold sngU viewOf; rw [SameRecord.chosen_eq h, SameRecord.cornerShift_eq h, SameRecord.port_eq h]

theorem sng_law {a : Arrival} (hz : Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) : HasLawOn a.slitData.law (sngU a) (sngD a).law := by
  have hs := slit_valid hz hb
  obtain ⟨m1, h1⟩ := N62_5Fin.view_fol hs a.chosen
  obtain ⟨m2, h2⟩ := h1.shift (a.chosen.sign * a.cornerShift a.chosen)
  rw [Measure.map_map m2 m1] at h2
  exact ⟨(m2.comp m1).aemeasurable, h2.eq (viewed_valid hs _ _) finite_empty fun _ _ => rfl⟩

theorem meas_view {Ω : Type} [MeasurableSpace Ω] (s : Side) (c : ℝ) {F : Ω → HField} (hF : Measurable F) :
    Measurable fun g => shift (s.select (N43_3Fin.flip (F g)) (F g)) c := by
  cases s
  · exact (ExtMillerWu.meas_shift c).comp (N43_3Fin.meas_flip.comp hF)
  · exact (ExtMillerWu.meas_shift c).comp hF

theorem meas_mv {Ω : Type} [MeasurableSpace Ω] {F : Ω → HField} {q : Ω → ℝ} (hF : Measurable F) (hq : Measurable q) :
    Measurable fun g => moveField hWin (q g : ℂ) 0 (F g) := N62_7Fin.meas_moveF.comp (hF.prodMk hq)

theorem meas_side {Ω : Type} [MeasurableSpace Ω] (s : Side) {l r : Ω → ℝ} (hl : Measurable l) (hr : Measurable r) : Measurable (s.select l r) := by
  cases s; exacts [hl, hr]

/-- The chosen side, from the index. -/
def chs (m : ℤ) : Side := if m ≤ 0 then .right else .left

theorem sng_meas {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField} (hb : b.valid)
    (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P) (hunz : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).unzipped) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      Slit a.stem a.z a.x a.port a.seam) (k' : ℝ) :
    AEMeasurable (fun g => (sngD ⟨k,θ,b,z,h g⟩).word k' 0 0) P ∧
      AEMeasurable (fun g => sngU ⟨k,θ,b,z,h g⟩ (⟨k,θ,b,z,h g⟩ : Arrival).unzipped) P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  let A : HField → Arrival := fun g => ⟨k,θ,b,z,h g⟩
  obtain ⟨G, hG, hGm, hGs⟩ := ((hS.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hr, hlr, hR⟩ := N62_7Fin.rnd_slit (h := h) hb hGm (measurable_fst.comp hrcm) hp hS'
  have hU : ∀ g ∈ G, (A g).unzipped = hunz.mk _ g := fun g hg => (hGs g hg).2
  set n : HField → ℤ := fun g => (hrec.mk _ g).2.1 with hnd
  -- the port and the shift for a fixed index
  let q : ℤ → HField → ℝ := fun m => (chs m).select l r
  have hq : ∀ m, Measurable (q m) := fun m => meas_side _ hl hr
  let T : ℤ → ℝ := fun m => (chs m).sign * (-(chs m).sign * lam k - arriveHeight k m (chs m))
  have hi : ∀ g ∈ G, (A g).index = n g := fun g hg => (hS' g hg).2.2.1
  have hc : ∀ g ∈ G, (A g).chosen = chs (n g) := fun g hg => by unfold Arrival.chosen chs; rw [hi g hg]
  have hq' : ∀ g ∈ G, (A g).port (A g).chosen = q (n g) g := fun g hg => by
    rw [hc g hg]; show _ = (chs (n g)).select l r g
    cases chs (n g); exacts [(hlr g hg).1, (hlr g hg).2]
  have hT : ∀ g ∈ G, (A g).chosen.sign * (A g).cornerShift (A g).chosen = T (n g) := fun g hg => by
    unfold Arrival.cornerShift; rw [hc g hg, hi g hg]
  constructor
  · have hW : ∀ m : ℤ, ∃ W : HField → Word, Measurable W ∧ ∀ g ∈ G ∩ n ⁻¹' {m}, (sngD (A g)).word k' 0 0 = W g := fun m => by
      have h3 : Rnd (G ∩ n ⁻¹' {m}) fun g => sngD (A g) := by
        refine (((hR m).seen (chs m) (hq m)).height (T m)).congr fun g hg => ?_
        have hm : n g = m := hg.2
        have e1 : (A g).viewedData (A g).chosen = N62_7Fin.seen (A g).chosen ((A g).port (A g).chosen) (A g).slitData := rfl
        show ((A g).viewedData (A g).chosen).withHeight _ = _
        rw [hT g hg.1, e1, hq' g hg.1, hc g hg.1, hm]
      exact h3.word (hGm.inter (hn (measurableSet_singleton m))) k'
    choose W hWm hWe using hW
    refine ⟨fun g => W (n g) g, N62_7Fin.glue hn hWm, ?_⟩
    exact Filter.mem_of_superset hG fun g hg => hWe _ g ⟨hg, rfl⟩
  · let V : ℤ → HField → HField := fun m g => shift ((chs m).select (N43_3Fin.flip (moveField hWin (q m g : ℂ) 0 (hunz.mk _ g))) (moveField hWin (q m g : ℂ) 0 (hunz.mk _ g))) (T m)
    have hV : ∀ m, Measurable (V m) := fun m => meas_view (chs m) (T m) (meas_mv hunz.measurable_mk (hq m))
    refine ⟨fun g => V (n g) g, N62_7Fin.glue hn hV, ?_⟩
    have key : ∀ g ∈ G, sngU (A g) (A g).unzipped = V (n g) g := fun g hg => by
      unfold sngU viewOf
      rw [hT g hg, hU g hg, hq' g hg, hc g hg]
    exact Filter.mem_of_superset hG key

/-- **The marked continuation as random boundary data.** -/
theorem sng_rdm (hK : narrow K) (hu : u ∈ H) : NullMeasurableSet (Reg K w u) (w.field K) ∧ ∃ κ,
    Rdm ((w.field K).restrict (Reg K w u)) (dual K) (Arrival.record ∘ low K w u) κ (fun g => sngD (low K w u g))
      fun g => sngU (low K w u g) (low K w u g).unzipped := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ≠ 2 := by
    have h1 : 2 < 16 / K := by rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
    exact h1.ne'
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have hlaw := N56_9Fin.out_law K w
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hkn := N62_5Fin.known_ae N62_1Fin.statement N62_5Fin.seamStep (θ := Side.right.θ+π-π) hK hb hz
  obtain ⟨hN, hG0⟩ := N62_5Fin.lawStep (dual K) (Side.right.θ+π-π) (w.outerSteps K) (-u⁻¹) hk hk2 hb hz hkn
  set A := low K w u with hA
  set P := (w.field K).restrict (Reg K w u) with hP
  rw [← hlaw] at hN hG0 hkn
  have hPm := N62_5Fin.map_restrict_null hm hN
  have hGu : Given P (Arrival.record ∘ A) (fun g => (A g).unzipped) fun r => (N62_5Fin.slitC (dual K) (Side.right.θ+π-π) (w.outerSteps K) r).law :=
    N73_1Fin.given_pull hm.aemeasurable (hPm ▸ hG0)
  have hNA : NullMeasurableSet (Reg K w u) (w.field K) := hN.preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩
  have hrm : AEMeasurable (Arrival.record ∘ A) P := hGu.1
  have hkA : ∀ᵐ g ∂P, N62_5Fin.Known (A g) := by
    refine (ae_restrict_iff'₀ hNA).2 ?_
    filter_upwards [ae_of_ae_map hm.aemeasurable hkn] with g h hg using h hg
  obtain ⟨κ, hG⟩ := N62_5Fin.exists_id hrm
  have hcon := N62_5Fin.const_ae hG
  have hlu := N62_5Fin.law_ae hG hGu
  have hS : ∀ᵐ g ∂P, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam := hkA.mono fun g h => h.slit
  obtain ⟨m1, m2⟩ := sng_meas (P := P) (k := dual K) (θ := Side.right.θ+π-π) (z := -u⁻¹) (h := centeredOut (dual K)) hb hrm hGu.2.1 hS (dual K)
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) := fun g g' h => ⟨rfl, rfl, rfl, h⟩
  refine ⟨hNA, κ, hG, hS.mono fun g h => viewed_valid (slit_valid h hb) _ _, m1, m2, ?_, ?_⟩
  · filter_upwards [hcon] with g a1
    filter_upwards [a1] with g' b1 using sng_same (hsame g g' b1)
  · filter_upwards [hcon, hlu, hS] with g a1 a2 a3
    have h1 := sng_law a3 hb
    have h3 : (κ ((Arrival.record ∘ A) g)).map (fun g' => (A g').unzipped) = (A g).slitData.law := a2.2
    have h2 : HasLawOn (κ ((Arrival.record ∘ A) g)) (fun g' => sngU (A g) (A g').unzipped) (sngD (A g)).law := by
      rw [← h3] at h1
      exact ⟨h1.1.comp_aemeasurable a2.1, (AEMeasurable.map_map_of_aemeasurable h1.1 a2.1).symm.trans h1.2⟩
    have h4 : (fun g' => sngU (A g') (A g').unzipped) =ᵐ[κ ((Arrival.record ∘ A) g)] fun g' => sngU (A g) (A g').unzipped := by
      filter_upwards [a1] with g' b1 using sngU_same (hsame g g' b1) _
    exact ⟨h2.1.congr h4.symm, (Measure.map_congr h4).trans h2.2⟩

/-- **The first strand of the marked continuation is tested.** -/
theorem sng_strand (hK : narrow K) (hu : u ∈ H) (hC : Carrier (dual K) C) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit →
    let W := turnW (dual K) ((sngD (low K w u g)).word (dual K) 0 0) 0
    let f := sngU (low K w u g) (low K w u g).unzipped
    W.ready → Tested (dual K) C W (sampleStage (dual K, W, f)) f := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨h1, κ, h2⟩ := sng_rdm (w := w) hK hu
  exact (ae_restrict_iff'₀ h1).1 (h2.strand (N56_9Fin.flowing_dual hK.1) hC)

end IGBlueprint.Lib.N69_2Fin
