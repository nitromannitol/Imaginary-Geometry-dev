import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1FobNoi
import IGBlueprint.Lib.N79_1ForGen
import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N40_2RepStaD
import IGBlueprint.Lib.N10_6Match

/-!
# Node 79.1, second line: `StartStep`

21.2 for the first line at the capacity time 1 (`N28_4Fin.disk_restart`) gives the law of the reduced field of the punctured disc given the record of the stub.
`N79_2LiftRead.exists_lift` reads the field of the whole disc, on the sheet of the word of the record, from the word and the reduced field. The field raised by `d`
and turned by `rot` has the mean of the word `fore` (`fore_init`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob
open IGBlueprint.Lib.N29_1 (ExteriorRecord cutExteriorField)
open IGBlueprint.Lib.N40_2Rep (redD)

variable {p : PairParameters}

theorem prob_wp (hp : p.good) : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
  (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1

/-- The stub. -/
def stub (p : PairParameters) (k : Smp p) : ExteriorRecord := (one p k).record (ps p).ρ 1

theorem harm_contOn (a : CircleWord) (q C : ℝ) : ContinuousOn (a.harmonic q C) (points dWin) := by
  rw [N21_1Pair.points_diskWin]; exact (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn

/-- 21.2 for the first line at the time 1. -/
theorem stub_given (hp : p.good) : ∃ K : ExteriorRecord → Measure (ModField punctured (ps p).r),
    Given (wpField (ps p).r) (stub p) (fun k => (one p k).rechart (ps p) 1 k) K ∧
      ∀ᵐ k ∂wpField (ps p).r, K (stub p k) = (gffLaw dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C)).map (redD (ps p)) := by
  have i0 := prob_wp hp
  obtain ⟨K, hG, hK⟩ := N28_4Fin.disk_restart (ps_good hp) 1
  rw [N29_1.entrance_eq_map (ps_good hp) (one_version hp)] at hG hK
  have hT : Measurable fun k : Smp p => (planeVersion (ps p) k, k) := (one_version hp).1.prodMk measurable_id
  have h1 := given_pull hT hG
  refine ⟨K, h1, ?_⟩
  exact (ae_of_ae_map hT.aemeasurable (ae_of_ae_map hG.1 hK)).mono fun k hk => hk.2.2

/-- **The mean of the raised and turned field is that of the word `fore`.** -/
theorem fore_init (p : PairParameters) (v : ℝ) (k : Smp p) (z : ℂ) :
    (stub p k).2.2.harmonic (ps p).q (ps p).C (cis (rot p v k) * z) + p.d + rot p v k * ((ps p).r / (2 * π)) = (fore p v (gap p k)).harmonic p.q (cst p) z := by
  have h1 : (stub p k).2.2 = CircleWord.reciprocal (v + gap p k + rot p v k) (v + rot p v k) p.ρ := by
    show CircleWord.reciprocal ((one p k).w 1) ((one p k).v 1) p.ρ = _
    have e1 : rot p v k = (one p k).v 1 - v := rfl
    have e2 : gap p k = (one p k).X 1 := rfl
    have e3 : (one p k).v 1 = (one p k).w 1 - (one p k).X 1 := rfl
    congr 1 <;> rw [e1] <;> [rw [e2, e3]; skip] <;> ring
  rw [h1, harm_turn, fore_harm]
  have hr : (ps p).r = (p.ρ + 2) * lam p.q := rfl
  have hq : (ps p).q = p.q := rfl
  rw [hr, hq, lam_def]
  rcases eq_or_ne (Real.sqrt p.q) 0 with h0 | h0
  · simp [h0]
  · have := Real.pi_ne_zero
    field_simp; ring

/-- The rechart of the raised field. -/
theorem rechart_raise {e : PlaneRay} (he : e.generated) {s : Seed} (hs : s.good) (t c : ℝ) (k : WPField s.r) {b : DiskField}
    (hb : redD s b = e.rechart s t k) : redD s (shift b c) = e.rechart s t (k.raise c) := by
  have hr := N21_2.seed_r_pos hs
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (show reduceField s.r (restrictField punctured b) = reduceField s.r (cutExteriorField s e t k.rep) from hb)
  obtain ⟨i, hi⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (k.raise c)).symm
  refine N25_2Pin.reduce_eq_iff.2 (?_ : ∃ m : ℤ, cutExteriorField s e t (k.raise c).rep = _)
  refine ⟨j + i, ?_⟩
  rw [hi, N40_2Rep.cut_shift he, N40_2Rep.cut_shift he, hj, N40_2Rep.restrict_shift', N25_2Pin.shift_shift, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
  congr 1
  push_cast; ring

/-- The parts of the field of the disc: `b` is the field before the raise and the turn, on the sheet of the word of the record. -/
structure Parts (p : PairParameters) (v : ℝ) (E : Set DiskField) (b φ : Smp p → DiskField) : Prop where
  starts : Starts p v φ
  eq : ∀ᵐ k ∂wpField (ps p).r, φ k = turnF ((ps p).r / (2 * π)) p.d (b k, rot p v k)
  red : ∀ᵐ k ∂wpField (ps p).r, redD (ps p) (b k) = (one p k).rechart (ps p) 1 k
  cen : ∀ᵐ k ∂wpField (ps p).r, b k - regular dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C) ∈ E

theorem exists_parts (hp : p.good) (v : ℝ) {E : Set DiskField} (hE : MeasurableSet E)
    (hEa : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → DiskField}, LQGMetric.IsZeroBoundaryGFF dWin g P → ∀ᵐ x ∂P, g x ∈ E) :
    ∃ b φ : Smp p → DiskField, Parts p v E b φ := by
  have i0 := prob_wp hp
  have hs := ps_good hp
  have hr := N21_2.seed_r_pos hs
  obtain ⟨K, hG, hK⟩ := stub_given hp
  obtain ⟨ℓ, hℓ, hℓs⟩ := N79_2LiftRead.exists_lift (ps p).r (ps p).q (ps p).C
  have hℓ' : ∀ a : CircleWord, ∀ᵐ b ∂gffLaw dWin (a.harmonic (ps p).q (ps p).C), ℓ (a, redD (ps p) b) = b := fun a => by
    have hm : Measurable fun b : DiskField => ((default, b) : DiskPair) := measurable_const.prodMk measurable_id
    have h := hℓs a ((gffLaw dWin (a.harmonic (ps p).q (ps p).C)).map fun b => (default, b)) (by
      rw [Measure.map_map measurable_snd hm]; exact Measure.map_id)
    exact ae_of_ae_map hm.aemeasurable h
  have hw : Measurable fun z : ExteriorRecord × ModField punctured (ps p).r => z.1.2.2 := measurable_fst.snd.snd
  have hl : Measurable fun z : ExteriorRecord × ModField punctured (ps p).r => ℓ (z.1.2.2, z.2) := hℓ.comp (hw.prodMk measurable_snd)
  set s : ℝ := (ps p).r / (2 * π) with hsd
  let Φ : ExteriorRecord × ModField punctured (ps p).r → DiskField := fun z => turnF s p.d (ℓ (z.1.2.2, z.2), RMk.headV z.1.2.2 - v)
  have hΦ : Measurable Φ := (measurable_turnF s p.d).comp (hl.prodMk ((RMk.measurable_headV.comp hw).sub_const v))
  have hG' := given_act hG hΦ
  let b : Smp p → DiskField := fun k => ℓ ((stub p k).2.2, (one p k).rechart (ps p) 1 k)
  have hφe : (fun k => Φ (stub p k, (one p k).rechart (ps p) 1 k)) =ᵐ[wpField (ps p).r] hG'.2.1.mk _ := hG'.2.1.ae_eq_mk
  have hredS : MeasurableSet {z : ExteriorRecord × ModField punctured (ps p).r | redD (ps p) (ℓ (z.1.2.2, z.2)) = z.2} :=
    (N40_2Rep.measurableSet_redD hr).preimage (hl.prodMk measurable_snd)
  have hredm := N40_2Rep.measurable_redD (ps p)
  have hred : ∀ᵐ k ∂wpField (ps p).r, redD (ps p) (b k) = (one p k).rechart (ps p) 1 k := by
    refine N40_2Rep.ae_given hG hredS ?_
    filter_upwards [hK] with k hk
    rw [hk]
    refine (ae_map_iff hredm.aemeasurable (measurable_prodMk_left hredS)).2 ?_
    filter_upwards [hℓ' (stub p k).2.2] with b' hb'
    show redD (ps p) (ℓ ((stub p k).2.2, redD (ps p) b')) = redD (ps p) b'
    rw [hb']
  have hcenS : MeasurableSet {z : ExteriorRecord × ModField punctured (ps p).r | ℓ (z.1.2.2, z.2) - regular dWin (z.1.2.2.harmonic (ps p).q (ps p).C) ∈ E} := by
    refine (N25_2.measurable_fld_iff.2 fun ψ => ?_ : Measurable fun z : ExteriorRecord × ModField punctured (ps p).r =>
      ℓ (z.1.2.2, z.2) - regular dWin (z.1.2.2.harmonic (ps p).q (ps p).C)) hE
    exact ((N25_2.measurable_eval ψ).comp hl).sub ((N25_2.measurable_eval ψ).comp ((N40_2Rep.measurable_harm (ps p)).comp hw))
  have hcen : ∀ᵐ k ∂wpField (ps p).r, b k - regular dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C) ∈ E := by
    refine N40_2Rep.ae_given hG hcenS ?_
    filter_upwards [hK] with k hk
    rw [hk]
    refine (ae_map_iff hredm.aemeasurable (measurable_prodMk_left hcenS)).2 ?_
    have hm := (harm_contOn (stub p k).2.2 (ps p).q (ps p).C).locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
    have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible hm
    filter_upwards [hℓ' (stub p k).2.2, hEa (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm)] with b' hb' hb2
    show ℓ ((stub p k).2.2, redD (ps p) b') - _ ∈ E
    rw [hb']
    exact hb2
  have hgen : ∀ᵐ k ∂wpField (ps p).r, (one p k).generated := N79_1For.ae_one hp (N40_2Rep.ae_generated hs)
  have heq : ∀ᵐ k ∂wpField (ps p).r, hG'.2.1.mk _ k = turnF s p.d (b k, rot p v k) := by
    filter_upwards [hφe] with k hk
    exact hk.symm
  refine ⟨b, hG'.2.1.mk _, ⟨⟨hG'.2.1.measurable_mk, ?_, ?_⟩, heq, hred, hcen⟩⟩
  · filter_upwards [heq, hred, hgen] with k h1 h2 h3
    refine ⟨shift (b k) p.d, ?_, rechart_raise h3 hs 1 p.d k h2⟩
    rw [h1, mul_div_assoc]
    rfl
  · refine ⟨_, N10_6.given_congr hG' (EventuallyEq.refl _ _) hφe (ae_of_all _ fun _ => rfl), ?_⟩
    filter_upwards [hK] with k hk
    show (K (stub p k)).map (fun y => Φ (stub p k, y)) = _
    have h1 : Measurable fun y => Φ (stub p k, y) := hΦ.comp measurable_prodMk_left
    rw [hk, Measure.map_map h1 hredm]
    have h2 : (gffLaw dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C)).map ((fun y => Φ (stub p k, y)) ∘ redD (ps p)) =
        (gffLaw dWin ((stub p k).2.2.harmonic (ps p).q (ps p).C)).map fun b' => turnF s p.d (b', rot p v k) := by
      refine Measure.map_congr ?_
      filter_upwards [hℓ' (stub p k).2.2] with b' hb'
      show turnF s p.d (ℓ ((stub p k).2.2, redD (ps p) b'), _) = _
      rw [hb']
      rfl
    rw [h2, map_turnF (harm_contOn _ _ _)]
    congr 1
    funext z
    exact fore_init p v k z

/-- **`StartStep`.** -/
theorem startStep : StartStep := fun p hp v => by
  obtain ⟨b, φ, h⟩ := exists_parts hp v (E := univ) MeasurableSet.univ fun _ => ae_of_all _ fun _ => mem_univ _
  exact ⟨φ, h.starts⟩

end IGBlueprint.Lib.N79_1Fst
