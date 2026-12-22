import IGBlueprint.Lib.N34_5FinDskLns
import IGBlueprint.Lib.N34_5FinAsmG
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N20_0RecordWord

/-!
# Node 34.5, `diskStep`: the law of the field in the disk of a mark

The field in the disk of the chain is the function `Psi` of the marked point, the turn and the unsigned field in the lens
(`disk_eq`). The marked point and the turn are read from the walls (`exists_read`), the unsigned field is independent of the walls, the past and
the field off the lens (`cellLaw`), and its law is taken by `Psi` to the law of the word (`psi_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Independence -/

section Push
variable {Ω X F Y C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace Y] [MeasurableSpace C]
  {P : Measure Ω}

theorem given_push [IsFiniteMeasure P] {μ : Measure F} [IsProbabilityMeasure μ] {A : Ω → X} {G : Ω → F} (h : Given P A G fun _ => μ)
    {c : X → C} (hc : Measurable c) {T : C × F → Y} (hT : Measurable T) {K : C → Measure Y}
    (hK : ∀ᵐ x ∂P, K (c (A x)) = μ.map fun f => T (c (A x), f)) (hKm : Measurable K) (hKp : ∀ᵐ x ∂P.map A, IsProbabilityMeasure (K (c x))) :
    Given P A (fun x => T (c (A x), G x)) fun x => K (c x) := by
  obtain ⟨hA, hG, -, -, hr⟩ := h
  have hj : P.map (fun x => (A x, G x)) = (P.map A).prod μ := by
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply_of_aemeasurable (hA.prodMk hG) (hs.prod ht), Measure.map_apply_of_aemeasurable hA hs]
    have h1 := hr s t hs ht
    rw [lintegral_const, Measure.restrict_apply_univ] at h1
    rw [mul_comm]
    exact h1
  refine ⟨hA, hT.comp_aemeasurable ((hc.comp_aemeasurable hA).prodMk hG), (hKm.comp hc).aemeasurable, hKp, fun s t hs ht => ?_⟩
  have hTc : Measurable fun q : X × F => T (c q.1, q.2) := hT.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  have hst : MeasurableSet {q : X × F | q.1 ∈ s ∧ T (c q.1, q.2) ∈ t} := (measurable_fst hs).inter (hTc ht)
  have e1 : P {x | A x ∈ s ∧ T (c (A x), G x) ∈ t} = P.map (fun x => (A x, G x)) {q : X × F | q.1 ∈ s ∧ T (c q.1, q.2) ∈ t} :=
    (Measure.map_apply_of_aemeasurable (hA.prodMk hG) hst).symm
  rw [e1, hj, Measure.prod_apply hst, lintegral_map' (measurable_measure_prodMk_left hst).aemeasurable hA,
    ← lintegral_indicator₀ (hA.nullMeasurableSet_preimage hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [hK] with x hx
  by_cases hs' : A x ∈ s
  · have hTx : Measurable fun f => T (c (A x), f) := hT.comp measurable_prodMk_left
    rw [indicator_of_mem (show x ∈ A ⁻¹' s from hs'), hx, Measure.map_apply hTx ht]
    congr 1
    ext f
    exact ⟨fun h => h.2, fun h => ⟨hs', h⟩⟩
  · rw [indicator_of_notMem (show x ∉ A ⁻¹' s from hs')]
    refine measure_mono_null (fun f hf => hs' hf.1) measure_empty

end Push

/-! ### The coordinate change is measurable -/

def fx (a : ℂ) : ℂ := if a ∈ H then a else Complex.I

theorem fx_mem (a : ℂ) : fx a ∈ H := by
  unfold fx; split_ifs with h
  · exact h
  · exact I_mem

theorem fx_eq {a : ℂ} (h : a ∈ H) : fx a = a := ite_eq_left h

theorem measurable_fx : Measurable fx := Measurable.ite N1_1.isOpen_H.measurableSet measurable_id measurable_const

theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

theorem meas_bb (w : ℂ) : Measurable fun y : ℂ × ℝ => bb (fx y.1) y.2 w := by
  have h1 : Measurable fun y : ℂ × ℝ => fx y.1 := measurable_fx.comp measurable_fst
  have h2 : Measurable fun y : ℂ × ℝ => (starRingEnd ℂ) (fx y.1) := Complex.continuous_conj.measurable.comp h1
  have h3 : Measurable fun y : ℂ × ℝ => cis (-y.2) * w := (measurable_cis.comp measurable_snd.neg).mul_const w
  have h4 : Measurable fun y : ℂ × ℝ => (fx y.1 - cis (-y.2) * w * (starRingEnd ℂ) (fx y.1)) / (1 - cis (-y.2) * w) :=
    (h1.sub (h3.mul h2)).div (measurable_const.sub h3)
  exact h4

theorem meas_gg (k : ℝ) (w : ℂ) : Measurable fun y : ℂ × ℝ => gg k (fx y.1) y.2 (bb (fx y.1) y.2 w) := by
  have h0 : Measurable fun y : ℂ × ℝ => (starRingEnd ℂ) (fx y.1) :=
    Complex.continuous_conj.measurable.comp (measurable_fx.comp measurable_fst)
  have h1 : Measurable fun y : ℂ × ℝ => (bb (fx y.1) y.2 w - (starRingEnd ℂ) (fx y.1)).arg :=
    Complex.measurable_arg.comp ((meas_bb w).sub h0)
  have h2 : Measurable fun y : ℂ × ℝ => y.2 + π / 2 := measurable_snd.add_const _
  exact ((h2.sub (h1.const_mul 2)).const_mul (chi k)).neg

theorem meas_pull (k : ℝ) : Measurable fun p : HField × (ℂ × ℝ) =>
    pullAdd dWin (fun w => bb (fx p.2.1) p.2.2 w) (fun w => gg k (fx p.2.1) p.2.2 (bb (fx p.2.1) p.2.2 w)) p.1 := by
  have hdW : points dWin = D := N21_1Pair.points_diskWin
  have hb (y : ℂ × ℝ) : IsConformalBijection (bb (fx y.1) y.2) (points dWin) H := by rw [hdW]; exact bij_bb (fx_mem y.1)
  exact N29_2.measurable_pullAdd_chartFamily (Ω := ℂ × ℝ) (U := hWin) (V := dWin) (fun y w => bb (fx y.1) y.2 w)
    (fun y w => gg k (fx y.1) y.2 (bb (fx y.1) y.2 w)) (fun y => (hb y).1) (fun y => (hb y).2.injOn)
    (fun y => (hb y).2.mapsTo) (fun w _ => meas_bb w)
    (fun y => (cont_gg k (fx_mem y.1)).comp (hb y).1.continuousOn (hb y).2.mapsTo) (fun w _ => meas_gg k w)

theorem meas_neg : Measurable fun T : HField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg

/-- The pullback as one function of its arguments. -/
def Pl (k : ℝ) (p : HField × (ℂ × ℝ)) : DiskField :=
  pullAdd dWin (fun w => bb (fx p.2.1) p.2.2 w) (fun w => gg k (fx p.2.1) p.2.2 (bb (fx p.2.1) p.2.2 w)) p.1

/-- The coordinate change as one function of its arguments. -/
def Tt (k : ℝ) (p : (ℂ × ℝ) × HField) : DiskField := Psi k (fx p.1.1) p.1.2 p.2

theorem meas_flip : Measurable fun p : (ℂ × ℝ) × HField => ((-p.2, p.1) : HField × (ℂ × ℝ)) :=
  (meas_neg.comp measurable_snd).prodMk measurable_fst

theorem meas_Tt (k : ℝ) : Measurable (Tt k) := by
  have h1 : Measurable (Pl k) := meas_pull k
  have h2 : Measurable (Pl k ∘ fun p : (ℂ × ℝ) × HField => ((-p.2, p.1) : HField × (ℂ × ℝ))) := Measurable.comp h1 meas_flip
  exact h2

/-! ### The word -/

/-- The word of the marked point and the turn. -/
def wd (k : ℝ) (y : ℂ × ℝ) : CircleWord := CircleWord.reciprocal (y.2 + 2 * (fx y.1).arg) y.2 (ordinaryInversion k).ρ

theorem meas_wd (k : ℝ) : Measurable (wd k) :=
  (N20_0.measurable_reciprocalWord _).comp ((measurable_snd.add
    ((Complex.measurable_arg.comp (measurable_fx.comp measurable_fst)).const_mul 2)).prodMk measurable_snd)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

/-- **The marked point and the turn are read from the walls.** -/
theorem exists_marks (B : Base k u q L R) (j : ℕ) : ∃ c : Walls → ℂ × ℝ × ℝ, Measurable c ∧ ∀ᵐ h ∂lawAt k u q j, ∀ a ∈ H,
    (len k u q L R j h).valid → InjOn (len k u q L R j h).project H → (len k u q L R j h).project a = u - q j →
      c (wal L R j h) = (a, ((len k u q L R j h).liftMap a).im + (len k u q L R j h).argument a + π / 2,
        ‖deriv (len k u q L R j h).project a‖) := by
  obtain ⟨⟨-, f, hf, hfe⟩, -, -⟩ := B.cells j u
  rw [← N34_5FinPrj.lawAt_eq B j] at hfe
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_read (u - q j)
  refine ⟨fun x => Φ (f x).2, hΦ.comp (measurable_snd.comp hf), ?_⟩
  filter_upwards [hfe] with h hh a ha hv hi hp
  have h1 : f (wal L R j h) = (len k u q L R j h).chartCode := hh
  refine hΦe (len k u q L R j h) (f (wal L R j h)).2 a hv ⟨fun ζ hζ => ?_, ?_⟩ ha hi hp
  · rw [h1]; exact ite_eq_left (subset_closure (mem_image_of_mem pt hζ))
  · rw [h1]; rfl

/-- The law of the word. -/
def Kk (k : ℝ) (a : CircleWord) : Measure DiskField :=
  gffLaw dWin (a.harmonic (ordinaryInversion k).q ((ordinaryInversion k).C + (ordinaryInversion k).P))

theorem Kk_wd (hk : 0 < k) (y : ℂ × ℝ) : Kk k (wd k y) = (plainHeights (dual k)).law.map fun f => Tt k (y, f) :=
  (psi_law hk (fx_mem y.1)).symm

theorem prob_plain (k : ℝ) : IsProbabilityMeasure (plainHeights (dual k)).law :=
  (N25_2.gff_gffLaw N7_1F.hWin_adm (((cont_two _ _).congr (plain_mean _)).locallyIntegrableOn hWin.isOpen.measurableSet)).1

theorem prob_Kk (hk : 0 < k) (y : ℂ × ℝ) : IsProbabilityMeasure (Kk k (wd k y)) := by
  have := prob_plain k
  rw [Kk_wd hk]
  exact (Measure.isProbabilityMeasure_map_iff ((meas_Tt k).comp measurable_prodMk_left).aemeasurable).2 this

theorem meas_Kk (k : ℝ) : Measurable fun y : ℂ × ℝ => Kk k (wd k y) := by
  have h1 : Measurable (Kk k) := N21_1Pair.measurable_diskGffLaw _ _
  exact h1.comp (meas_wd k)

theorem fin_lawAt (B : Base k u q L R) (j : ℕ) : IsFiniteMeasure (lawAt k u q j) := by
  have := N34_5FinPrj.prob B
  unfold lawAt; infer_instance

theorem word_eq (S : Setup k u q L R e g) (j : ℕ) {c : Walls → ℂ × ℝ × ℝ} (hce : ∀ᵐ h ∂lawAt k u q j, ∀ a ∈ H,
    (len k u q L R j h).valid → InjOn (len k u q L R j h).project H → (len k u q L R j h).project a = u - q j →
      c (wal L R j h) = (a, ((len k u q L R j h).liftMap a).im + (len k u q L R j h).argument a + π / 2,
        ‖deriv (len k u q L R j h).project a‖)) : ∀ᵐ h ∂lawAt k u q j,
    wd k ((c (wal L R j h)).1, (c (wal L R j h)).2.1) = (e h).word (ordinaryInversion k) (lev k q e j h) (g j h + 0) ∧
    Tt k (((c (wal L R j h)).1, (c (wal L R j h)).2.1), (len k u q L R j h).unsigned k (q j) (sec k L j h)) =
      (e h).diskField (ordinaryInversion k) (lev k q e j h) (fld k u L j h) ∧
    (e h).word (ordinaryInversion k) (lev k q e j h) (g j h + 0) ∈ Rcp (ordinaryInversion k).ρ := by
  filter_upwards [facts S j, hce] with h hF hc'
  obtain ⟨hv, a, ha, -, hi, hp, hθ, hw, hw', hD⟩ := hF
  rw [hc' a ha hv hi hp]
  refine ⟨?_, ?_, ?_⟩
  · simp only
    rw [← hθ]
    unfold wd Inward.word
    simp only [fx_eq ha, hw]
    congr 1
    · push_cast; ring
    · push_cast; ring
  · rw [hD]
    unfold Tt
    simp only [fx_eq ha]
  · refine mem_rcp ?_
    rw [add_sub_add_right_eq_sub]
    exact Ioo_subset_Icc_self hw'

theorem _root_.IGBlueprint.Lib.N34_5Fin.diskStep : DiskStep := by
  intro k u q L R e g S
  refine ⟨0, fun j => ?_⟩
  have B := S.toBase
  have hk := B.flow.1
  have hd : 0 < dual k := div_pos (by norm_num) hk
  have hG := (B.cells j u).2.2
  rw [← N34_5FinPrj.lawAt_eq B j] at hG
  have := fin_lawAt B j
  have := prob_plain k
  obtain ⟨c, hc, hce⟩ := exists_marks B j
  have hw := word_eq S j hce
  have hc1 : Measurable fun x : Walls => ((c x).1, (c x).2.1) := hc.fst.prodMk hc.snd.fst
  have hc2 : Measurable fun x : Walls × Curve × Patch => ((c x.1).1, (c x.1).2.1) := hc1.comp measurable_fst
  have h1 := given_push hG hc2 (meas_Tt k) (K := fun y => Kk k (wd k y)) (ae_of_all _ fun x => Kk_wd hk _) (meas_Kk k)
    (ae_of_all _ fun x => prob_Kk hk _)
  have hrm : Measurable fun x : Walls × Curve × Patch => (x.2.1, x.2.2, wd k ((c x.1).1, (c x.1).2.1)) :=
    (measurable_snd.fst).prodMk ((measurable_snd.snd).prodMk ((meas_wd k).comp hc2))
  have hrec : Recovers (lawAt k u q j) (fun h => (wal L R j h, pst k q j h, off k u q L R j h))
      (fun h => (pst k q j h, off k u q L R j h, (e h).word (ordinaryInversion k) (lev k q e j h) (g j h + 0))) :=
    ⟨h1.1, _, hrm, hw.mono fun h hh => congrArg (Prod.mk _) (congrArg (Prod.mk _) hh.1)⟩
  exact given_word (K := Kk k) (D := Rcp (ordinaryInversion k).ρ) (meas_rcp _) (kern_gff _ _ _ hd)
    (w := fun x : Walls × Curve × Patch => wd k ((c x.1).1, (c x.1).2.1)) (w' := fun y : Curve × Patch × CircleWord => y.2.2)
    (measurable_snd.snd) h1 hrec (hw.mono fun h hh => hh.2.1) (hw.mono fun h hh => hh.1) (hw.mono fun h hh => hh.2.2)

end IGBlueprint.Lib.N34_5FinDsk
