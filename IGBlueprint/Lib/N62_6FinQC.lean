import IGBlueprint.Lib.N62_6FinQCSpc
import IGBlueprint.Lib.N62_6FinQCCop
import IGBlueprint.Lib.N63_6FinAsm
import IGBlueprint.Lib.N40_3FinPerRun

/-!
# Node 62.6, the step `CopiesStep`

`copiesStep`: the copies of the chords of 62.5 are joined by the boundary lines of the ray, once the continuation rule holds. The rule is used for the chords
`j-1` and `j` as held stages on a space where the record of the arrival is a random variable (`exists_space`, `exists_stage`), and with the charts of `fits`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (width_pos)
open IGBlueprint.Lib.N63_6Fin (Plain Facts cpy)

variable {K : ℝ} {w : Word} {u : ℂ} {θ : ℝ}

theorem ae_plains (hK : narrow K) (hr : w.returnRange K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) : ∀ᵐ g ∂w.field K,
    let a := outwardArrival K w u θ g
    a.regularHit → ∀ j ≤ a.turns, Plain (N63_6Fin.chd a j) := by
  have h := N63_6Fin.carry N62_5Fin.n62_5 hK (N62_1Fin.branching_of hK hr) hr hu ht (U := {p | Plain p.2.1})
    ((measurable_fst.comp measurable_snd) N63_6Fin.meas_plain) fun _ hw r _ => N63_6Fin.ae_plain (N56_9Fin.flowing_dual hK.1) hw
  exact h.mono fun g h1 h2 => (h1 h2).2

/-- The marks: the places of the points `-v n`. -/
def marks (v : ℕ → ℝ) (s : Side) (a : Arrival) (n : ℕ) : ℝ := (value (a.place s (realPt (-v n)))).re

/-- The marks as a function of the record. -/
theorem exists_marks (hK : narrow K) (hr : w.returnRange K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) (v : ℕ → ℝ) (s : Side) :
    ∃ f : Rec → ℕ → ℝ, Measurable f ∧ ∀ᵐ g ∂w.field K, g ∈ Hit K w u θ →
      f (outwardArrival K w u θ g).record = marks v s (outwardArrival K w u θ g) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨h1, -, h3, -⟩ := exists_kernel hK hr hu ht 0
  have h4 := (N62_5Fin.place_meas (h := centeredOut (dual K)) h1 h3).2 s
  have h5 : AEMeasurable (fun g => marks v s (outwardArrival K w u θ g)) ((w.field K).restrict (Hit K w u θ)) :=
    aemeasurable_pi_iff.2 fun n => N43_3Fin.measurable_re.comp_aemeasurable (h4 _ (N9_8.realPt_mem_closure_half _))
  obtain ⟨-, f, hf, hfe⟩ := N32_3Fin.recovers_std (N26_1Fin.stdAe_std _) h1 h5 (D := univ) (ae_of_all _ fun _ => mem_univ _) fun g _ g' _ h => by
    funext n
    have h6 := same g' g h
    show (value ((outwardArrival K w u θ g).place s _)).re = (value ((outwardArrival K w u θ g').place s _)).re
    rw [SameRecord.place_eq h6]
  exact ⟨f, hf, (ae_restrict_iff'₀ (null_hits hK hu)).1 hfe⟩

/-- **One sample.** What the facts of one sample give. -/
theorem copies_of {a : Arrival} (hk : flowing a.k) (hb : a.b.valid) (hreg : a.regularHit) (F : Facts a) (hP : ∀ j ≤ a.turns, Plain (N63_6Fin.chd a j))
    {v : ℕ → ℝ} (hv : ∀ q : ℚ, ∃ n, v n = q) {D : ℕ → HeldStage} (hD : ∀ i ≤ a.turns, Stg a v i (D i))
    (h : ∀ j : ℕ, ∀ r F' G', fitsJoint N43_3Fin.flip a a.chosen (j * period a.k) r (D (j-1)) (D j) F' G' (marks v a.chosen a) →
      localWitness a a.chosen (j * period a.k) r (D (j-1)) (D j) F' G') : throughCopies N43_3Fin.flip N47_2Fin.jointGraph a := by
  intro j hj hjt b e
  have hW := width_pos F.slit
  have hA := hD (j-1) (by omega)
  have hB := hD j hjt
  refine ⟨⟨?_, weight_lt hk F.law j⟩, shift_tilt hjt, ?_, fun h1 => ?_⟩
  · rw [← right_zero F.slit hk hb hreg.2 hjt]; exact (F.legal j hjt).2 .right 0 le_rfl
  · exact witness_copies F.slit hP hj hjt hA hB (h j (a.width/2) _ _ (fits F hreg hk hb hv hj hjt hA hB (fun _ => rfl) (half_pos hW) (half_lt_self hW)))
  · have h2 := shift_eq a
    rw [← h1] at h2
    have h3 : a.chosen.sign * a.chosen.sign = 1 := by cases a.chosen <;> norm_num [Side.sign]
    show a.cornerShift a.chosen - a.chosen.sign * (j * period a.k) = 0
    rw [← h2, ← mul_assoc, h3, one_mul, sub_self]

/-- **The step.** -/
theorem copies (hK : narrow K) (hrule : continuationRule N43_3Fin.flip (dual K)) (hr : w.returnRange K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
      a.regularHit → throughCopies N43_3Fin.flip N47_2Fin.jointGraph a := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ≠ 2 := by
    have h1 : 2 < 16 / K := by rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
    exact h1.ne'
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  have hlaw := N56_9Fin.out_law K w
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hν : IsProbabilityMeasure (Word.bare.field (dual K)) := N7_1F.isProb_word _ _
  obtain ⟨Ω, _, P, q, hP, hq, hqe, hrec, hnull⟩ := exists_space (θ := θ-π) hk hk2 hb hz hm hlaw
  obtain ⟨v₀, hv₀⟩ := exists_surjective_nat ℚ
  let v : ℕ → ℝ := fun n => v₀ n
  have hv : ∀ q : ℚ, ∃ n, v n = q := fun q => (hv₀ q).imp fun n hn => by show ((v₀ n : ℚ) : ℝ) = q; rw [hn]
  set ν := Word.bare.field (dual K)
  set M := P.prod ν with hM
  let A : HField → Arrival := outwardArrival K w u θ
  choose D hD hDs using fun i => exists_stage hK hr hu ht i v hq hqe hrec
  choose f hf hfe using exists_marks hK hr hu ht v
  have hfst : M.map Prod.fst = P := by rw [hM, Measure.map_fst_prod, measure_univ, one_smul]
  let pj : Ω × HField → HField := fun x => q x.1
  have hpj : Measurable pj := hq.comp measurable_fst
  have hpje : M.map pj = w.field K := by
    rw [show pj = q ∘ Prod.fst from rfl, ← Measure.map_map hq measurable_fst, hfst, hqe]
  have hrecM : AEMeasurable (fun x => (A (pj x)).record) M :=
    ⟨fun x => hrec.mk _ x.1, hrec.measurable_mk.comp measurable_fst, Measure.quasiMeasurePreserving_fst.ae hrec.ae_eq_mk⟩
  have hL : HasLawOn M (fun x => centeredOut (dual K) (pj x)) (w.outerSteps K).law :=
    ⟨(hm.comp hpj).aemeasurable, by rw [← hlaw, ← hpje, Measure.map_map hm hpj]; rfl⟩
  -- the rule for all pairs of chords and both sides
  have hall : ∀ᵐ x ∂M, ∀ (j : ℕ) (s : Side), ∀ r F' G',
      fitsJoint N43_3Fin.flip (A (pj x)) s (j * period (dual K)) r (D (j-1) x) (D j x) F' G' (f s (A (pj x)).record) →
        localWitness (A (pj x)) s (j * period (dual K)) r (D (j-1) x) (D j x) F' G' := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
    exact hrule M (w.outerSteps K) (-u⁻¹) (θ-π) (j * period (dual K)) (fun x => centeredOut (dual K) (pj x)) (D (j-1)) (D j) (fun x => f s (A (pj x)).record) s
      inferInstance hb hz hL (hD _) (hD _) ⟨hrecM, f s, hf s, ae_of_all _ fun _ => rfl⟩
  have hgood : ∀ᵐ x ∂M, (∀ s, pj x ∈ Hit K w u θ → f s (A (pj x)).record = marks v s (A (pj x))) ∧
      ((A (pj x)).regularHit → Facts (A (pj x))) ∧ ((A (pj x)).regularHit → ∀ j ≤ (A (pj x)).turns, Plain (N63_6Fin.chd (A (pj x)) j)) := by
    refine ae_of_ae_map hpj.aemeasurable (p := fun g => (∀ s, g ∈ Hit K w u θ → f s (A g).record = marks v s (A g)) ∧
      ((A g).regularHit → Facts (A g)) ∧ ((A g).regularHit → ∀ j ≤ (A g).turns, Plain (N63_6Fin.chd (A g) j))) ?_
    rw [hpje]
    filter_upwards [ae_all_iff.2 hfe, ae_facts hK hr hu ht, ae_plains hK hr hu ht] with g a1 a2 a3 using ⟨a1, fun h => (a2 h).1, a3⟩
  have hfin : ∀ᵐ x ∂M, (A (pj x)).regularHit → throughCopies N43_3Fin.flip N47_2Fin.jointGraph (A (pj x)) := by
    filter_upwards [hall, hgood, ae_all_iff.2 hDs] with x c1 ⟨c2, c3, c4⟩ c5 hreg
    refine copies_of (a := A (pj x)) hk hb hreg (c3 hreg) (c4 hreg) hv (D := fun i => D i x) (fun i hi => c5 i hreg hi) fun j r F' G' h => ?_
    refine c1 j _ r F' G' ?_
    rw [c2 _ hreg]; exact h
  -- back to the law of the field
  let Z : Set HField := {g | (A g).regularHit ∧ ¬ throughCopies N43_3Fin.flip N47_2Fin.jointGraph (A g)} ∩ centeredOut (dual K) ⁻¹' Lnd (dual K) (θ-π) (w.outerSteps K) (-u⁻¹)
  have hZ : w.field K Z = 0 := by
    refine hnull Z inter_subset_right ?_
    have h1 : M ((q ⁻¹' Z) ×ˢ univ) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hfin)
      intro x hx h
      exact hx.1.1.2 (h hx.1.1.1)
    rwa [hM, Measure.prod_prod, measure_univ, mul_one] at h1
  have hc : ∀ᵐ g ∂w.field K, N62_5Fin.crv (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) = (A g).stem := by
    have h1 := N62_5Fin.ae_crv (θ := θ-π) hk hb hz
    rw [← hlaw] at h1
    exact ae_of_ae_map hm.aemeasurable h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ, hc] with g h1 h2 a hreg
  by_contra h3
  refine h1 ⟨⟨hreg, h3⟩, ?_⟩
  show (N62_5Fin.crv _ _ _ _ _).finish ≠ pole
  rw [h2]
  exact fun h4 => OnePoint.coe_ne_infty _ (hreg.1.2.2.symm.trans h4)

/-- **`CopiesStep`**, without a further hypothesis. -/
theorem copiesStep : CopiesStep := fun _ hK hrule _ hr _ hu _ ht => copies hK hrule hr hu ht

end IGBlueprint.Lib.N62_6Fin.QC

namespace IGBlueprint.Lib.N62_6Fin

/-- **`CopiesStep` is proved.** -/
theorem copiesStep : CopiesStep := QC.copiesStep

end IGBlueprint.Lib.N62_6Fin
