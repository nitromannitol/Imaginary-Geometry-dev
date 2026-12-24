import IGBlueprint.Lib.N78_MseRec
import IGBlueprint.Lib.N78_Mct
import IGBlueprint.Lib.N78_MliAsm

/-!
# Node 78.1, the Markov step: a curve stopped at a local record, without `SepStep`

`cut_loc'`: if the record `L` is local together with the curve `X` stopped at each fixed closed set, then it is local together with `X` stopped at
`C ∪ S (L h)`. The first stage is a gluing over the countably many covers (`glue_loc`), the limit is `LimitStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mct

variable {K : Type} [MeasurableSpace K] {m : ℂ → ℝ} {L : HField → K} {S : K → Set Sph} {X : HField → Curve} {C : Set Sph}

theorem known_read {P : Measure HField} {L' : HField → K} (hL' : Measurable L') {B : Set HField}
    (h : Known P (MeasurableSpace.comap L' inferInstance) B) : Known P (readSigma P L') B := by
  obtain ⟨A, hA, h1⟩ := h
  exact ⟨A, N42_1Fin.mem_readSigma.2 ⟨hL'.comap_le A hA, A, hA, .of_forall fun _ => Iff.rfl⟩, h1⟩

/-- A local record is local on every event. -/
theorem locOn_of_loc (hP : IsProbabilityMeasure (gffLaw hWin m)) (hL : Measurable L) (h : Loc m L S) (E : Set HField) : LocOn m E L S := by
  obtain ⟨g, h1, L', hL', hLe, hG⟩ := h
  have hsig : readSigma (gffLaw hWin m) L' = readSigma (gffLaw hWin m) L :=
    le_antisymm (N26_1Fin.readSigma_mono measurable_id (hLe.mono fun _ h => h.symm)) (N26_1Fin.readSigma_mono measurable_id hLe)
  obtain ⟨M, hM, hMe⟩ := N78_Mco.exists_factor hL hG.1 fun B hB => hsig ▸ known_read hL' (hG.2.1 B hB)
  refine ⟨g, h1.mono fun h a _ => a, ⟨M, hM, ?_⟩, fun φ => ?_⟩
  · filter_upwards [hMe, hLe] with h a b _
    rw [← a, b]
  · have hi : Integrable (fun h : HField => cis (h φ)) (gffLaw hWin m) :=
      N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
    have e1 := N42_1Fin.condExp_readSigma hL' hi
    have e2 := N42_1Fin.condExp_readSigma hL hi
    rw [hsig] at e1
    filter_upwards [e1, e2, hG.2.2 φ, hLe] with h a b c d _
    rw [← d]
    exact (b.symm.trans a).trans c

section
variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] {F : A → Set Sph} {a : K → A}

theorem code_loc' (hP : IsProbabilityMeasure (gffLaw hWin m)) (hLm : Measurable L) (hXm : Measurable X)
    (hJ : ∀ F, IsClosed F → Loc m (fun h => (L h, (X h).through F)) (fun k : K × Curve => S k.1 ∪ k.2.trace)) (hF : ∀ c, IsClosed (F c))
    (ham : Measurable a) : Loc m (fun h => (L h, (X h).through (F (a (L h))))) (fun k : K × Curve => S k.1 ∪ k.2.trace) :=
  glue_loc (a := a) (Z := fun c h => (X h).through (F c)) (E := fun _ => univ) ham (fun c => fix_meas hXm (hF c)) hLm
    (level_meas hF hLm hXm ham) (fun c => locOn_of_loc hP (hLm.prodMk (fix_meas hXm (hF c))) (hJ (F c) (hF c)) univ) hP
    (ae_of_all _ fun _ => mem_univ _)

end

attribute [local instance] finsetTop in
/-- **One level**, without `SepStep`. -/
theorem stage_loc' (hP : IsProbabilityMeasure (gffLaw hWin m)) (hLm : Measurable L) (hXm : Measurable X) (hS : SetRec S) (hC : IsClosed C)
    (hJ : ∀ F, IsClosed F → Loc m (fun h => (L h, (X h).through F)) (fun k : K × Curve => S k.1 ∪ k.2.trace)) (n : ℕ) :
    Loc m (fun h => (L h, (X h).through (nb (C ∪ S (L h)) n))) (fun k : K × Curve => S k.1 ∪ k.2.trace) := by
  have ham : Measurable fun k => codeOf (C ∪ S k) n := measurable_code (S := fun k => C ∪ S k) ((setRec_const hC).union hS) n
  simp only [nb_eq]
  exact code_loc' (A := Cod n) (F := cov n) (a := fun k => codeOf (C ∪ S k) n) hP hLm hXm hJ (isClosed_cov n) ham

/-- **The stopped curve beside a local record**, without `SepStep`. -/
theorem cut_loc' (hm : Harmonic H m) (hP : IsProbabilityMeasure (gffLaw hWin m)) (hLm : Measurable L)
    (hXm : Measurable X) (hS : SetRec S) (hC : IsClosed C) (hA : ∀ᵐ h ∂gffLaw hWin m, N78_Mco.ThinIn (X h).finiteTrace)
    (hL : Loc m L S) (hJ : ∀ F, IsClosed F → Loc m (fun h => (L h, (X h).through F)) (fun k : K × Curve => S k.1 ∪ k.2.trace)) :
    Loc m (fun h => (L h, (X h).through (C ∪ S (L h)))) (fun k : K × Curve => S k.1 ∪ k.2.trace) := by
  have hD : SetRec fun k => C ∪ S k := (setRec_const hC).union hS
  have hY : Measurable fun h => (X h).through (C ∪ S (L h)) := stop_meas (D := fun k => C ∪ S k) hD hLm hXm
  refine N78_Mli.limitStep' m hm K L S (fun h => (X h).through (C ∪ S (L h))) (fun n k => k.2.through (nb (C ∪ S k.1) n)) hLm hS hY
    (fun n => measurable_cut hD n) hL (fun n k hnk h => ?_) (ae_of_all _ fun h => ?_) (hA.mono fun h hT => ThinIn.mono (preimage_mono (N78_Mct.trace_through _ _)) hT) fun n => ?_
  · exact N77_3Fin.Sup.through_through (nb_anti _ hnk)
  · refine ⟨fun n => ((X h).through (C ∪ S (L h))).firstTime (nb (C ∪ S (L h)) n), fun n => ⟨N15_3G1Cut.firstTime_mem _ _, rfl⟩,
      ((X h).through (C ∪ S (L h))).firstTime (C ∪ S (L h)), N15_3G1Cut.firstTime_mem _ _, time_lim _ (hD.1 _), ?_⟩
    exact N77_3Fin.Sup.through_through subset_rfl
  · have e : (fun h => (L h, ((X h).through (C ∪ S (L h))).through (nb (C ∪ S (L h)) n))) =
        fun h => (L h, (X h).through (nb (C ∪ S (L h)) n)) :=
      funext fun h => by rw [N77_3Fin.Sup.through_through (subset_nb _ n)]
    show Loc m (fun h => (L h, ((X h).through (C ∪ S (L h))).through (nb (C ∪ S (L h)) n))) _
    rw [e]
    exact stage_loc' hP hLm hXm hS hC hJ n

end IGBlueprint.Lib.N78_Mse
