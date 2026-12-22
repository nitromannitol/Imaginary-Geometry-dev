import IGBlueprint.Lib.N22_1FinCode

/-!
# Node 22.1: an exit prescription restricts to smaller windows

For windows `V ⊆ O` about zero, stopping a law with the exit prescription for `O` at the exit from
`V` gives a law with the exit prescription for `V` (`prescription_restrict`). A stop of the
restricted ray is a stop of the original ray (`exitStop_lift`), and the conditional laws descend by
`greenGiven_map`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3

variable {U V O : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

theorem absolute_absolute_min (e : PlaneRay) (s t : ℝ) :
    (e.absolute t).absolute s = e.absolute (min s t) := by
  unfold PlaneRay.absolute
  have : ∀ u, min t (min s u) = min (min s t) u := fun u => by
    rw [← min_assoc, min_comm t s]
  simp only [PlaneRay.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext u <;> simp [Function.comp, this u]

theorem measurable_absolute (t : ℝ) : Measurable fun e : Good => e.1.absolute t := by
  refine measurable_planeRay_of
    (fun u => (measurable_rayU (min t u)).comp measurable_subtype_coe)
    (fun u => (measurable_rayX (min t u)).comp measurable_subtype_coe)
    (fun u => (measurable_rayη (min t u)).comp measurable_subtype_coe) ?_ ?_
  · have : (fun e : Good => decide (Continuous (e.1.absolute t).U ∧
        Continuous (e.1.absolute t).η)) = fun _ => true :=
      funext fun e => decide_eq_true ⟨(good_absolute e.2 _).1, (good_absolute e.2 _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun e : Good => decide (Continuous (e.1.absolute t).X)) =
        fun _ => true := funext fun e => decide_eq_true (good_absolute e.2 _).2.2
    rw [this]; exact measurable_const

/-- The history at `t` of the ray stopped at the exit from `V`, read from the history at `t`. -/
def reExit (V : Window) (e : PlaneRay) : PlaneRay :=
  if ∃ s, e.η s ∉ points V then e.exitRay V else e

theorem measurable_reExit (V : Window) : Measurable fun e : Good => reExit V e.1 := by
  have hset : MeasurableSet {e : Good | ∃ s, e.1.η s ∉ points V} := by
    have hK : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
    have he : {e : Good | ∃ s, e.1.η s ∉ points V} =
        ⋃ n : ℕ, (Subtype.val : Good → PlaneRay) ⁻¹' hits (points V)ᶜ (-n) n := by
      ext e
      have := nonempty_iff (K := (points V)ᶜ) (e := e.1)
      simp only [mem_iUnion] at this
      simp only [mem_iUnion, mem_preimage]
      exact this
    rw [he]
    exact MeasurableSet.iUnion fun n => measurableSet_val_hits hK _ _
  exact Measurable.ite hset (measurable_exitRay V) measurable_subtype_coe

theorem reExit_eq {e : PlaneRay} (h : Adm p O e) (h0 : (0 : ℂ) ∈ points V)
    (hVO : points V ⊆ points O) (t : ℝ) :
    (e.exitRay V).absolute t = reExit V (e.absolute t) := by
  have hl := h.leaves_sub h0 hVO
  unfold reExit PlaneRay.exitRay
  rw [absolute_absolute_min]
  rcases le_or_gt (e.exitTime V) t with ht | ht
  · have hx : ∃ s, (e.absolute t).η s ∉ points V :=
      ⟨e.exitTime V, by rw [← (SamePast.absolute e t).η (mem_Iic.2 ht)]; exact hl.1⟩
    rw [ite_eq_left hx, exitTime_congr (SamePast.absolute e t) hl ht, absolute_absolute_min,
      min_eq_right ht, min_eq_left ht]
  · have hx : ¬ ∃ s, (e.absolute t).η s ∉ points V := by
      rintro ⟨s, hs⟩
      exact hs (hl.2 _ ((min_le_left t s).trans_lt ht))
    rw [ite_eq_right hx, min_eq_left ht.le]

section

variable [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p O x.1) (h0 : (0 : ℂ) ∈ points V)
  (hVO : points V ⊆ points O)
include hJ h0 hVO

omit [IsFiniteMeasure J] in
theorem ae_adm_restr : ∀ᵐ x ∂J, Adm p V (restr V x).1 := by
  filter_upwards [hJ] with x hx
  rw [restr_eq V hx.good]
  exact hx.restrict h0 hVO

omit [IsFiniteMeasure J] in
theorem ae_good_map : ∀ᵐ y ∂J.map (restr V), y.1 ∈ Good :=
  (ae_map_iff (measurable_restr V).aemeasurable (measurable_fst measurableSet_good)).2
    ((ae_adm_restr hJ h0 hVO).mono fun _ h => h.good)

theorem ae_restr {q : ExitPair U → Prop} (h : ∀ᵐ x ∂J, q (exitRestrict V x)) :
    ∀ᵐ y ∂J.map (restr V), q y := by
  refine ae_map_of_ae' (measurable_restr V) (stdAe_pair (hJ.mono fun _ h => h.good))
    (stdAe_pair (ae_good_map hJ h0 hVO)) ?_
  filter_upwards [h, hJ] with x hx hx'
  rwa [restr_eq V hx'.good]

omit [IsFiniteMeasure J] in
/-- **A stop of the restricted ray is a stop of the original ray.** -/
theorem exitStop_lift {τ : PlaneRay → ℝ} (hτ : exitStop V (J.map (restr V)) τ) :
    exitStop O J (fun e => τ (e.exitRay V)) ∧
      ∀ᵐ x ∂J, τ (x.1.exitRay V) ≤ x.1.exitTime V := by
  obtain ⟨⟨hm, hk⟩, hle⟩ := hτ
  set r : PlaneRay → PlaneRay := onGood fun e => e.exitRay V with hr
  have hrm : Measurable r := measurable_onGood (measurable_exitRay V)
  have hmap : (J.map (restr V)).map Prod.fst = (J.map Prod.fst).map r := by
    rw [Measure.map_map measurable_fst (measurable_restr V), Measure.map_map hrm measurable_fst]
    rfl
  rw [hmap] at hm hk
  have hadm : ∀ᵐ x ∂J, x.1 ∈ Good := hJ.mono fun _ h => h.good
  have hle' : ∀ᵐ x ∂J, τ (x.1.exitRay V) ≤ x.1.exitTime V := by
    filter_upwards [ae_of_ae_map (measurable_restr V).aemeasurable hle, hJ] with x hx hx'
    rw [restr_eq V hx'.good] at hx
    rwa [show (exitRestrict V x).1.exitTime V = x.1.exitTime V from
      hx'.exitTime_restrict h0 hVO] at hx
  have hgood : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 hadm
  refine ⟨⟨⟨?_, fun t => ?_⟩, ?_⟩, hle'⟩
  · refine (hm.comp_measurable hrm).congr ?_
    filter_upwards [hgood] with e he
    show τ (r e) = _
    rw [hr, onGood_eq he]
  · obtain ⟨C, hC, h⟩ := known_iff.1 (hk t)
    have h' := ae_of_ae_map hrm.aemeasurable h
    set R : PlaneRay → PlaneRay := onGood (reExit V)
    have hRm : Measurable R := measurable_onGood (measurable_reExit V)
    -- the set of rays where the reading is correct is null-measurable through the pair law
    refine known_iff.2 ⟨R ⁻¹' C, hRm hC, ?_⟩
    have hB : MeasurableSet {e : PlaneRay | e ∈ Good ∧
        ((r e).absolute t ∈ C ↔ R (e.absolute t) ∈ C)} := by
      have habs : Measurable fun e : PlaneRay => onGood (fun e => e.absolute t) e :=
        measurable_onGood (measurable_absolute t)
      set a : PlaneRay → PlaneRay := onGood fun e => e.absolute t
      have e1 : {e : PlaneRay | e ∈ Good ∧ ((r e).absolute t ∈ C ↔ R (e.absolute t) ∈ C)} =
          Good ∩ ((a ∘ r) ⁻¹' C ∩ (R ∘ a) ⁻¹' C ∪ ((a ∘ r) ⁻¹' C)ᶜ ∩ ((R ∘ a) ⁻¹' C)ᶜ) := by
        ext e
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage, mem_compl_iff,
          Function.comp]
        refine and_congr_right fun he => ?_
        have h1 : r e ∈ Good := by
          rw [hr, onGood_eq he]; exact good_absolute he _
        rw [show a (r e) = (r e).absolute t from onGood_eq h1,
          show a e = e.absolute t from onGood_eq he]
        tauto
      rw [e1]
      have hA1 := (habs.comp hrm) hC
      have hA2 := (hRm.comp habs) hC
      exact measurableSet_good.inter ((hA1.inter hA2).union (hA1.compl.inter hA2.compl))
    have hB' : ∀ᵐ e ∂J.map Prod.fst, e ∈ {e : PlaneRay | e ∈ Good ∧
        ((r e).absolute t ∈ C ↔ R (e.absolute t) ∈ C)} := by
      refine (ae_map_iff measurable_fst.aemeasurable hB).2 ?_
      filter_upwards [hJ] with x hx
      refine ⟨hx.good, ?_⟩
      rw [hr, onGood_eq hx.good, show R (x.1.absolute t) = reExit V (x.1.absolute t) from
        onGood_eq (good_absolute hx.good t), ← reExit_eq hx h0 hVO t]
    filter_upwards [h', hB'] with e he he'
    have h1 : r e = e.exitRay V := by rw [hr, onGood_eq he'.1]
    rw [mem_preimage, ← he'.2, ← he]
    show τ (e.exitRay V) ≤ t ↔ τ (r e) ≤ t
    rw [h1]
  · filter_upwards [hle', hJ] with x hx hx'
    exact hx.trans (hx'.le_exit h0 hVO)

end

theorem aemeasurable_record {J : Measure (ExitPair U)} (hg : ∀ᵐ x ∂J, x.1 ∈ Good)
    {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ (J.map Prod.fst)) :
    AEMeasurable (fun x : ExitPair U => (τ x.1, x.1.absolute (τ x.1))) J := by
  have hg' : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 hg
  exact ((hτ.prodMk (aemeasurable_absolute hg' hτ)).comp_measurable measurable_fst)

/-- **An exit prescription restricts to a smaller window.** -/
theorem prescription_restrict (hm : LocallyIntegrableOn m (points U))
    (hJ : ExitPrescription p m O J) (h0 : (0 : ℂ) ∈ points V) (hVO : points V ⊆ points O) :
    ExitPrescription p m V (J.map (exitRestrict V)) := by
  obtain ⟨hG, had, hst⟩ := hJ
  have hprob : IsProbabilityMeasure J := hG.1
  have hadm : ∀ᵐ x ∂J, Adm p O x.1 := had
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => h.good
  rw [map_exitRestrict hgood V]
  have hrm := measurable_restr (U := U) V
  have hprob' : IsProbabilityMeasure (J.map (restr V)) :=
    ⟨by rw [Measure.map_apply hrm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hgood' := ae_good_map hadm h0 hVO
  refine ⟨gff_map hm hG hprob' measurable_snd ?_, ?_, fun τ hτ => ?_⟩
  · rw [Measure.map_map measurable_snd hrm]; rfl
  · refine ae_restr hadm h0 hVO (q := fun y => Adm p V y.1) ?_
    filter_upwards [hadm] with x hx using hx.restrict h0 hVO
  · obtain ⟨hσ, hle⟩ := exitStop_lift hadm h0 hVO hτ
    obtain ⟨M, hMg, hMG⟩ := hst _ hσ
    set F' : ExitPair U → ℝ × PlaneRay := fun y => (τ y.1, y.1.absolute (τ y.1)) with hF'
    have hFF : ∀ᵐ x ∂J, (τ (x.1.exitRay V), x.1.absolute (τ (x.1.exitRay V))) =
        F' (restr V x) := by
      filter_upwards [hle, hgood] with x hx hx'
      rw [restr_eq V hx']
      simp only [hF', exitRestrict]
      rw [show x.1.exitRay V = x.1.absolute (x.1.exitTime V) from rfl] at hx ⊢
      rw [absolute_absolute_min, min_eq_left hx]
    have hA : ∀ᵐ x ∂J, points U \ x.1.trace (τ (x.1.exitRay V)) =
        points U \ (restr V x).1.trace (τ (restr V x).1) := by
      filter_upwards [hle, hgood] with x hx hx'
      rw [restr_eq V hx']
      simp only [exitRestrict]
      rw [(SamePast.absolute x.1 (x.1.exitTime V)).trace hx]
      rfl
    obtain ⟨g, hg, hgM, hgG⟩ := greenGiven_map hrm (stdAe_pair hgood) (stdAe_pair hgood')
      (aemeasurable_record hgood' hτ.1.1) hFF (h' := Prod.snd) measurable_snd (fun _ => rfl)
      (A' := fun y => points U \ y.1.trace (τ y.1)) hA hMG
    refine ⟨fun y => g (F' y), ?_, hgG⟩
    refine ae_restr hadm h0 hVO (q := fun y => y.1.grounded p m (τ y.1) (g (F' y))) ?_
    filter_upwards [hMg, hgM, hFF, hle, hadm] with x h1 h2 h3 h4 h5
    rw [restr_eq V h5.good] at h3
    rw [← h3, ← h2]
    exact (SamePast.absolute x.1 (x.1.exitTime V)).grounded h5.tendsto
      h5.continuous_η.continuousOn h4 p h1

end IGBlueprint.Lib.N22_1Fin
