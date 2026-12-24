import IGBlueprint.Lib.N12_2FinGlu

/-!
# Node 12.2: the decision with an independent future

`Phi`: the probability of a copy, given the past, the output and its ends, if the future is drawn from a kernel which sees the new middle
near its ends only. `mix_eq`: the records weighted by `Phi` are the law of the decision with that future.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem isClosed_out (x : Sph) (r : ℝ) : IsClosed (sBall x r)ᶜ := N6_3.isClosed_outside x r

theorem meas_ste (n : ℕ) : Measurable (ste n) :=
  (N2_9.measurable_through (isClosed_out _ _)).prodMk ((N2_9.measurable_through (isClosed_out _ _)).comp N12_1Fin.measurable_rev)

theorem meas_restore : Measurable fun q : Curve × Ends => restoreCurve q.1 q.2 := by
  have a1 : Measurable fun q : Curve × Ends => q.2 .bottom := (measurable_pi_apply _).comp measurable_snd
  have a2 : Measurable fun q : Curve × Ends => (q.2 .top).rev :=
    N12_1Fin.measurable_rev.comp ((measurable_pi_apply End.top).comp measurable_snd)
  have h1 : Measurable fun q : Curve × Ends => (q.2 .bottom).join q.1 := CurveMeas.measurable_join.comp (a1.prodMk measurable_fst)
  exact CurveMeas.measurable_join.comp (h1.prodMk a2)

theorem meas_part {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve} {a : Ω → Ends} (hc : Measurable c) (ha : Measurable a) :
    Measurable fun ω => restoreCurve (c ω) (a ω) := 
  Measurable.comp (g := fun q : Curve × Ends => restoreCurve q.1 q.2) (f := fun ω => (c ω, a ω)) meas_restore (hc.prodMk ha)

theorem meas_whole : Measurable whole := by
  have h1 : Measurable fun q : Output × Remainders => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : Output × Remainders => q.2.1 := measurable_fst.comp measurable_snd
  have h3 : ∀ s i, Measurable fun q : Output × Remainders => restoreCurve (walkArc q.1.1 s i) (q.2.1 s i) := fun s i => by
    have a1 : Measurable fun q : Output × Remainders => walkArc q.1.1 s i := (meas_walkArc s i).comp h1
    have a2 : Measurable fun q : Output × Remainders => q.2.1 s i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply s).comp h2)
    exact meas_part a1 a2
  have h4 : Measurable fun q : Output × Remainders => restoreCurve q.1.2 q.2.2 :=
    meas_part (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have h5 : Measurable fun q : Output × Remainders => restoreWalks q.1.1 q.2.1 := meas_all h3
  exact h5.prodMk h4

/-- The update of the present. -/
def upn (a : Pst × Output) : Update := (a.1.1, a.2)

theorem meas_upn : Measurable upn := (measurable_fst.comp measurable_fst).prodMk measurable_snd

section Mix

variable (S : Sys k p) [Nonempty (Copy S.A)] (D : ℝ) (m : ℕ) (φ : StripRow → Walks) (n I : ℕ) (Λ : Kernel (Curve × Curve) (ℕ → Output))

/-- The futures with which a copy is chosen. -/
def picks (C : Copy S.A) : Set ((Pst × Output) × (ℕ → Output)) := {q | Fine (glue φ q.1 q.2) ∧ S.pickV D m (glue φ q.1 q.2) = C}

/-- The probability of a copy given the present. -/
def Tp (C : Copy S.A) (a : Pst × Output) : ℝ≥0∞ := Λ (ste n a.2.2) (Prod.mk a ⁻¹' picks S D m φ C)

/-- The weight. -/
def Phi (C : Copy S.A) (q : Pst × (Output × Remainders)) : ℝ≥0∞ := if idx C ≤ I then Tp S D m φ n Λ C (q.1, whole q.2) else 0

/-- The presents which allow a copy, with its records in a given set. -/
def pres (E : Copy S.A → Set Pst) (B : Set (Copy S.A × Update)) (C : Copy S.A) : Set (Pst × Output) :=
  {a | (idx C ≤ I ∧ C.compatible) ∧ a.1 ∈ E C ∧ upn a ∈ S.fit D C ∧ (C, S.obs D C (upn a)) ∈ B}

/-- The decision with its records in a given set. -/
def evB (E : Copy S.A → Set Pst) (B : Set (Copy S.A × Update)) : Set ((Pst × Output) × (ℕ → Output)) :=
  {q | Fine (glue φ q.1 q.2) ∧ q.1 ∈ pres S D I E B (S.pickV D m (glue φ q.1 q.2))}

variable {S D m φ n I Λ}

theorem meas_picks (hφ : Measurable φ) (C : Copy S.A) : MeasurableSet (picks S D m φ C) :=
  (meas_glue hφ meas_fine).inter (((meas_pickV S D m).comp (meas_glue hφ)) (MeasurableSpace.measurableSet_top (s := {C})))

theorem meas_Tp [IsMarkovKernel Λ] (hφ : Measurable φ) (C : Copy S.A) : Measurable (Tp S D m φ n Λ C) := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := Λ.comap (fun a : Pst × Output => ste n a.2.2)
    ((meas_ste n).comp (measurable_snd.comp measurable_snd))) (meas_picks (S := S) (D := D) (m := m) hφ C)
  exact h

theorem meas_Phi [IsMarkovKernel Λ] (hφ : Measurable φ) (C : Copy S.A) : Measurable (Phi S D m φ n I Λ C) := by
  unfold Phi
  by_cases h : idx C ≤ I
  · simp only [ite_eq_left h]
    exact (meas_Tp hφ C).comp (measurable_fst.prodMk (meas_whole.comp measurable_snd))
  · simp only [ite_eq_right h]; exact measurable_const

theorem Phi_le [IsMarkovKernel Λ] (C : Copy S.A) (q : Pst × (Output × Remainders)) : Phi S D m φ n I Λ C q ≤ 1 := by
  unfold Phi; split_ifs
  · exact prob_le_one
  · exact zero_le

variable {E : Copy S.A → Set Pst} {B : Set (Copy S.A × Update)}

omit [Nonempty (Copy S.A)] in
theorem meas_pres (hD : Adm S D) (hE : ∀ C, MeasurableSet (E C)) (hB : MeasurableSet B) (C : Copy S.A) : MeasurableSet (pres S D I E B C) := by
  by_cases h : C.compatible
  · refine (MeasurableSet.const _).inter ((measurable_fst (hE C)).inter (MeasurableSet.inter ?_ ?_))
    · exact meas_upn ((ms S h hD _ _).prod (os S h hD))
    · exact (measurable_prodMk_left.comp ((meas_obs S C D).comp meas_upn)) hB
  · have e : pres S D I E B C = ∅ := eq_empty_of_forall_notMem fun a ha => h ha.1.2
    rw [e]; exact .empty

theorem evB_eq : evB S D m φ I E B = ⋃ C, picks S D m φ C ∩ Prod.fst ⁻¹' pres S D I E B C := by
  ext q
  simp only [evB, picks, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h1, rfl⟩, h2⟩
  · rintro ⟨C, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩

theorem meas_evB (hφ : Measurable φ) (hD : Adm S D) (hE : ∀ C, MeasurableSet (E C)) (hB : MeasurableSet B) :
    MeasurableSet (evB S D m φ I E B) := by
  rw [evB_eq]
  exact .iUnion fun C => (meas_picks hφ C).inter (measurable_fst (meas_pres hD hE hB C))

theorem evB_sum (hφ : Measurable φ) (a : Pst × Output) :
    Λ (ste n a.2.2) (Prod.mk a ⁻¹' evB S D m φ I E B) = ∑' C, (pres S D I E B C).indicator (Tp S D m φ n Λ C) a := by
  rw [evB_eq, preimage_iUnion]
  have e : ∀ C, Prod.mk a ⁻¹' (picks S D m φ C ∩ Prod.fst ⁻¹' pres S D I E B C) =
      if a ∈ pres S D I E B C then Prod.mk a ⁻¹' picks S D m φ C else ∅ := fun C => by
    split_ifs with h
    · ext f; exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
    · exact eq_empty_of_forall_notMem fun f hf => h hf.2
  simp only [e]
  rw [measure_iUnion]
  · refine tsum_congr fun C => ?_
    by_cases h : a ∈ pres S D I E B C
    · rw [ite_eq_left h, indicator_of_mem h]; rfl
    · rw [ite_eq_right h, indicator_of_notMem h, measure_empty]
  · intro C C' hC
    refine Set.disjoint_left.2 fun f h1 h2 => hC ?_
    by_cases a1 : a ∈ pres S D I E B C
    · by_cases a2 : a ∈ pres S D I E B C'
      · simp only [a1, ite_true] at h1
        simp only [a2, ite_true] at h2
        exact h1.2.symm.trans h2.2
      · simp only [a2, ite_false] at h2; exact h2.elim
    · simp only [a1, ite_false] at h1; exact h1.elim
  · intro C
    split_ifs
    · exact measurable_prodMk_left (meas_picks hφ C)
    · exact .empty

variable (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P)
include hk hp hP

theorem mix_one [IsMarkovKernel Λ] (hD : Adm S D)
    (hE' : ∀ C : Copy S.A, C.compatible → ((fun X : Chain => X.past 0) ⁻¹' E C : Set Chain) =ᵐ[P] S.past D C) (hB : MeasurableSet B)
    (C : Copy S.A) (hC : C.compatible) :
    ((P.restrict {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C}).withDensity fun X =>
      Phi S D m φ n I Λ C (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1))).map (fun X => (C, S.obs D C (Sys.upd k p X))) B =
    ∫⁻ X, (pres S D I E B C).indicator (Tp S D m φ n Λ C) (now k p X) ∂P := by
  have hPp := hP.1
  have mU := upd_aem hk hp hP
  have mf : MeasurableSet (S.fit D C) := (ms S hC hD _ _).prod (os S hC hD)
  have mo : Measurable fun u : Update => (C, S.obs D C u) := measurable_prodMk_left.comp (meas_obs S C D)
  have mg : AEMeasurable (fun X => (C, S.obs D C (Sys.upd k p X))) P := mo.comp_aemeasurable mU
  set N : Set Chain := {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C} with hNd
  have hN : NullMeasurableSet N P := (past_null S hC hD hk hp hP).inter (mU.nullMeasurableSet_preimage mf)
  set G : Chain → ℝ≥0∞ := fun X => Phi S D m φ n I Λ C (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1)) with hG
  have hac : (P.restrict N).withDensity G ≪ P := (withDensity_absolutelyContinuous _ G).trans Measure.absolutelyContinuous_restrict
  have hN2 : NullMeasurableSet ((fun X => (C, S.obs D C (Sys.upd k p X))) ⁻¹' B) P := mg.nullMeasurableSet_preimage hB
  rw [Measure.map_apply_of_aemeasurable (mg.mono_ac hac) hB, withDensity_apply₀ G (hN2.mono_ac Measure.absolutelyContinuous_restrict),
    Measure.restrict_restrict₀ (hN2.mono_ac Measure.absolutelyContinuous_restrict), ← lintegral_indicator₀ (hN2.inter hN)]
  refine lintegral_congr_ae ?_
  filter_upwards [hE' C hC] with X hX
  have hX' : X.past 0 ∈ E C ↔ X ∈ S.past D C := iff_of_eq hX
  by_cases h1 : X ∈ (fun X => (C, S.obs D C (Sys.upd k p X))) ⁻¹' B ∩ N
  · rw [indicator_of_mem h1]
    have h2 : whole (C.observe p S.L D ((X 0).walks p k, X.old 1)) = ((X 0).walks p k, X.old 1) :=
      Prod.ext ((spl S hC hD).1.2.2.2 _ h1.2.2.2.1) ((spl S hC hD).1.2.2.1 true _ h1.2.2.2.2)
    have h3 : G X = if idx C ≤ I then Tp S D m φ n Λ C (now k p X) else 0 := by
      show (if idx C ≤ I then Tp S D m φ n Λ C (X.past 0, whole (C.observe p S.L D ((X 0).walks p k, X.old 1))) else 0) = _
      rw [h2]; rfl
    rw [h3]
    by_cases hI : idx C ≤ I
    · rw [ite_eq_left hI, indicator_of_mem (show now k p X ∈ pres S D I E B C from ⟨⟨hI, hC⟩, hX'.2 h1.2.1, h1.2.2, h1.1⟩)]
    · rw [ite_eq_right hI, indicator_of_notMem (fun h => hI h.1.1)]
  · rw [indicator_of_notMem h1, indicator_of_notMem (fun h => h1 ⟨h.2.2.2, hX'.1 h.2.1, h.2.2.1⟩)]

/-- **The weighted records are the law of the decision with an independent future.** -/
theorem mix_eq [IsMarkovKernel Λ] (hφ : Measurable φ) (hD : Adm S D) (hE : ∀ C, MeasurableSet (E C))
    (hE' : ∀ C : Copy S.A, C.compatible → ((fun X : Chain => X.past 0) ⁻¹' E C : Set Chain) =ᵐ[P] S.past D C) (hB : MeasurableSet B) :
    S.wLaw P D (Phi S D m φ n I Λ) B = ∫⁻ X, Λ (ste n (X.old 1)) (Prod.mk (now k p X) ⁻¹' evB S D m φ I E B) ∂P := by
  have hPp := hP.1
  have mn := now_aem hk hp hP
  let g : Copy S.A → Chain → ℝ≥0∞ := fun C X => (pres S D I E B C).indicator (Tp S D m φ n Λ C) (now k p X)
  have mg : ∀ C, AEMeasurable (g C) P := fun C =>
    ((meas_Tp hφ C).indicator (meas_pres hD hE hB C)).comp_aemeasurable mn
  have e1 : ∫⁻ X, Λ (ste n (X.old 1)) (Prod.mk (now k p X) ⁻¹' evB S D m φ I E B) ∂P = ∑' C, ∫⁻ X, g C X ∂P :=
    (lintegral_congr fun X => evB_sum hφ (now k p X)).trans (lintegral_tsum mg)
  have hs : Function.support (fun C => ∫⁻ X, g C X ∂P) ⊆ {C | C.compatible} := by
    intro C hC
    by_contra h
    refine hC ?_
    have e : pres S D I E B C = ∅ := eq_empty_of_forall_notMem fun a ha => h ha.1.2
    have e2 : ∀ X, g C X = 0 := fun X => by
      show (pres S D I E B C).indicator _ _ = 0
      rw [e]; exact indicator_of_notMem (notMem_empty _) _
    show ∫⁻ X, g C X ∂P = 0
    simp only [e2, lintegral_zero]
  rw [e1, ← tsum_subtype_eq_of_support_subset hs]
  refine (Measure.sum_apply _ hB).trans (tsum_congr fun C => ?_)
  exact mix_one hk hp hP hD hE' hB C.1 C.2

end Mix

end IGBlueprint.Lib.N12_2Fin
