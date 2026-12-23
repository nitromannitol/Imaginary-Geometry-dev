import IGBlueprint.Lib.N44_2FinLoc
import IGBlueprint.Lib.N43_5FinFil

/-!
# Node 44.2, step `EdgeStep`: records of a tree of labels

`Qr F U y₀ i`: the record of the label `i` and the records of the labels before it. An identity of integrals which holds for events of finitely
many records holds for its events (`cyl`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern Mean joinStep)

section Tree
variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]

/-- **The record of a label and of the labels before it.** The label `k` is before `i` when the record of `i` is in `U k`. -/
def Qr (F : ℕ → Ω → Y) (U : ℕ → Set Y) (y₀ : Y) (i : ℕ) (x : Ω) : ℕ → Y
  | 0 => F i x
  | k + 1 => if F i x ∈ U k then F k x else y₀

variable {F : ℕ → Ω → Y} {U : ℕ → Set Y} {y₀ : Y} {P : Measure Ω}

theorem measurable_qr (hF : ∀ i, Measurable (F i)) (hU : ∀ k, MeasurableSet (U k)) (i : ℕ) : Measurable (Qr F U y₀ i) :=
  measurable_pi_iff.2 fun n => by
    cases n with
    | zero => exact hF i
    | succ k => exact Measurable.ite (hF i (hU k)) (hF k) measurable_const

/-- What is known from the records of `i` and of the labels in `J`. -/
@[instance_reducible] def Jn (P : Measure Ω) (F : ℕ → Ω → Y) (i : ℕ) (J : Finset ℕ) : MeasurableSpace Ω := ⨆ k ∈ insert i J, readSigma P (F k)

theorem jn_le (i : ℕ) (J : Finset ℕ) : Jn P F i J ≤ mΩ := iSup₂_le fun _ _ => N30_2Ker.readSigma_le _

theorem le_jn {i k : ℕ} {J : Finset ℕ} (hk : k ∈ insert i J) : readSigma P (F k) ≤ Jn P F i J :=
  le_iSup₂ (f := fun k (_ : k ∈ insert i J) => readSigma P (F k)) k hk

theorem read_pre {G : Ω → Y} (hG : Measurable G) {B : Set Y} (hB : MeasurableSet B) : MeasurableSet[readSigma P G] (G ⁻¹' B) :=
  N42_1Fin.observed_le_readSigma hG _ ⟨B, hB, rfl⟩

theorem own_le (i : ℕ) : readSigma P (F i) ≤ readSigma P (Qr F U y₀ i) :=
  N30_2Ker.readSigma_mono (f := fun q : ℕ → Y => q 0) (measurable_pi_apply 0) (ae_of_all _ fun _ => rfl)

/-- **From finitely many records to all.** -/
theorem cyl [IsFiniteMeasure P] (hF : ∀ i, Measurable (F i)) (hU : ∀ k, MeasurableSet (U k)) (i : ℕ) {A A' : Ω → ℂ} (hA : Integrable A P)
    (hA' : Integrable A' P) {E : Set Ω} (hE : MeasurableSet[readSigma P (F i)] E)
    (h : ∀ (J : Finset ℕ) (C : Set Ω), MeasurableSet[Jn P F i J] C → (∀ x ∈ C, x ∈ E ∧ ∀ k ∈ J, F i x ∈ U k) → ∫ x in C, A x ∂P = ∫ x in C, A' x ∂P)
    {C : Set Ω} (hC : MeasurableSet[readSigma P (Qr F U y₀ i)] C) (hCE : C ⊆ E) : ∫ x in C, A x ∂P = ∫ x in C, A' x ∂P := by
  have hQ := measurable_qr (y₀ := y₀) hF hU i
  have hEm : MeasurableSet E := N30_2Ker.readSigma_le _ _ hE
  have key : ∀ B : Set (ℕ → Y), MeasurableSet B → ∫ x in Qr F U y₀ i ⁻¹' B ∩ E, A x ∂P = ∫ x in Qr F U y₀ i ⁻¹' B ∩ E, A' x ∂P := by
    -- the cylinders
    have hcyl : ∀ B ∈ squareCylinders (fun _ : ℕ => {s : Set Y | MeasurableSet s}),
        ∫ x in Qr F U y₀ i ⁻¹' B ∩ E, A x ∂P = ∫ x in Qr F U y₀ i ⁻¹' B ∩ E, A' x ∂P := by
      rintro _ ⟨s, b, hb, rfl⟩
      have hb' : ∀ n, MeasurableSet (b n) := fun n => hb n (mem_univ _)
      set I : Finset ℕ := Finset.range (s.sup id + 1) with hI
      set D := Qr F U y₀ i ⁻¹' ((s : Set ℕ).pi b) ∩ E with hD
      let O : Finset ℕ → Set Ω := fun J => {x | I.filter (fun k => F i x ∈ U k) = J}
      have hOm : ∀ J, MeasurableSet[readSigma P (F i)] (O J) := fun J => by
        have h1 : MeasurableSet {y : Y | I.filter (fun k => y ∈ U k) = J} := N43_5Fin.meas_filter I (fun y k => y ∈ U k) (fun k => hU k) J
        exact read_pre (hF i) h1
      have hDm : MeasurableSet D := (hQ (MeasurableSet.pi (Finset.countable_toSet _) fun n _ => hb' n)).inter hEm
      have hpart : D = ⋃ J ∈ I.powerset, D ∩ O J := by
        ext x
        simp only [mem_iUnion, Finset.mem_powerset]
        exact ⟨fun hx => ⟨_, Finset.filter_subset _ _, hx, rfl⟩, fun ⟨J, _, hx, _⟩ => hx⟩
      have hm : ∀ J ∈ I.powerset, MeasurableSet (D ∩ O J) := fun J _ => hDm.inter (N30_2Ker.readSigma_le _ _ (hOm J))
      have hdis : (I.powerset : Set (Finset ℕ)).PairwiseDisjoint fun J => D ∩ O J := fun J _ J' _ hne =>
        disjoint_left.2 fun x hx hx' => hne (hx.2.symm.trans hx'.2)
      rw [hpart, integral_biUnion_finset _ hm hdis fun J _ => hA.integrableOn, integral_biUnion_finset _ hm hdis fun J _ => hA'.integrableOn]
      refine Finset.sum_congr rfl fun J hJ => ?_
      by_cases hJ0 : ∃ x, x ∈ D ∩ O J
      · obtain ⟨x₀, hx₀, hx₀'⟩ := hJ0
        have hJf : ∀ x ∈ O J, ∀ k, k + 1 ∈ s → (F i x ∈ U k ↔ k ∈ J) := fun x hx k hk => by
          have h1 : k ∈ I := by
            rw [hI, Finset.mem_range]
            have := Finset.le_sup (f := id) hk
            simp only [id] at this; omega
          have hx : I.filter (fun k => F i x ∈ U k) = J := hx
          rw [← hx, Finset.mem_filter]
          exact ⟨fun h2 => ⟨h1, h2⟩, fun h2 => h2.2⟩
        have hform : D ∩ O J = (O J ∩ E ∩ {x | 0 ∈ s → F i x ∈ b 0}) ∩ ⋂ k ∈ J, {x | k + 1 ∈ s → F k x ∈ b (k + 1)} := by
          ext x
          simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨⟨⟨h3, h2⟩, fun h4 => h1 0 h4⟩, fun k hk h4 => ?_⟩
            have h5 : (if F i x ∈ U k then F k x else y₀) ∈ b (k + 1) := h1 (k + 1) h4
            rwa [ite_eq_left ((hJf x h3 k h4).2 hk)] at h5
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            refine ⟨⟨fun n hn => ?_, h2⟩, h1⟩
            cases n with
            | zero => exact h3 hn
            | succ k =>
              show (if F i x ∈ U k then F k x else y₀) ∈ b (k + 1)
              by_cases hk : k ∈ J
              · rw [ite_eq_left ((hJf x h1 k hn).2 hk)]; exact h4 k hk hn
              · rw [ite_eq_right fun h' => hk ((hJf x h1 k hn).1 h')]
                have h5 : (if F i x₀ ∈ U k then F k x₀ else y₀) ∈ b (k + 1) := hx₀.1 (k + 1) hn
                rwa [ite_eq_right fun h' => hk ((hJf x₀ hx₀' k hn).1 h')] at h5
        refine h J _ ?_ fun x hx => ⟨hx.1.2, fun k hk => ?_⟩
        · rw [hform]
          have hi : i ∈ insert i J := Finset.mem_insert_self _ _
          refine @MeasurableSet.inter _ (Jn P F i J) _ _ (@MeasurableSet.inter _ (Jn P F i J) _ _ (@MeasurableSet.inter _ (Jn P F i J) _ _ (le_jn hi _ (hOm J)) (le_jn hi _ hE)) ?_)
            (@Finset.measurableSet_biInter _ _ (Jn P F i J) _ _ fun k hk => ?_)
          · by_cases h0 : 0 ∈ s
            · simp only [h0, true_imp_iff]; exact le_jn hi _ (read_pre (hF i) (hb' 0))
            · simp only [h0, false_imp_iff]; exact @MeasurableSet.univ _ (Jn P F i J)
          · by_cases h0 : k + 1 ∈ s
            · simp only [h0, true_imp_iff]; exact le_jn (Finset.mem_insert_of_mem hk) _ (read_pre (hF k) (hb' (k + 1)))
            · simp only [h0, false_imp_iff]; exact @MeasurableSet.univ _ (Jn P F i J)
        · have h1 : I.filter (fun k => F i x ∈ U k) = J := hx.2
          rw [← h1] at hk
          exact (Finset.mem_filter.1 hk).2
      · have h0 : D ∩ O J = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hJ0 ⟨x, hx⟩
        rw [h0]; simp
    intro B hB
    refine MeasurableSpace.induction_on_inter (C := fun B _ => ∫ x in Qr F U y₀ i ⁻¹' B ∩ E, A x ∂P = ∫ x in Qr F U y₀ i ⁻¹' B ∩ E, A' x ∂P)
      generateFrom_squareCylinders.symm (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ)
      ?_ hcyl ?_ ?_ B hB
    · simp
    · intro B hB ih
      have hu := hcyl univ ⟨∅, fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩
      rw [preimage_univ, univ_inter] at hu
      have hs : Qr F U y₀ i ⁻¹' Bᶜ ∩ E = E \ (Qr F U y₀ i ⁻¹' B ∩ E) := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff, not_and]; tauto
      have hBm : MeasurableSet (Qr F U y₀ i ⁻¹' B ∩ E) := (hQ hB).inter hEm
      rw [hs, setIntegral_sdiff hBm hA.integrableOn inter_subset_right, setIntegral_sdiff hBm hA'.integrableOn inter_subset_right, ih, hu]
    · intro f hd hf ih
      have hs : Qr F U y₀ i ⁻¹' (⋃ n, f n) ∩ E = ⋃ n, Qr F U y₀ i ⁻¹' f n ∩ E := by rw [preimage_iUnion, iUnion_inter]
      have hm : ∀ n, MeasurableSet (Qr F U y₀ i ⁻¹' f n ∩ E) := fun n => (hQ (hf n)).inter hEm
      have hd' : Pairwise (Function.onFun Disjoint fun n => Qr F U y₀ i ⁻¹' f n ∩ E) := fun n n' hne =>
        ((hd hne).preimage _).mono inter_subset_left inter_subset_left
      rw [hs, integral_iUnion hm hd' hA.integrableOn, integral_iUnion hm hd' hA'.integrableOn]
      exact tsum_congr ih
  obtain ⟨-, _, ⟨B, hB, rfl⟩, hCB⟩ := N42_1Fin.mem_readSigma.1 hC
  have h1 : C =ᵐ[P] (Qr F U y₀ i ⁻¹' B ∩ E : Set Ω) := by
    filter_upwards [hCB] with x hx
    refine propext ⟨fun h2 => ⟨hx.1 h2, hCE h2⟩, fun h2 => hx.2 h2.1⟩
  rw [setIntegral_congr_set h1, setIntegral_congr_set h1]
  exact key B hB

end Tree

/-- **A joint record of finitely many labels** with a kernel. -/
theorem fin_join {P : Measure HField} {m : ℂ → ℝ} {Y : Type} [MeasurableSpace Y] {F : ℕ → HField → Y} {S : Y → Set ℂ} {T : ℕ → HField → HField}
    (hm : Mean m) (hfd : GFF P id m) (hk : ∀ j, Kern P (F j) S (T j)) (J : Finset ℕ) (hJ : J.Nonempty) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (F' : HField → Z) (S' : Z → Set ℂ) (M : HField → HField), Kern P F' S' M ∧
      (∀ h, S' (F' h) = ⋃ j ∈ J, S (F j h)) ∧ ∀ j ∈ J, readSigma P (F j) ≤ readSigma P F' := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨Y, _, F a, S, T a, hk a, fun h => by simp, fun j hj => by rw [Finset.mem_singleton.1 hj]⟩
  | cons a J ha hJ ih =>
    obtain ⟨Z, _, F', S', M, k, h1, h2⟩ := ih
    obtain ⟨M', -, k'⟩ := joinStep P m (F a) F' S S' (T a) M hm hfd (hk a) k
    refine ⟨_, _, _, _, M', k', fun h => ?_, fun j hj => ?_⟩
    · show S (F a h) ∪ S' (F' h) = _
      rw [h1, Finset.cons_eq_insert, Finset.set_biUnion_insert]
    · rcases Finset.mem_cons.1 hj with rfl | hj
      · exact N30_2Ker.readSigma_mono (f := fun y : (Y × Z) × HField => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
      · exact (h2 j hj).trans (N30_2Ker.readSigma_mono (f := fun y : (Y × Z) × HField => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl))

end IGBlueprint.Lib.N44_2Fin
