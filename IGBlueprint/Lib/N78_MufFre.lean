import IGBlueprint.Lib.N78_MufFib

/-!
# Node 78.1, `LawStep`, part (a): the free chords for a fixed held path

`Free`: the statement of `PlaneLaw` for one pair. `free_first`: the first path is held. `free_second`: the second path is held, from `TipStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_5Second (gap)

attribute [-instance] IGBlueprint.curveTopology

/-- The statement of `PlaneLaw` for the held path `A`, the stub `S`, the moving path `B` and the new law `κ`. -/
def Free (p : PairParameters) (j : Bool) (m : ℕ) (A S B : Curve) (κ : Measure DirectedPair) : Prop :=
  (∀ n ∈ Mid A m j S, HasLawOn κ (fun y => fam A j S n (pr y (!j))) (famLaw p A j S B n)) ∧
    iIndepFun (fun (n : Mid A m j S) (y : DirectedPair) => fam A j S n (pr y (!j))) κ

variable {p : PairParameters} {A : Curve} {M : Measure Curve} {m : ℕ} {s : ℝ} {Λ : Kernel (Curve × Curve) DirectedPair}

theorem free_empty {j : Bool} {S B : Curve} {κ : Measure DirectedPair} [IsProbabilityMeasure κ] (h : Mid A m j S = ∅) : Free p j m A S B κ := by
  refine ⟨fun n hn => by rw [h] at hn; exact hn.elim, ?_⟩
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s' t _ => ?_
  have : s' = ∅ := Finset.eq_empty_of_forall_notMem fun n _ => (h.subset n.2).elim
  rw [this]
  simp

theorem disj_from {B : Curve} (hB : Moves A B) (hm : m ∈ lensIdx A) : Disjoint {n | Later A n m} (From A m) := by
  refine disjoint_left.2 fun n hn hF => ?_
  rcases hF.2 with rfl | h
  · exact later_asymm hB hn hn
  · exact later_asymm hB hn h

/-- **The first path is held.** -/
theorem free_first (hp : p.good) (F : Frame p false s m A M Λ) (hm : m ∈ lensIdx A) :
    ∀ᵐ b ∂M, Free p false m A (orderedPrefix A s) b (Λ (kp false s m (A, b))) := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have := F.prob
  have := F.mark
  obtain ⟨hT, hTl⟩ := all_law F.comp
  obtain ⟨t, ht, htl⟩ := tail_fun F.comp hm (F.once hm) (measurable_snd.comp_aemeasurable F.meas)
  obtain ⟨B₀, hB₀⟩ := (ae_moves F.comp).exists
  have hch : IsProbabilityMeasure (chordal p.q p.word) := chord_prob hp
  obtain ⟨I, hI⟩ : ∃ I : Set ℕ, ∀ n, n ∈ I ↔ n ∈ lensIdx A ∧ Later A n m := ⟨{n | n ∈ lensIdx A ∧ Later A n m}, fun _ => Iff.rfl⟩
  have hIJ : Disjoint I (From A m) := (disj_from hB₀ hm).mono_left fun n hn => ((hI n).1 hn).2
  have hσ : Measurable fun b : Curve => sg false (A, b) := (meas_sg false).comp measurable_prodMk_left
  have hr : M.restrict {b : Curve | orderedPrefix A s ∈ (univ : Set Curve)} = M := by
    rw [show {b : Curve | orderedPrefix A s ∈ (univ : Set Curve)} = univ from eq_univ_of_forall fun _ => mem_univ _, Measure.restrict_univ]
  have hpi : ∀ n, IsProbabilityMeasure (if n ∈ lensIdx A then chordal p.q p.word else Measure.dirac (default : Curve)) := fun n => inferInstance
  have h := core (N := M) (S := fun _ => orderedPrefix A s) (tl := tailAt A m) (Λ := Λ) (σ := fun b => sg false (A, b)) F.meas hσ
    (fun b b' e => congrArg Prod.snd e) F.new (E := univ) MeasurableSet.univ (T := allT A) (c := fun _ => default) (by rw [hr]; exact hT) aemeasurable_const
    (fun n => if n ∈ lensIdx A then chordal p.q p.word else Measure.dirac default) (Kernel.const _ (Measure.dirac default)) (by
      intro Φ hΦ
      rw [hr, lintegral_const, measure_univ, mul_one]
      have h1 : Measurable fun l : ℕ → Curve => Φ (orderedPrefix A s, l, default) := hΦ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      have h2 := lintegral_map' h1.aemeasurable hT
      rw [hTl] at h2
      refine h2.symm.trans (lintegral_congr fun l => ?_)
      rw [Kernel.const_apply]
      exact (lintegral_dirac' (f := fun v => Φ (orderedPrefix A s, l, v)) default (hΦ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).symm)
    hIJ m default ht (by rw [hr]; exact htl) (W := fun y => put I m default (allT A (pr y true), default)) fun b => rfl
  filter_upwards [h] with b hb
  obtain ⟨a1, a2⟩ := hb (mem_univ _)
  have hκ : IsProbabilityMeasure (Λ (kp false s m (A, b))) := inferInstance
  have hν : ∀ n, IsProbabilityMeasure (if n = m then Kernel.const Curve (Measure.dirac (default : Curve)) (orderedPrefix A s) else
      if n ∈ I then (if n ∈ lensIdx A then chordal p.q p.word else Measure.dirac default) else Measure.dirac default) := fun n => by
    rw [Kernel.const_apply]; infer_instance
  have hMid : ∀ n ∈ Mid A m false (orderedPrefix A s), n ∈ I ∧ n ≠ m := fun n hn => by
    have h1 : n ∈ I := (hI n).2 ⟨hn.1, ⟨hm, hn.2.1⟩⟩
    exact ⟨h1, fun e => disjoint_left.1 hIJ h1 (by rw [e]; exact ⟨hm, Or.inl rfl⟩)⟩
  obtain ⟨c1, c2⟩ := of_law (κ := Λ (kp false s m (A, b))) a1 hν a2 (I := Mid A m false (orderedPrefix A s))
    (f := fun n y => fam A false (orderedPrefix A s) n (pr y true)) fun n hn => ae_of_all _ fun y => by
      obtain ⟨e1, e2⟩ := hMid n hn
      simp only [fam, put, allT, e1, e2, ((hI n).1 e1).1, Bool.false_eq_true, false_and, ite_true, ite_false]
  refine ⟨fun n hn => ?_, c2⟩
  obtain ⟨e1, e2⟩ := hMid n hn
  have c3 := c1 n hn
  simp only [e1, e2, ((hI n).1 e1).1, ite_true, ite_false] at c3
  simp only [famLaw, Bool.false_eq_true, false_and, ite_false]
  exact c3

/-- The tip is in one lens only. -/
theorem tip_unique {B : Curve} (hB : Moves A B) {n k : ℕ} (hn : n ∈ lensIdx A) (hk : k ∈ lensIdx A) {S : Curve} (h : TipIn A n S) (h' : TipIn A k S) : n = k := by
  obtain ⟨-, -, hbij, -⟩ := (N77_5Second.triple_of hB.lifts).2.2.2
  obtain ⟨_, ⟨v, hv, rfl⟩, ev⟩ := h
  obtain ⟨_, ⟨w, hw, rfl⟩, ew⟩ := h'
  obtain ⟨y, hy, e⟩ := (lensAt_spec hn).1.1.2.1
  obtain ⟨y', hy', e'⟩ := (lensAt_spec hk).1.1.2.1
  have hvg : v ∈ gap (heldLift A) ((heldLift A).translate 1) := connectedComponentIn_subset _ _ (e ▸ hv)
  have hwg : w ∈ gap (heldLift A) ((heldLift A).translate 1) := connectedComponentIn_subset _ _ (e' ▸ hw)
  have hvw : v = w := hbij.injOn hvg hwg (OnePoint.coe_injective (ev.trans ew.symm))
  subst hvw
  refine lensAt_injOn A hn hk (TopologicalSpace.Opens.ext ?_)
  show points (lensAt A n).dom = points (lensAt A k).dom
  rw [e] at hv ⊢
  rw [e'] at hw ⊢
  exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hw).symm

theorem meas_tip (A : Curve) (n : ℕ) : MeasurableSet {S : Curve | TipIn A n S} := by
  have h1 : IsOpen (pt '' (lensAt A n).physical) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ (lensAt A n).dom.isOpen)
  exact N17_2Ends.continuous_finish.measurable h1.measurableSet

/-- **The second path is held.** -/
theorem free_second (hTip : TipStep) (hp : p.good) (F : Frame p true s m A M Λ) (hm : m ∈ lensIdx A) :
    ∀ᵐ b ∂M, Free p true m A (orderedPrefix b s) b (Λ (kp true s m (A, b))) := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have := F.prob
  have := F.mark
  obtain ⟨B₀, hB₀⟩ := (ae_moves F.comp).exists
  have hS : AEMeasurable (fun b => orderedPrefix b s) M := measurable_fst.comp_aemeasurable F.meas
  have key : ∀ m₀ ∈ lensIdx A, ∀ᵐ b ∂M, TipIn A m₀ (orderedPrefix b s) → Free p true m A (orderedPrefix b s) b (Λ (kp true s m (A, b))) := by
    intro m₀ hm₀
    by_cases hL : Later A m₀ m
    swap
    · refine ae_of_all _ fun b hb => ?_
      have hκ : IsProbabilityMeasure (Λ (kp true s m (A, b))) := inferInstance
      refine free_empty (eq_empty_of_forall_notMem fun n hn => hL ?_)
      rcases hn.2.2 rfl with h | ⟨m₁, h1, h2, h3⟩
      · exact tip_unique hB₀ hn.1 hm₀ h hb ▸ ⟨hm, hn.2.1⟩
      · exact later_trans hB₀ hm₀ (tip_unique hB₀ h1 hm₀ h2 hb ▸ h3) ⟨hm, hn.2.1⟩
    obtain ⟨hT, hTl⟩ := all_law F.comp
    obtain ⟨t, ht, htl⟩ := tail_fun F.comp hm (F.once hm) (measurable_snd.comp_aemeasurable F.meas)
    have hch : IsProbabilityMeasure (chordal p.q p.swap.word) := chord_prob (heldPar_good hp true)
    obtain ⟨L, hLm, hE, hR, hLe, hj⟩ := hTip p hp s A M F.proper.1 F.comp (by
      filter_upwards [F.proper.2, F.stub rfl] with b h1 h2 using ⟨h1, h2.1, h2.2⟩) hS m₀ hm₀
    obtain ⟨I, hI⟩ : ∃ I : Set ℕ, ∀ n, n ∈ I ↔ Later A m₀ n ∧ Later A n m := ⟨{n | Later A m₀ n ∧ Later A n m}, fun _ => Iff.rfl⟩
    have hIJ : Disjoint I (From A m) := (disj_from hB₀ hm).mono_left fun n hn => ((hI n).1 hn).2
    have hσ : Measurable fun b : Curve => sg true (A, b) := (meas_sg true).comp measurable_prodMk_left
    have hTm : AEMeasurable (laterT A m₀) M := by
      refine ((meas_keep {n | Later A m₀ n} default).comp_aemeasurable hT).congr (ae_of_all _ fun b => funext fun n => ?_)
      by_cases hn : Later A m₀ n
      · simp only [Function.comp, mem_ofPred_eq, laterT, allT, hn, hn.1, ite_true]
      · simp only [Function.comp, mem_ofPred_eq, laterT, hn, ite_false]
    have h := core (N := M) (S := fun b => orderedPrefix b s) (tl := tailAt A m) (Λ := Λ) (σ := fun b => sg true (A, b)) F.meas hσ
      (fun b b' e => congrArg Prod.fst e) F.new (E := {S | TipIn A m₀ S}) (meas_tip A m₀) (T := laterT A m₀)
      (c := fun b => restT A m₀ (orderedPrefix b s) b) (hTm.mono_measure Measure.restrict_le_self) hR
      (fun n => if Later A m₀ n then chordal p.q p.swap.word else Measure.dirac default) L hj hIJ m₀ default ht (by
        filter_upwards [ae_restrict_of_ae htl] with b hb
        rw [hb]
        congr 1
        funext n
        by_cases hn : n ∈ From A m
        · have h1 : Later A m₀ n := by
            rcases hn.2 with rfl | h
            · exact hL
            · exact later_trans hB₀ hm₀ hL h
          simp only [hn, ite_true, allT, laterT, hn.1, h1]
        · simp only [hn, ite_false])
      (W := fun y => put I m₀ default (laterT A m₀ (pr y false), restT A m₀ (orderedPrefix y.1 s) (pr y false))) fun b => rfl
    filter_upwards [h, hLe, F.same] with b hb hbL hbs hbT
    obtain ⟨a1, a2⟩ := hb hbT
    have hκ : IsProbabilityMeasure (Λ (kp true s m (A, b))) := inferInstance
    have hν : ∀ n, IsProbabilityMeasure (if n = m₀ then L (orderedPrefix b s) else
        if n ∈ I then (if Later A m₀ n then chordal p.q p.swap.word else Measure.dirac default) else Measure.dirac default) := fun n => inferInstance
    have hMid : ∀ n ∈ Mid A m true (orderedPrefix b s), n = m₀ ∨ (n ∈ I ∧ n ≠ m₀ ∧ ¬ TipIn A n (orderedPrefix b s)) := fun n hn => by
      rcases hn.2.2 rfl with h1 | ⟨m₁, h1, h2, h3⟩
      · exact Or.inl (tip_unique hB₀ hn.1 hm₀ h1 hbT)
      · by_cases hne : n = m₀
        · exact Or.inl hne
        refine Or.inr ⟨(hI n).2 ⟨tip_unique hB₀ h1 hm₀ h2 hbT ▸ h3, ⟨hm, hn.2.1⟩⟩, hne, fun h4 => hne (tip_unique hB₀ hn.1 hm₀ h4 hbT)⟩
    obtain ⟨c1, c2⟩ := of_law (κ := Λ (kp true s m (A, b))) a1 hν a2 (I := Mid A m true (orderedPrefix b s))
      (f := fun n y => fam A true (orderedPrefix b s) n (pr y false)) fun n hn => by
        filter_upwards [hbs] with y hy
        have hy2 : orderedPrefix y.1 s = orderedPrefix b s := hy.2
        rcases hMid n hn with rfl | ⟨e1, e2, e3⟩
        · simp only [fam, put, hbT, and_self, ite_true, hy2]
        · simp only [fam, put, laterT, e1, ((hI n).1 e1).1, e2, e3, and_false, ite_true, ite_false]
    refine ⟨fun n hn => ?_, c2⟩
    have c3 := c1 n hn
    rcases hMid n hn with rfl | ⟨e1, e2, e3⟩
    · simp only [ite_true] at c3
      simp only [famLaw, hbT, and_self, ite_true]
      rw [← hbL hbT]
      exact c3
    · simp only [e1, ((hI n).1 e1).1, e2, ite_true, ite_false] at c3
      simp only [famLaw, e3, and_false, ite_false]
      exact c3
  have key' : ∀ᵐ b ∂M, ∀ m₀ : ℕ, m₀ ∈ lensIdx A → TipIn A m₀ (orderedPrefix b s) → Free p true m A (orderedPrefix b s) b (Λ (kp true s m (A, b))) :=
    ae_all_iff.2 fun m₀ => by
      by_cases h : m₀ ∈ lensIdx A
      · exact (key m₀ h).mono fun b hb _ => hb
      · exact ae_of_all _ fun b h' => (h h').elim
  filter_upwards [key'] with b hb
  by_cases h : ∃ m₀ ∈ lensIdx A, TipIn A m₀ (orderedPrefix b s)
  · obtain ⟨m₀, h1, h2⟩ := h
    exact hb m₀ h1 h2
  · have hκ : IsProbabilityMeasure (Λ (kp true s m (A, b))) := inferInstance
    refine free_empty (eq_empty_of_forall_notMem fun n hn => h ?_)
    rcases hn.2.2 rfl with h1 | ⟨m₁, h1, h2, -⟩
    · exact ⟨n, hn.1, h1⟩
    · exact ⟨m₁, h1, h2⟩

end IGBlueprint.Lib.N78_Muf
