import IGBlueprint.Lib.N63_7FinMdt
import IGBlueprint.Lib.N63_7FinBnk
import IGBlueprint.Lib.N62_5Fin

/-!
# Node 63.7, `MainStep`: the almost sure part

`patch_law`: a variable with a constant conditional law on an event is extended to the whole space with the same law. `agree_ae`: 63.6 for the arrival
of a root word and the arrivals of the fields after the times `tl n`. `bank_ae`: 63.3 for these fields. `pcp_ae`: the pieces of the arrival of a root word.
`mainStep`: **for a root word the completed curve is the bank.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (gN const_ae cuts_ae good_ae)
open IGBlueprint.Lib.N49_2Fin (ix lvl ul cr tl)
open IGBlueprint.Lib.N36_2Fin (J)

section Patch

variable {A X Y : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Extension of a variable with a constant conditional law.** -/
theorem patch_law {μ : Measure A} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set A} (hS : NullMeasurableSet S μ)
    {F : A → X} {G : A → Y} (h : Given (μ.restrict S) F G fun _ => ν) : HasLawOn (μ.prod ν) (fun x : A × Y => if x.1 ∈ S then G x.1 else x.2) ν := by
  classical
  obtain ⟨S', hS1, hS2, hS3⟩ := hS.exists_measurable_subset_ae_eq
  set G' := h.2.1.mk G with hG'
  have hm : Measurable G' := h.2.1.measurable_mk
  have hGe : ∀ᵐ a ∂μ, a ∈ S → G a = G' a := (ae_restrict_iff'₀ hS).1 h.2.1.ae_eq_mk
  have hm' : Measurable fun x : A × Y => if x.1 ∈ S' then G' x.1 else x.2 :=
    Measurable.ite (measurable_fst hS2) (hm.comp measurable_fst) measurable_snd
  have he : (fun x : A × Y => if x.1 ∈ S then G x.1 else x.2) =ᵐ[μ.prod ν] fun x => if x.1 ∈ S' then G' x.1 else x.2 := by
    have h1 : ∀ᵐ a ∂μ, (a ∈ S' ↔ a ∈ S) ∧ (a ∈ S → G a = G' a) := (hS3.mem_iff).and hGe
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with x hx
    by_cases h2 : x.1 ∈ S
    · rw [ite_eq_left h2, ite_eq_left (hx.1.2 h2), hx.2 h2]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (hx.1.1 h3)]
  refine ⟨⟨_, hm', he⟩, (Measure.map_congr he).trans (Measure.ext fun B hB => ?_)⟩
  rw [Measure.map_apply hm' hB]
  have hset : (fun x : A × Y => if x.1 ∈ S' then G' x.1 else x.2) ⁻¹' B = (S' ∩ G' ⁻¹' B) ×ˢ univ ∪ S'ᶜ ×ˢ B := by
    ext x
    by_cases h2 : x.1 ∈ S' <;> simp [h2]
  have hd : Disjoint ((S' ∩ G' ⁻¹' B) ×ˢ (univ : Set Y)) (S'ᶜ ×ˢ B) := by
    rw [Set.disjoint_left]; rintro x ⟨h1, -⟩ ⟨h2, -⟩; exact h2 h1.1
  rw [hset, measure_union hd (hS2.compl.prod hB), Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  have h2 : μ (S' ∩ G' ⁻¹' B) = μ S' * ν B := by
    have h3 := h.2.2.2.2 univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ] at h3
    rw [measure_congr hS3, mul_comm, ← h3, inter_comm, ← Measure.restrict_apply (hm hB), Measure.restrict_congr_set hS3]
    refine measure_congr ?_
    filter_upwards [h.2.1.ae_eq_mk] with a ha
    exact propext (show G' a ∈ B ↔ G a ∈ B by rw [ha])
  rw [h2, ← add_mul, measure_add_measure_compl hS2, measure_univ, one_mul]

end Patch

variable {K : ℝ} {s : Side} {v : ℂ}

/-- The range of the bare word. -/
theorem bare_range (hK : narrow K) : Word.bare.returnRange K := by
  obtain ⟨h1, h2⟩ := hK
  refine ⟨(N36_2Fin.bare_branching h1).1, fun e t ht => ?_⟩
  have : Word.bare.cum e t = 0 := by
    cases e <;> (unfold Word.cum; exact Finset.sum_eq_zero fun i _ => i.elim0)
  rw [this]; unfold crit avoid; constructor <;> linarith

theorem angle_mem (e : Side) : e.θ + π ∈ Icc (π/2) (3*π/2) := by
  have h : e.θ = π/2 ∨ e.θ = -(π/2) := by
    cases e
    · left; show -(-1) * π/2 = _; ring
    · right; show -(1) * π/2 = _; ring
  rcases h with h | h <;> rw [h] <;> constructor <;> linarith [Real.pi_pos]

/-- **63.6 for the later fields.** -/
theorem agree_ae (h35 : Open35_3) (h636 : N63_6Fin.Goal) (hK : narrow K) (hv : v ∈ H) (e : Side) : ∀ᵐ g ∂JR K s, ∀ n,
    (cr K s v g (tl K s v n g)).separated → ∀ E E' : SharedEnd, ∀ O,
      let a := outw K s v e g
      let b := outwardArrival K .bare (ul s n) (e.θ + π) (gN K s v n g)
      N63_6Fin.Comp E E' O a b → a.regularHit → b.regularHit → E.stop O (completed a) = E'.stop O (completed b) := by
  obtain ⟨ht1, -⟩ := N49_2Fin.timeStep (N49_2Fin.fineRStep h35) K s hK v hv
  have hp1 : IsProbabilityMeasure (JR K s) := N15_8Fin.isProb_field K _
  have hp2 : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  rw [ae_all_iff]; intro n
  have hM := (N49_2Fin.markovR h35 K s hK v hv _ (ht1 n)).1
  have hS := (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1
  have hh := patch_law hS hM
  have hg : HasLawOn ((JR K s).prod (J K)) (Prod.fst : HField × HField → HField) (JR K s) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have ht := angle_mem e
  have h1 := h636 _ K (s.rootWord K) .bare v (ul s n) (e.θ + π) (e.θ + π) _ _ hK (root_range hK s) (bare_range hK) hv (N49_2Fin.ul_mem s n) ht ht hg hh
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with g h2 hs E E' O a b hC ha hb
  obtain ⟨y, h3⟩ := h2.exists
  have h4 := h3 E E' O
  simp only [] at h4
  rw [ite_eq_left hs] at h4
  exact (h4 hC).2.2.2 ha hb

/-- **63.3 for the later fields.** -/
theorem bank_ae (h35 : Open35_3) (h633 : Open63_3) (hK : narrow K) (hv : v ∈ H) (e : Side) : ∀ᵐ g ∂JR K s, ∀ n,
    (cr K s v g (tl K s v n g)).separated →
      let b := outwardArrival K .bare (ul s n) (e.θ + π) (gN K s v n g)
      b.regularHit ∧ completed b = (geometricBanks K .bare (ul s n) (gN K s v n g) e).map (coverOut (ul s n)) := by
  obtain ⟨ht1, -⟩ := N49_2Fin.timeStep (N49_2Fin.fineRStep h35) K s hK v hv
  rw [ae_all_iff]; intro n
  have hM := (N49_2Fin.markovR h35 K s hK v hv _ (ht1 n)).1
  have hS := (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1
  refine (ae_restrict_iff'₀ hS).1 ?_
  exact const_ae (p := fun g => let b := outwardArrival K .bare (ul s n) (e.θ + π) g
      b.regularHit ∧ completed b = (geometricBanks K .bare (ul s n) g e).map (coverOut (ul s n))) hM
    ((((h633 K (ul s n) hK (N49_2Fin.ul_mem s n)).2 e).1.2).mono fun g h => ⟨h.1, h.2.2.2⟩)

/-- **The pieces of the arrival of a root word.** -/
theorem pcp_ae (hK : narrow K) (hv : v ∈ H) (e : Side) : ∀ᵐ g ∂JR K s, (outw K s v e g).regularHit → Pcp (outw K s v e g) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  let U : Set ((Word × ℝ) × (Curve × HField)) := {p | N63_6Fin.Plain p.2.1} ∩ {p | realPt p.1.2 ∉ p.2.1.trace}
  have hreal : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hU : MeasurableSet U := ((measurable_fst.comp measurable_snd) N63_6Fin.meas_plain).inter
    (((hreal.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)) N43_4Fin.measurableSet_mem_trace).compl
  have hUf : ∀ w', w'.legal → ∀ r > 0, ∀ᵐ x ∂paired (dual K) w', ((w',r),x) ∈ U := fun w' hw' r hr => by
    have h := N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ hw' hr.ne'
    rw [← N15_6.paired_fst hk.1 hw'.1] at h
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h, N63_6Fin.ae_plain hk hw'] with x h1 h2 using ⟨h2, h1⟩
  filter_upwards [N63_6Fin.carry N62_5Fin.n62_5 hK (N49_2Fin.word_ok hK).1 (root_range hK s) hv (angle_mem e) hU hUf] with g h hr
  obtain ⟨h1, h2⟩ := h hr
  exact ⟨⟨h1.slit, fun j hj => (h2 j hj).1⟩, fun j hj => (h2 j hj.le).2⟩

/-- **For a root word the completed curve is the bank.** -/
theorem mainStep : MainStep := fun h35 h633 h636 K s v hK hv hreg => by
  rw [ae_all_iff]; intro e
  have hT := (N49_2Fin.timeStep (N49_2Fin.fineRStep h35) K s hK v hv).2
  filter_upwards [good_ae h35 hK s hv, cuts_ae h35 hK s hv, stp_lift h35 (bareLift_of h633) hK s hv, geo_lift h35 (bareLift_of h633) hK s hv, hT, hreg e, pcp_ae (s := s) hK hv e,
    agree_ae (s := s) h35 h636 hK hv e, bank_ae (s := s) h35 h633 hK hv e] with g h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨hl, Z, hZ, hp, he, -⟩ := h4
  have hO := hp.2.2.2.2
  rw [he]
  refine main_det hK hv h1.1 h1.2 h2 h5.2.2 h5.1 hZ hO.2.1 (Z' := fun n => geometricBanks K .bare (ul s n) (gN K s v n g)) h3 h8 h9 h6 (h7 h6)

end IGBlueprint.Lib.N63_7Fin
