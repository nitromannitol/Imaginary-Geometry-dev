import IGBlueprint.Lib.N57_2FinLmt
import IGBlueprint.Lib.N57_2FinEar

/-!
# Node 57.2: the conditional law of the rooted field given its banks (`ProdStep`)

`prodStep`: at the time `tl n` the later field is independent of the past, so its conditional law given the past and the later banks is the law of the plain
cells. The banks are a function of these data. So the conditional law given the banks is an average of these laws, and `limit` applies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep cr tl ix lvl ul gq markovR timeStep)
open IGBlueprint.Lib.N49_1Fin (RT qs qs_ex)
open IGBlueprint.Lib.N36_2Fin (J)

variable {K : ℝ} {s : Side} {v : ℂ}

/-- The level is seen in the past. -/
def En (s : Side) (n : ℕ) : Set (ℝ≥0 × (ℕ → ℝ × ℝ)) := ⋃ k : ℕ, {p | p.1 ≤ qs k ∧ (p.2 k).2 - (p.2 k).1 = lvl s n}

theorem meas_En (s : Side) (n : ℕ) : MeasurableSet (En s n) := MeasurableSet.iUnion fun k => by
  have h1 : Measurable fun p : ℝ≥0 × (ℕ → ℝ × ℝ) => p.2 k := (measurable_pi_apply k).comp measurable_snd
  exact (measurableSet_le measurable_fst measurable_const).inter (measurableSet_eq_fun (h1.snd.sub h1.fst) measurable_const)

theorem mem_En (n : ℕ) (g : HField) : Fp K s v n g ∈ En s n ↔ g ∈ Sn K s v n := by
  have key : ∀ k, tl K s v n g ≤ qs k → ((Fp K s v n g).2 k).2 - ((Fp K s v n g).2 k).1 = gq (ix s) (RR K s v g) (tl K s v n g) := fun k hk => by
    show (RR K s v g).V (ix s) (min (tl K s v n g) (qs k)) - (RR K s v g).W (min (tl K s v n g) (qs k)) = _
    rw [min_eq_left hk]; rfl
  unfold En
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, h1, h2⟩
    rw [key k h1] at h2; exact h2
  · intro h
    obtain ⟨k, hk, -⟩ := qs_ex (lt_add_of_pos_right (tl K s v n g) one_pos)
    exact ⟨k, hk.le, (key k hk.le).trans h⟩

/-- **The step `ProdStep`.** -/
theorem prodStep : ProdStep := fun h35 h50 hMs K s hK v hv => by
  have hK0 : 0 < K := by linarith [hK.1]
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hprob : IsProbabilityMeasure (JR K s) := N15_8Fin.isProb_field K _
  have hprobJ : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  have hne : Nonempty HField := (JR K s).nonempty_of_neZero
  have hnC : Nonempty Curve := ⟨fullLift K .bare v (Classical.arbitrary HField)⟩
  obtain ⟨hZ, hX⟩ := hMs h35 h50 K s hK v hv
  set Z0 := geometricBanks K (s.rootWord K) v
  set X0 := fullLift K (s.rootWord K) v
  set Z1 := hZ.mk Z0
  set X1 := hX.mk X0
  have hZ1 : Measurable Z1 := hZ.measurable_mk
  have hX1 : Measurable X1 := hX.measurable_mk
  have eZ : ∀ᵐ g ∂JR K s, Z0 g = Z1 g := hZ.ae_eq_mk
  have eX : ∀ᵐ g ∂JR K s, X0 g = X1 g := hX.ae_eq_mk
  have hP := pth_ae h35 h50 hK s hv
  obtain ⟨ht1, -⟩ := timeStep (fineRStep h35) K s hK v hv
  -- the plain cells
  have hb : ∀ n, ∃ κb : BankPair → Measure HField, Given (J K) (Zb K s n) id κb ∧
      ∀ᵐ x ∂(J K).map (Zb K s n), ∃ d, coverGraphs K .bare (ul s n) x d (κb x) := fun n => (h50 K (ul s n) hK (N49_2Fin.ul_mem s n)).2.1
  choose κb hb1 hb2 using hb
  -- the past
  let ρ : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) → ℝ≥0 × (ℕ → ℝ × ℝ) := fun p => (p.1, fun k => p.2 (qs k))
  have hρ : Measurable ρ := measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (qs k)).comp measurable_snd)
  have hG : ∀ n, Given ((JR K s).restrict (Sn K s v n)) (Fp K s v n) (gN K s v n) (fun _ => J K) ∧ NullMeasurableSet (Sn K s v n) (JR K s) := fun n =>
    given_sub (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1 (markovR h35 K s hK v hv _ (ht1 n)).1 hρ (meas_En s n) fun g =>
      ⟨fun h => ⟨(Sn_v h).1, (mem_En n g).2 h⟩, fun h => (mem_En n g).1 h.2⟩
  -- the banks as a function
  let ψ : ∀ n, (ℝ≥0 × (ℕ → ℝ × ℝ)) × BankPair → BankPair := fun n q =>
    if h : ∃ g, Pth K s v g ∧ g ∈ Sn K s v n ∧ (Fp K s v n g, Zb K s n (gN K s v n g)) = q then Z0 h.choose else q.2
  have hψ : ∀ n, ∀ᵐ g ∂JR K s, g ∈ Sn K s v n → Z1 g = ψ n (Fp K s v n g, Zb K s n (gN K s v n g)) := fun n => by
    filter_upwards [hP, eZ] with g h1 h2 h3
    have h : ∃ g', Pth K s v g' ∧ g' ∈ Sn K s v n ∧ (Fp K s v n g', Zb K s n (gN K s v n g')) = (Fp K s v n g, Zb K s n (gN K s v n g)) := ⟨g, h1, h3, rfl⟩
    have e : ψ n (Fp K s v n g, Zb K s n (gN K s v n g)) = Z0 h.choose := dite_eq_left h
    obtain ⟨c1, c2, c3⟩ := h.choose_spec
    rw [e, ← h2]
    exact h1.det' c1 h3 c2 (congrArg Prod.fst c3).symm (congrArg Prod.snd c3).symm
  have hAv := fun n => aver_of (P := JR K s) hZ1 (hG n).2 (hG n).1 (hb1 n) (hψ n)
  choose N hN using hAv
  let κ : BankPair → Measure HField := fun z => condDistrib (id : HField → HField) Z1 (JR K s) z
  have hκm : Measurable κ := (condDistrib (id : HField → HField) Z1 (JR K s)).measurable
  refine ⟨κ, ⟨hZ, aemeasurable_id, hκm.aemeasurable, ae_of_all _ fun z => inferInstance, fun A B hA hB => ?_⟩, ?_⟩
  · have e1 : (Z0 ⁻¹' A : Set HField) =ᵐ[JR K s] Z1 ⁻¹' A := by
      filter_upwards [eZ] with g h
      refine propext ?_
      show Z0 g ∈ A ↔ Z1 g ∈ A
      rw [h]
    have e2 : ({g | Z0 g ∈ A ∧ id g ∈ B} : Set HField) =ᵐ[JR K s] Z1 ⁻¹' A ∩ id ⁻¹' B := e1.inter (ae_eq_refl _)
    change (JR K s) {g | Z0 g ∈ A ∧ id g ∈ B} = ∫⁻ g in Z0 ⁻¹' A, κ (Z0 g) B ∂(JR K s)
    rw [measure_congr e2, Measure.restrict_congr_set e1, ← setLIntegral_preimage_condDistrib hZ1 aemeasurable_id hB hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [eZ] with g h
    show _ = κ (Z0 g) B
    rw [h]
  · change ∀ᵐ x ∂(JR K s).map Z0, _
    rw [Measure.map_congr hZ.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hZ1 ?_
    -- the plain cells of the later banks
    have hbl : ∀ᵐ g ∂JR K s, ∀ n, g ∈ Sn K s v n → ∃ d, coverGraphs K .bare (ul s n) (Zb K s n (gN K s v n g)) d (κb n (Zb K s n (gN K s v n g))) :=
      ae_all_iff.2 fun n => (ae_restrict_iff'₀ (hG n).2).1 (const_ae (hG n).1 (ae_of_ae_map (hb1 n).1 (hb2 n)))
    have hfib : ∀ᵐ g ∂JR K s, Fbr K s v (Z1 g) X1 N g := by
      have a1 : ∀ᵐ g ∂JR K s, ∀ n, ∀ᵐ g' ∂N n g, X0 g' = X1 g' := ae_all_iff.2 fun n => (hN n).null _ eX
      have a2 : ∀ᵐ g ∂JR K s, ∀ n, ∀ᵐ g' ∂N n g, Pth K s v g' := ae_all_iff.2 fun n => (hN n).null _ hP
      have a3 := ae_all_iff.2 fun n => (hN n).fib
      filter_upwards [hP, eZ, a1, a2, a3, hbl] with g b1 b2 b3 b4 b5 b6
      refine ⟨b1, b2, b3, fun n hn => ?_⟩
      obtain ⟨c1, c2, c3⟩ := b5 n hn
      refine ⟨c1, by rw [c2]; exact b6 n hn, ?_⟩
      filter_upwards [b4 n, c3] with g' e1 e2 using ⟨e1, e2.1, e2.2.1, e2.2.2⟩
    have hav : ∀ᵐ g ∂JR K s, ∀ n A, MeasurableSet A → ∫⁻ g', N n g' A ∂κ (Z1 g) = κ (Z1 g) A := ae_all_iff.2 fun n => (hN n).aver
    filter_upwards [cond_fibre hZ1 (P := JR K s), cond_ae hZ1 hfib, cond_ae hZ1 eX, hav] with g b1 b2 b3 b4
    refine limit hK hv (μ := κ (Z1 g)) (N := N) (X1 := X1) (fun n => (hN n).prob) (fun n => (hN n).meas) b4 hX1 ?_ b3
    filter_upwards [b1, b2] with g' c1 c2
    rw [← c1]; exact c2

end IGBlueprint.Lib.N57_2Fin
