import IGBlueprint.Lib.N39_4FinMne

/-!
# Node 39.4: a bounded mean does not matter, end of the proof

`low_iff`: a low ray has, for one bound, readings outside each member of an exhaustion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N39_2Fin (fl2)

variable {θ : ℝ} {U : Window} {z : ℂ} {m : ℂ → ℝ}

/-- An exhaustion of a domain. -/
theorem exists_exh (hm : properMean U m) (hz : z ∈ points U) : ∃ O : ℕ → Set ℂ, (∀ n, IsOpen (O n)) ∧ Monotone O ∧
    (∀ n, IsCompact (closure (O n)) ∧ closure (O n) ⊆ points U) ∧ ∀ L ⊆ points U, IsCompact L → ∃ n, L ⊆ O n := by
  have hex : Exhausts (around U z) (exhauster (around U z)) := (exitLaws_of N22_1Fin.n22_1_of (good fl2)
    (N30_2Around.properData_around 0 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hz)).ex
  let T := Homeomorph.addRight z
  refine ⟨fun n => T '' points (exhauster (around U z) n), fun n => T.isOpenMap _ (exhauster (around U z) n).isOpen,
    fun i j hij => image_mono (exhausts_mono hex hij), fun n => ?_, fun L hLU hL => ?_⟩
  · have h1 := (hex.1 n).1.2.2
    rw [← T.image_closure]
    refine ⟨h1.1.image T.continuous, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact N25_1Fin.mem_around.1 (h1.2 hw)
  · have h1 : IsCompact (T ⁻¹' L) := T.isCompact_preimage.2 hL
    have h2 : T ⁻¹' L ⊆ ⋃ k, points (exhauster (around U z) k) := by
      rw [hex.2]; exact fun w hw => N25_1Fin.mem_around.2 (hLU hw)
    obtain ⟨n, hn⟩ := h1.elim_directed_cover (fun k => points (exhauster (around U z) k))
      (fun k => (exhauster (around U z) k).isOpen) h2 (directed_of_isDirected_le (exhausts_mono hex))
    exact ⟨n, fun w hw => ⟨T.symm w, hn (by simpa using hw), T.apply_symm_apply w⟩⟩

theorem Tr.low_iff {γ : Ray} {h : Fld U} (H : Tr θ U z γ h) (hz : z ∈ points U) {O : ℕ → Set ℂ}
    (hO : ∀ n, IsCompact (closure (O n)) ∧ closure (O n) ⊆ points U) (hL : ∀ L ⊆ points U, IsCompact L → ∃ n, L ⊆ O n) :
    Low θ U z h ↔ ∃ M : ℕ, ∀ n, h ∈ Al θ U z M (O n) := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, fun n => ?_⟩
    obtain ⟨K, h1, h2, h3⟩ := hM _ (hO n).2 (hO n).1
    obtain ⟨T, hT, rfl⟩ := (H.seen_iff hz).1 h1
    obtain ⟨g₀, hg₀⟩ := N26_1Fin.exists_plateau (H.cpt T).1 (H.sub hz hT)
    obtain ⟨_, ⟨g, ⟨g1, g2, g3, V, g4, g5, g6⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (s := {c | ∃ g, plateau (fr U z γ T) U g 1 ∧ c = energy (points U) g}) ⟨_, g₀, hg₀, rfl⟩ (h2.trans_lt hN)
    obtain ⟨s, s1, -, s3⟩ := exists_cw (H.cpt T).1 (H.cpt T).2 (g4.inter U.isOpen) (subset_inter g5 (H.sub hz hT))
    have hs : cw s ≤ U := fun w hw => (s3 (subset_closure hw)).2
    refine mem_iUnion₂.2 ⟨(T, s), ⟨hs, g, ⟨g1, g2, g3, V, g4, fun w hw => (s3 hw).1, g6⟩, hlt.le⟩, ?_⟩
    exact (H.rd_iff T hs fun K => ¬ K ⊆ O n).2 ⟨hT, s1, fun h4 => h3 (h4.trans subset_closure)⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, fun L h1 h2 => ?_⟩
    obtain ⟨n, hn⟩ := hL L h1 h2
    obtain ⟨⟨T, s⟩, ⟨hs, g, ⟨g1, g2, g3, V, g4, g5, g6⟩, hgE⟩, h3⟩ := mem_iUnion₂.1 (hM n)
    obtain ⟨h4, h5, h6⟩ := (H.rd_iff T hs fun K => ¬ K ⊆ O n).1 h3
    refine ⟨_, (H.seen_iff hz).2 ⟨T, h4, rfl⟩, ?_, fun h7 => h6 (h7.trans hn)⟩
    refine (csInf_le (s := {c | ∃ g, plateau (fr U z γ T) U g 1 ∧ c = energy (points U) g}) ⟨0, ?_⟩ ⟨g, ⟨g1, g2, g3, V, g4, (h5.trans subset_closure).trans g5, g6⟩, rfl⟩).trans hgE
    rintro c ⟨g, -, rfl⟩
    exact Lib.N39_1.energy_nonneg _ _

/-- **A bounded mean does not matter.** -/
theorem meanStep : MeanStep := by
  intro θ U m hb hm ⟨C, hC⟩ z hz h0
  obtain ⟨O, o1, o2, o3, o4⟩ := exists_exh hm hz
  have hP0 := prob_mean (mean_zero hm)
  have hanti : ∀ M : ℕ, Antitone fun n => Al θ U z M (O n) := fun M a b hab h h1 => by
    obtain ⟨i, hi, Y, h2, h3⟩ := mem_iUnion₂.1 h1
    exact mem_iUnion₂.2 ⟨i, hi, Y, h2, fun h4 => h3 (h4.trans (o2 hab))⟩
  have h1 : ∀ M : ℕ, gffLaw U 0 (⋂ n, Al θ U z M (O n)) = 0 := fun M => by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h0, exists_tr θ (mean_zero hm) hz] with h h2 ⟨γ, H⟩ h3
    exact h2 ((H.low_iff hz o3 o4).2 ⟨M, fun n => mem_iInter.1 h3 n⟩)
  have h2 : ∀ M : ℕ, gffLaw U m (⋂ n, Al θ U z M (O n)) = 0 := fun M => by
    have h3 := tendsto_measure_iInter_atTop (μ := gffLaw U 0) (fun n => (meas_Al (θ := θ) (U := U) (z := z) (o1 n) (M : ℝ)).nullMeasurableSet)
      (hanti M) ⟨0, measure_ne_top _ _⟩
    rw [h1 M] at h3
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (C ^ 2 * M))) h3 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h4
    have h5 : gffLaw U m (⋂ n, Al θ U z M (O n)) ^ 2 ≤ 0 := ge_of_tendsto h4 (.of_forall fun n =>
      (pow_le_pow_left₀ zero_le (measure_mono (iInter_subset _ n)) 2).trans (cnt_two hb hm hz hC (Nat.cast_nonneg M) (o1 n)))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 zero_le)
  have h3 := ae_all_iff.2 fun M => measure_eq_zero_iff_ae_notMem.1 (h2 M)
  filter_upwards [h3, exists_tr θ hm hz] with h h4 ⟨γ, H⟩ h5
  obtain ⟨M, hM⟩ := (H.low_iff hz o3 o4).1 h5
  exact h4 M (mem_iInter.2 hM)

end IGBlueprint.Lib.N39_4Fin
