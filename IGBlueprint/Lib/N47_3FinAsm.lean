import IGBlueprint.Lib.N47_3FinMrg
import IGBlueprint.Lib.N47_3FinLat

/-!
# Node 47.3: the assembly

`statement_of`: the corrected 47.3 from the steps, 35.3, 42.2 and 47.2. For almost every field the paths of the available candidates are a
`Family`; its limit is the only curve which agrees with them (`exists_limitAlong`), so it does not depend on the family of candidates, and it is a
limit of measurable selections (`measurable_fromCenter`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {p : HitProgram}

/-- The steps. -/
structure Steps3 : Prop where
  meas : MeasStep
  retain : RetainStep
  early : EarlyStep
  join : JoinStep
  cont : ContStep

theorem isClosed_aim (p : HitProgram) (D : HitBook) (i : ℕ) : IsClosed (p.aim D i) := by
  unfold HitProgram.aim
  split
  · exact isClosed_empty
  · rename_i x _
    have h1 : IsCompact (D.tests x.2) := by
      unfold HitBook.tests
      split
      · dsimp only; split_ifs
        · exact isCompact_closedBall _ _
        · exact isCompact_empty
      · exact isCompact_singleton
    exact (h1.image OnePoint.continuous_coe).isClosed

theorem zero_aim (hp : p.offered D) : pt 0 ∉ p.aim D 0 := by
  have h1 := hp.1
  unfold HitProgram.aim
  rcases hl : p.tests with _ | ⟨i, l⟩
  · simp
  · simpa using h1 i l hl

theorem disc_nhds : disc ∈ 𝓝 (pt 0) := N47_2Fin.isRegion_disc.1.mem_nhds ⟨0, by simp [D], rfl⟩

/-- What holds for almost every field and one program. -/
structure GoodLot (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (B B₀ : Set Candidate) (g : HField) : Prop where
  retain : ∀ d ∈ B, d.available K w g → retains p D K w u g d ∧ (p.path D K w u g d).trace ⊆ closure disc
  early : ∀ d ∈ B, d.available K w g → p.strict → earlierTips p D K w u g d
  late : ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ B₀, d.available K w g ∧ d.tip K w u g ∈ N
  join : ∃ a ∈ Ioo (0 : ℝ) 1, ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo s 1, ∃ t ∈ Ioo 0 a,
      ((p.path D K w u g d).part 0 s).trace ∪ ((origin p K w u g).part 0 t).trace ⊆ V ∧
        (p.path D K w u g d).part s s' = (origin p K w u g).part t a
  cont : ∀ d ∈ B, ∀ d' ∈ B, d.available K w g → d'.available K w g →
    Continues (p.aim D 0) disc (p.path D K w u g d) (p.path D K w u g d')

theorem ae_good (S : Steps3) (h35 : Open35_3) (h42 : Open42_2) (h47 : N47_2Fin.Statement) (hc : Case D K w u p) {B B₀ : Set Candidate}
    (hB : B.Countable) (hv : ∀ d ∈ B, d.valid K w) (hB₀ : comparisons K w u B₀) : ∀ᵐ g ∂w.field K, GoodLot D K w u p B B₀ g := by
  have h1 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → retains p D K w u g d ∧ (p.path D K w u g d).trace ⊆ closure disc :=
    (ae_ball_iff hB).2 fun d hd => S.retain D K w u p d hc (hv d hd)
  have h2 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → p.strict → earlierTips p D K w u g d := (ae_ball_iff hB).2 fun d hd => by
    by_cases hp : p.strict
    · exact (S.early h42 D K w u p d hc hp (hv d hd)).mono fun g h a _ => h a
    · exact ae_of_all _ fun g _ h => absurd h hp
  have h3 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, ∀ d' ∈ B, d.available K w g → d'.available K w g →
      Continues (p.aim D 0) disc (p.path D K w u g d) (p.path D K w u g d') :=
    (ae_ball_iff hB).2 fun d hd => (ae_ball_iff hB).2 fun d' hd' => S.cont D K w u p d d' hc (hv d hd) (hv d' hd')
  filter_upwards [h1, h2, h3, lateStep h35 h47 K w u B₀ hc.hK hc.hw hc.hu hB₀, S.join D K w u p B hc hB hv] with g a1 a2 a3 a4 a5
  exact ⟨a1, a2, a4, a5, a3⟩

/-- **The limit of the continued paths.** -/
theorem exists_limitAlong {B B₀ : Set Candidate} (hsub : B₀ ⊆ B) (hp : p.offered D) {g : HField} (h : GoodLot D K w u p B B₀ g) :
    ∃ X, limitAlong p D K w u g B X ∧ ∀ Y, limitAlong p D K w u g B₀ Y → X = Y := by
  set C := {d ∈ B | d.available K w g} with hC
  set C₀ := {d ∈ B₀ | d.available K w g} with hC₀
  have hs : C₀ ⊆ C := fun d hd => ⟨hsub hd.1, hd.2⟩
  have hA := isClosed_aim p D 0
  have h0 := zero_aim hp
  have hlate : ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ C₀, d.tip K w u g ∈ N := fun N hN => by
    obtain ⟨d, hd, h1, h2⟩ := h.late N hN
    exact ⟨d, ⟨hd, h1⟩, h2⟩
  have hO : Follows C (fun d => d.tip K w u g) (p.path D K w u g) (origin p K w u g) := by
    obtain ⟨a, ha, h1⟩ := h.join
    refine ⟨a, ha, fun V hV => ?_⟩
    obtain ⟨N, hN, h2⟩ := h1 V hV
    exact ⟨N, hN, fun d hd hdN => h2 d hd.1 hd.2 hdN⟩
  have F : Family (p.aim D 0) C C₀ (fun d => d.tip K w u g) (p.path D K w u g) :=
    { sub := hs, closed := hA, off := h0, late := hlate
      simple := fun d hd => (h.retain d hd.1 hd.2).1.2.1
      miss := fun d hd => (h.retain d hd.1 hd.2).1.2.2.1
      agree := agree_of_follows hs hA h0 disc_nhds (fun d hd => (h.retain d hd.1 hd.2).1.2.2.1) hlate hO
        fun d hd d' hd' => h.cont d hd.1 d' hd'.1 hd.2 hd'.2 }
  obtain ⟨X, x0, x1, hX⟩ := F.exists_raw
  refine ⟨X, ⟨x0, F.simple_limit x0 x1 hX, F.trace_limit x0 x1 hX (subset_closure (mem_of_mem_nhds disc_nhds))
    fun d hd => (h.retain d hd.1 hd.2).2, fun hl => ?_, F.start_limit x0 x1 hX hO, fun V hV => ?_⟩, fun Y hY => ?_⟩
  · obtain ⟨N, hN, h1⟩ := hX univ univ_mem
    obtain ⟨d, hd, hdN⟩ := F.late N hN
    exact (h1 d (hs hd) hdN).finish.trans ((h.retain d (hsub hd.1) hd.2).1.2.2.2.2.2.1 hl)
  · obtain ⟨N, hN, h1⟩ := hX V hV
    exact ⟨N, hN, fun d hd ha hdN => h1 d ⟨hd, ha⟩ hdN⟩
  · refine limit_unique (A := p.aim D 0) (Z := p.path D K w u g) hlate (fun V hV => ?_) fun V hV => ?_
    · obtain ⟨N, hN, h1⟩ := hX V hV
      exact ⟨N, hN, fun d hd => h1 d (hs hd)⟩
    · obtain ⟨N, hN, h1⟩ := hY.2.2.2.2.2 V hV
      exact ⟨N, hN, fun d hd hdN => h1 d hd.1 hd.2 hdN⟩

theorem limitAlong.anti {B B₀ : Set Candidate} (hsub : B₀ ⊆ B) {g : HField} {X : Curve} (h : limitAlong p D K w u g B X) :
    limitAlong p D K w u g B₀ X := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun V hV => ?_⟩
  obtain ⟨N, hN, h1⟩ := h.2.2.2.2.2 V hV
  exact ⟨N, hN, fun d hd => h1 d (hsub hd)⟩

/-- **The limit is a measurable function of the field.** -/
theorem measurable_of_limit (S : Steps3) (hc : Case D K w u p) {B₀ : Set Candidate} (hB : B₀.Countable) (hv : ∀ d ∈ B₀, d.valid K w)
    {X : HField → Curve} (hX : ∀ᵐ g ∂w.field K, limitAlong p D K w u g B₀ (X g) ∧
      ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ B₀, d.available K w g ∧ d.tip K w u g ∈ N) : AEMeasurable X (w.field K) := by
  rcases B₀.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ᵐ g ∂w.field K, False := hX.mono fun g h => by obtain ⟨d, hd, -⟩ := h.2 univ univ_mem; exact hd
    have h1 : w.field K = 0 := by
      rw [← ae_eq_bot]; exact Filter.empty_mem_iff_bot.1 (h0.mono fun _ h => h)
    rw [h1]; exact aemeasurable_zero_measure
  obtain ⟨e, he⟩ := hB.exists_eq_range hne
  have hed : ∀ i, e i ∈ B₀ := fun i => he ▸ mem_range_self i
  let T : ℕ → ℕ → Set HField := fun n i => {g | (e i).available K w g ∧ (e i).tip K w u g ∈ Metric.ball (pt 0) (1 / ((n : ℝ) + 1))}
  have mT : ∀ n i, NullMeasurableSet (T n i) (w.field K) := fun n i =>
    (S.meas D K w u p (e i) hc (hv _ (hed i))).1 _ Metric.isOpen_ball
  let sel : ℕ → HField → ℕ := fun n g => sInf {i | g ∈ T n i}
  let G : ℕ → HField → Curve := fun n g => p.path D K w u g (e (sel n g))
  have hsel : ∀ᵐ g ∂w.field K, ∀ n, g ∈ T n (sel n g) := hX.mono fun g h n => by
    obtain ⟨d, hd, h1, h2⟩ := h.2 _ (Metric.ball_mem_nhds (pt 0) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    obtain ⟨i, rfl⟩ : d ∈ range e := he ▸ hd
    exact Nat.sInf_mem (s := {i | g ∈ T n i}) ⟨i, h1, h2⟩
  have mG : ∀ n, AEMeasurable (G n) (w.field K) := fun n => by
    have h1 : AEMeasurable (G n) ((w.field K).restrict (⋃ i, T n i ∩ {g | sel n g = i})) := by
      refine aemeasurable_iUnion_iff.2 fun i => ?_
      have m1 : NullMeasurableSet (T n i ∩ {g | sel n g = i}) (w.field K) := by
        have h2 : T n i ∩ {g | sel n g = i} = T n i ∩ ⋂ j ∈ Finset.range i, (T n j)ᶜ := by
          ext g
          simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_compl_iff]
          refine and_congr_right fun h3 => ⟨fun h4 j hj h5 => ?_, fun h4 => ?_⟩
          · exact absurd (Nat.sInf_le (s := {i | g ∈ T n i}) h5) (not_le.2 (show j < sel n g by rw [h4]; exact hj))
          · refine le_antisymm (Nat.sInf_le (s := {i | g ∈ T n i}) h3) (not_lt.1 fun h5 => ?_)
            exact h4 _ h5 (Nat.sInf_mem (s := {i | g ∈ T n i}) ⟨i, h3⟩)
        rw [h2]
        exact (mT n i).inter (Finset.nullMeasurableSet_biInter _ fun j _ => (mT n j).compl)
      have h2 : AEMeasurable (fun g => p.path D K w u g (e i)) ((w.field K).restrict (T n i ∩ {g | sel n g = i})) :=
        (S.meas D K w u p (e i) hc (hv _ (hed i))).2.mono_measure (Measure.restrict_mono_set _ fun g hg => hg.1.1)
      refine h2.congr ((ae_restrict_iff'₀ m1).2 (ae_of_all _ fun g hg => ?_))
      show _ = p.path D K w u g (e (sel n g))
      rw [show sel n g = i from hg.2]
    have h2 : ∀ᵐ g ∂w.field K, g ∈ ⋃ i, T n i ∩ {g | sel n g = i} := hsel.mono fun g h => mem_iUnion.2 ⟨sel n g, h n, rfl⟩
    rwa [Measure.restrict_eq_self_of_ae_mem h2] at h1
  refine aemeasurable_of_tendsto_metrizable_ae atTop mG ?_
  filter_upwards [hX, hsel] with g h1 h2
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨V, hV, hVε⟩ := small_nhd (pt 0) (half_pos hε)
  obtain ⟨N, hN, h3⟩ := h1.1.2.2.2.2.2 V hV
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨n₀, fun n hn => ?_⟩
  have h4 : (e (sel n g)).tip K w u g ∈ N := hδN (Metric.ball_subset_ball
    ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hn₀.le) (h2 n).2)
  have h5 := dist_le_of_joined hVε (h3 _ (hed _) (h2 n).1 h4)
  rw [dist_comm]
  exact h5.trans_lt (half_lt_self hε)

/-- **The corrected 47.3 from the steps.** -/
theorem statement_of (S : Steps3) (h35 : Open35_3) (h42 : Open42_2) (h47 : N47_2Fin.Statement) : Statement := by
  intro D K w u E A hK hw hu hd hE hEv hA hAo
  obtain ⟨z, hz⟩ := exists_seeds
  have hB₀ : comparisons K w u (radialComparisons K w u) := by
    obtain ⟨-, B, hB, -⟩ := h47 K w u z E (by linarith) hw hu hz hE hEv
    exact Classical.epsilon_spec (p := comparisons K w u) ⟨B, hB⟩
  refine ⟨hB₀, ?_⟩
  set B₀ := radialComparisons K w u with eB₀
  have hBc : (B₀ ∪ E).Countable := hB₀.1.union hE
  have hBv : ∀ d ∈ B₀ ∪ E, d.valid K w := fun d hd => hd.elim (hB₀.2.1 d) (hEv d)
  have hg : ∀ p ∈ A, ∀ᵐ g ∂w.field K, GoodLot D K w u p (B₀ ∪ E) B₀ g := fun p hp =>
    ae_good S h35 h42 h47 ⟨hK, hw, hu, hd, hAo p hp⟩ hBc hBv hB₀
  have key : ∀ p ∈ A, ∀ {g}, GoodLot D K w u p (B₀ ∪ E) B₀ g → limitAlong p D K w u g (B₀ ∪ E) (fromCenter D K w u p g) ∧
      ∀ Y, limitAlong p D K w u g (B₀ ∪ E) Y → fromCenter D K w u p g = Y := fun p hp g h => by
    obtain ⟨X, h1, h2⟩ := exists_limitAlong subset_union_left (hAo p hp) h
    have h3 : limitAlong p D K w u g B₀ (fromCenter D K w u p g) :=
      Classical.epsilon_spec (p := limitAlong p D K w u g (radialComparisons K w u)) ⟨X, limitAlong.anti subset_union_left h1⟩
    have h4 := h2 _ h3
    exact ⟨h4 ▸ h1, fun Y hY => h4 ▸ h2 Y (limitAlong.anti subset_union_left hY)⟩
  refine ⟨fun p hp => ?_, ?_⟩
  · refine measurable_of_limit S ⟨hK, hw, hu, hd, hAo p hp⟩ hB₀.1 hB₀.2.1 ((hg p hp).mono fun g h => ⟨?_, h.late⟩)
    exact limitAlong.anti subset_union_left (key p hp h).1
  · have h1 : ∀ᵐ g ∂w.field K, ∀ p ∈ A, GoodLot D K w u p (B₀ ∪ E) B₀ g := (ae_ball_iff hA).2 hg
    filter_upwards [h1] with g h p hp
    have h2 := key p hp (h p hp)
    exact ⟨h2.1, h2.2, fun d hd ha => ⟨((h p hp).retain d hd ha).1, fun hs => (h p hp).early d hd ha hs⟩⟩

end IGBlueprint.Lib.N47_3Fin
