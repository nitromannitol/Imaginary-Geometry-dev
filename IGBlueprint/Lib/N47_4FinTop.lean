import IGBlueprint.Lib.N47_4FinExp

/-!
# Node 47.4: the assembly, second part

`statement_of`: the statement from the steps, 35.3, 42.2 and the corrected 47.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_3Fin (cut_common run_part_one run_part_zero trace_part trace_zero_part image_glue Continues)

local notation "𝕀" => unitInterval

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {B : Set Candidate} {g : HField}

theorem offered_of_pool {p : HitProgram} (hp : p ∈ pool D) : p.offered D := ⟨hp.1, hp.2.imp strict_of_rational id⟩

theorem ae_site (h35 : Open35_3) (h42 : Open42_2) (h47 : N47_3Fin.Statement) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : D.forProfile w u)
    {E : Set Candidate} (hE : E.Countable) (hEv : ∀ d ∈ E, d.valid K w) :
    comparisons K w u (radialComparisons K w u ∪ E) ∧ (∀ d ∈ radialComparisons K w u ∪ E, disintegrates d K w u) ∧
    ∀ᵐ g ∂w.field K, Site D K w u (radialComparisons K w u ∪ E) g := by
  have hK4 : 4 < K := by linarith
  obtain ⟨hB', -, h1⟩ := h47 D K w u E (pool D) hK hw hu hd hE hEv (countable_pool D) fun p hp => offered_of_pool hp
  have hB : comparisons K w u (radialComparisons K w u ∪ E) := ⟨hB'.1.union hE, fun d hd => hd.elim (hB'.2.1 d) (hEv d),
    hB'.2.2.mono fun g h s t hst hb => by obtain ⟨v, hv, d, hd, h1⟩ := h s t hst hb; exact ⟨v, hv, d, Or.inl hd, h1⟩⟩
  set B := radialComparisons K w u ∪ E
  obtain ⟨z, hz⟩ := N47_3Fin.exists_seeds
  obtain ⟨-, B', -, h2, h3⟩ := N47_2Fin.n47_2_of h35 h42 K w u z B hK4 hw hu hz hB.1 hB.2.1
  have h4 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → N47_2Fin.Slit (d.slit K w g) (d.walks K w g) :=
    (ae_ball_iff hB.1).2 fun d hd => N47_2Fin.slitStep K w d hK4 hw (hB.2.1 d hd)
  have h5 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → comparison d K w u g ∧ (cut d K w u g).start = pt (cis (2*u.arg)) :=
    (ae_ball_iff hB.1).2 fun d hd => N47_2Fin.word_facts h42 N47_2Fin.slitStep N47_2Fin.walkStep N47_2Fin.fillStep N47_2Fin.bandStep N47_2Fin.placeStep
      hK4 hw hu (hB.2.1 d hd)
  refine ⟨hB, fun d hd => h2 d (Or.inl hd), ?_⟩
  filter_upwards [h1, hB.2.2, h3, h4, h5, N47_2Fin.radial_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK4 hw hu] with g a1 a2 a3 a4 a5 a6
  have hlate := fun {V : Set Sph} (hV : V ∈ 𝓝 (pt 0)) t => exists_late a6.1 rfl (a6.2.1 hK) a2
    (fun d hd ha => N47_3Fin.cut_finish hu (hB.2.1 d hd) (a4 d hd ha) (a5 d hd ha).1) hV t
  refine ⟨a6.1, ?_, fun V hV t => hlate hV t, fun d hd ha => (a5 d hd ha).1, fun p hp => (a1 p hp).1, fun p hp d hd ha => (a1 p hp).2.2 d hd ha⟩
  obtain ⟨v, -, d, hd, hr, -, -⟩ := hlate univ_mem 0
  obtain ⟨τ, -, e⟩ := a6.1.arc_path v
  rw [← (a5 d hd hr.1).2, ← hr.2, e, run_part_zero]; rfl

theorem ae_dense (S : Steps4) (h42 : Open42_2) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : D.forProfile w u)
    (hB : B.Countable) (hBv : ∀ d ∈ B, d.valid K w) : ∀ᵐ g ∂w.field K, Dense D K w u B g := by
  have hdc : (HitProgram.dictionary D).Countable := (countable_pool D).mono fun p hp => pool_of_dictionary hp
  have hcase : ∀ p ∈ pool D, Case D K w u p := fun p hp => ⟨hK, hw, hu, hd, offered_of_pool hp⟩
  have hone : ∀ θ ∈ rationalAngles, ∀ i, pt 0 ∉ pt '' D.tests i → Case D K w u ⟨[(θ,i)], none⟩ := fun θ hθ i hi => by
    refine hcase _ ⟨fun j l h => ?_, Or.inl ⟨by simp [HitProgram.letters], fun x hx => ?_⟩⟩
    · simp only [List.cons.injEq] at h; rw [← h.1]; exact hi
    · simp only [HitProgram.letters, List.map_cons, List.map_nil, Option.toList_none, List.append_nil, List.mem_singleton] at hx; exact hx ▸ hθ
  have hrc : (rationalAngles).Countable := (countable_range _).mono inter_subset_right
  have h1 : ∀ᵐ g ∂w.field K, ∀ p ∈ HitProgram.dictionary D, ∀ d ∈ B, d.available K w g → (p.path D K w u g d).trace ⊆ (cut d K w u g).trace :=
    (ae_ball_iff hdc).2 fun p hp => (ae_ball_iff hB).2 fun d hd =>
      S.ins h42 D K w u p d (hcase p (pool_of_dictionary hp)) (strict_of_rational hp.1) hp.2.1 (hBv d hd)
  have h2 : ∀ᵐ g ∂w.field K, ∀ θ ∈ rationalAngles, ∀ i, pt 0 ∉ pt '' D.tests i → ∀ d ∈ B, d.available K w g →
      let b := (⟨[(θ,i)],none⟩ : HitProgram).outcome D K w u g d
      let F := d.chart K w u g
      b.insideTip → (∃ e, b.log.getLast? = some e ∧ e.used = true) → d.tip K w u g ∉ pt '' D.tests i →
        ((tipChord b K).map (F ∘ b.state.chart ∘ exchange)).trace ⊆
          closure (⋃ p ∈ {p ∈ HitProgram.dictionary D | p.tests.head? = some (θ,i)},
            ⋃ (_ : reached D (p.path D K w u g d) p.tests), (p.path D K w u g d).trace) :=
    (ae_ball_iff hrc).2 fun θ hθ => ae_all_iff.2 fun i => by
      by_cases hi : pt 0 ∈ pt '' D.tests i
      · exact ae_of_all _ fun g h => absurd hi h
      · exact ((ae_ball_iff hB).2 fun d hd => S.dense h42 D K w u θ i d (hone θ hθ i hi) hθ (hBv d hd)).mono fun g h _ => h
  have h3 : ∀ᵐ g ∂w.field K, ∀ p ∈ HitProgram.dictionary D, ∀ θ i, p.tests.head? = some (θ,i) → ∀ d ∈ B, d.available K w g →
      ((⟨[(θ,i)],none⟩ : HitProgram).path D K w u g d).Prefix (p.path D K w u g d) := (ae_ball_iff hdc).2 fun p hp => by
    rcases hh : p.tests.head? with _ | ⟨θ, i⟩
    · exact ae_of_all _ fun g θ i h => by simp at h
    · refine ((ae_ball_iff hB).2 fun d hd => S.head D K w u p θ i d (hcase p (pool_of_dictionary hp)) hh (hBv d hd)).mono fun g h θ' i' e => ?_
      rw [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h
  have h4 : ∀ᵐ g ∂w.field K, ∀ θ ∈ rationalAngles, ∀ q, pt 0 ∉ pt '' D.tests (.inl q) → ∀ d ∈ B, d.available K w g →
      d.tip K w u g ∉ pt '' D.tests (.inl q) → (((⟨[],some θ⟩ : HitProgram).path D K w u g d).trace ∩ pt '' D.tests (.inl q)).Nonempty →
        let b := (⟨[(θ,.inl q)],none⟩ : HitProgram).outcome D K w u g d
        b.insideTip ∧ (∃ e, b.log.getLast? = some e ∧ e.used = true) ∧ d.chart K w u g b.state.past.finish ∈ pt '' D.tests (.inl q) :=
    (ae_ball_iff hrc).2 fun θ hθ => ae_all_iff.2 fun q => by
      by_cases hi : pt 0 ∈ pt '' D.tests (.inl q)
      · exact ae_of_all _ fun g h => absurd hi h
      · exact ((ae_ball_iff hB).2 fun d hd => S.stop D K w u θ q d (hone θ hθ _ hi) hθ.1 (hBv d hd)).mono fun g h _ => h
  have h5 : ∀ᵐ g ∂w.field K, ∀ p ∈ HitProgram.dictionary D, ∀ d ∈ B, ∀ d' ∈ B, d.available K w g → d'.available K w g →
      Continues (p.aim D 0) disc (p.path D K w u g d) (p.path D K w u g d') :=
    (ae_ball_iff hdc).2 fun p hp => (ae_ball_iff hB).2 fun d hd => (ae_ball_iff hB).2 fun d' hd' =>
      S.cont D K w u p d d' (hcase p (pool_of_dictionary hp)) (hBv d hd) (hBv d' hd')
  filter_upwards [h1, h2, h3, h4, h5] with g a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩

theorem extreme_pool (D : HitBook) (s : Side) : HitProgram.extreme s ∈ pool D := ⟨fun i l h => by simp [HitProgram.extreme] at h, Or.inr ⟨s, rfl⟩⟩

/-- The two walks agree with those of the late candidates. -/
theorem Site.banks (S : Site D K w u B g) {V : Set Sph} (hV : V ∈ 𝓝 (pt 0)) : ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
    ∀ s, Joined V (highBanks D K w u g s) (d.banks K w u g s) := by
  have h1 : ∀ s : Side, ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N → Joined V (highBanks D K w u g s) (d.banks K w u g s) := fun s => by
    obtain ⟨N, hN, h⟩ := S.joined (extreme_pool D s) hV
    refine ⟨N, hN, fun d hd ha ht => ?_⟩
    obtain ⟨a, ha', b, hb, h2, h3⟩ := h d hd ha ht
    rw [(S.ret _ (extreme_pool D s) d hd ha).1.2.2.2.2.1 s rfl] at h2 h3
    exact ⟨a, ha', b, hb, h2.trans sdiff_subset, h3⟩
  choose N hN h using h1
  refine ⟨N .left ∩ N .right, inter_mem (hN _) (hN _), fun d hd ha ht s => ?_⟩
  cases s
  exacts [h .left d hd ha ht.1, h .right d hd ha ht.2]

/-- **The band of the radial path.** -/
theorem Site.band (S : Site D K w u B g) (hL : LimitStep) (hK : 8 ≤ K)
    (hm : ∀ d ∈ B, d.available K w g → (d.banks K w u g).contacts ∩ disc = {d.tip K w u g}) :
    (highBanks D K w u g).bandLaw K (radialPath K w u g) ∧ (highBanks D K w u g).contacts ∩ disc = {pt 0} := by
  refine hL K (radialTarget K w u g) (highBanks D K w u g) hK S.whole ?_ (fun s => ?_) fun V hV t => ?_
  · rw [show (radialTarget K w u g).path.start = _ from S.start]
    exact ⟨_, by simp [IGBlueprint.circle, norm_cis], rfl⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := S.lim _ (extreme_pool D s)
    exact ⟨h2, h1, (h4 rfl).trans S.start.symm, h3⟩
  · obtain ⟨N, hN, h1⟩ := S.banks hV
    obtain ⟨v, hv, d, hd, hr, ht, e⟩ := S.late N hN t
    have h2 := (S.comp d hd hr.1).2.2.1
    refine ⟨v, hv, d.banks K w u g, ?_, ?_, ?_, h1 d hd hr.1 ht⟩
    · rw [hr.2]; exact h2
    · rw [← h2.2.2.2 hK, ← hr.2, S.whole.arc_trace]
      rintro ⟨z, hz, h3⟩
      rw [OnePoint.coe_injective h3] at hz
      exact (S.whole.zero_mem v).2 hz
    · rw [e]; exact hm d hd hr.1

/-- **The statement of 47.4 from the steps.** -/
theorem statement_of (S : Steps4) (h35 : Open35_3) (h42 : Open42_2) (h47 : N47_3Fin.Statement) : Statement := by
  intro D K w u hK hw hu hd
  obtain ⟨E, hE, hEv, hEa⟩ := exists_exposed h35 h42 hK hw hu
  obtain ⟨hB, hdis, hsite⟩ := ae_site h35 h42 h47 hK hw hu hd hE hEv
  have hPA : HitProgram.dictionary D ∪ range HitProgram.extreme ⊆ pool D :=
    union_subset (fun p hp => pool_of_dictionary hp) (by rintro _ ⟨s, rfl⟩; exact extreme_pool D s)
  have hAc := (countable_pool D).mono hPA
  obtain ⟨hB0, hmeas, htip⟩ := h47 D K w u ∅ (HitProgram.dictionary D ∪ range HitProgram.extreme) hK hw hu hd countable_empty (fun d h => h.elim)
    hAc fun p hp => offered_of_pool (hPA hp)
  have hB' : (radialComparisons K w u ∪ ∅).Countable := by rw [union_empty]; exact hB0.1
  have hB'v : ∀ d ∈ radialComparisons K w u ∪ ∅, d.valid K w := by rw [union_empty]; exact hB0.2.1
  have hstart : ∀ᵐ g ∂w.field K, ∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme, ∀ d ∈ radialComparisons K w u ∪ ∅, d.available K w g →
      (p.path D K w u g d).start = d.tip K w u g ∧ d.tip K w u g ∈ disc := (ae_ball_iff hAc).2 fun p hp => (ae_ball_iff hB').2 fun d hd' =>
    path_start ⟨hK, hw, hu, hd, offered_of_pool (hPA hp)⟩ (hB'v d hd')
  have hmeet : ∀ᵐ g ∂w.field K, ∀ d ∈ radialComparisons K w u ∪ E, d.available K w g → (d.banks K w u g).contacts ∩ disc = {d.tip K w u g} :=
    (ae_ball_iff hB.1).2 fun d hd' => S.meet K w u d hK hw hu (hB.2.1 d hd')
  have hZm : AEMeasurable (highBanks D K w u) (w.field K) := aemeasurable_pi_iff.2 fun s => hmeas _ (Or.inr ⟨s, rfl⟩)
  refine ⟨hAc, ⟨hmeas, ?_⟩, ?_, ?_⟩
  · filter_upwards [htip, hstart] with g a1 a2 p hp
    obtain ⟨b1, b2, b3⟩ := a1 p hp
    refine ⟨b1, b2, fun d hd' ha => ⟨retains_typed ?_ (cpt_not_disc _) (b3 d hd' ha).1 ?_, (b3 d hd' ha).2⟩⟩
    · rcases hp with hp | ⟨s, rfl⟩
      exacts [hp.2.1, rfl]
    · rw [(a2 p hp d hd' ha).1]; exact (a2 p hp d hd' ha).2
  · refine S.law h35 h42 K w u _ (radialComparisons K w u ∪ E) hK hw hu hB hdis hZm ?_ (hEa.mono fun g h V hV => ?_)
    filter_upwards [hsite, hmeet] with g a1 a2
    exact ⟨(a1.band S.limit hK a2).1, (a1.band S.limit hK a2).2, fun V hV => a1.banks hV⟩
    obtain ⟨d, h1, h2⟩ := h V hV
    exact ⟨d, Or.inr h1, h2⟩
  · filter_upwards [hsite, hmeet, ae_dense S h42 hK hw hu hd hB.1 hB.2.1] with g a1 a2 a3
    obtain ⟨c1, c2⟩ := a1.band S.limit hK a2
    have hfin : (radialPath K w u g).finish = pt 0 := path_finish a1.whole
    have htr := a1.trace_eq a3
    have hsub : (radialPath K w u g).trace ⊆ closure disc := by rw [c1.2.2.2 hK]; exact c1.2.2.1
    refine ⟨c1, S.lift K _ _ u hK hu c1 a1.start hfin, c2, htr, fun U a b f hf => ?_⟩
    obtain ⟨e1, e2, e3⟩ := S.chart K _ _ u U a b f hK hu c1 hf
    have hdc : ContinuousOn (diskToHalf u) (closure disc) := N59_2Fin.continuous_diskToHalf u hu |>.continuousOn
    have hdm : MapsTo (diskToHalf u) (closure disc) (closure half) := fun x hx => by
      rw [← N47_2Fin.image_dth hu]; exact mem_image_of_mem _ hx
    have hFc : ContinuousOn (f ∘ diskToHalf u) (closure disc) := hf.1.1.2.comp hdc hdm
    obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' N47_2Fin.compact_cdisc hsub hFc
    have hU : MapsTo f (closure half) (closure U) := fun x hx =>
      closure_mono hf.1.1.1.2.2.1.mapsTo.image_subset (hf.1.1.2.image_closure (mem_image_of_mem f hx))
    refine ⟨⟨?_, ?_, ?_⟩, e1, e2, e3, ?_⟩
    · rw [m1, a1.start]
      show f (diskToHalf u _) = a
      rw [← N47_2Fin.roundIn_zero hu, (N47_2Fin.dth_roundIn hu (N47_2Fin.mem_chalf.2 (by simp))).2, hf.1.2.1]
    · rw [m2, hfin]
      show f (diskToHalf u _) = _
      rw [← N47_2Fin.roundIn_self hu, (N47_2Fin.dth_roundIn hu (subset_closure ⟨u, hu, rfl⟩)).2]
    · rw [m3]
      rintro _ ⟨x, hx, rfl⟩
      exact hU (hdm (hsub hx))
    · rw [m3, htr]
      set T := ⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D (fromCenter D K w u p g) p.tests), (fromCenter D K w u p g).trace with eT
      have hT : closure T ⊆ closure disc := by rw [← show ranges D (fun p => fromCenter D K w u p g) = closure T from rfl, ← htr]; exact hsub
      have hFT : ContinuousOn (f ∘ diskToHalf u) (closure T) := hFc.mono hT
      have h1 : (f ∘ diskToHalf u) '' closure T = closure ((f ∘ diskToHalf u) '' T) :=
        Subset.antisymm hFT.image_closure (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hFT).isClosed)
      show (f ∘ diskToHalf u) '' closure T = _
      rw [h1, eT]
      congr 1
      simp only [image_iUnion]
      refine iUnion₂_congr fun p hp => iUnion_congr fun _ => ?_
      exact (N59_2Fin.map_facts' N47_2Fin.compact_cdisc (a1.lim p (pool_of_dictionary hp)).2.2.1 hFc).2.2.symm

end IGBlueprint.Lib.N47_4Fin
