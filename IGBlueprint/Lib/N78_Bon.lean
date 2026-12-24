import IGBlueprint.Lib.N78_BonTal
import IGBlueprint.Lib.N78_BonCrv
import IGBlueprint.Lib.N78_BonLen
import IGBlueprint.Lib.N78_BdsPts
import IGBlueprint.Lib.N78_TrlFinChe
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N17_2Step

/-!
# 78.1, `boundary_steps`: `TimesOnce`

In each interval of time a line has a point which it visits once and which is not on the other line. On the tail of a path this holds for each pair with
ordered lifts (`tail`), on an auxiliary almost surely (`flow_fine`, `aux_once`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Bon
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.E3.RayW IGBlueprint.Lib.N78_Bds

local notation "I" => unitInterval

/-! ### Curves -/

theorem DnF.mono {N N' : Set Sph} {F : ℝ → Sph} (h : DnF N F) (hN : ∀ t ∈ Ioo (0 : ℝ) 1, F t ∉ N → F t ∉ N') : DnF N' F :=
  fun a b ha hab hb => by
    obtain ⟨t, ht, h1, h2⟩ := h a b ha hab hb
    exact ⟨t, ht, h1, hN t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩ h2⟩

/-- The property passes from a path to its curve. -/
theorem DnF.curve {N : Set Sph} {F : ℝ → Sph} (hF : ContinuousOn F I) (h : DnF N F) : DnF N (Curve.ofFun F).run := by
  obtain ⟨φ, p1, p2, p3, p4, p5, p6, p7⟩ := N11_1FinFin.clock_exists hF
  intro a b ha hab hb
  obtain ⟨c, h1, h2⟩ := exists_between hab
  obtain ⟨d, h3, h4⟩ := exists_between h2
  obtain ⟨s1, i1, e1⟩ := p6 c ⟨ha.trans h1.le, by linarith⟩
  obtain ⟨s2, i2, e2⟩ := p6 d ⟨by linarith, h4.le.trans hb⟩
  have h12 : s1 < s2 := by
    by_contra! hn
    have := p1 i2 i1 hn
    rw [e1, e2] at this; linarith
  obtain ⟨t, ht, o1, o2⟩ := h s1 s2 i1.1 h12 i2.2
  have htI : t ∈ I := ⟨i1.1.trans ht.1.le, ht.2.le.trans i2.2⟩
  refine ⟨φ t, ⟨h1.trans_le ?_, lt_of_le_of_lt ?_ h4⟩, fun r hr he => ?_, by rwa [p7 t htI]⟩
  · rw [← e1]; exact p1 i1 htI ht.1.le
  · rw [← e2]; exact p1 htI i2 ht.2.le
  · obtain ⟨s, hs, rfl⟩ := p6 r hr
    rw [p7 s hs, p7 t htI] at he
    rw [o1 s hs he]

/-- The property passes to the part after a time. -/
theorem DnF.after {N : Set Sph} {c : Curve} (h : DnF N c.run) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) :
    DnF (N ∪ {c.run σ}) (c.part σ 1).run := by
  have hσ : 0 < 1 - σ := sub_pos.2 h1
  refine DnF.curve (F := fun s => c.run (σ + (1 - σ) * s)) ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn ?_
  intro a b ha hab hb
  obtain ⟨t, ht, o1, o2⟩ := h (σ + (1 - σ) * a) (σ + (1 - σ) * b) (by positivity) (by nlinarith) (by nlinarith)
  have e : σ + (1 - σ) * ((t - σ) / (1 - σ)) = t := by field_simp; ring
  refine ⟨(t - σ) / (1 - σ), ⟨?_, ?_⟩, fun s hs he => ?_, ?_⟩
  · rw [lt_div_iff₀ hσ]; linarith [ht.1]
  · rw [div_lt_iff₀ hσ]; linarith [ht.2]
  · simp only [e] at he
    rw [eq_div_iff hσ.ne', ← o1 _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ he]; ring
  · simp only [e]
    rintro (h2 | h2)
    · exact o2 h2
    · have h3 := o1 σ ⟨h0, h1.le⟩ (Eq.symm h2)
      have : 0 ≤ (1 - σ) * a := mul_nonneg hσ.le ha
      linarith [ht.1]

/-- **Two curves which meet at the common end only.** -/
theorem DnF.join {N : Set Sph} {A B : Curve} (he : A.finish = B.start) (hA : DnF (N ∪ {A.finish}) A.run) (hB : DnF (N ∪ {B.start}) B.run)
    (hAB : A.trace ∩ B.trace ⊆ {A.finish}) : DnF N (A.join B).run := by
  rw [N1_1J.join_eq]
  refine DnF.curve (N1_1J.continuous_joinF he).continuousOn ?_
  have fA : ∀ s : ℝ, s ≤ 1 / 2 → N1_1J.joinF A B s = A.run (2 * s) := fun s hs => ite_eq_left hs
  have fB : ∀ s : ℝ, 1 / 2 < s → N1_1J.joinF A B s = B.run (2 * s - 1) := fun s hs => ite_eq_right (not_le.2 hs)
  intro a b ha hab hb
  rcases lt_or_ge a (1 / 2) with h | h
  · obtain ⟨t, ht, o1, o2⟩ := hA (2 * a) (2 * min b (1 / 2)) (by linarith) (by linarith [lt_min hab h]) (by linarith [min_le_right b (1 / 2)])
    have t1 : t / 2 ≤ 1 / 2 := by linarith [ht.2, min_le_right b (1 / 2 : ℝ)]
    have e : N1_1J.joinF A B (t / 2) = A.run t := by rw [fA _ t1]; congr 1; ring
    have htI : t ∈ I := ⟨by linarith [ht.1], by linarith⟩
    refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2, min_le_left b (1 / 2 : ℝ)]⟩, fun s hs hse => ?_, by rw [e]; exact fun h => o2 (Or.inl h)⟩
    rw [e] at hse
    rcases le_or_gt s (1 / 2) with h1 | h1
    · rw [fA s h1] at hse
      linarith [o1 (2 * s) ⟨by linarith [hs.1], by linarith⟩ hse]
    · rw [fB s h1] at hse
      exact absurd (hAB ⟨⟨t, htI, rfl⟩, 2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, hse⟩) fun h => o2 (Or.inr h)
  · obtain ⟨t, ht, o1, o2⟩ := hB (2 * a - 1) (2 * b - 1) (by linarith) (by linarith) (by linarith)
    have t1 : 1 / 2 < (t + 1) / 2 := by linarith [ht.1]
    have e : N1_1J.joinF A B ((t + 1) / 2) = B.run t := by rw [fB _ t1]; congr 1; ring
    have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs hse => ?_, by rw [e]; exact fun h => o2 (Or.inl h)⟩
    rw [e] at hse
    rcases le_or_gt s (1 / 2) with h1 | h1
    · rw [fA s h1] at hse
      have h2 : B.run t ∈ ({A.finish} : Set Sph) := hAB ⟨⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, hse⟩, t, htI, rfl⟩
      rw [he] at h2
      exact absurd h2 fun h => o2 (Or.inr h)
    · rw [fB s h1] at hse
      linarith [o1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ hse]

/-! ### The lines -/

theorem part_trace {c : Curve} {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : (c.part σ 1).trace ⊆ c.trace := by
  have hc : ContinuousOn (fun s => c.run (σ + (1 - σ) * s)) I := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  unfold Curve.part
  rw [N5_2.trace_ofFun hc]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨σ + (1 - σ) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩

/-- **From the auxiliaries to the lines**, for each sample on `Base`. -/
theorem once_of {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hA : ∀ j, DnF {(aux e x γ j).finish} (aux e x γ j).run) : Once (two e x γ) := by
  have hl : ∀ j, Datum.lineOf (two e x γ) j = line e x γ j := by rintro (_ | _) <;> rfl
  obtain ⟨hp1, hp2, ho, -, hd, -, hj, -⟩ := hB
  have hdj : ∀ j, Disjoint (aux e x γ j).trace (aux e x γ (!j)).trace := by
    rintro (_ | _)
    · exact hd
    · exact hd.symm
  have ht : ∀ j, DnF (pr x (!j)).trace (pr x j).run := by
    rintro (_ | _) a b ha hab hb
    · obtain ⟨t, ht, h1, h2⟩ := (tail ho ha hab hb).1
      exact ⟨t, ht, fun s hs he => (h1.subset ⟨hs, he⟩ : s ∈ ({t} : Set ℝ)), h2⟩
    · obtain ⟨t, ht, h1, h2⟩ := (tail ho ha hab hb).2
      exact ⟨t, ht, fun s hs he => (h1.subset ⟨hs, he⟩ : s ∈ ({t} : Set ℝ)), h2⟩
  have hsub : ∀ j, (pr x j).trace ⊆ x.1.trace ∪ x.2.trace := by
    rintro (_ | _)
    · exact subset_union_left
    · exact subset_union_right
  have hfin : ∀ j, (aux e x γ j).finish ∈ (pr x j).trace := fun j => (hj j).2.2.2.2.2.2.2.1
  have hoff : ∀ j, Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace) := fun j => (hj j).2.2.2.2.2.2.2.2.1
  have hσ : ∀ j, arrive e x γ j ∈ I ∧ (pr x j).run (arrive e x γ j) = (aux e x γ j).finish := fun j => N17_2Step.firstTime_spec (hfin j)
  have hstart : ∀ j, (aux e x γ j).finish = ((pr x j).part (arrive e x γ j) 1).start := fun j => by
    rw [N1_1J.part_start]; exact (hσ j).2.symm
  have htr : ∀ j, (line e x γ j).trace ⊆ (aux e x γ j).trace ∪ (pr x j).trace := fun j => by
    show ((aux e x γ j).join ((pr x j).part (arrive e x γ j) 1)).trace ⊆ _
    rw [N42_1JoinGeometry.trace_join (hstart j)]
    exact union_subset_union_right _ (part_trace (hσ j).1.1 (hσ j).1.2)
  have hlt : ∀ j, arrive e x γ j < 1 := fun j => by
    refine lt_of_le_of_ne (hσ j).1.2 fun h1 => ?_
    have h2 := (hσ j).2
    obtain ⟨y, -, h3⟩ := (hj j).2.2.1
    have h4 : (pr x j).run 1 = pole := by
      cases j
      · exact hp1.2.1
      · exact hp2.2.1
    rw [h1, h4, h3] at h2
    exact OnePoint.coe_ne_infty _ h2.symm
  intro j
  have main : DnF (line e x γ (!j)).trace (line e x γ j).run := by
    refine DnF.join (hstart j) ((hA j).mono fun t ht0 hne => ?_) (((ht j).after (hσ j).1.1 (hlt j)).mono fun t ht0 hne => ?_) ?_
    · have htm : (aux e x γ j).run t ∈ (aux e x γ j).trace := ⟨t, ⟨ht0.1.le, ht0.2.le⟩, rfl⟩
      rintro (h | h)
      · rcases htr _ h with h | h
        · exact Set.disjoint_left.1 (hdj j) htm h
        · exact Set.disjoint_left.1 (hoff j) ⟨htm, hne⟩ (hsub _ h)
      · exact hne h
    · have htm := part_trace (c := pr x j) (hσ j).1.1 (hσ j).1.2 ⟨t, ⟨ht0.1.le, ht0.2.le⟩, rfl⟩
      rintro (h | h)
      · rcases htr _ h with h | h
        · by_cases hf : ((pr x j).part (arrive e x γ j) 1).run t = (aux e x γ (!j)).finish
          · exact hne (Or.inl (by rw [hf]; exact hfin _))
          · exact Set.disjoint_left.1 (hoff (!j)) ⟨h, hf⟩ (hsub _ htm)
        · exact hne (Or.inl h)
      · rw [N1_1J.part_start] at h
        exact hne (Or.inr h)
    · rintro z ⟨h1, h2⟩
      by_contra hne
      exact Set.disjoint_left.1 (hoff j) ⟨h1, hne⟩ (hsub _ (part_trace (hσ j).1.1 (hσ j).1.2 h2))
  intro a b ha hab hb
  rw [hl, hl]
  obtain ⟨t, h1, h2, h3⟩ := main a b ha hab hb
  refine ⟨t, h1, Subset.antisymm (fun s hs => h2 s hs.1 hs.2) (singleton_subset_iff.2 ⟨⟨ha.trans h1.1.le, h1.2.le.trans hb⟩, rfl⟩), h3⟩

/-! ### The source -/

theorem source_fine {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (S : Source p P e)
    (j : Bool) : ∀ᵐ ω ∂S.μ, (∃ l, lensProp e (S.X ω) j l) → rayOf (S.Γ ω) j ∈ Fine := by
  have : IsProbabilityMeasure P := hP.1
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hAn : NullMeasurableSet A P := lensMeas p P hp hP e j
  have hAA' : toMeasurable P A =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hC : MeasurableSet {g : Ray × Ray | rayOf g j ∉ Fine} := by
    cases j
    · exact (measurable_fst measurableSet_fine).compl
    · exact (measurable_snd measurableSet_fine).compl
  have h0 : S.μ {ω | S.X ω ∈ toMeasurable P A ∧ S.Γ ω ∈ {g : Ray × Ray | rayOf g j ∉ Fine}} = 0 := by
    rw [S.auxiliaries _ _ (measurableSet_toMeasurable _ _) hC]
    have h2 : ∀ᵐ x ∂P.restrict (toMeasurable P A), ((auxLaw p e x false).prod (auxLaw p e x true)) {g : Ray × Ray | rayOf g j ∉ Fine} = 0 := by
      refine (ae_restrict_iff' (measurableSet_toMeasurable _ _)).2 ?_
      filter_upwards [hAA'.mem_iff] with x hx hxA
      have hl : ∃ l, lensProp e x j l := hx.1 hxA
      have hprob : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := by
        intro i
        unfold auxLaw
        split_ifs with hh
        · exact hh.2
        · infer_instance
      have := hprob false
      have := hprob true
      have h3 : ∀ᵐ γ ∂auxLaw p e x j, γ ∈ Fine := by
        unfold auxLaw
        rw [ite_eq_left ⟨hl, flow_prob hp hl⟩]
        exact flow_fine hp hl
      have h4 : ∀ᵐ g ∂(auxLaw p e x false).prod (auxLaw p e x true), rayOf g j ∈ Fine := by
        cases j
        · exact Measure.quasiMeasurePreserving_fst.ae h3
        · exact Measure.quasiMeasurePreserving_snd.ae h3
      exact ae_iff.1 h4
    rw [lintegral_congr_ae h2, lintegral_zero]
  have h1 : ∀ᵐ ω ∂S.μ, ¬ (S.X ω ∈ toMeasurable P A ∧ S.Γ ω ∈ {g : Ray × Ray | rayOf g j ∉ Fine}) := by
    rw [ae_iff]; simpa only [not_not] using h0
  filter_upwards [h1] with ω h hl
  by_contra hn
  exact h ⟨subset_toMeasurable P A hl, hn⟩

/-- **Part 3 of `boundary_steps`.** -/
theorem timesOnce : TimesOnce := by
  intro p P hp hP e S
  filter_upwards [source_fine hp hP e S false, source_fine hp hP e S true] with ω h0 h1 hB
  refine once_of hB fun j => ?_
  have hF : rayOf (S.Γ ω) j ∈ Fine := by
    have h := (hB.2.2.2.2.2.2.1 j).1
    cases j
    · exact h0 h
    · exact h1 h
  obtain ⟨-, -, ho, -, -, -, hj, -⟩ := hB
  obtain ⟨hl, -, ⟨y, ⟨hy, hland⟩, -⟩, hs, -⟩ := hj j
  have hL := lens_ok ho hl
  refine aux_once hF (seed_height hl) (y := y) ?_ hland hL.1 hL.2 hs
  split_ifs at hy
  · exact hy.ne'
  · exact hy.ne

end IGBlueprint.Lib.N78_Bon
