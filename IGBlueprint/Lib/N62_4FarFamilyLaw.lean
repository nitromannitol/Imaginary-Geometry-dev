import IGBlueprint.Lib.N62_4FarTest
import IGBlueprint.Lib.N62_4FarMerge
import IGBlueprint.Lib.N62_4FarGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- For each original ready word and deterministic listed roots the full
far probe test holds under the actual joint coupled law. -/
theorem ae_far_family {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {w : Word} (hw : w.ready)
    (xs : ℕ→ℝ) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z ∂paired k u,(u,z)∈E) :
    ∀ᵐ z ∂coupled k w,FarProbeFamily k E w xs z.1 z.2 := by
  letI : Countable Side := Function.Injective.countable
    (f := fun s : Side => match s with | .left=>false | .right=>true)
    (by intro s t h; cases s <;> cases t <;> simp_all)
  obtain ⟨R,hR0,hR⟩ := exists_marks_cutoff w
  have hGood := ae_good_terminal_chord k w ⟨hk.1,hk.2.le⟩ hw
  rw [←N4_5ZT.paired_fst hk.1 hw.1] at hGood
  have hGood' := ae_of_ae_map measurable_fst.aemeasurable hGood
  have hbank (s : Side) (j : ℕ) : ∀ᵐ z ∂paired k w,
      z.1.finish=pole → w.total s∈Ioo (-2) (avoid k) → -2<w.total s.opp →
      ∃ M : ℕ,∀ n,xs n∈s.ray → (M:ℝ) < |xs n| → FarProbeTest k E j w (xs n) z.1 z.2 := by
    by_cases hweights : w.total s∈Ioo (-2) (avoid k) ∧ -2<w.total s.opp
    · let L := max R (j:ℝ)
      have hL0 : 0<L := hR0.trans_le (le_max_left _ _)
      have hFar (y : ℝ) (hy : L < |y|) : y∉w.marks ∧ ∀ r,Far w r y := hR y ((le_max_left _ _).trans_lt hy)
      have hg : w.total s∈Ioo (-2) 0 := ⟨hweights.1.1,hweights.1.2.trans (by unfold avoid; linarith [hk.2])⟩
      have hOvers : ∀ᵐ z ∂paired k w,∀ n, xs n∈s.ray → L < |xs n| → z.1.finish=pole → SideOvershot s z.1 (xs n) := by
        apply ae_all_iff.2
        intro n
        by_cases hn : xs n∈s.ray ∧ L < |xs n|
        · have h := ae_side_probe hk hw s (xs n) hn.1 ((hFar _ hn.2).2 s) hweights.1 hweights.2
          rw [←N4_5ZT.paired_fst hk.1 hw.1] at h
          exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun z hz _ _=>hz
        · exact ae_of_all _ fun z h₁ h₂ _=>(hn ⟨h₁,h₂⟩).elim
      have hTests : ∀ᵐ z ∂paired k w,∀ n, xs n∈s.ray → L < |xs n| → z.1.finish=pole →
          ∀ p : Pocket,p.ofChord z.1 → p.last<1 → realPt (xs n)∈p.base →
            (∀ y∈p.base,L < |(value y).re|) →
            (∀ r∈Ico p.first 1,L<‖value (z.1.run r)‖) →
            Disjoint (closure (onSphere p.dom)) (pt '' closedBall (0:ℂ) L) →
            FarProbeTest k E j w (xs n) z.1 z.2 := by
        apply ae_all_iff.2
        intro n
        by_cases hn : xs n∈s.ray ∧ L < |xs n|
        · have hx0 : xs n≠0 := fun h=>by rw [h,abs_zero] at hn; exact hL0.not_gt hn.2
          have hmerge := ae_far_merge hk h41 hw hn.1 hx0 (fun r _=>(hFar _ hn.2).2 r) (hFar _ hn.2).1 hg hweights.2 hFar
          have hready : (N42_1RootCode.root k w (xs n)).ready := by
            rw [N42_1RootCode.root_eq_steps hw.1]
            exact far_probe_ready hk.1 hw.1 hn.1 hx0 (fun r _=>(hFar _ hn.2).2 r) (hFar _ hn.2).1 hg hweights.2
          have hcarry := ae_probeCarrier hk hw.1 (xs n) hready hE hfull
          filter_upwards [hmerge,hcarry] with z hm hC _ _ htop p hp hpl hx hbase htail hclosed
          obtain ⟨hs,hfin,hfar,hmerg⟩ := hm htop p hp hpl hx hbase htail hclosed
          obtain ⟨hP,hRest,hPath,hForce⟩ := hC
          have hgen := N4_6Gen.generated_of_mem hRest.1
          have hraw := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)
          refine ⟨hs,hfin,hfar.mono_right (image_mono (closedBall_subset_closedBall (le_max_right _ _))),hmerg,hRest,?_,?_,hForce⟩
          · rwa [hraw] at hP
          · exact hraw.symm.trans hPath
        · exact ae_of_all _ fun z h₁ h₂ _ _ _ _ _ _ _ _=>(hn ⟨h₁,h₂⟩).elim
      filter_upwards [hGood',hOvers,hTests] with z hgood hov ht htop _ _
      obtain ⟨M,hM,hp⟩ := exists_far_pockets (hgood htop) s xs L hL0 (fun n hn hfar=>hov n hn hfar htop)
      refine ⟨⌈M⌉₊,?_⟩
      intro n hn hfar
      have hnM : M < |xs n| := (Nat.le_ceil M).trans_lt hfar
      obtain ⟨p,hp',hs,hbase,hpl,hfarB,hfarT,hclose⟩ := hp n hn hnM
      exact ht n hn (hM.trans_lt hnM) htop p hp' hpl hbase hfarB hfarT hclose
    · exact ae_of_all _ fun z _ hs hm=>(hweights ⟨hs,hm⟩).elim
  have hAll : ∀ᵐ z ∂paired k w,∀ s : Side,∀ j : ℕ,
      z.1.finish=pole → w.total s∈Ioo (-2) (avoid k) → -2<w.total s.opp →
      ∃ M : ℕ,∀ n,xs n∈s.ray → (M:ℝ) < |xs n| → FarProbeTest k E j w (xs n) z.1 z.2 :=
    ae_all_iff.2 fun s=>ae_all_iff.2 fun j=>hbank s j
  unfold paired at hAll
  have hA := ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) hAll
  filter_upwards [hA,N4_1.ae_good2 hk.1 hw.1] with z ha hgood
  intro s j
  by_cases h : z.1.life=⊤ ∧ w.total s∈Ioo (-2) (avoid k) ∧ -2<w.total s.opp
  · have hfin : z.1.path.finish=pole := by
      rw [PathMeasurable.path_eq_raw hgood.1,N4_3Rep.finish_ofRaw,PathMeasurable.raw_apply,if_pos hgood.1]
      simp [Stage.fromTime,Stage.endPoint,h.1]
    obtain ⟨M,hM⟩ := ha s j hfin h.2.1 h.2.2
    refine ⟨M,fun n hn=>?_⟩
    rw [←PathMeasurable.path_eq_raw hgood.1]
    exact hM n hn.2.2.2.1 hn.2.2.2.2
  · exact ⟨0,fun n hn=>(h ⟨hn.1,hn.2.1,hn.2.2.1⟩).elim⟩

/-- The law-wise complete test survives conditioning on the actual
word and countable probe list of either held stage. -/
theorem ae_held_far_family {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    {w : Ω→Word} {xs : Ω→ℕ→ℝ} {a : Ω→Stage} {h : Ω→HField}
    (hD : Conditional P (fun x=>(w x,xs x)) (fun x=>(a x,h x))
      (fun b J=>b.1.ready ∧ J≪coupled k b.1))
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z ∂paired k u,(u,z)∈E) :
    ∀ᵐ x ∂P,FarProbeFamily k E (w x) (xs x) (a x) (h x) := by
  apply N1_1.ae_of_conditional hD (measurableSet_farProbeFamily k hE)
  intro b J hJ
  exact hJ.2.ae_le (ae_far_family hk h41 hJ.1 b.2 hE hfull)

end IGBlueprint.Lib.N62_4
