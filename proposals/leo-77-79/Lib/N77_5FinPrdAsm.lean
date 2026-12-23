import IGBlueprint.Lib.N77_5FinPrdMea
import IGBlueprint.Lib.N77_5FinPrdMix
import IGBlueprint.Lib.N77_5FinPrdRef
import IGBlueprint.Lib.N77_5FinPrdCnt
import IGBlueprint.Lib.N77_5FinPrdCor
import IGBlueprint.Lib.N77_5Tips

/-!
# 77.5, the product clause: the assembly

`first_side`: given the first path the exterior part and the pockets have the null events of a fixed product. `second_side`: given the
second path the middle of the first one has the null events of the chord of its ribbon. `goal_of`: the two together give the clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : PairParameters} {μ : Measure DirectedPair} {A D : Curve} {j : ℤ} {B C : Ribbon}

theorem bare_flat (s : Side) (r t : ℝ) (_ : 0 ≤ r) (_ : 0 ≤ t) : Word.bare.cum s r = Word.bare.cum s t := by
  rw [N13_2Fin.cum_bare, N13_2Fin.cum_bare]

theorem word_flat (p : PairParameters) (s : Side) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : p.word.cum s r = p.word.cum s t := by
  unfold PairParameters.word
  rw [N77_5Tips.cum_adj _ _ s hr, N77_5Tips.cum_adj _ _ s ht]

theorem word_legal (hp : p.good) : p.word.legal := by
  have hl : 0 < lam p.q := by
    have h0 : 0 < p.q := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  refine N7_1.legal_adj ?_ ?_
  · have : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hl
    unfold PairParameters.left; linarith
  · have : 0 < p.d / lam p.q := div_pos hp.2.1 hl
    unfold PairParameters.right; linarith

theorem ribbon_open (h : ribbonPair B C A D j) : (IsOpen B.inner ∧ IsOpen B.outer) ∧ IsOpen C.inner ∧ IsOpen C.outer :=
  ⟨⟨h.2.2.1.1.1, h.1.1.1.1.2.1.1⟩, h.2.2.2.1.1.1, h.2.1.1.1.1.2.1.1⟩

theorem fin_ref {w : Word} (hp : p.good) (hw : w.legal) (B : Ribbon) : IsFiniteMeasure (B.reference p.q w) := by
  have : IsProbabilityMeasure (chordal p.q w) := StageLaw.isProbabilityMeasure_chordal hp.1.1 hw.1
  unfold Ribbon.reference inChart
  infer_instance

/-- **Given the first path.** -/
theorem first_side [IsFiniteMeasure μ] (hG : FirstGeo) (hp : p.good) (hd : Disjoint (innerFill A) (outerFill D))
    (hk : ∀ᵐ x ∂μ, keepsStubs A D j x) {a b : Sph} {Z : Measure (Curve × Curve)} [IsFiniteMeasure Z] {M : Curve → Measure Curve}
    (hM : ∀ᵐ X ∂μ.map Prod.fst, FreeMid A D X → ∀ l, BigLens A X l →
      lensMap l (pt 0) = a ∧ lensMap l pole = b ∧
        HasLawOn (M X) (cutUp a b) ((inChart (lensMap l) (chordal p.q p.word)).prod Z))
    (hr : ribbonPair B C A D j) :
    ∀ᵐ X ∂μ.map Prod.fst, (mid A D X).openTrace ⊆ B.outer → (C.entry = a ∧ C.exit = b) ∧
      Equivalent (((M X).map (cutUp C.entry C.exit)).restrict {v | v.1 ∈ core C}) ((C.reference p.q p.word).prod Z) := by
  have h1 : ∀ᵐ X ∂μ.map Prod.fst, ∃ Y, keepsStubs A D j (X, Y) :=
    ae_down measurable_fst (p := fun X => ∃ Y, keepsStubs A D j (X, Y)) (hk.mono fun x hx => ⟨x.2, hx⟩)
  filter_upwards [hM, h1] with X h2 h3 ho
  obtain ⟨Y, hY⟩ := h3
  obtain ⟨l, hl, hs⟩ := hG A D j (X, Y) B C hd hY hr ho
  have hdis : FreeMid A D X := ⟨B.outer, B.chart, hr.1.1.1.1, hr.2.2.2.2.2.1.mono_left subset_union_left, ho⟩
  obtain ⟨e0, e1, -, hlaw⟩ := h2 hdis l hl
  have c0 : C.entry = a := hs.1.2.1.symm.trans e0
  have c1 : C.exit = b := hs.1.2.2.symm.trans e1
  refine ⟨⟨c0, c1⟩, ?_⟩
  have h4 := refStep p.q hp.1 p.word (word_legal hp) (word_flat p) C _ _ hr.2.1 hr.2.2.2.1.1 hs (lens_countable hY.2.2.2.2.2.2.2.1.1 hl.1 _)
  have : IsProbabilityMeasure (chordal p.q p.word) := StageLaw.isProbabilityMeasure_chordal hp.1.1 (word_legal hp).1
  have : IsFiniteMeasure (inChart (lensMap l) (chordal p.q p.word)) := by unfold inChart; infer_instance
  rw [c0, c1, hlaw]
  have e : ({v : Curve × (Curve × Curve) | v.1 ∈ core C}) = core C ×ˢ (univ : Set (Curve × Curve)) := by ext v; simp
  rw [e, ← Measure.prod_restrict, Measure.restrict_univ]
  have := fin_ref hp (word_legal hp) C
  exact ⟨h4.2.prod Measure.AbsolutelyContinuous.rfl, h4.1.prod Measure.AbsolutelyContinuous.rfl⟩

/-- The second paths of the event. -/
def held (B C : Ribbon) : Set Curve := {Y | Y.outerPart C.entry C.exit ∈ core C ∧ Disjoint Y.trace B.outer}

theorem meas_held (hr : ribbonPair B C A D j) : MeasurableSet (held B C) := by
  obtain ⟨⟨-, o2⟩, o3, o4⟩ := ribbon_open hr
  exact ((measurable_fst.comp (meas_cutUp C.entry C.exit)) (meas_core o3 o4)).inter (meas_miss o2)

/-- **Given the second path.** -/
theorem second_side [IsFiniteMeasure μ] (hG : SecondGeo) (hp : p.good) (hd : Disjoint (innerFill A) (outerFill D))
    (hk : ∀ᵐ x ∂μ, keepsStubs A D j x) {κ : Curve → Measure Curve} (hκ : Given μ Prod.snd (fun x => mid A D x.1) κ)
    (hM : ∀ᵐ Y ∂μ.map Prod.snd, ∀ G f, TipChart A D Y G f →
      Equivalent ((κ Y).restrict {m | m.openTrace ⊆ G}) (inChart f (chordal p.q .bare)))
    (hr : ribbonPair B C A D j)
    (hc : ∀ᵐ x ∂μ, x.2 ∈ held B C → mid A D x.1 ∈ core B → (mid A D x.1).openTrace ⊆ B.outer) :
    ∀ᵐ Y ∂μ.map Prod.snd, Y ∈ held B C → Equivalent ((κ Y).restrict (core B)) (B.reference p.q .bare) := by
  obtain ⟨⟨o1, o2⟩, -, -⟩ := ribbon_open hr
  have hT := meas_held hr
  have hcm := meas_core o1 o2
  have h1 : ∀ᵐ Y ∂μ.map Prod.snd, ∃ X, keepsStubs A D j (X, Y) :=
    ae_down measurable_snd (p := fun Y => ∃ X, keepsStubs A D j (X, Y)) (hk.mono fun x hx => ⟨x.1, hx⟩)
  -- the first path stays in the disk, for the kernel
  have h2 : ∀ᵐ Y ∂μ.map Prod.snd, ∀ᵐ m ∂κ Y, Y ∈ held B C → m ∈ core B → m.openTrace ⊆ B.outer := by
    obtain ⟨L, hL, hLK, hPG⟩ := N1_1.map_pair_eq_compProd hκ
    have hS : MeasurableSet {q : Curve × Curve | q.1 ∈ held B C → q.2 ∈ core B → q.2.openTrace ⊆ B.outer} :=
      (measurable_fst hT).imp ((measurable_snd hcm).imp (measurable_snd (N77_3Fin.Sup.meas_open o2)))
    have h3 : ∀ᵐ q ∂(μ.map Prod.snd) ⊗ₘ L, q.1 ∈ held B C → q.2 ∈ core B → q.2.openTrace ⊆ B.outer := by
      rw [← hPG]
      exact (ae_map_iff (measurable_snd.prodMk ((meas_mid A D).comp measurable_fst)).aemeasurable hS).2 hc
    filter_upwards [Measure.ae_ae_of_ae_compProd h3, hLK] with Y a1 a2
    rwa [← a2]
  filter_upwards [hM, h1, h2] with Y a1 a2 a3 hY
  obtain ⟨X, hX⟩ := a2
  obtain ⟨G, f, hf, hs⟩ := hG A D j (X, Y) B C hd hX hr hY.2
  have h4 := refStep p.q hp.1 .bare N77_3Fin.Sup.bare_ok bare_flat B G f hr.1 hr.2.2.1.1 hs
    ((countable_singleton pole).mono fun z hz => hf.2.2.2 z hz.1 (hz.2.trans hr.2.2.2.2.2.2.2.1))
  have h5 := a1 G f hf
  have h6 : (κ Y).restrict (core B) = ((κ Y).restrict {m | m.openTrace ⊆ G}).restrict (core B) := by
    rw [Measure.restrict_restrict hcm]
    refine Measure.restrict_congr_set ?_
    filter_upwards [a3] with m hm
    exact propext ⟨fun h => ⟨h, (hm hY h).trans hs.2.1⟩, fun h => h.1⟩
  rw [h6]
  exact Equiv.trans ⟨h5.1.restrict _, h5.2.restrict _⟩ (Equiv.symm h4)

/-- **The product clause from its parts.** -/
theorem goal_of (h3 : CleanStep) (h4 : FirstLaw) (h5 : FirstGeo) (h6 : SecondLaw) (h7 : SecondGeo) :
    Goal := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  filter_upwards [coreStep p hp P hP s t hm hn K hK hkeep, h3 p hp P hP s t hm hn K hK hkeep, h4 p hp P hP s t hm hn K hK hkeep,
    h6 p hp P hP s t hm hn K hK hkeep, hkeep] with w a1 a3 a4 a6 hk hd
  obtain ⟨a, b, Z, hZ, M, hMg, hM⟩ := a4 hd
  obtain ⟨κ, hκ, hκM⟩ := a6 hd
  have a1 := a1 hd
  have a3 := a3 hd
  generalize invertedReverse w.2.1 = D at *
  generalize w.1 = A at *
  generalize w.2.2 = j at *
  generalize hμ : K w = μ at *
  have : IsProbabilityMeasure μ := by rw [← hμ]; infer_instance
  refine ⟨fun a' b' => if a' = a ∧ b' = b then Z else 0, fun a' b' => by dsimp only; split_ifs <;> infer_instance, fun B C hr hpos => ?_⟩
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ribbon_open hr
  have hB := meas_core o1 o2
  have hC := meas_core o3 o4
  have mm := meas_mid A D
  have mc := meas_cutUp C.entry C.exit
  have := fin_ref hp N77_3Fin.Sup.bare_ok B
  have := fin_ref hp (word_legal hp) C
  set T₁ : Set Curve := {X | mid A D X ∈ core B ∧ (mid A D X).openTrace ⊆ B.outer} with hT₁
  have hT₁m : MeasurableSet T₁ := (mm hB).inter (mm (N77_3Fin.Sup.meas_open o2))
  set S : Set (Curve × (Curve × Curve)) := {v | v.1 ∈ core C} with hS
  have hSm : MeasurableSet S := measurable_fst hC
  -- the event, in the two forms
  have e1 : {x : DirectedPair | inStubRibbons B C x} =ᵐ[μ] {x : DirectedPair | x.1 ∈ T₁ ∧ cutUp C.entry C.exit x.2 ∈ S} := by
    filter_upwards [hk, a1, a3] with x k1 k2 k3
    obtain ⟨c1, c2⟩ := k2 B C hr
    have k4 : mid A D x.1 = x.1.between B.entry B.exit := by rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; rfl
    refine propext ⟨fun h => ?_, fun h => ⟨k4 ▸ c1.2 h.1.1, c2.2 h.2⟩⟩
    have h' : B.confined (mid A D x.1) := k4 ▸ h.1
    exact ⟨⟨c1.1 h', (k3 B C hr h' h.2).1⟩, c2.1 h.2⟩
  have hc : ∀ᵐ x ∂μ, x.2 ∈ held B C → mid A D x.1 ∈ core B → (mid A D x.1).openTrace ⊆ B.outer := by
    filter_upwards [a1, a3] with x k2 k3 k4 k5
    obtain ⟨c1, c2⟩ := k2 B C hr
    exact (k3 B C hr (c1.2 k5) (c2.2 k4.1)).1
  have e2 : {x : DirectedPair | inStubRibbons B C x} =ᵐ[μ] {x : DirectedPair | x.2 ∈ held B C ∧ mid A D x.1 ∈ core B} := by
    filter_upwards [a1, a3] with x k2 k3
    obtain ⟨c1, c2⟩ := k2 B C hr
    have k4 : mid A D x.1 = x.1.between B.entry B.exit := by rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; rfl
    refine propext ⟨fun h => ?_, fun h => ⟨k4 ▸ c1.2 h.2, c2.2 h.1.1⟩⟩
    have h' : B.confined (mid A D x.1) := k4 ▸ h.1
    exact ⟨⟨c2.1 h.2, (k3 B C hr h' h.2).2⟩, c1.1 h'⟩
  have hfun : (fun x : DirectedPair => (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit)) =
      fun x : DirectedPair => (mid A D x.1, cutUp C.entry C.exit x.2) := by
    funext x; rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; rfl
  have mΦ : Measurable fun x : DirectedPair => (mid A D x.1, cutUp C.entry C.exit x.2) :=
    (mm.comp measurable_fst).prodMk (mc.comp measurable_snd)
  rw [hfun]
  set Λ := (μ.restrict {x | inStubRibbons B C x}).map fun x : DirectedPair => (mid A D x.1, cutUp C.entry C.exit x.2) with hΛ
  have hΛ0 : Λ ≠ 0 := by
    obtain ⟨E, hE, hEs, h0⟩ := hpos
    rw [hΛ, Ne, Measure.map_eq_zero_iff mΦ.aemeasurable, Measure.restrict_eq_zero]
    exact (h0.trans_le (measure_mono hEs)).ne'
  -- given the first path
  have f0 := first_side h5 hp hd hk hM hr
  have f1 : Given μ Prod.fst (fun x => cutUp C.entry C.exit x.2) fun X => (M X).map (cutUp C.entry C.exit) :=
    N10_7.given_push107 hMg (g := fun q : Curve × Curve => cutUp C.entry C.exit q.2) (mc.comp measurable_snd)
  have f2 : Equivalent Λ (((μ.restrict {x | x.1 ∈ T₁}).map fun x : DirectedPair => mid A D x.1).prod ((C.reference p.q p.word).prod Z)) := by
    rw [hΛ, Measure.restrict_congr_set e1]
    exact null_law f1 measurable_fst (mc.comp measurable_snd) mm hT₁m hSm (f0.mono fun X h hX => (h hX.2).2)
  -- the two ends
  have hab : C.entry = a ∧ C.exit = b := by
    by_contra hne
    have : μ.map Prod.fst T₁ = 0 := measure_eq_zero_iff_ae_notMem.2 (f0.mono fun X h hX => hne (h hX.2).1)
    rw [Measure.map_apply measurable_fst hT₁m] at this
    refine hΛ0 ?_
    rw [hΛ, Measure.map_eq_zero_iff mΦ.aemeasurable, Measure.restrict_eq_zero, measure_congr e1]
    exact measure_mono_null (fun x hx => hx.1) this
  -- given the second path
  have g0 := second_side h7 hp hd hk hκ hκM hr hc
  have g1 := null_law hκ measurable_snd (mm.comp measurable_fst) mc (meas_held hr) hB g0
  have g2 : Equivalent Λ ((B.reference p.q .bare).prod
      ((μ.restrict {x | x.2 ∈ held B C}).map fun x : DirectedPair => cutUp C.entry C.exit x.2)) := by
    have e3 : Λ = ((μ.restrict {x | x.2 ∈ held B C ∧ mid A D x.1 ∈ core B}).map
        fun x : DirectedPair => (cutUp C.entry C.exit x.2, mid A D x.1)).map Prod.swap := by
      have mΨ : Measurable fun x : DirectedPair => (cutUp C.entry C.exit x.2, mid A D x.1) :=
        (mc.comp measurable_snd).prodMk (mm.comp measurable_fst)
      rw [hΛ, Measure.restrict_congr_set e2, Measure.map_map measurable_swap mΨ]
      rfl
    rw [e3, ← Measure.prod_swap]
    exact ⟨g1.1.map measurable_swap, g1.2.map measurable_swap⟩
  simp only [hab, and_self, ite_true]
  exact two_ways hΛ0 f2 g2

/-- **The clause in the form which the root calls**, from the product clause and the facts on the pair itself. -/
theorem of_goal (hG : Goal) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair) (hP : OrderedResampling p P) (s t : ℚ)
    (hm : AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P)
    (hn : NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P)
    (hkeep : ∀ᵐ x ∂P, singleEnds x.1 s t →
      keepsStubs (retainedPair x.1 s t).1 (invertedReverse (retainedPair x.1 s t).2.1) (retainedPair x.1 s t).2.2 x)
    (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Disjoint (innerFill w.1) (outerFill (invertedReverse w.2.1)) →
        ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
          ∀ B C, ribbonPair B C w.1 (invertedReverse w.2.1) w.2.2 → Positive (K w) {x | inStubRibbons B C x} →
            Equivalent (((K w).restrict {x | inStubRibbons B C x}).map fun x =>
                (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit))
              ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit))) := by
  have : IsProbabilityMeasure P := hP.1
  refine hG p hp P hP s t hm hn K hK (ae_fibre hm.restrict hK
    (Q := fun w x => keepsStubs w.1 (invertedReverse w.2.1) w.2.2 x) ?_)
  exact (ae_restrict_iff'₀ hn).2 hkeep

end IGBlueprint.Lib.N77_5FinPrd
