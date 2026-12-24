import IGBlueprint.Lib.N78_1FinOnc
import IGBlueprint.Lib.N78_1FinHru
import IGBlueprint.Lib.N78_CrsFin
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N78_1FinSln
import IGBlueprint.Lib.N78_1FinEvt

/-! Node 78.1: `held_determines`: each crossing is a Borel function of the cut and its own full path; the first full path is a Borel function of the cut and its
crossing. No good observation is used, only the clauses of `Succeeds`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- What is used of a successful trial. -/
structure Won (t : OuterTrial) : Prop where
  outer : t.observation = t.data.outer
  marked : t.data.marked
  separated : t.data.separated
  stubMark : t.data.stubMark
  proper : ∀ j, pr t.full j ∈ properCurves
  geo : stubGeometry t.full.1
  stub : t.data.stub = orderedPrefix t.full.1 t.data.time
  tip : singleTip t.full.1 t.data.time
  cross : crossProp t.data t.full t.crossing

section
open Lib Lib.N78_LshFin Lib.N78_CrsFin

/-- One crossing: same cut, same path, same crossing. -/
theorem Won.path_inj {t t' : OuterTrial} (h : Won t) (h' : Won t') (j : Bool) (hI : t.data = t'.data) (hx : pr t.full j = pr t'.full j) :
    pr t.crossing j = pr t'.crossing j := by
  have hn : Numbers t.data := ⟨h.marked, h.separated, h.stubMark⟩
  obtain ⟨e, he, hse, -⟩ := h.marked.2.2.2.2.2.2.2.1
  obtain ⟨μ, H⟩ := banks h.marked h.separated h.stubMark (fun u v huv => noArc hn huv) (by rw [hse]; exact noRetrace_prefix he _)
  have s0 : t.data.stub.run 0 = pt 0 := by rw [hse]; exact stub_start he _
  have hB := h.cross
  have hB' : crossProp t.data t'.full t'.crossing := hI ▸ h'.cross
  have g : ∀ j, Good t.data (pr t.crossing j) := fun j => by
    cases j
    · exact (good_of hB).1
    · exact (good_of hB).2
  have g' : ∀ j, Good t.data (pr t'.crossing j) := fun j => by
    cases j
    · exact (good_of hB').1
    · exact (good_of hB').2
  have l : ∀ j, logCrossing t.data j (pr t.full j) (pr t.crossing j) := fun j => by
    cases j
    · exact hB.2.2.2.1
    · exact hB.2.2.2.2.1
  have l' : ∀ j, logCrossing t.data j (pr t'.full j) (pr t'.crossing j) := fun j => by
    cases j
    · exact hB'.2.2.2.1
    · exact hB'.2.2.2.2.1
  obtain ⟨e1, i1⟩ := l j
  obtain ⟨e1', i1'⟩ := l' j
  rw [← hx] at e1'
  have u := fun (c : Curve) (K : Set Sph) => N4_1.firstTime_mem c K
  have n1 := ends_ne H h.marked (g j) e1
  have st : value ((pr t'.crossing j).run 0) = value ((pr t.crossing j).run 0) + (((0:ℤ):ℝ) * fullTurn : ℝ) * Complex.I := by
    have a : (pr t.crossing j).run 0 = _ := i1
    have b : (pr t'.crossing j).run 0 = _ := i1'
    rw [a, b]; simp
  rw [← liftShift_zero (pr t.crossing j)]
  exact (shifted H h.marked (g j) (g' j) e1 e1' (fun r hr => by rw [s0]; exact zero_inside (h.proper j) (inside_unit (u _ _) (u _ _) n1 hr)) st).symm

end

/-- The first path is put together from the stub, the crossing and the tail of the outer line. -/
theorem Won.first_eq {t : OuterTrial} (h : Won t) :
    t.full.1 = t.data.stub.join ((t.crossing.1.map (t.data.logPoint ∘ value)).join
      (t.data.outer.paths.1.between (t.crossing.1.map (t.data.logPoint ∘ value)).finish pole)) := by
  obtain ⟨hc, -, -, hl, -, ha, -⟩ := h.cross
  have hprop : t.full.1 ∈ properCurves := h.proper false
  obtain ⟨z, hz, hfin, htimes⟩ := Lib.N77_5Tips.tip_data hprop.1 h.geo h.tip
  set τ := (coordinateRay t.full.1).capTime t.full.1 t.data.time with hτ
  have hmem : τ ∈ t.full.1.times (pt z) := by rw [htimes]; rfl
  have hrun : t.full.1.run τ = pt z := hmem.2
  have h0 : t.full.1.run 0 = pt 0 := hprop.1
  have h1 : t.full.1.run 1 = pole := hprop.2.1
  have hL : 0 < Lib.N1_1.Lc t.full.1 := Lib.N1_1.Lc_pos_of_ne (by
    show t.full.1.run 0 ≠ t.full.1.run 1
    rw [h0, h1]; exact OnePoint.coe_ne_infty _)
  have hstub : t.data.stub.finish = pt z := by rw [h.stub]; exact hfin
  have hset : {s ∈ unitInterval | t.full.1.run s ∈ ({t.data.stub.finish} : Set Sph)} = {τ} := by
    rw [hstub]; exact htimes
  have hτI : τ ∈ unitInterval := hmem.1
  have hft : t.full.1.firstTime {t.data.stub.finish} = τ := by
    unfold Curve.firstTime
    rw [hset]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr rfl)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    · rintro v (rfl | rfl)
      · exact zero_le_one
      · exact hτI.1
    · rintro v (rfl | rfl)
      · exact hτI.2
      · exact le_rfl
  have hstart : (t.crossing.1.map (t.data.logPoint ∘ value)).start = t.data.stub.finish := by
    have e1 : t.crossing.1.map (t.data.logPoint ∘ value) = t.full.1.part (t.full.1.firstTime {t.data.stub.finish})
        (t.full.1.firstTime (frontier t.data.outer.region)) := hl.1
    rw [e1, hft, Lib.N1_1J.part_start, hrun, hstub]
  have hpre : t.data.stub = t.full.1.part 0 τ := by
    obtain ⟨r, hr, hr'⟩ := Lib.N77_5RayMeas.prefix_nonempty h.geo t.data.time
    have hr1 : t.full.1.part 0 r = orderedPrefix t.full.1 t.data.time := hr'
    have h2 : r ∈ t.full.1.times (pt z) := ⟨hr, by rw [← hfin, ← hr1, Lib.N1_1J.part_finish]⟩
    rw [htimes] at h2
    rw [h.stub, ← hr1, show r = τ from h2]
  have hafter : (t.data.outer.append (t.crossing.1.map (t.data.logPoint ∘ value), t.crossing.2.map (t.data.logPoint ∘ value))).1 =
      t.full.1.part τ 1 := by
    refine ha.trans ?_
    show t.full.1.after (t.full.1.part 0 (t.full.1.firstTime _)) = _
    rw [hstart, hft]
    exact Lib.N1_1.after_part _ hτI hL
  have h3 := Lib.N1_1J.join_part t.full.1 (τ := τ) ⟨lt_of_le_of_ne hτI.1 fun h => ?_, lt_of_le_of_ne hτI.2 fun h => ?_⟩ hL (by
    rw [hrun, h1]; exact OnePoint.coe_ne_infty _)
  · rw [← hpre, ← hafter] at h3
    exact h3.symm
  · rw [← h, h0] at hrun
    exact hz (OnePoint.coe_injective hrun).symm
  · rw [h, h1] at hrun
    exact OnePoint.coe_ne_infty _ hrun.symm

theorem Won.first_inj {t t' : OuterTrial} (h : Won t) (h' : Won t') (hI : t.data = t'.data) (hx : t.crossing.1 = t'.crossing.1) :
    t.full.1 = t'.full.1 := by
  rw [h.first_eq, h'.first_eq, hI, hx]

/-! ### From the source to the law of the successes -/

variable {p : PairParameters} {P J : Measure DirectedPair} {e : Exp}

theorem won_ae (hp : p.good) (hP : OrderedResampling p P) (hJ : J = P) (S : Source p J e) (δ : Decor) (u D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Won (S.trial δ u D ω) := by
  have hG : ∀ᵐ ω ∂S.μ, stubGeometry (S.X ω).1 := by
    refine ae_of_ae_map (p := fun x : DirectedPair => stubGeometry x.1) S.hX ?_
    rw [S.law, hJ]
    exact (firstGeometry p P hp hP).mono fun x h => h.2
  filter_upwards [hG] with ω hω
  unfold Source.trial trialMap
  split_ifs with h
  · intro _
    obtain ⟨ho, hs, ht, h1, h2, h3, hB⟩ : cutProp (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) _ (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) _) :=
      Classical.epsilon_spec h.2.2.1.2.2.1
    refine ⟨ho.symm, h1, h2, h3, fun j => ?_, hω, ?_, ?_, Classical.epsilon_spec hB⟩
    · cases j
      · exact h.1.1
      · exact h.1.2.1
    · exact hs.trans (congrArg (orderedPrefix (S.X ω).1) ht.symm)
    · exact (congrArg (singleTip (S.X ω).1) ht).mpr h.2.2.1.1
  · intro h
    exact absurd h (by simp [badTrial])

/-- A reading `k` of the trial which on success is fixed by the reading `a` is a Borel function of `a`. No measurability of the clauses is asked. -/
theorem success_reader (S : Source p J e) {δ : Decor} {u D : ℝ} (hT : AEMeasurable (S.trial δ u D) S.μ) {Z Y C : Type} [MeasurableSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace C] [StandardBorelSpace C] {a : OuterTrial → Z} (ha : Measurable a)
    {k : OuterTrial → Y} (hk : Measurable k) {c : Z → C} (hc : Measurable c) (hci : Function.Injective c) {q0 : OuterTrial → Prop}
    (h0 : ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → q0 (S.trial δ u D ω)) (fib : ∀ t t', q0 t → q0 t' → a t = a t' → k t = k t') :
    ∃ h : Z → Y, Measurable h ∧ (∀ᵐ x ∂onSuccess (S.R δ u D), h (a x) = k x) ∧
      ∀ q : Z → Y → Prop, (∀ t, q0 t → q (a t) (k t)) → ∀ᵐ z ∂(onSuccess (S.R δ u D)).map a, q z (h z) := by
  set T := hT.mk (S.trial δ u D) with hTd
  have hTm : Measurable T := hT.measurable_mk
  set ν := S.μ.restrict (T ⁻¹' {x | x.test = true}) with hν
  have hmap : ν.map T = onSuccess (S.R δ u D) := by
    unfold onSuccess Source.R
    rw [Measure.map_congr hT.ae_eq_mk, Measure.restrict_map hTm measurableSet_trial_test]
  have hN : ∀ᵐ ω ∂ν, ω ∈ {ω | q0 (T ω)} := by
    refine (ae_restrict_iff' (hTm measurableSet_trial_test)).2 ?_
    filter_upwards [h0, hT.ae_eq_mk] with ω h1 h2 h3
    have h3' : (T ω).test = true := h3
    show q0 (T ω)
    rw [hTd, ← h2] at h3' ⊢
    exact h1 h3'
  obtain ⟨h, hh, h1, h2⟩ := reader ν (a ∘ T) (k ∘ T) (ha.comp hTm) (hk.comp hTm) c hc hci _ hN fun ω hω ω' hω' he => fib _ _ hω hω' he
  refine ⟨h, hh, ?_, fun q hq => ?_⟩
  · rw [← hmap]
    exact (ae_map_iff hTm.aemeasurable (measurableSet_eq_fun (hh.comp ha) hk)).2 h1
  · rw [← hmap, Measure.map_map ha hTm]
    exact h2 q fun ω hω => hq _ hω

theorem code_curve {Y : Type} [MeasurableSpace Y] : Measurable (Prod.map encodeCut id : AnnularCut × Y → CutCode × Y) ∧
    Function.Injective (Prod.map encodeCut id : AnnularCut × Y → CutCode × Y) :=
  ⟨measurable_encodeCut.prodMap measurable_id, encodeCut_injective.prodMap Function.injective_id⟩

section
variable (hp : p.good) (hP : OrderedResampling p P) (hJ : J = P) (S : Source p J e) {δ : Decor} {u D : ℝ} (hT : AEMeasurable (S.trial δ u D) S.μ)
include hp hP hJ hT

/-- The crossings are a crossing of the cut, under the law. -/
theorem crossing_law : ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (fun x => (x.data, x.crossing)), z.1.crossing z.2 := by
  obtain ⟨h, -, -, hq⟩ := success_reader S hT (a := fun x => (x.data, x.crossing)) (k := fun _ => ()) (measurable_trial_data.prodMk measurable_trial_crossing)
    measurable_const code_curve.1 code_curve.2 (won_ae hp hP hJ S δ u D) fun _ _ _ _ _ => rfl
  exact hq (fun z _ => z.1.crossing z.2) fun t ht => ht.cross.1

/-- **Each crossing is a function of the cut and its own full path.** -/
theorem path_reader (j : Bool) : ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
    (∀ᵐ x ∂onSuccess (S.R δ u D), h (x.data, pr x.full j) = pr x.crossing j) ∧
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (fun x => (x.data, pr x.full j)), logCrossing z.1 j z.2 (h z) := by
  obtain ⟨h, h1, h2, hq⟩ := success_reader S hT (a := fun x => (x.data, pr x.full j)) (k := fun x => pr x.crossing j)
    (measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_full)) ((measurable_pr j).comp measurable_trial_crossing)
    code_curve.1 code_curve.2 (won_ae hp hP hJ S δ u D)
    fun t t' h h' he => h.path_inj h' j (congrArg Prod.fst he) (congrArg Prod.snd he)
  refine ⟨h, h1, h2, hq (fun z b => logCrossing z.1 j z.2 b) fun t ht => ?_⟩
  cases j
  · exact ht.cross.2.2.2.1
  · exact ht.cross.2.2.2.2.1

/-- **The first full path is a function of the cut and its crossing.** -/
theorem first_reader : ∃ g : AnnularCut × Curve → Curve, Measurable g ∧ ∀ᵐ x ∂onSuccess (S.R δ u D), g (x.data, x.crossing.1) = x.full.1 := by
  obtain ⟨g, h1, h2, -⟩ := success_reader S hT (a := fun x => (x.data, x.crossing.1)) (k := fun x => x.full.1)
    (measurable_trial_data.prodMk measurable_trial_crossing.fst) measurable_trial_full.fst
    code_curve.1 code_curve.2 (won_ae hp hP hJ S δ u D) fun t t' h h' he => h.first_inj h' (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact ⟨g, h1, h2⟩

end

/-- **`held_determines`** from `trial_measurable`. -/
theorem heldDetermines (trial_measurable : TrialMeas) : HeldDetermines := by
  intro p P J hp hP u hu hJ δ hδ e S D
  have hT := trial_measurable p P J hp hP u hu hJ e S δ hδ.measurable hδ.field_measurable D
  have hac : normalize (onSuccess (S.R δ u D)) ≪ onSuccess (S.R δ u D) := Measure.smul_absolutelyContinuous
  have hmap : ∀ {Z : Type} [MeasurableSpace Z] {a : OuterTrial → Z}, Measurable a →
      (normalize (onSuccess (S.R δ u D))).map a ≪ (onSuccess (S.R δ u D)).map a := fun ha => hac.map ha
  refine ⟨(hmap (measurable_trial_data.prodMk measurable_trial_crossing)).ae_le (crossing_law hp hP hJ S hT), fun j => ?_, ?_⟩
  · obtain ⟨h, h1, h2, h3⟩ := path_reader hp hP hJ S hT j
    exact ⟨h, h1, hac.ae_le h2, (hmap (measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_full))).ae_le h3⟩
  · obtain ⟨g, h1, h2⟩ := first_reader hp hP hJ S hT
    exact ⟨g, h1, hac.ae_le h2⟩

end IGBlueprint.E3
