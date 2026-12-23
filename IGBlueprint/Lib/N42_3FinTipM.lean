import IGBlueprint.Lib.N42_3FinAsm
import IGBlueprint.Lib.N42_1FinMPiece
import IGBlueprint.Lib.N40_1FinTrace

/-!
# Node 42.3: measurability of charts and tips

Under the event that a program of constant times has interior tips only, the chart of the state at a point of the half-plane
and the tip are almost everywhere measurable (`chart_aem`, `tip_aem`). So the event that a random point lies in the closure of
the tips of the programs with first angle `φ` is null-measurable (`null_tips`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin
open IGBlueprint.Lib.N42_1Fin (Reg fixS measurable_fixS aemeasurable_at)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {b : Steps}

theorem valid_const (q : ℝ≥0) : OwnTest.valid (fun _ _ => (q : ℝ≥0∞)) := by
  constructor
  · exact measurable_const
  · intros; exact Iff.rfl

theorem valid_cs (l : List (ℝ × ℝ≥0)) : ∀ i ∈ cs l, OwnTest.valid i.2 := by
  intro i hi
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hi
  exact valid_const _

theorem unzip_aem {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {a : Ω → Stage} (ha : AEMeasurable a Q)
    (hg : ∀ᵐ ω ∂Q, ∃ w, Reg w (a ω) ∧ 0 < (a ω).life) (t : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    AEMeasurable (fun ω => (a ω).unzip t z) Q := by
  refine ⟨_, N37_3Gm.measurable_unzip (measurable_fixS.comp ha.measurable_mk) (fun g => (N42_1Fin.cont_fixS _).1.1)
    (fun g => N42_1Fin.fixS_zero _) (measurable_const (a := t)) hz, ?_⟩
  filter_upwards [hg, ha.ae_eq_mk] with ω h1 h2
  obtain ⟨w, h3, h4⟩ := h1
  show (a ω).unzip t z = (fixS (ha.mk a ω)).unzip t z
  rw [← h2, fixS_reg h3 h4]

/-- What holds almost surely at the cut after a program of constant times. -/
theorem snoc_setup (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (l : List (ℝ × ℝ≥0)) (p : ℝ × ℝ≥0) :
    NullMeasurableSet (AV k b x₀ (cs (l ++ [p]))) b.law ∧
    b.law.restrict (AV k b x₀ (cs (l ++ [p]))) ≪ b.law.restrict (AV k b x₀ (cs l)) ∧
    AEMeasurable (fun ω => (ct k b x₀ (cs l) ω).strand k p.1) (b.law.restrict (AV k b x₀ (cs (l ++ [p])))) ∧
    ∀ᵐ ω ∂b.law.restrict (AV k b x₀ (cs (l ++ [p]))),
      (∃ ρ G A x, Rep k ρ ω (ct k b x₀ (cs l) ω) x G A) ∧ (ct k b x₀ (cs l) ω).available k (p.1, fun _ _ => (p.2 : ℝ≥0∞)) ∧
        Reg ((ct k b x₀ (cs l) ω).turn k p.1) ((ct k b x₀ (cs l) ω).strand k p.1) ∧
          0 < ((ct k b x₀ (cs l) ω).strand k p.1).life := by
  have e : cs (l ++ [p]) = cs l ++ [(p.1, fun _ _ => (p.2 : ℝ≥0∞))] := by simp [cs]
  rw [e]
  set i : Switch := (p.1, fun _ _ => (p.2 : ℝ≥0∞)) with hi
  obtain ⟨ρ, ℓ, R, G, A, h⟩ := exists_pre hk hb x₀ (cs l) (valid_cs l)
  have hms := (h.cutFresh hk hb (i := i) (valid_const _)).1
  have hsub : AV k b x₀ (cs l ++ [i]) ⊆ AV k b x₀ (cs l) := fun ω hω => (mem_snoc.1 hω).1
  have hac : b.law.restrict (AV k b x₀ (cs l ++ [i])) ≪ b.law.restrict (AV k b x₀ (cs l)) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl)
  have f1 := h.first hk hb p.1
  refine ⟨hms, hac, AEMeasurable.mono_ac ?_ hac, (ae_restrict_iff'₀ hms).2 ?_⟩
  · have h1 : AEMeasurable (fun ω => str k (dn k ℓ p.1) ρ ((R ω).1, shift (ct k b x₀ (cs l) ω).h (p.1 * chi k)))
        (b.law.restrict (AV k b x₀ (cs l))) :=
      (measurable_str k (dn k ℓ p.1) ρ).comp_aemeasurable (f1.mR.fst.prodMk f1.mg)
    refine h1.congr ((ae_restrict_iff'₀ h.ms).2 ?_)
    filter_upwards [h.rep] with ω a1 hω
    obtain ⟨a2, -, a3⟩ := a1 hω
    rw [a2.strand p.1]
    unfold dl dn
    rw [a3]
  · filter_upwards [h.rep, h.good hk hb p.1] with ω a1 a2 hω
    obtain ⟨c1, c2⟩ := mem_snoc.1 hω
    have a3 := a2 c1 c2.1
    exact ⟨⟨_, _, _, _, (a1 c1).1⟩, c2, a3.reg, a3.pos⟩

theorem ct_cs {x₀ : ℝ} {l : List (ℝ × ℝ≥0)} {p : ℝ × ℝ≥0} {ω : HField}
    (ha : (ct k b x₀ (cs l) ω).available k (p.1, fun _ _ => (p.2 : ℝ≥0∞))) :
    ct k b x₀ (cs (l ++ [p])) ω = cut (ct k b x₀ (cs l) ω) k (p.1, fun _ _ => (p.2 : ℝ≥0∞)) := by
  rw [← ct_snoc ha]
  simp [cs]

theorem chart_cont {ρ : Side → List ℝ} {ω : HField} {c : SwitchState} {x : Mks} {G : ℂ → ℂ} {A : ℂ → ℝ}
    (hr : Rep k ρ ω c x G A) : ContinuousOn (fun z => c.chart (pt z)) IGBlueprint.H :=
  (OnePoint.continuous_coe.comp_continuousOn hr.conf.hol.continuousOn).congr fun z hz => hr.f z hz

/-- **The chart after a program of constant times.** -/
theorem chart_aem (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (l : List (ℝ × ℝ≥0)) :
    ∀ z ∈ IGBlueprint.H, AEMeasurable (fun ω => (ct k b x₀ (cs l) ω).chart (pt z)) (b.law.restrict (AV k b x₀ (cs l))) := by
  induction l using List.reverseRecOn with
  | nil => exact fun z _ => aemeasurable_const
  | append_singleton l p ih =>
    intro z hz
    obtain ⟨-, hac, hst, hgood⟩ := snoc_setup hk hb x₀ l p
    have h2 := unzip_aem hst (hgood.mono fun ω h => ⟨_, h.2.2⟩) p.2 hz
    have h3 := aemeasurable_at (F := fun ω z => (ct k b x₀ (cs l) ω).chart (pt z)) QuantumZipper.isOpen_H.measurableSet
      (hgood.mono fun ω h => by
        obtain ⟨⟨_, _, _, _, hr⟩, -⟩ := h
        exact chart_cont hr)
      (fun z hz => (ih z hz).mono_ac hac) h2
      (hgood.mono fun ω h => (conf_unzip h.2.2.1 h.2.1.2.2.1.le).maps hz)
    refine h3.congr (hgood.mono fun ω h => ?_)
    show (ct k b x₀ (cs l) ω).chart (pt (((ct k b x₀ (cs l) ω).strand k p.1).unzip p.2 z)) =
      (ct k b x₀ (cs (l ++ [p])) ω).chart (pt z)
    rw [ct_cs h.2.1, ← (h.2.2.1.unzip h.2.1.2.2.1.le).1 z hz]
    rfl

/-- **The tip after a program of constant times.** -/
theorem tip_aem (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (l : List (ℝ × ℝ≥0)) :
    AEMeasurable (fun ω => tip (ct k b x₀ (cs l) ω)) (b.law.restrict (AV k b x₀ (cs l))) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, p, rfl⟩
  · exact aemeasurable_const
  · rw [List.concat_eq_append]
    obtain ⟨-, hac, hst, hgood⟩ := snoc_setup hk hb x₀ l p
    have h3 := aemeasurable_at (F := fun ω z => (ct k b x₀ (cs l) ω).chart (pt z)) QuantumZipper.isOpen_H.measurableSet
      (hgood.mono fun ω h => by
        obtain ⟨⟨_, _, _, _, hr⟩, -⟩ := h
        exact chart_cont hr)
      (fun z hz => (chart_aem hk hb x₀ l z hz).mono_ac hac) ((measurable_η p.2).comp_aemeasurable hst)
      (hgood.mono fun ω h => h.2.1.2.2.2)
    refine h3.congr (hgood.mono fun ω h => ?_)
    obtain ⟨⟨_, _, _, _, hr⟩, ha, hg, -⟩ := h
    show (ct k b x₀ (cs l) ω).chart (pt (((ct k b x₀ (cs l) ω).strand k p.1).η p.2)) =
      tip (ct k b x₀ (cs (l ++ [p])) ω)
    have h5 := hr.tip_cut ha hg
    rw [ct_cs ha, h5]
    exact hr.f _ ha.2.2.2

theorem av_null (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (l : List (ℝ × ℝ≥0)) :
    NullMeasurableSet (AV k b x₀ (cs l)) b.law := by
  obtain ⟨ρ, ℓ, R, G, A, h⟩ := exists_pre hk hb x₀ (cs l) (valid_cs l)
  exact h.ms

/-- **A random point in the closure of the tips.** -/
theorem null_tips (hk : flowing k) (hb : b.valid) {A : Set ℝ} (hA : A.Countable) (hT : ratT.Countable) (φ : ℝ) {B : Set HField}
    (hB : NullMeasurableSet B b.law) {X : HField → Sph} (hX : AEMeasurable X (b.law.restrict B)) :
    NullMeasurableSet {ω | ω ∈ B ∧ X ω ∉ closure (Tips₁ k A ratT φ (SwitchState.start k b 0 ω))} b.law := by
  have := (countable_lists hA hT).to_subtype
  set 𝓑 := TopologicalSpace.countableBasis Sph with h𝓑
  have h1 : ∀ (L : List (ℝ × ℝ≥0)) {V : Set Sph}, IsOpen V → NullMeasurableSet {ω | ω ∈ AV k b 0 (cs L) ∧
      tip (ct k b 0 (cs L) ω) ∈ V} b.law := fun L V hV => by
    have h2 := (tip_aem hk hb 0 L).nullMeasurable hV.measurableSet
    have h3 := (nullMeasurableSet_restrict (av_null hk hb 0 L)).1 h2
    convert h3 using 1
    ext ω
    exact and_comm
  have h4 : ∀ {V : Set Sph}, IsOpen V → NullMeasurableSet {ω | ω ∈ B ∧ X ω ∈ V} b.law := fun {V} hV => by
    have h3 := (nullMeasurableSet_restrict hB).1 (hX.nullMeasurable hV.measurableSet)
    convert h3 using 1
    ext ω
    exact and_comm
  have e : {ω | ω ∈ B ∧ X ω ∉ closure (Tips₁ k A ratT φ (SwitchState.start k b 0 ω))} =
      ⋃ V ∈ 𝓑, ({ω | ω ∈ B ∧ X ω ∈ V} ∩ ⋂ q : {l : List (ℝ × ℝ≥0) | ∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT}, ⋂ (s : ℝ≥0) (_ : s ∈ ratT) (_ : φ ∈ A),
        {ω | ω ∈ AV k b 0 (cs ((φ, s) :: q.1)) ∧ tip (ct k b 0 (cs ((φ, s) :: q.1)) ω) ∈ V}ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, exists_prop]
    rw [(TopologicalSpace.isBasis_countableBasis Sph).mem_closure_iff]
    push Not
    constructor
    · rintro ⟨a1, V, a2, a3, a4⟩
      refine ⟨V, a2, ⟨a1, a3⟩, fun q s hs hφ hq hV => ?_⟩
      refine (Set.eq_empty_iff_forall_notMem.1 a4) _ ⟨hV, s, q.1, fun i hi => ?_, hq, rfl⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨hφ, hs⟩
      · exact q.2 i hi
    · rintro ⟨V, a2, ⟨a1, a3⟩, a4⟩
      refine ⟨a1, V, a2, a3, Set.eq_empty_iff_forall_notMem.2 ?_⟩
      rintro z ⟨hV, s, l, c1, c2, rfl⟩
      have c3 := c1 _ List.mem_cons_self
      exact a4 ⟨l, fun i hi => c1 i (List.mem_cons_of_mem _ hi)⟩ s c3.2 c3.1 c2 hV
  rw [e]
  refine NullMeasurableSet.biUnion (TopologicalSpace.countable_countableBasis Sph) fun V hV => ?_
  have hVo := TopologicalSpace.isOpen_of_mem_countableBasis hV
  refine (h4 hVo).inter (NullMeasurableSet.iInter fun q => ?_)
  refine NullMeasurableSet.biInter hT fun s _ => NullMeasurableSet.iInter fun _ => (h1 _ hVo).compl

end IGBlueprint.Lib.N42_3Fin
