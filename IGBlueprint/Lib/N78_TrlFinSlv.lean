import IGBlueprint.Lib.N78_TrlFinObs
import IGBlueprint.Lib.N78_1FinUqc

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 4737 to 4956, with text and names unchanged,
over the common words `N78_1FinWrd`. The chosen cut and
its crossing pair are measurable, from `CutUnique` and `CutCoding`. (`def CutUnique` is in `N78_1FinUqc`.) -/

section
/-! `CutExistsMeas`, `CutMeas` and `CrossingMeas` of the root of `trial_measurable` (node 78.1) from two new named parts,
the uniqueness of the chosen cut and crossing pair (`CutUnique`, deterministic) and a Borel coding of the relation which
they solve (`CutCoding`), and from the measurability of the prefix, of the auxiliaries and of the base event. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### The two new parts -/

/-- The clauses on the three numbers of the cut and on the crossing pair, with the stub as a free curve. -/
def Solves (o : OuterObservation) (x : DirectedPair) (t : Curve) (s : ℝ) (n : ℝ × ℝ × ℝ) (B : DirectedPair) : Prop :=
  let I : AnnularCut := ⟨o, t, s, n.1, n.2.1, n.2.2⟩
  I.marked ∧ I.separated ∧ I.stubMark ∧ crossProp I x B

/-- The relation is a projection of a Borel set, over the paths, the two auxiliary curves and the stub. -/
def CutCoding : Prop := ∀ (e : Exp) (δ : Decor), (∀ e, Measurable (δ e)) → ∀ s : ℝ,
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (G : Set ((Pairs × Curve) × Z))
    (dec : Z → (ℝ × ℝ × ℝ) × DirectedPair), MeasurableSet G ∧ Measurable dec ∧
    ∀ (w : Pairs) (t : Curve), w.1.1 ∈ properCurves → w.1.2 ∈ properCurves → t = orderedPrefix w.1.1 s →
      ∀ (n : ℝ × ℝ × ℝ) (B : DirectedPair),
        (∃ z, ((w, t), z) ∈ G ∧ dec z = (n, B)) ↔ Solves (obsG e δ w.1 w.2) w.1 t s n B

/-! ### Projections pulled back -/

theorem UM.preimage_aem {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → β} (hg : AEMeasurable g μ) {S : Set β} (hS : UM S) : NullMeasurableSet (g ⁻¹' S) μ := by
  have h : NullMeasurableSet (hg.mk g ⁻¹' S) μ :=
    (hS (μ.map (hg.mk g))).preimage ⟨hg.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩
  refine h.congr ?_
  filter_upwards [hg.ae_eq_mk] with a ha
  show (hg.mk g a ∈ S) = (g a ∈ S)
  rw [ha]

/-- A function which is the only solution of a relation coded by a Borel set is measurable. -/
theorem aem_of_coding {α Y Z β : Type} [MeasurableSpace α] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → Y} (hg : AEMeasurable g ν) {G : Set (Y × Z)} (hG : MeasurableSet G)
    {dec : Z → β} (hdec : Measurable dec) {T : Set α} (hT : NullMeasurableSet T ν) {f : α → β}
    (h : ∀ᵐ a ∂ν, a ∈ T → (∃ z, (g a, z) ∈ G) ∧ ∀ z, (g a, z) ∈ G → dec z = f a) :
    AEMeasurable f (ν.restrict T) := by
  refine NullMeasurable.aemeasurable fun V hV => ?_
  have hum : UM {y : Y | ∃ z, (y, z) ∈ G ∧ dec z ∈ V} :=
    um_ex (hG.inter ((hdec hV).preimage measurable_snd))
  have h1 : NullMeasurableSet (g ⁻¹' {y : Y | ∃ z, (y, z) ∈ G ∧ dec z ∈ V}) (ν.restrict T) :=
    (UM.preimage_aem hg hum).mono_ac Measure.restrict_le_self.absolutelyContinuous
  refine h1.congr ?_
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem₀ hT] with a ha haT
  obtain ⟨⟨z, hz⟩, huniq⟩ := ha haT
  apply propext
  show (∃ z, (g a, z) ∈ G ∧ dec z ∈ V) ↔ f a ∈ V
  constructor
  · rintro ⟨z', hz', hV'⟩
    rwa [huniq z' hz'] at hV'
  · intro hfa
    exact ⟨z, hz, by rwa [huniq z hz]⟩

/-! ### The three conclusions -/

theorem qmp_fst {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)}
    (s : Setting p P e κ) :
    Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) (P ⊗ₘ κ) P := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  refine ⟨measurable_fst, ?_⟩
  rw [show (P ⊗ₘ κ).map Prod.fst = P from Measure.fst_compProd P κ]

/-- The paths, the two auxiliaries and the stub. -/
theorem aem_data (hA : AuxMeas) (hP : PrefixMeas) {p : PairParameters} {P : Measure DirectedPair} {e : Exp}
    {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) (t : ℝ) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      (((q.1, aux e q.1 q.2), orderedPrefix q.1.1 t) : Pairs × Curve)) (P ⊗ₘ κ) := by
  have h1 : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => orderedPrefix q.1.1 t) (P ⊗ₘ κ) :=
    (hP p P s.good s.resampling t).1.comp_quasiMeasurePreserving (qmp_fst s)
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2) (P ⊗ₘ κ) :=
    aemeasurable_pi_iff.2 fun j => hA p P e κ s j
  exact (measurable_fst.aemeasurable.prodMk haux).prodMk h1

theorem cutExistsMeas_of (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) : CutExistsMeas := by
  intro p P e κ s δ hδ u _ k
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  obtain ⟨Z, _, _, G, dec, hG, _, hGS⟩ := hC e δ hδ (u - (k : ℝ))
  have hum : UM {y : Pairs × Curve | ∃ z, (y, z) ∈ G} := um_ex hG
  refine (UM.preimage_aem (aem_data hA hP s (u - (k : ℝ))) hum).congr ?_
  filter_upwards [(qmp_fst s).ae s.resampling.2.1] with q hq
  apply propext
  show (∃ z, (((q.1, aux e q.1 q.2), orderedPrefix q.1.1 (u - (k : ℝ))), z) ∈ G) ↔
    ∃ I, cutProp (obs e δ q.1 q.2) q.1 (u - (k : ℝ)) I
  have key := hGS (q.1, aux e q.1 q.2) (orderedPrefix q.1.1 (u - (k : ℝ))) hq.1 hq.2 rfl
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2, h3, h4⟩ := (key (dec z).1 (dec z).2).1 ⟨z, hz, rfl⟩
    exact ⟨_, rfl, rfl, rfl, h1, h2, h3, _, h4⟩
  · rintro ⟨⟨o, t, r, a, b, c⟩, ho, ht, hr, h1, h2, h3, B, h4⟩
    change o = obs e δ q.1 q.2 at ho
    change t = orderedPrefix q.1.1 (u - (k : ℝ)) at ht
    change r = u - (k : ℝ) at hr
    subst o
    subst t
    subst r
    obtain ⟨z, hz, _⟩ := (key (a, b, c) B).2 ⟨h1, h2, h3, h4⟩
    exact ⟨z, hz⟩

/-- The three numbers and the crossing pair of the selected cut are measurable where the success conditions hold. -/
theorem aem_solution (hU : CutUnique) (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) (hB : BaseMeas)
    {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)}
    (s : Setting p P e κ) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (u : ℝ) (hu : SingleTips P u) (k : ℕ) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      (((cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).modulus, (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).driver,
          (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).force),
        Classical.epsilon (crossProp (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))) q.1)))
      ((P ⊗ₘ κ).restrict ({q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q})) := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  obtain ⟨Z, _, _, G, dec, hG, hdec, hGS⟩ := hC e δ hδ (u - (k : ℝ))
  have hgood : CutGoodMeas := cutGoodMeas_of hA hP (cutExistsMeas_of hC hA hP)
  refine aem_of_coding (aem_data hA hP s (u - (k : ℝ))) hG hdec
    ((hB p P e κ s).inter (hgood p P e κ s δ hδ u hu k)) (Eventually.of_forall fun q hq => ?_)
  obtain ⟨hbase, _, hcg⟩ := hq
  have hx1 : q.1.1 ∈ properCurves := hbase.1
  have hx2 : q.1.2 ∈ properCurves := hbase.2.1
  set o := obs e δ q.1 q.2 with ho
  set t := u - (k : ℝ) with ht
  have key := hGS (q.1, aux e q.1 q.2) (orderedPrefix q.1.1 t) hx1 hx2 rfl
  have hex : ∃ I, cutProp o q.1 t I := hcg.2.2.1
  have hI : cutProp o q.1 t (cut o q.1 t) := Classical.epsilon_spec hex
  have hBex : ∃ B, crossProp (cut o q.1 t) q.1 B := hI.2.2.2.2.2.2
  have hBs : crossProp (cut o q.1 t) q.1 (Classical.epsilon (crossProp (cut o q.1 t) q.1)) :=
    Classical.epsilon_spec hBex
  -- every coded solution is the chosen one
  have uniq : ∀ z, (((q.1, aux e q.1 q.2), orderedPrefix q.1.1 t), z) ∈ G →
      dec z = (((cut o q.1 t).modulus, (cut o q.1 t).driver, (cut o q.1 t).force),
        Classical.epsilon (crossProp (cut o q.1 t) q.1)) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := (key (dec z).1 (dec z).2).1 ⟨z, hz, rfl⟩
    have hI' : cutProp o q.1 t ⟨o, orderedPrefix q.1.1 t, t, (dec z).1.1, (dec z).1.2.1, (dec z).1.2.2⟩ :=
      ⟨rfl, rfl, rfl, h1, h2, h3, _, h4⟩
    obtain ⟨e1, e2⟩ := hU o q.1 t hx1 hx2 hcg _ _ _ _ hI' hI h4 hBs
    refine Prod.ext ?_ e2
    rw [← e1]
  refine ⟨?_, uniq⟩
  have hsol : Solves (obsG e δ q.1 (aux e q.1 q.2)) q.1 (orderedPrefix q.1.1 t) t
      ((cut o q.1 t).modulus, (cut o q.1 t).driver, (cut o q.1 t).force)
      (Classical.epsilon (crossProp (cut o q.1 t) q.1)) := by
    have heta : (⟨obsG e δ q.1 (aux e q.1 q.2), orderedPrefix q.1.1 t, t, (cut o q.1 t).modulus,
        (cut o q.1 t).driver, (cut o q.1 t).force⟩ : AnnularCut) = cut o q.1 t := by
      obtain ⟨h1, h2, h3, _⟩ := hI
      rw [← obs_eq, ← ho]
      generalize cut o q.1 t = I at h1 h2 h3 ⊢
      cases I
      simp only at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    obtain ⟨_, _, _, h4, h5, h6, _⟩ := hI
    unfold Solves
    simp only
    rw [heta]
    exact ⟨h4, h5, h6, hBs⟩
  obtain ⟨z, hz, _⟩ := (key _ _).2 hsol
  exact ⟨z, hz⟩

theorem crossingMeas_of (hU : CutUnique) (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) (hB : BaseMeas) :
    CrossingMeas := by
  intro p P e κ s δ hδ u hu k
  exact (aem_solution hU hC hA hP hB s δ hδ u hu k).snd

theorem cutMeas_of (hU : CutUnique) (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) (hB : BaseMeas) :
    CutMeas := by
  intro p P e κ s δ hδ u hu k
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  set t := u - (k : ℝ) with ht
  have hgood : CutGoodMeas := cutGoodMeas_of hA hP (cutExistsMeas_of hC hA hP)
  have hT : NullMeasurableSet ({q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}) (P ⊗ₘ κ) :=
    (hB p P e κ s).inter (hgood p P e κ s δ hδ u hu k)
  set ν := (P ⊗ₘ κ).restrict ({q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}) with hν
  have hn := (aem_solution hU hC hA hP hB s δ hδ u hu k).fst
  have hdata := (aem_data hA hP s t).restrict (s := {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} ∩
    {q | GoodAt e δ u k q})
  have hobs : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => obs e δ q.1 q.2) ν := by
    have h := (m_obs e δ hδ).comp_aemeasurable hdata.fst
    exact h
  have mk : Measurable fun a : (OuterObservation × Curve) × (ℝ × ℝ × ℝ) =>
      (⟨a.1.1, a.1.2, t, a.2.1, a.2.2.1, a.2.2.2⟩ : AnnularCut) :=
    measurable_comap_iff.2 (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_const.prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))))
  have h := mk.comp_aemeasurable ((hobs.prodMk hdata.snd).prodMk hn)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem₀ hT] with q hq
  obtain ⟨_, _, hcg⟩ := hq
  have hI : cutProp (obs e δ q.1 q.2) q.1 t (cut (obs e δ q.1 q.2) q.1 t) := Classical.epsilon_spec hcg.2.2.1
  obtain ⟨h1, h2, h3, _⟩ := hI
  show (⟨obs e δ q.1 q.2, orderedPrefix q.1.1 t, t, (cut (obs e δ q.1 q.2) q.1 t).modulus,
      (cut (obs e δ q.1 q.2) q.1 t).driver, (cut (obs e δ q.1 q.2) q.1 t).force⟩ : AnnularCut) =
    cut (obs e δ q.1 q.2) q.1 t
  rw [← h2]
  generalize cut (obs e δ q.1 q.2) q.1 t = I at h1 h2 h3 ⊢
  cases I
  simp only at h1 h3 ⊢
  rw [h1, h3]


end IGBlueprint.E3
end
