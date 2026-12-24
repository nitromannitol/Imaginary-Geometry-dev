import IGBlueprint.Lib.N77_3FinFib
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 77.3: the charts of the retained paths form a Borel relation

`Charts` is the set of pairs of two retained paths and a map of the closed half-plane which is a chart of their domain.
It is a Borel set (`charts_meas`). `charts_dom`, `dom_charts`: its points are the charts `Dom`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine kor_shut kor_zero kor_pole kor_half)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N8_1Fin (fold continuous_fold fold_mem fold_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The closed half-plane as a space. -/
abbrev HP : Type := ↥(closure half)

/-- The maps of the closed half-plane. -/
abbrev Maps : Type := C(HP, Sph)

instance : MeasurableSpace Maps := borel _
instance : BorelSpace Maps := ⟨rfl⟩
instance : CompactSpace HP := isCompact_iff_compactSpace.1 half_compact
instance : PolishSpace Maps := inferInstance

/-- The fold as a map to the closed half-plane. -/
def foldK (p : Sph) : HP := ⟨fold p, fold_mem p⟩

theorem foldK_cont : Continuous foldK := continuous_fold.subtype_mk _

/-- The map of the sphere given by a map of the closed half-plane. -/
def ext (g : Maps) : SphereMap := fun p => g (foldK p)

theorem ext_cont (g : Maps) : Continuous (ext g) := g.continuous.comp foldK_cont

theorem ext_eq (g : Maps) {p : Sph} (hp : p ∈ closure half) : ext g p = g ⟨p, hp⟩ :=
  congrArg g (Subtype.ext (fold_eq hp))

namespace Sup

/-! ### Countable reductions -/

section Count

variable {P X : Type} [MeasurableSpace P] [TopologicalSpace X] [SecondCountableTopology X] {Φ : P → X → ℝ≥0∞} {Q : Set X}

theorem exists_dense (hQ : Q.Nonempty) : ∃ d : ℕ → X, (∀ i, d i ∈ Q) ∧ Q ⊆ closure (range d) := by
  have : Nonempty Q := hQ.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Q
  refine ⟨fun i => d i, fun i => (d i).2, fun x hx => ?_⟩
  have h1 := image_closure_subset_closure_image (f := (Subtype.val : Q → X)) (s := range d) continuous_subtype_val
  rw [hd.closure_eq, ← range_comp] at h1
  exact h1 ⟨⟨x, hx⟩, mem_univ _, rfl⟩

/-- Positivity on a compact set. -/
theorem meas_pos (hQ : IsCompact Q) (hm : ∀ x, Measurable fun p => Φ p x) (hc : ∀ p, Continuous (Φ p)) :
    MeasurableSet {p | ∀ x ∈ Q, 0 < Φ p x} := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨d, h1, h2⟩ := exists_dense hne
  have e : {p | ∀ x ∈ Q, 0 < Φ p x} = ⋃ n : ℕ, ⋂ i : ℕ, {p | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Φ p (d i)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨x₀, hx₀, hmin⟩ := hQ.exists_isMinOn hne (hc p).continuousOn
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (h x₀ hx₀).ne'
      refine ⟨n, fun i => ?_⟩
      calc ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
        _ ≤ Φ p x₀ := hn.le
        _ ≤ _ := hmin (h1 i)
    · rintro ⟨n, hn⟩ x hx
      have h3 : closure (range d) ⊆ {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Φ p x} :=
        closure_minimal (by rintro _ ⟨i, rfl⟩; exact hn i) (isClosed_le continuous_const (hc p))
      exact lt_of_lt_of_le (ENNReal.inv_pos.2 (by finiteness)) (h3 (h2 hx))
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => measurableSet_le measurable_const (hm _)

/-- Vanishing on a set. -/
theorem meas_zero (hm : ∀ x, Measurable fun p => Φ p x) (hc : ∀ p, Continuous (Φ p)) :
    MeasurableSet {p | ∀ x ∈ Q, Φ p x = 0} := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨d, h1, h2⟩ := exists_dense hne
  have e : {p | ∀ x ∈ Q, Φ p x = 0} = ⋂ i : ℕ, {p | Φ p (d i) = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h i => h _ (h1 i), fun h x hx => ?_⟩
    exact (closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i) (isClosed_eq (hc p) continuous_const)
      : closure (range d) ⊆ {x | Φ p x = 0}) (h2 hx)
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hm _) measurable_const

end Count

/-- The distance to a path. -/
theorem trace_dist (c : Curve) (p : Sph) : infEDist p c.trace = ⨅ q : ℚ, infEDist p {c.run (min 1 (max 0 (q : ℝ)))} := by
  have hcl : c.trace = closure (range fun q : ℚ => c.run (min 1 (max 0 (q : ℝ)))) := by
    refine subset_antisymm ?_ (closure_minimal ?_ (trace_shut c))
    · rintro _ ⟨s, hs, rfl⟩
      have h1 : Continuous fun x : ℝ => c.run (min 1 (max 0 x)) := (N17_2Window.continuous_run c).comp (by fun_prop)
      have h2 := h1.range_subset_closure_image_dense Rat.isDenseEmbedding_coe_real.dense
      have h3 : c.run s ∈ range fun x : ℝ => c.run (min 1 (max 0 x)) :=
        ⟨s, by simp only; rw [max_eq_right hs.1, min_eq_right hs.2]⟩
      have := h2 h3
      rwa [← range_comp] at this
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, rfl⟩
  rw [hcl, infEDist_closure]
  rw [show (range fun q : ℚ => c.run (min 1 (max 0 (q : ℝ)))) = ⋃ q : ℚ, {c.run (min 1 (max 0 (q : ℝ)))} by
    ext x; simp [eq_comm]]
  exact infEDist_iUnion _ _

/-- The distance to the complement of the domain. -/
def gapE (z : Curve × Curve) (p : Sph) : ℝ≥0∞ := infEDist p halfᶜ ⊓ (infEDist p z.1.trace ⊓ infEDist p z.2.trace)

theorem gapE_eq (z : Curve × Curve) (p : Sph) : gapE z p = infEDist p (halfᶜ ∪ kept z) := by
  unfold gapE kept
  rw [infEDist_union, infEDist_union]

theorem gapE_cont (z : Curve × Curve) : Continuous (gapE z) := by
  rw [show gapE z = fun p => infEDist p (halfᶜ ∪ kept z) from funext (gapE_eq z)]
  exact continuous_infEDist

theorem gapE_pos {z : Curve × Curve} {p : Sph} : 0 < gapE z p ↔ p ∈ half \ kept z := by
  have hc : IsClosed (halfᶜ ∪ kept z) := N17_2Far.isOpen_half.isClosed_compl.union (kept_closed z)
  rw [gapE_eq, pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero, hc.closure_eq]
  simp [not_or]

theorem trace_meas : Measurable fun x : Curve × Sph => infEDist x.2 x.1.trace := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  simp_rw [trace_dist, infEDist_singleton]
  refine Measurable.iInf fun q => ?_
  exact measurable_snd.edist ((N1_1.measurable_run _).comp measurable_fst)

theorem gap1_meas : Measurable fun x : (Curve × Curve) × Sph => infEDist x.2 (halfᶜ : Set Sph) := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun p : Sph => infEDist p (halfᶜ : Set Sph) := continuous_infEDist.measurable
  exact h.comp measurable_snd

theorem swp1 {F : Curve × Sph → ℝ≥0∞} (hF : Measurable F) : Measurable fun x : (Curve × Curve) × Sph => F (x.1.1, x.2) :=
  have h : Measurable fun x : (Curve × Curve) × Sph => ((x.1.1, x.2) : Curve × Sph) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  hF.comp h

theorem swp2 {F : Curve × Sph → ℝ≥0∞} (hF : Measurable F) : Measurable fun x : (Curve × Curve) × Sph => F (x.1.2, x.2) :=
  have h : Measurable fun x : (Curve × Curve) × Sph => ((x.1.2, x.2) : Curve × Sph) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  hF.comp h

theorem gap2_meas : Measurable fun x : (Curve × Curve) × Sph => infEDist x.2 x.1.1.trace :=
  swp1 (F := fun x => infEDist x.2 x.1.trace) trace_meas

theorem gap3_meas : Measurable fun x : (Curve × Curve) × Sph => infEDist x.2 x.1.2.trace :=
  swp2 (F := fun x => infEDist x.2 x.1.trace) trace_meas

theorem gapE_meas : Measurable fun x : (Curve × Curve) × Sph => gapE x.1 x.2 := by
  have h := gap1_meas.inf (gap2_meas.inf gap3_meas)
  exact h

/-! ### Holomorphic maps -/

/-- The maps into the open half-plane. -/
def Up : Set Maps := {g | ∀ x : HP, x.1 ∈ half → g x ∈ half}

/-- The holomorphic ones. -/
def Hol : Set Maps := {g | g ∈ Up ∧ DifferentiableOn ℂ (localCoord (ext g)) H}

theorem hol_closed : Hol = Up ∩ closure Hol := by
  refine subset_antisymm (fun g hg => ⟨hg.1, subset_closure hg⟩) fun g hg => ⟨hg.1, ?_⟩
  have hne : (𝓝[Hol] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hg.2
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := 𝓝[Hol] g) (F := fun f : Maps => localCoord (ext f)) ?_
    (by filter_upwards [self_mem_nhdsWithin] with f hf using hf.2) N1_1.isOpen_H
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hzc : pt z ∈ closure half := subset_closure (mem_half.2 hz)
  have h1 : Tendsto (fun y : Maps × ℂ => localCoord (ext y.1) y.2) (𝓝[Hol] g ×ˢ 𝓝[H] z) (𝓝 (localCoord (ext g) z)) := by
    have h2 : Continuous fun y : Maps × ℂ => ext y.1 (pt y.2) := by
      show Continuous fun y : Maps × ℂ => y.1 (foldK (pt y.2))
      exact ContinuousEval.continuous_eval.comp (continuous_fst.prodMk (foldK_cont.comp (OnePoint.continuous_coe.comp continuous_snd)))
    have h3 : ext g (pt z) ≠ pole := fun e => by
      have := hg.1 ⟨pt z, hzc⟩ (mem_half.2 hz)
      rw [← ext_eq g hzc, e] at this
      exact N17_2Comp.pole_not_mem_half this
    have h4 : Tendsto (fun y : Maps × ℂ => ext y.1 (pt y.2)) (𝓝[Hol] g ×ˢ 𝓝[H] z) (𝓝 (ext g (pt z))) :=
      (h2.tendsto (g, z)).mono_left (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    exact (N4_5.continuousAt_value h3).tendsto.comp h4
  have h5 : Tendsto (fun y : Maps × ℂ => localCoord (ext g) y.2) (𝓝[Hol] g ×ˢ 𝓝[H] z) (𝓝 (localCoord (ext g) z)) := by
    have h3 : ext g (pt z) ≠ pole := fun e => by
      have := hg.1 ⟨pt z, hzc⟩ (mem_half.2 hz)
      rw [← ext_eq g hzc, e] at this
      exact N17_2Comp.pole_not_mem_half this
    have h6 : ContinuousAt (localCoord (ext g)) z :=
      ContinuousAt.comp (f := fun w : ℂ => ext g (pt w)) (N4_5.continuousAt_value h3)
        ((ext_cont g).comp OnePoint.continuous_coe).continuousAt
    exact (h6.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_snd
  exact (h5.prodMk_nhds h1).mono_right (nhds_le_uniformity _)

theorem up_meas : MeasurableSet Up := by
  have h1 : ∀ n : ℕ, IsCompact {x : HP | ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x.1 halfᶜ} := fun n =>
    (isClosed_le continuous_const (continuous_infEDist.comp continuous_subtype_val)).isCompact
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have e : Up = ⋂ n : ℕ, {g : Maps | ∀ x ∈ {x : HP | ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x.1 halfᶜ}, 0 < infEDist (g x) halfᶜ} := by
    have hpos : ∀ p : Sph, 0 < infEDist p halfᶜ ↔ p ∈ half := fun p => by
      rw [pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero, N17_2Far.isOpen_half.isClosed_compl.closure_eq]
      simp
    ext g
    simp only [mem_iInter, mem_ofPred_eq, hpos]
    constructor
    · intro h n x hx
      exact h x ((hpos _).1 (lt_of_lt_of_le (ENNReal.inv_pos.2 (by finiteness)) hx))
    · intro h x hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt ((hpos _).2 hx).ne'
      exact h n x ((ENNReal.inv_le_inv.2 le_self_add).trans hn.le)
  rw [e]
  refine MeasurableSet.iInter fun n => meas_pos (h1 n) (fun x => ?_) fun g => continuous_infEDist.comp g.continuous
  exact (continuous_infEDist.comp (continuous_eval_const x)).measurable

theorem hol_meas : MeasurableSet Hol := by
  rw [hol_closed]; exact up_meas.inter isClosed_closure.measurableSet

end Sup

open Sup

/-- **The charts of the retained paths**, as maps of the closed half-plane. -/
def Charts : Set ((Curve × Curve) × Maps) :=
  {x | x.1.1.finish ∈ half ∧ x.1.2.finish ∈ half ∧ x.2 ⟨pt 0, pt_zero_mem⟩ = x.1.1.finish ∧
    x.2 ⟨pole, pole_mem⟩ = x.1.2.finish ∧ x.2 ∈ Hol ∧ (∀ p : HP, p.1 ∈ half → x.2 p ∈ half \ kept x.1) ∧
    (∀ p : HP, p.1 ∉ half → x.2 p ∉ half \ kept x.1) ∧ (∀ p r : HP, p.1 ∈ half → r.1 ∈ half → x.2 p = x.2 r → p = r) ∧
    ∀ p : HP, (x.2 p = x.2 ⟨pt 0, pt_zero_mem⟩ → p.1 = pt 0) ∧ (x.2 p = x.2 ⟨pole, pole_mem⟩ → p.1 = pole)}

/-- The points of the relation are charts. -/
theorem charts_dom {z : Curve × Curve} {g : Maps} (h : (z, g) ∈ Charts) : Dom z (ext g) := by
  obtain ⟨t1, t2, e0, e1, ⟨-, hd⟩, hin, hout, hinj, hs⟩ := h
  have hcl : ∀ {p : Sph}, p ∈ half → p ∈ closure half := fun h => subset_closure h
  have hsem : Sem (ext g) := by
    refine ⟨(ext_cont g).continuousOn, fun p hp q hq e => ?_, fun p hp => ?_, hd⟩
    · rw [ext_eq g (hcl hp), ext_eq g (hcl hq)] at e
      exact congrArg Subtype.val (hinj _ _ hp hq e)
    · rw [ext_eq g (hcl hp)]; exact (hin _ hp).1
  have a0 : ext g (pt 0) = z.1.finish := by rw [ext_eq g pt_zero_mem]; exact e0
  have a1 : ext g pole = z.2.finish := by rw [ext_eq g pole_mem]; exact e1
  refine ⟨⟨hsem, ?_, ?_⟩, ?_, a0, a1⟩
  · rintro p (rfl | rfl | h)
    · rw [a0]; exact kor_half t1
    · rw [a1]; exact kor_half t2
    · exact kor_half (hsem.up h)
  · rintro p hp q (rfl | rfl | h) e
    · refine (hs ⟨p, hp⟩).1 ?_
      rw [← ext_eq g hp, ← ext_eq g pt_zero_mem]; exact e
    · refine (hs ⟨p, hp⟩).2 ?_
      rw [← ext_eq g hp, ← ext_eq g pole_mem]; exact e
    · have hph : p ∈ half := by
        by_contra hn
        refine hout ⟨p, hp⟩ hn ?_
        rw [← ext_eq g hp, e, ext_eq g (hcl h)]
        exact hin _ h
      exact hsem.injh hph h e
  · obtain ⟨x₀, hx₀⟩ : (half : Set Sph).Nonempty := ⟨pt Complex.I, mem_half.2 (by simp)⟩
    have hsub : ext g '' half ⊆ half \ kept z := by
      rintro _ ⟨p, hp, rfl⟩
      rw [ext_eq g (hcl hp)]; exact hin _ hp
    have hpc : IsPreconnected (ext g '' half) := N6_4Fin.half_conn.image _ (ext_cont g).continuousOn
    refine ⟨ext g x₀, hsub ⟨x₀, hx₀, rfl⟩, subset_antisymm (hpc.subset_connectedComponentIn ⟨x₀, hx₀, rfl⟩ hsub) ?_⟩
    set C := connectedComponentIn (half \ kept z) (ext g x₀)
    have hCs : C ⊆ half \ kept z := connectedComponentIn_subset _ _
    have ho : IsOpen (ext g '' half) := (sem_cht hsem).1.1.2.1.1
    have hcs : IsClosed (ext g '' closure half) := (half_compact.image (ext_cont g)).isClosed
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hcs.isOpen_compl ?_ ?_
      ⟨ext g x₀, mem_connectedComponentIn (hsub ⟨x₀, hx₀, rfl⟩), x₀, hx₀, rfl⟩
    · exact disjoint_left.2 fun p h1 h2 => h2 (image_mono subset_closure h1)
    · intro p hp
      by_cases h : p ∈ ext g '' closure half
      · obtain ⟨y, hy, rfl⟩ := h
        refine .inl ⟨y, ?_, rfl⟩
        by_contra hn
        refine hout ⟨y, hy⟩ hn ?_
        rw [← ext_eq g hy]; exact hCs hp
      · exact .inr h

/-- The restriction of a map which is continuous on the closed half-plane. -/
def res (ψ : SphereMap) (h : ContinuousOn ψ (closure half)) : Maps := ⟨fun p => ψ p.1, h.comp_continuous continuous_subtype_val fun p => p.2⟩

/-- The charts are points of the relation. -/
theorem dom_charts {z : Curve × Curve} {ψ : SphereMap} (h : Dom z ψ) (t1 : z.1.finish ∈ half) (t2 : z.2.finish ∈ half) :
    (z, res ψ h.fine.cont) ∈ Charts := by
  have hψ := h.fine
  refine ⟨t1, t2, h.zero, h.inf, ⟨fun x hx => hψ.up hx, hψ.diff.congr fun w hw => ?_⟩, fun p hp => h.sub ⟨p.1, hp, rfl⟩,
    fun p hp hm => hp (fine_up hψ h.comp p.2 hm), fun p r hp hr e => Subtype.ext (hψ.injh hp hr e),
    fun p => ⟨fun e => hψ.sg p.1 p.2 _ kor_zero e, fun e => hψ.sg p.1 p.2 _ kor_pole e⟩⟩
  have hc : pt w ∈ closure half := subset_closure (mem_half.2 hw)
  show value (ext _ (pt w)) = value (ψ (pt w))
  rw [ext_eq _ hc]; rfl


end IGBlueprint.Lib.N77_3Fin
