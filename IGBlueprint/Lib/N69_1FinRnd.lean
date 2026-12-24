import IGBlueprint.Lib.N69_1FinPar
import IGBlueprint.Lib.N77_3FinSel

/-!
# Node 69.1: `GapGood` in a random chart

`meas_fresh`: the charts whose image contains a compact set form a measurable set. **`good_prod`**: for a measurable family of charts and an independent
critical field, `GapGood` holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (Charts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

variable {K : ℝ} {D : HitBook} {Y : Type} [MeasurableSpace Y] {F : Y → SphereMap}

/-- The compact exhaustion of the half-plane. -/
def Kx (n : ℕ) : Set Sph := {p | ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist p (halfᶜ : Set Sph)}

theorem kx_cpt (n : ℕ) : IsCompact (Kx n) := (isClosed_le continuous_const continuous_infEDist).isCompact

theorem kx_half (n : ℕ) : Kx n ⊆ half := fun p hp => N77_3Fin.Sup.half_pos.1 (lt_of_lt_of_le (ENNReal.inv_pos.2 (by finiteness)) hp)

theorem kx_mono {m n : ℕ} (h : m ≤ n) : Kx m ⊆ Kx n := fun p hp => by
  refine le_trans (ENNReal.inv_le_inv.2 ?_) hp
  gcongr

theorem kx_cover {S : Set Sph} (hS : IsCompact S) (h : S ⊆ half) : ∃ n, S ⊆ Kx n := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨p, hp, hm⟩ := hS.exists_isMinOn hne (continuous_infEDist (s := (halfᶜ : Set Sph))).continuousOn
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (N77_3Fin.Sup.half_pos.2 (h hp)).ne'
  exact ⟨n, fun q hq => ((ENNReal.inv_le_inv.2 le_self_add).trans hn.le).trans (hm hq)⟩

theorem meas_img (hF : Charts F) (n : ℕ) (t : Sph) : Measurable fun y => infEDist t (F y '' Kx n) := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  rcases (Kx n).eq_empty_or_nonempty with h | h
  · simp only [h, image_empty, infEDist_empty]; exact measurable_const
  obtain ⟨d, h1, h2⟩ := N77_3Fin.Sup.exists_dense h
  have e : ∀ y, infEDist t (F y '' Kx n) = ⨅ i, edist t (F y (d i)) := fun y => by
    have h3 : F y '' Kx n ⊆ closure (range fun i => F y (d i)) := by
      rintro _ ⟨p, hp, rfl⟩
      have hc := (hF.cont y).mono (kx_half n) p hp
      have h4 : p ∈ closure (range d) := h2 hp
      have h5 := (hc.mono (show range d ⊆ Kx n by rintro _ ⟨i, rfl⟩; exact h1 i)).mem_closure_image h4
      rwa [← range_comp] at h5
    refine le_antisymm (le_iInf fun i => infEDist_le_edist_of_mem ⟨_, h1 i, rfl⟩) ?_
    refine le_trans ?_ (infEDist_anti h3)
    rw [infEDist_closure]
    refine le_infEDist.2 ?_
    rintro _ ⟨i, rfl⟩; exact iInf_le _ i
  simp only [e]
  refine Measurable.iInf fun i => ?_
  obtain ⟨z, hz, e1⟩ := kx_half n (h1 i)
  have := hF.meas ⟨z, hz⟩
  rw [← e1]
  exact measurable_const.edist this

/-- **The charts whose image contains a compact set.** -/
theorem meas_fresh (hF : Charts F) {T : Set Sph} (hT : IsCompact T) :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ y, Chart (F y) → (y ∈ S ↔ T ⊆ F y '' half) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨univ, MeasurableSet.univ, fun y _ => by simp⟩
  obtain ⟨t, h1, h2⟩ := N77_3Fin.Sup.exists_dense hne
  refine ⟨⋃ n, ⋂ i, {y | infEDist (t i) (F y '' Kx n) = 0}, MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (meas_img hF n _) measurable_const, fun y hy => ?_⟩
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have hc : IsClosed (F y '' Kx n) := ((kx_cpt n).image_of_continuousOn ((hF.cont y).mono (kx_half n))).isClosed
    refine (h2.trans (closure_minimal ?_ hc)).trans (image_mono (kx_half n))
    rintro _ ⟨i, rfl⟩
    rw [← hc.closure_eq]; exact mem_closure_iff_infEDist_zero.2 (hn i)
  · intro h
    have hcl : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
    have hS : IsCompact (closure half ∩ F y ⁻¹' T) := hcl.of_isClosed_subset (hy.cont.preimage_isClosed_of_isClosed isClosed_closure hT.isClosed) inter_subset_left
    obtain ⟨n, hn⟩ := kx_cover hS fun p hp => by
      by_contra h3; exact hy.off p ⟨hp.1, h3⟩ (h hp.2)
    refine ⟨n, fun i => ?_⟩
    obtain ⟨p, hp, e⟩ := h (h1 i)
    rw [← e]
    exact infEDist_zero_of_mem ⟨p, hn ⟨subset_closure hp, by show F y p ∈ T; rw [e]; exact h1 i⟩, rfl⟩

/-- Rational times suffice. -/
theorem trace_iff {c : Curve} {A : Set Sph} (hA : IsClosed A) : c.trace ⊆ A ↔ ∀ q : ℚ, c.run (min 1 (max 0 (q : ℝ))) ∈ A := by
  constructor
  · exact fun h q => h ⟨_, ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, rfl⟩
  · intro h p hp
    have h1 := N77_3Fin.Sup.trace_dist c p
    rw [infEDist_zero_of_mem hp] at h1
    rw [← hA.closure_eq, mem_closure_iff_infEDist_zero]
    refine le_antisymm (h1.symm ▸ le_iInf fun q => infEDist_anti (singleton_subset_iff.2 (h q))) zero_le

theorem fresh_set (hF : Charts F) (q : HitProgram) : ∃ S : Set Y, MeasurableSet S ∧ ∀ y, Chart (F y) → (y ∈ S ↔ q ∈ Fresh D (F y)) := by
  by_cases h0 : q ∈ HitProgram.dictionary D
  swap
  · exact ⟨∅, MeasurableSet.empty, fun y _ => ⟨fun h => h.elim, fun h => h0 h.1⟩⟩
  by_cases h1 : q = held 3
  · exact ⟨univ, MeasurableSet.univ, fun y _ => ⟨fun _ => ⟨h0, Or.inl h1⟩, fun _ => mem_univ _⟩⟩
  by_cases h2 : ∃ i l, q.tests = ((3 : ℝ), i) :: l
  · obtain ⟨i, l, e⟩ := h2
    obtain ⟨S, hS, h3⟩ := meas_fresh hF (N47_4Fin.isClosed_test D i).isCompact
    refine ⟨S, hS, fun y hy => (h3 y hy).trans ⟨fun h => ⟨h0, Or.inr ⟨i, l, e, h⟩⟩, fun h => ?_⟩⟩
    obtain ⟨-, h4 | ⟨j, l', e', h4⟩⟩ := h
    · exact absurd h4 h1
    · rw [e] at e'
      have : i = j := (Prod.ext_iff.1 (List.cons.inj e').1).2
      exact this ▸ h4
  · exact ⟨∅, MeasurableSet.empty, fun y _ => ⟨fun h => h.elim, fun h => (h.2.elim h1 fun ⟨i, l, e, _⟩ => h2 ⟨i, l, e⟩).elim⟩⟩

/-- An event of the product with full fibres is full. -/
theorem prod_full {ν : Measure Y} {μ : Measure HField} [SFinite ν] [SFinite μ] {S : Set (Y × HField)} (hS : NullMeasurableSet S (ν.prod μ))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (y, x) ∈ S) : ∀ᵐ p ∂ν.prod μ, p ∈ S := by
  obtain ⟨M, -, hM, hME⟩ := hS.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ p ∂ν.prod μ, (p ∈ M ↔ p ∈ S) := hME.mono fun p hp => iff_of_eq hp
  have h2 : ∀ᵐ p ∂ν.prod μ, p ∈ M := by
    refine (Measure.measure_prod_null hM.compl).2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod h1, h] with y a b
    filter_upwards [a, b] with x a b using a.2 b
  filter_upwards [h1, h2] with p a b using a.1 b

theorem meas_chordG (K : ℝ) : Measurable (chordG K) :=
  (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp (N47_2FinLaw.meas_joint _)

theorem comp2 {ρ : Measure (Y × HField)} {G : Curve × Sph → ℝ≥0∞} (hG : Measurable G) {X : Y × HField → Curve} {z : Y × HField → Sph}
    (hX : AEMeasurable X ρ) (hz : AEMeasurable z ρ) : AEMeasurable (fun p => G (X p, z p)) ρ :=
  have h : AEMeasurable (fun p => (X p, z p)) ρ := hX.prodMk hz
  hG.comp_aemeasurable h

theorem mdist {ρ : Measure (Y × HField)} {X : Y × HField → Curve} {z : Y × HField → Sph} (hX : AEMeasurable X ρ) (hz : AEMeasurable z ρ) :
    AEMeasurable (fun p => infEDist (z p) (X p).trace) ρ :=
  comp2 (G := fun x => infEDist x.2 x.1.trace) N77_3Fin.Sup.trace_meas hX hz

theorem mrun (t : ℝ) {ρ : Measure (Y × HField)} {X : Y × HField → Curve} (hX : AEMeasurable X ρ) : AEMeasurable (fun p => (X p).run t) ρ :=
  (N1_1.measurable_run t).comp_aemeasurable hX

/-- The event that one curve lies on another. -/
theorem null_sub {ρ : Measure (Y × HField)} {X Z : Y × HField → Curve} (hX : AEMeasurable X ρ) (hZ : AEMeasurable Z ρ) :
    NullMeasurableSet {p | (X p).trace ⊆ (Z p).trace} ρ := by
  have e : {p | (X p).trace ⊆ (Z p).trace} = ⋂ r : ℚ, {p | infEDist ((X p).run (min 1 (max 0 (r : ℝ)))) (Z p).trace = 0} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, ← mem_closure_iff_infEDist_zero, (N9_8.isClosed_trace _).closure_eq]
    exact trace_iff (N9_8.isClosed_trace _)
  rw [e]
  exact NullMeasurableSet.iInter fun r => nullMeasurableSet_eq_fun (mdist hZ (mrun _ hX)) aemeasurable_const

/-- The event that countably many curves, chosen by the parameter, are dense in another. -/
theorem null_dense {ρ : Measure (Y × HField)} {ι : Type} [Countable ι] {X : Y × HField → Curve} {Z : ι → Y × HField → Curve} (hX : AEMeasurable X ρ)
    (hZ : ∀ i, AEMeasurable (Z i) ρ) {S : ι → Set Y} (hS : ∀ i, MeasurableSet (S i)) :
    NullMeasurableSet {p | (X p).trace ⊆ closure (⋃ i, if p.1 ∈ S i then (Z i p).trace else ∅)} ρ := by
  have e : {p | (X p).trace ⊆ closure (⋃ i, if p.1 ∈ S i then (Z i p).trace else ∅)} =
      ⋂ r : ℚ, {p | (⨅ i, if p.1 ∈ S i then infEDist ((X p).run (min 1 (max 0 (r : ℝ)))) (Z i p).trace else ⊤) = 0} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    rw [trace_iff isClosed_closure]
    refine forall_congr' fun r => ?_
    rw [mem_closure_iff_infEDist_zero, infEDist_iUnion]
    refine iff_of_eq (congrArg (· = 0) (iInf_congr fun i => ?_))
    split_ifs
    exacts [rfl, infEDist_empty]
  rw [e]
  refine NullMeasurableSet.iInter fun r => nullMeasurableSet_eq_fun (AEMeasurable.iInf fun i => ?_) aemeasurable_const
  have hm := mdist (hZ i) (mrun (min 1 (max 0 (r : ℝ))) hX)
  have hSq : MeasurableSet {p : Y × HField | p.1 ∈ S i} := measurable_fst (hS i)
  refine ((hm.indicator hSq).add ((aemeasurable_const (b := (⊤ : ℝ≥0∞))).indicator hSq.compl)).congr (Eventually.of_forall fun p => ?_)
  by_cases h : p.1 ∈ S i <;> simp [h, indicator]

variable [StandardBorelSpace Y] [Nonempty Y]

theorem chord_prod (h42 : Open42_2) (hK : narrow K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    ∀ᵐ p ∂ν.prod (Jw K), ∀ q ∈ Pool, (wayG D K (F p.1) q p.2).trace ⊆ (chordG K p.2).trace := by
  have := N7_1F.isProb_word K (criticalPair K)
  obtain ⟨-, w2⟩ := ways (D := D) hK.1 ν hF hC
  refine (ae_ball_iff countable_pool).2 fun q hq =>
    prod_full (S := {p | (wayG D K (F p.1) q p.2).trace ⊆ (chordG K p.2).trace}) (null_sub (w2 q hq) ((meas_chordG K).comp measurable_snd).aemeasurable) ?_
  filter_upwards [hC] with y hy
  filter_upwards [chord_ae (D := D) h42 hK hy] with h a using a.2 q hq

theorem dense_prod (hK : narrow K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) → (chordG K p.2).trace ⊆ closure (⋃ q ∈ Fresh D (F p.1), (wayG D K (F p.1) q p.2).trace) := by
  have := N7_1F.isProb_word K (criticalPair K)
  obtain ⟨-, w2⟩ := ways (D := D) hK.1 ν hF hC
  choose S hS hS' using fun q => fresh_set (D := D) hF q
  have : Countable Pool := countable_pool.to_subtype
  have hAe : ∀ p : Y × HField, Chart (F p.1) → (⋃ q : Pool, if p.1 ∈ S q then (wayG D K (F p.1) q p.2).trace else ∅) =
      ⋃ q ∈ Fresh D (F p.1), (wayG D K (F p.1) q p.2).trace := fun p hp => by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hz⟩
      by_cases h : p.1 ∈ S q
      · rw [ite_eq_left h] at hz; exact ⟨q, (hS' q _ hp).1 h, hz⟩
      · rw [ite_eq_right h] at hz; exact hz.elim
    · rintro ⟨q, hq, hz⟩
      exact ⟨⟨q, hq.1.1, hq.1.2.1⟩, by rw [ite_eq_left ((hS' q _ hp).2 hq)]; exact hz⟩
  have key := prod_full (null_dense (ρ := ν.prod (Jw K)) (X := fun p => chordG K p.2) (Z := fun q : Pool => fun p => wayG D K (F p.1) q p.2)
    ((meas_chordG K).comp measurable_snd).aemeasurable (fun q => w2 q q.2) fun q : Pool => hS q) (by
      filter_upwards [hC] with y hy
      filter_upwards [dense_ae (D := D) hK hy] with h a
      show _ ⊆ closure _
      rw [hAe (y, h) hy]; exact a)
  filter_upwards [key] with p a hp
  have a' : (chordG K p.2).trace ⊆ closure (⋃ q : Pool, if p.1 ∈ S q then (wayG D K (F p.1) q p.2).trace else ∅) := a
  rwa [hAe p hp] at a'

/-- **`GapGood` in a random chart.** -/
theorem good_prod (h42 : Open42_2) (hK : narrow K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    ∀ᵐ p ∂ν.prod (Jw K), GapGood D K (F p.1) p.2 := by
  have hK4 : 4 < K := hK.1
  have := N7_1F.isProb_word K (criticalPair K)
  have hcp : ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) := Measure.quasiMeasurePreserving_fst.ae hC
  have e3 : ∀ᵐ p ∂ν.prod (Jw K), (chordG K p.2).trace ⊆ closure half := by
    have h1 : ∀ᵐ h ∂Jw K, (chordG K h).trace ⊆ closure half := by
      filter_upwards [ae_out (K := K) (wall_chord hK4), chord_same hK] with h a b
      rw [b.1]; exact a.half
    exact Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [(ways (D := D) hK4 ν hF hC).1, hcp, chord_prod (D := D) h42 hK ν hF hC, dense_prod (D := D) hK ν hF hC, e3] with p a1 a2 a3 a4 a5
  exact ⟨fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).1, fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).2.1,
    fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).2.2.1, fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).2.2.2.1, a3, a5,
    fun q hq θ i l ht hd => same_prg hK4 a2 hq a1 ht hd, a4 a2⟩

end IGBlueprint.Lib.N69_1Fin
