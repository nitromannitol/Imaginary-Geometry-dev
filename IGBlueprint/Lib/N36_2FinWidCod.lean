import IGBlueprint.Lib.N36_2FinWidSht
import IGBlueprint.Lib.N36_2FinWidGiv
import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N34_5FinDsk
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N7_4FinL
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N18_1FinCou

/-!
# Node 36.2, step `WideStep`: measurability

`wal_ae`: a property of the walls and of one curve, which is almost sure, is almost sure for the law. `meas_exp`: the map `expPacked` is
a Borel map. `neg_plain`: the graph at minus the field of a disk has the law of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N28_2Fin (decR encR decR_encR measurable_decR measurable_encR RayStd)
open IGBlueprint.Lib.N22_1Fin (StdAe)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-! ### The walls -/

/-- Each ray of the pair is good. -/
def Codd (w : Walls) : Prop := (∀ n, w.1 n ∈ N22_1Fin.Good) ∧ ∀ n, w.2 n ∈ N22_1Fin.Good

theorem codd_ray {E E' : PlaneRay} {d : ℤ} (hE : Nice E) (hE' : Nice E') : Codd (E.sequence, (E'.addIndex d).sequence) :=
  ⟨fun n => N29_7Fin.good_seq hE n, fun n => N32_3Fin.good_seq hE' d n⟩

theorem Duo.codd {k : ℝ} {z : ℂ} {w w' : Walls} {c c' : Contour} (D : Duo k z w w' c c') : Codd w ∧ Codd w' := by
  obtain ⟨E, E', d, hE, hE', rfl, rfl⟩ := D.ex
  exact ⟨codd_ray hE hE', codd_ray hE' hE⟩

def enc (w : Walls) : RayStd × RayStd := (encR w.1, encR w.2)
def dcd (s : RayStd × RayStd) : Walls := (decR s.1, decR s.2)

theorem meas_enc : Measurable enc := (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
theorem meas_dcd : Measurable dcd := (measurable_decR.comp measurable_fst).prodMk (measurable_decR.comp measurable_snd)
theorem dcd_enc {w : Walls} (h : Codd w) : dcd (enc w) = w := Prod.ext (decR_encR h.1) (decR_encR h.2)

theorem meas_codd : MeasurableSet {w : Walls | Codd w} := by
  have h1 : MeasurableSet {w : Walls | ∀ n, w.1 n ∈ N22_1Fin.Good} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => ((measurable_pi_apply n).comp measurable_fst) N22_1Fin.measurableSet_good
  have h2 : MeasurableSet {w : Walls | ∀ n, w.2 n ∈ N22_1Fin.Good} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => ((measurable_pi_apply n).comp measurable_snd) N22_1Fin.measurableSet_good
  exact h1.inter h2

section Transfer

variable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P]

/-- **From almost every sample to almost every value.** -/
theorem wal_ae (hP : StdAe P) {Z : Ω → Walls} {S : Ω → C} (hZ : AEMeasurable Z P) (hS : AEMeasurable S P)
    (hc : ∀ᵐ x ∂P, Codd (Z x)) {p : Walls × C → Prop} (h : ∀ᵐ x ∂P, p (Z x, S x)) :
    ∀ᵐ a ∂P.map fun x => (Z x, S x), p a := by
  have hA := hZ.prodMk hS
  obtain ⟨f, hf, hfe⟩ := hA
  have e : P.map (fun x => (Z x, S x)) = P.map f := Measure.map_congr hfe
  rw [e]
  refine N22_1Fin.ae_map_of_ae' hf hP ⟨(RayStd × RayStd) × C, inferInstance, inferInstance, fun a => (enc a.1, a.2),
    fun s => (dcd s.1, s.2), (meas_enc.comp measurable_fst).prodMk measurable_snd,
    (meas_dcd.comp measurable_fst).prodMk measurable_snd, ?_⟩ ?_
  · have h1 : ∀ᵐ a ∂P.map f, Codd a.1 := (ae_map_iff hf.aemeasurable (measurable_fst meas_codd)).2 (by
      filter_upwards [hc, hfe] with x h1 h2
      show Codd (f x).1
      rw [← h2]; exact h1)
    filter_upwards [h1] with a ha
    exact Prod.ext (dcd_enc ha) rfl
  · filter_upwards [h, hfe] with x h1 h2
    rw [← h2]; exact h1

theorem wal_ae' (hP : StdAe P) {Z : Ω → Walls} (hZ : AEMeasurable Z P)
    (hc : ∀ᵐ x ∂P, Codd (Z x)) {p : Walls → Prop} (h : ∀ᵐ x ∂P, p (Z x)) : ∀ᵐ a ∂P.map Z, p a := by
  have h1 := wal_ae (C := Unit) hP hZ (S := fun _ => ()) aemeasurable_const hc (p := fun q => p q.1) h
  have hm : Measurable fun w : Walls => (w, ()) := measurable_id.prodMk measurable_const
  have h2 : (P.map fun x => (Z x, ())) = (P.map Z).map fun w => (w, ()) := (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ).symm
  rw [h2] at h1
  exact ae_of_ae_map hm.aemeasurable h1

end Transfer

/-! ### The chart -/

theorem meas_exp : Measurable expPacked := by
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  have hc : Continuous packed := by
    show Continuous fun z => pt (N29_5Fin.pk z)
    exact OnePoint.continuous_coe.comp N29_5Fin.continuous_pk
  have hi : Function.Injective packed := fun a b h => N29_5Fin.pk_injective (OnePoint.coe_injective h)
  have he : MeasurableEmbedding packed := hc.measurableEmbedding hi
  have hu : unpack = Function.extend packed id fun _ => Classical.epsilon fun _ : ℂ => False := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hi.extend_apply]
      exact hi (Classical.epsilon_spec (p := fun y => packed y = packed z) ⟨z, rfl⟩)
    · rw [Function.extend_apply' _ _ _ hx]
      unfold unpack
      congr 1; funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  have hum : Measurable unpack := by rw [hu]; exact he.measurable_extend measurable_id measurable_const
  unfold expPacked
  refine Measurable.ite (measurableSet_singleton _) measurable_const (Measurable.ite (measurableSet_singleton _) measurable_const ?_)
  exact OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp hum)

/-- The chart at `z`, from its code. -/
def rdc (z : ℂ) (c : Window × SphereMap × ℝ) : SphereMap := translate z ∘ expPacked ∘ c.2.1

theorem rdc_code (l : Lens) (z : ℂ) : EqOn (rdc z l.chartCode) (l.chartAt z) (closure half) := fun x hx => by
  show translate z (expPacked (if x ∈ closure half then l.chart x else pole)) = _
  rw [ite_eq_left hx]; rfl

theorem meas_rdc (z : ℂ) (x : Sph) : Measurable fun c : Window × SphereMap × ℝ => rdc z c x := by
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  exact (N5_2.continuous_translate z).measurable.comp (meas_exp.comp ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)))

/-! ### The law of the chord -/

section Chord

variable {K : ℝ}

theorem bare_mean (K : ℝ) : EqOn (Word.bare.mean K) (N9_5Fin.two (lam K) (-lam K)) H := by
  have e1 : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
  have e2 : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
  refine N9_5Fin.two_mean ?_ (N4_1.mean_spec' K .bare) (fun x hx => ?_) fun x hx => ?_
  · exact (Set.finite_singleton (0 : ℝ)).subset fun x hx => by simpa [Word.marks, InteractingSLE.forceJumpSet] using hx
  · show InteractingSLE.forceBoundaryData K _ _ _ _ x = _
    unfold InteractingSLE.forceBoundaryData
    rw [ite_eq_right (not_lt.2 hx.le), Finset.sum_of_isEmpty, add_zero, mul_one]; rfl
  · show InteractingSLE.forceBoundaryData K _ _ _ _ x = _
    unfold InteractingSLE.forceBoundaryData
    rw [ite_eq_left hx, Finset.sum_of_isEmpty, add_zero, mul_one]; rfl

/-- **Minus the unsigned field of a disk has the law of the field of the half-plane.** -/
theorem neg_plain (hK : 0 < K) : (plainHeights (dual (dual K))).law.map (fun T => -T) = J K := by
  rw [N18_1Fin.dual_dual hK]
  have h1 := N34_5FinDsk.plain_mean K
  refine (N34_5FinDsk.neg_law N37_3.hWin_adm ((N34_5FinDsk.cont_two _ _).congr h1)).trans (N15_6.gffLaw_congr fun x hx => ?_)
  rw [h1 hx, bare_mean K hx]
  unfold N9_5Fin.two; ring

/-- The graph at minus the field. -/
def ngr (K : ℝ) (T : HField) : Curve := graphPath K .bare (-T)

theorem meas_ngr (hK : 0 < K) : Measurable (ngr K) := (N7_4Fin.meas_graph hK N1_3.ordered_bare).comp N34_5FinDsk.meas_neg

theorem law_ngr (hK : 0 < K) : (plainHeights (dual (dual K))).law.map (ngr K) = chordal K .bare := by
  have h1 := (N15_6.hasLawOn_graphPath hK N1_3.ordered_bare).2
  rw [← h1]
  show _ = (J K).map _
  rw [← neg_plain hK, Measure.map_map (N7_4Fin.meas_graph hK N1_3.ordered_bare) N34_5FinDsk.meas_neg]
  rfl

theorem trace_ngr (hK : 0 < K) : ∀ᵐ T ∂(plainHeights (dual (dual K))).law, (ngr K T).trace ⊆ closure half := by
  have h1 := N3_2.ae_trace hK N1_3.ordered_bare
  rw [← law_ngr hK] at h1
  exact ae_of_ae_map (meas_ngr hK).aemeasurable h1

/-- **The image of the graph has the law of the chord in the chart.** -/
theorem law_img (hK : 0 < K) {f g : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U) (hf : StripChart f U x y)
    (hg : StripChart g U x y) {r : SphereMap} (hr : EqOn r f (closure half)) :
    (plainHeights (dual (dual K))).law.map (fun T => (ngr K T).map r) = chordIn g K .bare := by
  have ht := N3_2.ae_trace hK N1_3.ordered_bare
  have hK' : IsCompact (closure half) := isClosed_closure.isCompact
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  have h1 : AEMeasurable (fun c : Curve => c.map f) (chordal K .bare) := N17_2Chart.aemeasurable_map hK' hc ht
  have h2 : (plainHeights (dual (dual K))).law.map (fun T => (ngr K T).map r) = inChart f (chordal K .bare) := by
    have e : (fun T => (ngr K T).map r) =ᵐ[(plainHeights (dual (dual K))).law] fun T => (ngr K T).map f :=
      (trace_ngr hK).mono fun T hT => N17_2Chart.map_congr hT hr
    rw [Measure.map_congr e]
    unfold inChart
    rw [← law_ngr hK] at h1 ⊢
    exact (AEMeasurable.map_map_of_aemeasurable h1 (meas_ngr hK).aemeasurable).symm
  rw [h2]
  exact N17_2Chart.inChart_eq_of_stripChart (fun a ha => N1_3.inChart_dil_bare hK ha) ht hU hf hg

end Chord

end IGBlueprint.Lib.N36_2Fin
