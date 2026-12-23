import IGBlueprint.Lib.N36_2FinFubRul
import IGBlueprint.Lib.N36_2FinFubSwp

/-!
# Node 36.2, step `FubStep`: the two uses of the theorem of Fubini

`exists_crd`: coordinates of a random disk as one measurable function. `pairs_ae`: from fixed points of the plane to almost every point and
almost every pair of points in the coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Fub

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

theorem isOpenH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- **The coordinates as one measurable function.** -/
theorem exists_crd {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G) {κ : Ω → ℂ → ℂ}
    (hc : ∀ h ∈ G, ContinuousOn (κ h) H) {κ' : Ω → ℂ → ℂ} (hm : ∀ y, Measurable fun h => κ' h y) (he : ∀ h ∈ G, EqOn (κ' h) (κ h) H) :
    ∃ Φ : ℂ × Ω → ℂ, Measurable Φ ∧ ∀ h ∈ G, ∀ y ∈ H, Φ (y, h) = κ h y := by
  have h1 : Measurable fun p : H × G => κ' p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (y : H) (h : G) => κ' h y)
      (fun h => continuousOn_iff_continuous_domRestrict.1 ((hc h h.2).congr (he h h.2))) (fun y => (hm y).comp measurable_subtype_coe)
  have hA : MeasurableSet (H ×ˢ G : Set (ℂ × Ω)) := measH.prod hG
  refine ⟨fun p => if p ∈ H ×ˢ G then κ' p.2 p.1 else 0, ?_, fun h hh y hy => ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
    · have h2 : Measurable fun p : (H ×ˢ G : Set (ℂ × Ω)) => ((⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) : H × G) :=
        ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
      have e : (H ×ˢ G : Set (ℂ × Ω)).domRestrict (fun p => if p ∈ H ×ˢ G then κ' p.2 p.1 else 0) =
          (fun p : H × G => κ' p.2 p.1) ∘ fun p : (H ×ˢ G : Set (ℂ × Ω)) => ((⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) : H × G) :=
        funext fun p => ite_eq_left p.2
      rw [e]; exact h1.comp h2
    · have e : (H ×ˢ G : Set (ℂ × Ω))ᶜ.domRestrict (fun p => if p ∈ H ×ˢ G then κ' p.2 p.1 else 0) = fun _ => (0:ℂ) :=
        funext fun p => ite_eq_right p.2
      rw [e]; exact measurable_const
  · show (if (y, h) ∈ H ×ˢ G then κ' h y else 0) = _
    rw [ite_eq_left (show (y, h) ∈ H ×ˢ G from ⟨hy, hh⟩)]
    exact he h hh hy

section Pairs

variable {K : ℝ} {Ω : Type} [MeasurableSpace Ω] {Φ : ℂ × Ω → ℂ} {a : Ω → Curve} {f : Ω → HField} {G : Set Ω}

/-- The pairs of points for which the rule is read from a continuous branch. -/
def BP (K : ℝ) (f : Ω → HField) : Set ((ℂ × ℂ) × Ω) := {p | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ RF K (p.1.1, f p.2) ∈ Cset}

/-- The pairs of points in the order of the rule. -/
def RP (K : ℝ) (f : Ω → HField) : Set ((ℂ × ℂ) × Ω) := {p | p ∈ BP K f ∧ Rule K p.1.1 p.1.2 (f p.2)}

/-- The pairs of points in the order of the curve. -/
def PP (a : Ω → Curve) : Set ((ℂ × ℂ) × Ω) := {p | Prior (a p.2) p.1.2 p.1.1}

theorem meas_BP (hK0 : 0 < K) (hfm : Measurable f) : MeasurableSet (BP K f) := by
  have h1 : Measurable fun p : (ℂ × ℂ) × Ω => (p.1.1, f p.2) := measurable_fst.fst.prodMk (hfm.comp measurable_snd)
  exact (measurable_fst.fst measH).inter ((measurable_fst.snd measH).inter ((meas_RF hK0).comp h1 measurableSet_Cset))

theorem meas_RP (hK0 : 0 < K) (hfm : Measurable f) : MeasurableSet (RP K f) := by
  have h1 : Measurable fun p : (ℂ × ℂ) × Ω => (p.1, f p.2) := measurable_fst.prodMk (hfm.comp measurable_snd)
  exact h1 (meas_rule hK0)

theorem meas_fst (ham : Measurable a) (g : (ℂ × ℂ) × Ω → ℂ) (hg : Measurable g) :
    Measurable fun p : (ℂ × ℂ) × Ω => (a p.2).firstTime {pt (g p)} := by
  have h1 : Measurable fun p : (ℂ × ℂ) × Ω => (a p.2, pt (g p)) :=
    (ham.comp measurable_snd).prodMk (PathMeasurable.measurable_pt.comp hg)
  have h2 : Measurable ((fun z : Curve × Sph => z.1.firstTime {z.2}) ∘ fun p : (ℂ × ℂ) × Ω => (a p.2, pt (g p))) :=
    Measurable.comp N14_1.measurable_firstTime_point h1
  exact h2

theorem meas_PP (ham : Measurable a) : MeasurableSet (PP a) := by
  have h1 := meas_fst (Ω := Ω) ham (fun p => p.1.2) measurable_fst.snd
  have h2 := meas_fst (Ω := Ω) ham (fun p => p.1.1) measurable_fst.fst
  exact measurableSet_lt h1 h2

/-- The bad pairs. -/
def EP (K : ℝ) (a : Ω → Curve) (f : Ω → HField) : Set ((ℂ × ℂ) × Ω) := {p | p ∈ BP K f ∧ ¬ (p ∈ PP a ↔ p ∈ RP K f)}

theorem meas_EP (hK0 : 0 < K) (ham : Measurable a) (hfm : Measurable f) : MeasurableSet (EP K a f) :=
  (meas_BP hK0 hfm).inter ((meas_PP ham).iff (meas_RP hK0 hfm)).compl

variable [StandardBorelSpace Ω] {P : Measure Ω} [SFinite P]

theorem once_ae (hΦ : Measurable Φ) (ham : Measurable a) (hGm : MeasurableSet G) (hG2 : ∀ᵐ h ∂P, h ∈ G)
    (hi1 : ∀ h ∈ G, InjOn (fun y => Φ (y, h)) H)
    (hq1 : ∀ h ∈ G, Measure.QuasiMeasurePreserving (fun y => Φ (y, h)) HA (volume : Measure ℂ))
    (H1 : ∀ u, ∀ᵐ h ∂P, h ∈ G → ∀ y ∈ H, Φ (y, h) = u → Once (a h) y) : ∀ᵐ h ∂P, ∀ᵐ v ∂HA, Once (a h) v := by
  have h1 : Measurable fun p : ℂ × Ω => (a p.2, p.1) := (ham.comp measurable_snd).prodMk measurable_fst
  have hE : MeasurableSet {p : ℂ × Ω | ¬ Once (a p.2) p.1} := (h1 meas_once).compl
  have h2 := swap (P := P) (μ := HA) (ν := (volume : Measure ℂ)) hΦ measH HA_mem hGm hG2 hi1 (fun h hh p hp => (hq1 h hh).ae hp) hE
    (ae_of_all _ fun u => (H1 u).mono fun h g1 hh y hy e => not_not.2 (g1 hh y hy e))
  exact h2.mono fun h h3 => h3.mono fun v hv => not_not.1 hv

omit [StandardBorelSpace Ω] in
theorem cts_swap (hK0 : 0 < K) (hfm : Measurable f) (H2 : ∀ v ∈ H, ∀ᵐ h ∂P, RF K (v, f h) ∈ Cset) :
    ∀ᵐ h ∂P, ∀ᵐ v ∂HA, RF K (v, f h) ∈ Cset := by
  have h1 : Measurable fun p : ℂ × Ω => (p.1, f p.2) := measurable_fst.prodMk (hfm.comp measurable_snd)
  have hm : MeasurableSet {p : ℂ × Ω | RF K (p.1, f p.2) ∈ Cset} := (meas_RF hK0).comp h1 measurableSet_Cset
  exact (Measure.ae_ae_comm (p := fun v h => RF K (v, f h) ∈ Cset) hm).1 (HA_mem.mono fun v hv => H2 v hv)

theorem order_ae (hK0 : 0 < K) (hΦ : Measurable Φ) (ham : Measurable a) (hfm : Measurable f) (hGm : MeasurableSet G)
    (hG2 : ∀ᵐ h ∂P, h ∈ G) (hi1 : ∀ h ∈ G, InjOn (fun y => Φ (y, h)) H)
    (hq1 : ∀ h ∈ G, Measure.QuasiMeasurePreserving (fun y => Φ (y, h)) HA (volume : Measure ℂ))
    (H3 : ∀ u b, u ≠ b → ∀ᵐ h ∂P, h ∈ G → ∀ y ∈ H ×ˢ H, Φ (y.1, h) = u → Φ (y.2, h) = b →
      (Prior (a h) y.2 y.1 ↔ Rule K y.1 y.2 (f h))) : ∀ᵐ h ∂P, ∀ᵐ v ∂HA.prod HA, (v, h) ∉ EP K a f := by
  have hΨ : Measurable fun p : (ℂ × ℂ) × Ω => (Φ (p.1.1, p.2), Φ (p.1.2, p.2)) :=
    (hΦ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (hΦ.comp (measurable_fst.snd.prodMk measurable_snd))
  refine swap (P := P) (μ := HA.prod HA) (ν := (volume : Measure ℂ).prod (volume : Measure ℂ)) hΨ (measH.prod measH) HA_mem2 hGm hG2
    (fun h hh x hx y hy e => ?_) (fun h hh p hp => (Scl.qmp_prod (hq1 h hh) (hq1 h hh)).ae hp) (meas_EP hK0 ham hfm) ?_
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (hi1 h hh hx.1 hy.1 e1) (hi1 h hh hx.2 hy.2 e2)
  · filter_upwards [ne_ae] with ⟨u, b⟩ hne
    filter_upwards [H3 u b hne] with h g1 hh y hy e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rintro ⟨g3, g4⟩
    exact g4 ((g1 hh y hy e1 e2).trans ⟨fun h' => ⟨g3, h'⟩, fun h' => h'.2⟩)

/-- **From fixed points of the plane to almost every pair in the coordinates.** -/
theorem pairs_ae (hK0 : 0 < K) (hΦ : Measurable Φ) (ham : Measurable a) (hfm : Measurable f)
    (hGm : MeasurableSet G) (hG2 : ∀ᵐ h ∂P, h ∈ G) (hi1 : ∀ h ∈ G, InjOn (fun y => Φ (y, h)) H)
    (hq1 : ∀ h ∈ G, Measure.QuasiMeasurePreserving (fun y => Φ (y, h)) HA (volume : Measure ℂ))
    (H1 : ∀ u, ∀ᵐ h ∂P, h ∈ G → ∀ y ∈ H, Φ (y, h) = u → Once (a h) y)
    (H2 : ∀ v ∈ H, ∀ᵐ h ∂P, RF K (v, f h) ∈ Cset)
    (H3 : ∀ u b, u ≠ b → ∀ᵐ h ∂P, h ∈ G → ∀ y ∈ H ×ˢ H, Φ (y.1, h) = u → Φ (y.2, h) = b →
      (Prior (a h) y.2 y.1 ↔ Rule K y.1 y.2 (f h))) :
    ∀ᵐ h ∂P, Sorted K (a h) (f h) ∧ ∀ᵐ v ∂HA, Once (a h) v := by
  filter_upwards [once_ae hΦ ham hGm hG2 hi1 hq1 H1, cts_swap hK0 hfm H2, order_ae hK0 hΦ ham hfm hGm hG2 hi1 hq1 H3] with h k1 k2 k3
  refine ⟨?_, k1⟩
  unfold Sorted
  filter_upwards [k3, HA_mem2, Measure.quasiMeasurePreserving_fst.ae k2] with p l1 l2 l3
  have l4 : (p, h) ∈ BP K f := ⟨l2.1, l2.2, l3⟩
  have l5 : (p, h) ∈ PP a ↔ (p, h) ∈ RP K f := by
    by_contra h'; exact l1 ⟨l4, h'⟩
  exact l5.trans ⟨fun h' => h'.2, fun h' => ⟨l4, h'⟩⟩

end Pairs

end IGBlueprint.Lib.N36_2Fin.Fub
