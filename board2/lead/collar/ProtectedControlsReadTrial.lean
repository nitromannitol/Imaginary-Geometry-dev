import IGBlueprint.Lib.N4_1LocalChartRead
import IGBlueprint.Lib.N4_1ProtectedChartAdapted
import IGBlueprint.Lib.N4_1ProtectedCompensator

/-! A drift read only needs its geometric identities on the measurable
valid prefix set. Its indicator is measurable on the ambient space. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
namespace IGBlueprint.Lib.N4_1

theorem measurable_indicator_of_subtype {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    {G : Set Ω} (hG : MeasurableSet G) {f : Ω → E}
    (hf : Measurable fun ω : G => f ω) : Measurable (G.indicator f) := by
  intro U hU
  have h := hG.subtype_image (hf hU)
  by_cases h0 : (0:E)∈U
  · convert h.union hG.compl using 1
    ext ω
    by_cases hω : ω∈G <;> simp [hω,h0]
  · convert h using 1
    ext ω
    by_cases hω : ω∈G <;> simp [hω,h0]

theorem measurable_subtype_of_indicator {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    {G : Set Ω} {f : Ω → E} (hf : Measurable (G.indicator f)) :
    Measurable fun ω : G => f ω := by
  convert hf.comp measurable_subtype_coe using 1
  funext ω
  exact (indicator_of_mem ω.property f).symm

set_option maxHeartbeats 400000 in
theorem measurable_indicator_chart_drift {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {G : Set Ω} (hG : MeasurableSet G) (q : ℝ) (b : ι → ℝ)
    {f : Ω → ℂ → ℂ} {w a W R : Ω → ℝ} {v V : ι → Ω → ℝ}
    (hw : Measurable (G.indicator w)) (hv : ∀ i, Measurable (G.indicator (v i)))
    (hW : Measurable (G.indicator W)) (hV : ∀ i, Measurable (G.indicator (V i)))
    (ha : Measurable (G.indicator a)) (hR : Measurable (G.indicator R))
    (hsec : Measurable (G.indicator fun ω => deriv (deriv (f ω)) (w ω)))
    (ha' : ∀ ω∈G, deriv (f ω) (w ω)=a ω)
    (hW' : ∀ ω∈G, f ω (w ω)=W ω) (hV' : ∀ ω∈G, ∀ i, f ω (v i ω)=V i ω)
    (hn : ∀ ω∈G, ∀ i, w ω≠v i ω → f ω (w ω)≠f ω (v i ω))
    (hh : ∀ ω∈G, ∃ r>0, DifferentiableOn ℂ (f ω) (ball (w ω:ℂ) r)) :
    Measurable (G.indicator fun ω => chartDrift q b (f ω) (w ω) (fun i => (v i ω:ℂ)) (R ω)) := by
  apply measurable_indicator_of_subtype hG
  exact measurable_local_chart_drift q b (measurable_subtype_of_indicator hw)
    (fun i => measurable_subtype_of_indicator (hv i))
    (measurable_subtype_of_indicator hW) (fun i => measurable_subtype_of_indicator (hV i))
    (measurable_subtype_of_indicator ha) (measurable_subtype_of_indicator hR)
    (measurable_subtype_of_indicator hsec)
    (fun ω => ha' ω ω.property) (fun ω => hW' ω ω.property)
    (fun ω => hV' ω ω.property) (fun ω => hn ω ω.property) (fun ω => hh ω ω.property)

end IGBlueprint.Lib.N4_1

/-! All scalar chart observations needed to localize the transformed
SLE are measurable on the deterministic protected-prefix event. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem measurable_indicator_re {Ω : Type} [MeasurableSpace Ω] {G : Set Ω}
    {f : Ω → ℂ} (h : Measurable (G.indicator f)) :
    Measurable (G.indicator fun ω => (f ω).re) := by
  convert Complex.continuous_re.measurable.comp h using 1
  funext ω
  by_cases hω : ω∈G <;> simp [hω]

set_option maxHeartbeats 500000 in
theorem adapted_protected_controls {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → ℝ}
    (hW : Adapted 𝓕 (fun t : ℝ≥0 => W t))
    (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω=0)
    {T : Ω → ℝ≥0} {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G)
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω∈G, ProtectedChartGeometry (W · ω) (T ω) a l r K φ)
    (ht : ∀ ω∈G, t≤T ω)
    {X : ℝ → Ω → ι → ℝ} (hXm : ∀ i, Measurable[𝓕 t] (fun ω => X t ω i))
    (hXc : ∀ ω i, Continuous (fun u => X u ω i))
    (hXI : ∀ ω∈G, ∀ i u, u∈Icc 0 (T ω:ℝ) → X u ω i∈Icc (gmap (W · ω) u l).re (gmap (W · ω) u r).re)
    {R : ℝ → Ω → ℝ} (hRm : Measurable[𝓕 t] (R t))
    (q : ℝ) (b : ι → ℝ) :
    let F := fun ω => canonicalChart a K (fun u => W u ω) t
    Measurable[𝓕 t] (G.indicator fun ω => (F ω (W t ω)).re) ∧
    (∀ i, Measurable[𝓕 t] (G.indicator fun ω => (F ω (X t ω i)).re)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => (deriv (F ω) (W t ω)).re) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (deriv (F ω)) (W t ω)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => chartDrift q b (F ω) (W t ω) (fun i => (X t ω i:ℂ)) (R t ω)) := by
  intro F
  have hlr := hl.trans hr
  have htI (ω : Ω) (hω : ω∈G) : (t:ℝ)∈Icc 0 (T ω:ℝ) :=
    ⟨t.coe_nonneg,NNReal.coe_le_coe.2 (ht ω hω)⟩
  have hWI (ω : Ω) (hω : ω∈G) : W t ω∈Icc (gmap (W · ω) t l).re (gmap (W · ω) t r).re :=
    Ioo_subset_Icc_self ((canonical_force_bounds (hWc ω) (hW0 ω) (T ω).coe_nonneg hl hr
      (p ω hω).leftFlow (p ω hω).rightFlow).1 t (htI ω hω))
  have hWr := adapted_protected_chart hW hWc hG ha hlr hra hK hφ p ht
    ((Complex.continuous_ofReal.measurable.comp (hW t)).indicator hG) hWI
  have hXr (i : ι) := adapted_protected_chart hW hWc hG ha hlr hra hK hφ p ht
    ((Complex.continuous_ofReal.measurable.comp (hXm i)).indicator hG)
    (fun ω hω => hXI ω hω i t (htI ω hω))
  letI : MeasurableSpace Ω := 𝓕 t
  have h0 : Measurable (G.indicator fun ω => (F ω (W t ω)).re) := measurable_indicator_re hWr.1
  have h1 (i : ι) : Measurable (G.indicator fun ω => (F ω (X t ω i)).re) := measurable_indicator_re (hXr i).1
  have h2 : Measurable (G.indicator fun ω => (deriv (F ω) (W t ω)).re) := measurable_indicator_re hWr.2.1
  have hdriver (ω : Ω) (hω : ω∈G) :
      F ω (W t ω)=((F ω (W t ω)).re:ℂ) ∧
      deriv (F ω) (W t ω)=((deriv (F ω) (W t ω)).re:ℂ) := by
    have he := (p ω hω).canonical_eq (hWc ω) hK (ht ω hω)
    have hd := (p ω hω).driver t (htI ω hω)
    change F ω = _ at he
    rw [he]
    dsimp only [ProtectedChartGeometry.C]
    dsimp only at hd
    rw [hd.1,ofReal_re]
    exact ⟨rfl,hd.2.2⟩
  have hcontact (ω : Ω) (hω : ω∈G) (i : ι) :
      (W t ω≠X t ω i → F ω (W t ω)≠F ω (X t ω i)) ∧
      F ω (X t ω i)=((F ω (X t ω i)).re:ℂ) := by
    obtain ⟨_,hne,hreal,_⟩ := (p ω hω).contact (hWc ω) (hW0 ω) hl hr hra hK hφ (hXc ω i) (hXI ω hω i)
    have hn := hne t (htI ω hω)
    have hh := hreal t (htI ω hω)
    simp only [Real.toNNReal_coe] at hn hh
    exact ⟨hn,Complex.ext (by simp) (by simpa using hh)⟩
  refine ⟨h0,h1,h2,hWr.2.2,?_⟩
  exact measurable_indicator_chart_drift hG q b ((hW t).indicator hG)
    (fun i => (hXm i).indicator hG) h0 h1 h2 (hRm.indicator hG) hWr.2.2
    (fun ω hω => (hdriver ω hω).2) (fun ω hω => (hdriver ω hω).1)
    (fun ω hω i => (hcontact ω hω i).2) (fun ω hω i => (hcontact ω hω i).1)
    (fun ω hω => (p ω hω).hol_at (hWc ω) hlr hra hK hφ (ht ω hω) (hWI ω hω))

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.adapted_protected_controls
