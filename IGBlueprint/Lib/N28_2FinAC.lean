import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.RayFamilies
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N25_1FinFam

/-!
# Node 28.2: the field seen on a sheet is absolutely continuous

`field_ac`: for a window `O` compactly inside a window `V` carrying a logarithm, the law of the field
of any background, with the insertion of the seed added on the sheet, is absolutely continuous in `O`
with respect to the zero-boundary field of `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint LQGMetric N25_2

variable {W V : Window}

/-- The zero-boundary field of `W` seen in `V` keeps an equivalent law when a harmonic function is
added. -/
theorem ref_add_equiv (hW : ZBAdmissible W) (hWne : (points W).Nonempty)
    (hVc : IsCompact (closure (points V))) (hVW : closure (points V) ⊆ points W) {g : ℂ → ℝ}
    (hg : Harmonic (points W) g) :
    Equivalent (((gffLaw W 0).map (restrictField V)).map (· + regular V g))
      ((gffLaw W 0).map (restrictField V)) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have hR : Measurable (restrictField (U := W) V) := measurable_restrictField hVW'
  have hP0 : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
    isProbabilityMeasure_gffLaw hW locallyIntegrableOn_zero
  obtain ⟨f, hf, hfg⟩ := exists_cutoff hVc hVW hg
  have hfloc : LocallyIntegrableOn f (points W) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hgloc : LocallyIntegrableOn g (points V) :=
    ((continuousOn_of_harmonic hg).mono hVW').locallyIntegrableOn V.isOpen.measurableSet
  have e4 : (fun x => x + regular V g) ∘ restrictField (U := W) V =
      restrictField V ∘ (· + regular W f) := by
    funext T
    refine N25_2.fld_ext fun φ => ?_
    simp only [Function.comp_apply]
    rw [restrictField_eq hVW', restrictField_eq hVW', restrictDist_add]
    show _ + regular V g φ = _ + regular W f (InteractingSLE.GFF.testIncl V W φ)
    rw [regular_apply hfloc, regular_apply hgloc]
    congr 1
    congr 1
    funext z
    rw [InteractingSLE.GFF.coe_testIncl hVW']
    by_cases hz : z ∈ points V
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  rw [Measure.map_map (measurable_add_fld _) hR, e4, ← Measure.map_map hR (measurable_add_fld _)]
  have hcm := equivalent_shift_zb hW hWne (isZeroBoundaryGFF_gffLaw_zero hW) ⟨f, hf⟩
  rw [Measure.map_id] at hcm
  exact equivalent_map hR hcm

theorem harmonic_insertion {l : Sheet} (hl : l.over W) (p : Seed) :
    Harmonic (points W) (l.insertion p) := by
  intro z hz
  have ha : AnalyticAt ℂ l.log z := hl.1.analyticAt (W.isOpen.mem_nhds hz)
  have h1 := ha.harmonicAt_im
  have h2 := ha.harmonicAt_re
  have h3 := (h1.const_smul (c := -p.A)).add (h2.const_smul (c := -p.b))
  have e : l.insertion p = (-p.A • fun z => (l.log z).im) + -p.b • fun z => (l.log z).re := by
    funext w
    show -p.A * (l.log w).im - p.b * (l.log w).re = -p.A * (l.log w).im + -p.b * (l.log w).re
    ring
  rw [e]
  exact h3

/-- A plane field, seen in a window, is absolutely continuous for the zero-boundary field. -/
theorem plane_ac {r : ℝ} (hr : 0 < r) (hW : Greenian W) (hVne : (points V).Nonempty)
    (hVc : IsCompact (closure (points V))) (hVW : closure (points V) ⊆ points W) :
    ((wpField r).map ModField.rep).map (restrictField V) ≪ (gffLaw W 0).map (restrictField V) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have hR : Measurable (restrictField (U := W) V) := measurable_restrictField hVW'
  have hRT : Measurable (restrictField (U := ⊤) V) := measurable_restrictField le_top
  have hrep : Measurable (ModField.rep (U := ⊤) (r := r)) := N21_2.measurable_rep hr
  have h0 : Harmonic (points W) (0 : ℂ → ℝ) := fun x _ => InnerProductSpace.harmonicAt_const 0
  have hc1 := (clause_one (g := .turns r) (show (Gauge.turns r).plane from hr) hW h0 ⟨hVc, hVW⟩).2
  have hpin : Measurable ((Gauge.turns r).pin : Fld V → Fld V) := N25_2Pin.measurable_pin_turns hVne hr
  have hsh : ∀ c : ℝ, Measurable fun f : Fld V => shift f c := fun c => measurable_add_fld _
  -- every field is an integer shift of its pinned version
  have hback : ∀ f : Fld V, ∃ m : ℤ, shift ((Gauge.turns r).pin f) (m * r) = f := fun f => by
    refine ⟨⌊f (unitTest V) / r⌋, ?_⟩
    rw [N25_2Pin.pin_turns hVne hr]
    unfold N25_2Pin.canon
    rw [N25_2Pin.shift_shift]
    push_cast
    rw [neg_mul, neg_add_cancel, N25_2Pin.shift_zero]
  have hforth : ∀ f : Fld V, ∃ n : ℤ, (Gauge.turns r).pin f = shift f (n * r) := fun f =>
    ⟨-⌊f (unitTest V) / r⌋, N25_2Pin.pin_turns hVne hr f⟩
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  have hz : ∀ c : ℝ, (gffLaw W 0) {T | shift (restrictField V T) c ∈ A} = 0 := fun c => by
    have h1 := (ref_add_equiv hW.2 (hVne.mono fun z hz => hVW' hz) hVc hVW
      (g := fun _ => c) fun x _ => InnerProductSpace.harmonicAt_const c).1 hA0
    have h2 : Measurable fun f : Fld V => f + regular V (fun _ => c) := measurable_add_fld _
    rw [Measure.map_apply h2 hA, Measure.map_apply hR (h2 hA)] at h1
    exact h1
  have hB : ∀ m : ℤ, (wpField r) {x | shift ((Gauge.turns r).pin
      (restrictField V x.rep)) (m * r) ∈ A} = 0 := fun m => by
    have hBm : MeasurableSet {f : Fld V | shift f (m * r) ∈ A} := hsh _ hA
    have h1 : (Gauge.turns r).properLaw W 0 V {f : Fld V | shift f (m * r) ∈ A} = 0 := by
      show ((gffLaw W 0).map fun T => (Gauge.turns r).pin (restrictField V T)) _ = 0
      have hm1 : Measurable fun T : Fld W => (Gauge.turns r).pin (restrictField V T) := hpin.comp hR
      rw [Measure.map_apply hm1 hBm]
      refine measure_mono_null (t := ⋃ n : ℤ, {T | shift (restrictField V T) (n * r + m * r) ∈ A})
        (fun T hT => ?_) (measure_iUnion_null fun n => hz _)
      obtain ⟨n, hn⟩ := hforth (restrictField V T)
      refine mem_iUnion.2 ⟨n, ?_⟩
      have hT' : shift ((Gauge.turns r).pin (restrictField V T)) (m * r) ∈ A := hT
      rw [hn, N25_2Pin.shift_shift] at hT'
      exact hT'
    have h2 := hc1 h1
    have h3 : (wpField r).map (fun x => (Gauge.turns r).pin (restrictField V x.rep))
      {f : Fld V | shift f (m * r) ∈ A} = 0 := h2
    have hm2 : Measurable fun x : WPField r => (Gauge.turns r).pin (restrictField V x.rep) :=
      hpin.comp (hRT.comp hrep)
    rwa [Measure.map_apply hm2 hBm] at h3
  rw [Measure.map_map hRT hrep, Measure.map_apply (hRT.comp hrep) hA]
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hB)
  obtain ⟨m, hm⟩ := hback (restrictField V x.rep)
  refine mem_iUnion.2 ⟨m, ?_⟩
  show shift ((Gauge.turns r).pin (restrictField V x.rep)) (m * r) ∈ A
  rw [hm]
  exact hx

theorem field_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {p : Seed}
    (hp : p.good) (hb : b.fits p) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) (hW : Greenian W)
    (hWU : W ≤ b.U) (hVne : (points V).Nonempty) (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) {l : Sheet} (hl : l.over W) :
    P.map (fun x => l.field V p (h x)) ≪ (gffLaw W 0).map (restrictField V) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have hVU : V ≤ b.U := hVW'.trans hWU
  have hR : Measurable (restrictField (U := b.U) V) := measurable_restrictField hVU
  have ha : Measurable fun f : Fld V => f + regular V (l.insertion p) := measurable_add_fld _
  have h1 : b.law.map (restrictField V) ≪ (gffLaw W 0).map (restrictField V) := by
    rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, g1, g2, -⟩ | ⟨-, rfl⟩
    · have e : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
      rw [e]
      exact (proper_equiv_ref g1.2 g2 hWU hVc hVW (hVne.mono fun z hz => hVW' hz)).1
    · rw [N28_3.plane_background_law hp]
      exact plane_ac (N21_2.seed_r_pos hp) hW hVne hVc hVW
  have e : P.map (fun x => l.field V p (h x)) =
      ((b.law.map (restrictField V)).map fun f => f + regular V (l.insertion p)) := by
    rw [← hh.2, AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hh.1,
      AEMeasurable.map_map_of_aemeasurable ha.aemeasurable (hR.comp_aemeasurable hh.1)]
    rfl
  rw [e]
  exact (h1.map ha).trans
    (ref_add_equiv hW.2 (hVne.mono fun z hz => hVW' hz) hVc hVW (harmonic_insertion hl p)).1

end IGBlueprint.Lib.N28_2Fin
