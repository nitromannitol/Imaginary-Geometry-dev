import IGBlueprint.Couplings
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N2_3Graph
import IGBlueprint.Lib.N2_3KK

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §2. Optional field and measurable dependence. -/

/-- 2.2. No lifetime limit, announcing sequence, projection property or
conditional character on swept interiors is an input. -/
theorem n2_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (q : ℝ) (w : Word) (hq : 0 < q)
    (hw : w.ordered) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField)
    (hC : SignedCoupling q w P F X B h) :
    (∀ᵐ ω ∂P, (X ω).toDrive.finiteLimits w) ∧
    ∃ r : RecordedDrive w X,
      (w.ready → Announced P (driveInfo P w X r) (fun ω => (X ω).life)) ∧
      ∀ (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime (driveInfo P w X r) τ),
        (∀ᵐ ω ∂P, τ ω < (X ω).life) →
          AtChordStop P hτ.measurableSpace q w X h B τ := by
  exact ⟨Lib.N2_2.finiteLimits_of_coupling hq hC, Lib.N2_2.recordedDrive_of_coupling hC,
    fun hr => Lib.N2_2.announced_of_coupling hq hr hC _,
    fun τ hτ hτζ => Lib.N2_2Integrand.atChordStop_of hC hq hw _ hτ hτζ⟩

/-- A straightening chart with *real* forward derivative argument. The stage
in this chart always records the curve in the prime-end compactification.
Boundary extensions are also reported in physical coordinates when available. -/
structure Frame where
  dom : Window
  coord : InteractingSLE.Chart

namespace Frame
instance : MeasurableSpace Frame := observed fun f : Frame => (f.dom,f.coord)
def valid (f : Frame) := Forward f.coord (points f.dom)
def write (f : Frame) (σ : ℝ) (h : HField) :=
  coordField f.dom f.coord.1 f.coord.2.2 σ h

def ext (f : Frame) (g : SphereMap) : Prop :=
  Extended g half (onSphere f.dom) ∧ ∀ z ∈ H, g (pt z) = pt (f.coord.2.1 z)

def physical (f : Frame) (c : Curve) : Option Curve :=
  if ∃ g, f.ext g then some (c.map (Classical.epsilon f.ext)) else none

def restrict (f : Frame) (U : Window) (h : Fld f.dom) : Patch :=
  ⟨f.dom ⊓ U, restrictField (f.dom ⊓ U) h⟩
end Frame

structure ChartExperiment where
  q : ℝ
  w : Word
  frame : Frame

namespace ChartExperiment
instance : MeasurableSpace ChartExperiment := observed fun p : ChartExperiment => (p.q,p.w,p.frame)
def valid (p : ChartExperiment) : Prop := 0 < p.q ∧ p.w.ordered ∧ p.frame.valid

abbrev Raw := Stage × HField
abbrev Full := Raw × Curve × Option Curve × Patch
abbrev Cut := Option Curve × Option Curve × Patch

def fullObs (p : ChartExperiment) (x : Raw) : Full :=
  (x, x.1.path, p.frame.physical x.1.path, ⟨p.frame.dom, p.frame.write (chi p.q) x.2⟩)

def stopObs (p : ChartExperiment) (S : PrefixStop) (U : Window) (x : Raw) : Cut :=
  let c := x.1.path
  let v := p.frame.restrict U (p.frame.write (chi p.q) x.2)
  if c ∈ S.hits then (some (S.cut c),p.frame.physical (S.cut c),v) else (none,none,v)

def law (p : ChartExperiment) := coupled p.q p.w

/-- The target can include marks. This states the uniform version even when
determination holds on only a subset of the inputs. No measure on inputs. -/
def UniformGraph {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (F : ChartExperiment → Raw → Y) (G : ChartExperiment → Raw → Z) : Prop :=
  ∃ g : ChartExperiment × Y → Z, Measurable g ∧ ∀ p, p.valid →
    Recovers p.law (F p) (G p) →
      ∀ᵐ x ∂p.law, g (p, F p x) = G p x
end ChartExperiment

open ChartExperiment in
/-- 2.3. Joint Borel kernels in variance, list, domain, chart and branch,
including immediate killing. The last clause also allows other Borel observations
encoded in standard Borel spaces. -/
theorem n2_3 :
    (∀ q : ℝ, 0 < q → ∀ w : Word, w.ordered →
      (∃! μ, IsCoupledLaw q w μ) ∧ (∃! ν, IsStageLaw q w ν)) ∧
    ProbKernelOn {p : ChartExperiment | p.valid} (fun p => p.law.map p.fullObs) ∧
    (∀ S : PrefixStop, S.Valid →
      ProbKernelOn {p : ChartExperiment × Window | p.1.valid}
        (fun p => p.1.law.map (p.1.stopObs S p.2)) ∧
      ∀ U : Window, UniformGraph (fun p x => (p.stopObs S U x).2.2)
        (fun p x => (p.stopObs S U x).1)) ∧
    UniformGraph (fun _ x => x.2) (fun _ x => x.1) ∧
    (∀ {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z]
      (F : ChartExperiment → Raw → Y) (G : ChartExperiment → Raw → Z),
      Measurable (Function.uncurry F) → Measurable (Function.uncurry G) →
      UniformGraph F G) := by
  have measurable_frame : Measurable fun p : ChartExperiment => p.frame :=
    measurable_snd.comp (measurable_snd.comp (comap_measurable fun p : ChartExperiment => (p.q, p.w, p.frame)))
  have measurable_coord : Measurable fun p : ChartExperiment => p.frame.coord :=
    measurable_snd.comp ((comap_measurable fun f : Frame => (f.dom, f.coord)).comp measurable_frame)
  have measurable_coordInv : ∀ z : ℂ, Measurable fun p : ChartExperiment => p.frame.coord.2.1 z := fun z =>
    (measurable_pi_apply z).comp (measurable_fst.comp (measurable_snd.comp measurable_coord))
  have measurable_par : Measurable fun p : ChartExperiment =>
      ((chi p.q, p.frame.dom, p.frame.coord) : Lib.N2_3.Par) := by
    have hq : Measurable fun p : ChartExperiment => p.q :=
      measurable_fst.comp (comap_measurable fun p : ChartExperiment => (p.q, p.w, p.frame))
    have hchi : Measurable chi := by
      unfold chi QuantumZipper.chiC
      exact (measurable_const.div Real.continuous_sqrt.measurable).sub
        (Real.continuous_sqrt.measurable.div_const 2)
    exact (hchi.comp hq).prodMk ((measurable_fst.comp ((comap_measurable
      fun f : Frame => (f.dom, f.coord)).comp measurable_frame)).prodMk measurable_coord)
  have o2field : ∃ Ψ : ChartExperiment × Raw → Patch, Measurable Ψ ∧
      ∀ p : ChartExperiment, p.valid → ∀ x : Raw,
        Ψ (p, x) = ⟨p.frame.dom, p.frame.write (chi p.q) x.2⟩ := by
    obtain ⟨Ψ, hΨ, hΨe⟩ := Lib.N2_3.exists_patch_write
    exact ⟨fun q => Ψ ((chi q.1.q, q.1.frame.dom, q.1.frame.coord), q.2.2),
      hΨ.comp ((measurable_par.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)),
      fun p hp x => hΨe _ hp.2.2 x.2⟩
  have o2 : ∃ Φ : ChartExperiment × Raw → Full, Measurable Φ ∧
      ∀ p : ChartExperiment, p.valid → ∀ᵐ x ∂p.law, Φ (p, x) = p.fullObs x := by
    obtain ⟨Ψ, hΨ, hΨe⟩ := o2field
    have hc : Measurable fun q : ChartExperiment × Raw => Curve.ofRaw (Lib.PathMeasurable.raw q.2.1) :=
      Lib.PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)
    have h0 := Lib.N2_3.measurable_physS (G := fun p : ChartExperiment => p.frame.coord.2.1)
      measurable_coordInv
    have h1 : Measurable fun q : ChartExperiment × Raw =>
        (q.1, Curve.ofRaw (Lib.PathMeasurable.raw q.2.1)) := measurable_fst.prodMk hc
    have hph := h0.comp h1
    refine ⟨fun q => (q.2, Curve.ofRaw (Lib.PathMeasurable.raw q.2.1), _ ∘ _ <| q, Ψ q),
      measurable_snd.prodMk (hc.prodMk (hph.prodMk hΨ)), fun p hp => ?_⟩
    filter_upwards [Lib.N2_3.ae_path_coupled hp.1 hp.2.1, Lib.N2_3.ae_trace_coupled hp.1 hp.2.1]
      with x h1 h2
    rw [h1] at h2
    have h4 := Lib.N2_3.physP_eq hp.2.2 h2
    simp only [Function.comp_apply, fullObs]
    rw [hΨe p hp x, h1, ← h4]
    rfl
  have o3 : ∀ S : PrefixStop, S.Valid → ∃ Ψ : (ChartExperiment × Window) × Raw → Cut,
      Measurable Ψ ∧ ∀ p : ChartExperiment, p.valid → ∀ U : Window,
        ∀ᵐ x ∂p.law, Ψ ((p, U), x) = p.stopObs S U x := by
    intro S hS
    classical
    obtain ⟨Ψ, hΨ, hΨe⟩ := Lib.N2_3.exists_patch_write
    have hc : Measurable fun q : (ChartExperiment × Window) × Raw =>
        Curve.ofRaw (Lib.PathMeasurable.raw q.2.1) :=
      Lib.PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)
    have hp1 : Measurable fun q : (ChartExperiment × Window) × Raw =>
        ((chi q.1.1.q, q.1.1.frame.dom, q.1.1.frame.coord) : Lib.N2_3.Par) :=
      measurable_par.comp (measurable_fst.comp measurable_fst)
    have hp2 := hΨ.comp (hp1.prodMk (measurable_snd.comp measurable_snd))
    have hv := Lib.N2_3.measurable_resP.comp (hp2.prodMk (measurable_snd.comp measurable_fst))
    have hcut := hS.2.1.comp hc
    have h0 := Lib.N2_3.measurable_physS (G := fun p : ChartExperiment => p.frame.coord.2.1)
      measurable_coordInv
    have hph := h0.comp ((measurable_fst.comp measurable_fst).prodMk hcut)
    have hsome := Lib.N2_3.measurable_optDec.comp ((measurable_const (a := true)).prodMk hcut)
    have hA : MeasurableSet {q : (ChartExperiment × Window) × Raw |
        Curve.ofRaw (Lib.PathMeasurable.raw q.2.1) ∈ S.hits} := hS.1.preimage hc
    refine ⟨fun q => if Curve.ofRaw (Lib.PathMeasurable.raw q.2.1) ∈ S.hits then
        (Lib.N2_3.optDec (true, S.cut (Curve.ofRaw (Lib.PathMeasurable.raw q.2.1))),
          Lib.N2_3.physS q.1.1.frame.coord.2.1 (S.cut (Curve.ofRaw (Lib.PathMeasurable.raw q.2.1))),
          Lib.N2_3.resP (Ψ ((chi q.1.1.q, q.1.1.frame.dom, q.1.1.frame.coord), q.2.2)) q.1.2)
      else (none, none, Lib.N2_3.resP (Ψ ((chi q.1.1.q, q.1.1.frame.dom, q.1.1.frame.coord), q.2.2))
        q.1.2), ?_, fun p hp U => ?_⟩
    · exact Measurable.ite hA (hsome.prodMk (hph.prodMk hv))
        ((measurable_const (a := (none : Option Curve))).prodMk
          ((measurable_const (a := (none : Option Curve))).prodMk hv))
    filter_upwards [Lib.N2_3.ae_path_coupled hp.1 hp.2.1, Lib.N2_3.ae_trace_coupled hp.1 hp.2.1]
      with x h1 h2
    rw [h1] at h2
    have hw : Lib.N2_3.resP (Ψ ((chi p.q, p.frame.dom, p.frame.coord), x.2)) U =
        p.frame.restrict U (p.frame.write (chi p.q) x.2) := by
      rw [hΨe _ hp.2.2 x.2]
      rfl
    simp only [stopObs, Function.comp_apply]
    rw [h1, hw]
    by_cases hh : Curve.ofRaw (Lib.PathMeasurable.raw x.1) ∈ S.hits
    · rw [if_pos hh, if_pos hh, ← Lib.N2_3.physP_eq hp.2.2
        ((Lib.N2_3.trace_prefix (hS.2.2 _ hh).1).trans h2)]
      rfl
    · rw [if_neg hh, if_neg hh]
  have hK : ProbKernelOn {p : ChartExperiment | p.valid} (fun p => p.law) := by
    obtain ⟨L, hL, hLe⟩ := Lib.N2_3KK.exists_coupled_kernel
    have hqw : Measurable fun p : ChartExperiment => (p.q, p.w) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp
        (comap_measurable fun p : ChartExperiment => (p.q, p.w, p.frame))
    exact ⟨⟨fun p => L (p.q, p.w), hL.comp hqw, fun p hp => hLe p.q p.w hp.1 hp.2.1⟩,
      fun p hp => Lib.N2_3KK.isProbabilityMeasure_coupled hp.1 hp.2.1⟩
  have := Lib.N2_3.standardBorelSpace_pcode
  refine ⟨Lib.N2_3.clause1, ?_, fun S hS => ⟨?_, fun U => ?_⟩, ?_, ?_⟩
  · obtain ⟨Φ, hΦ, hΦF⟩ := o2
    exact Lib.N2_3Graph.probKernelOn_map_ae hK measurable_id (fun p hp => hp) hΦ hΦF
  · obtain ⟨Ψ, hΨ, hΨS⟩ := o3 S hS
    exact Lib.N2_3Graph.probKernelOn_map_ae hK measurable_fst (fun p hp => hp) hΨ
      fun p hp => hΨS p.1 hp p.2
  · obtain ⟨Ψ, hΨ, hΨS⟩ := o3 S hS
    have hU : Measurable fun q : ChartExperiment × Raw => Ψ ((q.1, U), q.2) :=
      hΨ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    refine Lib.N2_3Graph.exists_uniform_graph_code (F := fun p x => (p.stopObs S U x).2.2) hK
      Lib.N2_3.measurable_pcode
      (Lib.N2_3.measurable_pcode.comp (measurable_snd.comp (measurable_snd.comp hU))) ?_
      (dY := fun q => Lib.N2_3.pdec q.2) (fun _ => Lib.N2_3.measurable_pdec)
      (fun p _ => Filter.Eventually.of_forall fun x => Lib.N2_3.pdec_pcode _)
      Lib.N2_3.measurable_optCode (Lib.N2_3.measurable_optCode.comp (measurable_fst.comp hU)) ?_
      (Lib.N2_3.measurable_optDec.comp measurable_snd)
      (fun p _ => Filter.Eventually.of_forall fun x => Lib.N2_3.optDec_optCode _)
    · intro p hp
      filter_upwards [hΨS p hp U] with x hx
      simp only [Function.comp_apply, hx]
    · intro p hp
      filter_upwards [hΨS p hp U] with x hx
      simp only [Function.comp_apply, hx]
  · have := Lib.N2_3.standardBorelSpace_stageCode
    exact Lib.N2_3Graph.exists_uniform_graph_decode (F := fun _ x => x.2) hK
      (measurable_snd.comp measurable_snd) Lib.N2_3.measurable_code
      (Lib.N2_3.measurable_code.comp (measurable_fst.comp measurable_snd))
      (Lib.N2_3.measurable_decode.comp measurable_snd)
      fun p hp => Lib.N2_3.ae_decode_coupled hp.1 hp.2.1
  · intro Y Z _ _ _ _ _ F G hF hG
    exact IGBlueprint.Lib.N2_3Graph.exists_uniform_graph hK hF hG

end IGBlueprint
