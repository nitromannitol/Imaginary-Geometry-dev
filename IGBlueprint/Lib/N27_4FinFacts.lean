import IGBlueprint.Lib.N27_4FinSides
import IGBlueprint.Lib.N27_4FinEarly
import IGBlueprint.Lib.N27_4FinLaw
import InteractingSLE.Spec.Exist.FlowField

/-!
# Node 27.4: path facts for the flow lines of any field with step data

`ae_nice`: the path of a flow line is regular, injective, starts at its root and stays in the closed
half plane. `ae_full`: with a legal word it is a full proper curve. `path_pair`: two flow lines
from one root with two angles satisfy the hypotheses of 5.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE
open InteractingSLE.Supp9B

/-- The path facts of one line. -/
structure Nice (x : ℝ) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Prop where
  reg : Regular Γ ζ
  inj : InjOn Γ {t | (t : ℝ≥0∞) < ζ}
  pos : 0 < ζ
  zero : Γ 0 = x
  im : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (Γ t).im

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ}
  {b : Steps} {h : Ω → HField} {x θ : ℝ}

theorem ae_nice (hk : flowing k) (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hw : (b.word k x θ).ready) {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h Γ ζ) : ∀ᵐ ω ∂P, Nice x (Γ ω) (ζ ω) := by
  filter_upwards [N5_2.ae_continuousOn hF, N5_2.ae_transient hk.1 hw.1 hF,
    ae_line hk hb hh hF (A := fun h => completedTrace (Γ h) (ζ h))
      (Eventually.of_forall fun _ => rfl) hw] with ω h2 h3 h4
  obtain ⟨X, hg, hs, -, hl, hlζ, hη, -⟩ := h4
  have hX : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → Γ ω t = X.η t + x := fun t ht => by rw [hη t ht]; ring
  refine ⟨⟨h2, h3⟩, ?_, hlζ ▸ hl, ?_, ?_⟩
  · intro s hs' t ht hst
    have hs'' : (s : ℝ≥0∞) < ζ ω := hs'
    have ht'' : (t : ℝ≥0∞) < ζ ω := ht
    rw [hX s hs''.le, hX t ht''.le] at hst
    exact hs.1 (show (s : ℝ≥0∞) < X.life from hlζ ▸ hs'') (show (t : ℝ≥0∞) < X.life from hlζ ▸ ht'')
      (add_right_cancel hst)
  · rw [hX 0 (by simp)]
    obtain ⟨⟨h0, -, -⟩, -⟩ := hg
    have : X.η 0 = 0 := by simpa using h0
    rw [this, zero_add]
  · intro t ht
    rw [hX t ht]
    have := hg.2.1 t (ht.trans_eq hlζ.symm)
    simpa using this

theorem ready_of_legal' {w : Word} (hw : w.legal) : w.ready := N5_2.ready_of_legal hw

/-- The curve of a line, moved to its root, with the shifted field. -/
theorem path_line (hk : flowing k) {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hw : (b.word k x θ).ready)
    (hF : IsFlowLine k b.value b.changes x θ P h Γ ζ) :
    PathOf k (b.word k x θ) P
        (fun ω => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω))
        (fun ω => completedTrace (fun t => Γ ω t - x) (ζ ω)) ∧
      ∀ᵐ ω ∂P, Regular (Γ ω) (ζ ω) := by
  obtain ⟨h', hT, -, hP⟩ := flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω))
    (Eventually.of_forall fun _ => rfl)
  have hr : ∀ᵐ ω ∂P, Regular (Γ ω) (ζ ω) := by
    filter_upwards [N5_2.ae_continuousOn hF, N5_2.ae_transient hk.1 hw.1 hF] with ω h1 h2
      using ⟨h1, h2⟩
  refine ⟨?_, hr⟩
  have e : (fun ω => (completedTrace (fun t => Γ ω t - x) (ζ ω),
      pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω))) =ᵐ[P]
      fun ω => ((completedTrace (Γ ω) (ζ ω)).map (translate (-x)), h' ω) := by
    filter_upwards [hr] with ω h1
    rw [map_translate_ct h1 x]
    exact congrArg _ (translate_eq (hT ω))
  exact ⟨hP.1.congr e.symm, (Measure.map_congr e).trans hP.2⟩

/-- A line with a legal word is a full proper curve. -/
theorem ae_full (hk : flowing k) (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hw : (b.word k x θ).legal) {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h Γ ζ) :
    ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ IsProperCurve (Γ ω) ∧
      N5_3Fin.Good (completedTrace (fun t => Γ ω t - x) (ζ ω)) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hr := N5_2.ready_of_legal hw
  have hP := (path_line hk hr hF).1
  have hlaw : HasLawOn P (fun ω => completedTrace (fun t => Γ ω t - x) (ζ ω))
      (chordal k (b.word k x θ)) := by
    refine ⟨measurable_fst.comp_aemeasurable hP.1, ?_⟩
    rw [← N15_6.paired_fst hk.1 hr.1, ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hP.1]
    rfl
  have hg := N5_3Fin.legal_good hko hw
  rw [← hlaw.2] at hg
  filter_upwards [ae_nice hk hb hh hr hF, ae_of_ae_map hlaw.1 hg] with ω h1 h2
  have h3 : ζ ω = ⊤ := by
    by_contra hne
    have hreg : Regular (fun t => Γ ω t - x) (ζ ω) :=
      ⟨h1.reg.1.sub continuousOn_const, fun h => absurd h hne⟩
    obtain ⟨φ, -, -, -, hφ, h4⟩ := ct_clock hreg (fun s hs t ht hst => h1.inj hs ht (by simpa using hst)) h1.pos
    have h5 : φ 1 = 1 := by
      have := (h4 1).not.2 (by simp)
      exact le_antisymm (φ 1).2.2 (not_lt.1 this)
    have h6 := hφ 1
    rw [h5] at h6
    have h7 : (completedTrace (fun t => Γ ω t - x) (ζ ω)).run 1 = pole := h2.2.2.1
    rw [show ((1 : I) : ℝ) = 1 from rfl, h7, ctFun] at h6
    simp [hne, pt, pole] at h6
  refine ⟨h3, ?_, h2⟩
  have hcont : Continuous (Γ ω) := by
    refine continuousOn_univ.1 ?_
    convert h1.reg.1 using 1
    ext t; simp [h3]
  refine ⟨hcont, fun s t hst => h1.inj (by simp [h3]) (by simp [h3]) hst, fun t => h1.im t (by simp [h3]), ?_⟩
  have h5 : Tendsto ((fun z : ℂ => (z : Sph)) ∘ Γ ω) atTop (𝓝 pole) := h1.reg.2 h3
  rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
    ← OnePoint.comap_coe_nhds_infty]
  exact tendsto_comap_iff.2 h5

/-- Two angles at one root differ by a constant height. -/
theorem diffBy_angles (hk : 0 < k) (hb : b.valid) (x θ θ' : ℝ) :
    DiffBy k ((θ - θ') * chi k) (b.word k x θ) (b.word k x θ') := by
  intro y hy
  rw [word_heights hk hb x θ fun h => hy (Or.inl h), word_heights hk hb x θ' fun h => hy (Or.inr h)]
  ring

theorem pull_shift (x c c' : ℝ) (h : HField) :
    shift (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => c) h) (c' - c) =
      pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => c') h := by
  have h1 := Exist.isTranslateAddConst_flowField x c h
  rw [translate_eq h1]
  symm
  refine translate_eq fun φ φ' hφ => ?_
  rw [N25_2Pin.shift_apply, h1 φ φ' hφ]
  show h φ + c * (∫ z, φ' z) + (c' - c) * (∫ z, φ' z) = h φ + c' * ∫ z, φ' z
  ring

/-- **5.3 for two lines from one root.** -/
theorem pair_law (hk : flowing k) (hb : b.valid) {θ' : ℝ} (hθ : θ' < θ)
    (hw : (b.word k x θ).legal) (hw' : (b.word k x θ').legal)
    {Γ Δ : Ω → ℝ≥0 → ℂ} {ζ ξ : Ω → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes x θ P h Γ ζ)
    (hG : IsFlowLine k b.value b.changes x θ' P h Δ ξ) :
    let L := fun ω => completedTrace (fun t => Γ ω t - x) (ζ ω)
    let R := fun ω => completedTrace (fun t => Δ ω t - x) (ξ ω)
    let F := fun ω => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω)
    let D := (θ - θ') * chi k
    0 < D ∧
    Conditional P L (fun ω => (R ω, shift (F ω) (-D)))
      (ReadsSecond k .right (b.word k x θ') (D / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, F ω)) (ReadsSecond k .left (b.word k x θ) (D / lam k - 2)) := by
  intro L R F D
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hD : 0 < D := mul_pos (sub_pos.2 hθ) hχ
  have h1 := (path_line hk (N5_2.ready_of_legal hw) hF).1
  have h2 := (path_line hk (N5_2.ready_of_legal hw') hG).1
  have e : (fun ω => shift (F ω) (-D)) =
      fun ω => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ' * chi k) (h ω) := by
    funext ω
    rw [← pull_shift x (θ * chi k) (θ' * chi k) (h ω)]
    congr 1
    show -((θ - θ') * chi k) = _
    ring
  rw [← e] at h2
  exact ⟨hD, N5_3Fin.n5_3 P inferInstance k D ⟨hk.1, hk.2.le⟩ hD _ _ hw hw'
    (diffBy_angles hk.1 hb x θ θ') (fun h4 => absurd h4 hk.2.ne) F L R h1 h2⟩

end IGBlueprint.Lib.N27_4Fin
