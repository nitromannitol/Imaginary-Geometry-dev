import IGBlueprint.Lib.PrintedIV19
import IGBlueprint.Lib.PrintedP4Line
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N7_3Base

/-!
# Theorem 1.9 of Imaginary Geometry IV with the cone point on the boundary

The field `h - α arg` in the half-plane, whose cone point is `0` on the real line, is a field
with piecewise constant boundary data: the data of `h` is lowered by `απ` on the negative
half-line.  Hence the two cases of Theorem 1.9 with a line from the real line apply to it.  The
case of two lines from the real line is `boundaryCrossOnce`.  The case of a ray from a point of
the half-plane and a line from the real line is `mixedCrossOnce_of`, which assumes `CoverShared`,
the covering of a line from the real line by rays.  `CoverShared` is the one hypothesis here.

The wide gap of two lines from the real line is not claimed: if the angle of the line from the
right start minus the angle of the line from the left start is `π` or more, nothing is said
about the number of their crossings.

That no line crosses itself is proved here.  For a line from the real line it follows from
the fact that the line has no double point, and for a ray from a point of the half-plane it
follows from the bound of one crossing between two rays, applied to the ray and itself.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.PrintedIV

/-- The step data of `h - α arg`. -/
def coneSteps (b : Steps) (α : ℝ) : Steps :=
  ⟨fun x => b.value x - (if x < 0 then α * π else 0), insert 0 b.changes⟩

/-- The field `h - α arg`. -/
def coneField (α : ℝ) (h : HField) : HField :=
  pullAdd hWin (fun z => z) (fun z => -α * z.arg) h

theorem coneSteps_valid (b : Steps) (α : ℝ) (hb : b.valid) : (coneSteps b α).valid := by
  intro y hy
  simp only [coneSteps, Finset.mem_insert, not_or] at hy
  have h0 : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) := by
    rcases lt_or_gt_of_ne hy.1 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact iff_of_true hz h
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le)
  filter_upwards [hb y hy.2, h0] with z h1 h2
  show b.value z - (if z < 0 then α * π else 0) = b.value y - (if y < 0 then α * π else 0)
  rw [h1, if_congr h2 rfl rfl]

private theorem harmonicOnNhd_arg :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ => z.arg) QuantumZipper.H := by
  intro z hz
  have hz' : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))
  have h := (analyticAt_clog hz').harmonicAt_im
  have e : (fun w => (Complex.log w).im) = Complex.arg := funext Complex.log_im
  rwa [e] at h

/-- Subtracting `α arg` from the harmonic extension of the data of `h`. -/
theorem coneExt {b : Steps} {α : ℝ} {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension b.value (b.changes : Set ℝ) u) :
    InteractingSLE.IsBoundedHarmonicExtension (coneSteps b α).value
      ((coneSteps b α).changes : Set ℝ) (fun z => u z - α * z.arg) := by
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := hu
  refine ⟨h1.sub (InteractingSLE.Impl.harmonicOnNhd_const_mul α harmonicOnNhd_arg),
    ⟨C + |α| * π, fun z hz => ?_⟩, fun x hx => ?_⟩
  · calc |u z - α * z.arg| ≤ |u z| + |α * z.arg| := abs_sub _ _
      _ ≤ C + |α| * π := by
        rw [abs_mul]
        exact add_le_add (hC z hz)
          (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) (abs_nonneg _))
  · simp only [coneSteps, Finset.coe_insert, mem_insert_iff, not_or] at hx
    show Tendsto (fun z => u z - α * z.arg) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (b.value x - if x < 0 then α * π else 0))
    have harg : Tendsto Complex.arg (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (if x < 0 then π else 0)) := by
      rcases lt_or_gt_of_ne hx.1 with h | h
      · rw [ite_eq_left h]
        exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ))
          (by simpa using h) (Complex.ofReal_im x)).mono_left
          (nhdsWithin_mono _ fun w (hw : w ∈ QuantumZipper.H) => show 0 ≤ w.im from le_of_lt hw)
      · rw [ite_eq_right (not_lt.2 h.le)]
        have hs : (x : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h))
        have := (Complex.continuousAt_arg hs).tendsto
        rw [Complex.arg_ofReal_of_nonneg h.le] at this
        exact this.mono_left nhdsWithin_le_nhds
    have h4 := (h3 x hx.2).sub (harg.const_mul α)
    have e : (b.value x - if x < 0 then α * π else 0) =
        b.value x - α * (if x < 0 then π else 0) := by
      split_ifs <;> ring
    rw [e]
    exact h4

private theorem continuousOn_coneTerm (α : ℝ) :
    ContinuousOn (fun z : ℂ => -α * z.arg) (points hWin) := fun _ hz =>
  (continuousAt_const.mul (Complex.continuousAt_arg
    (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))))).continuousWithinAt

private theorem integrable_mul_test {g : ℂ → ℝ} (hg : ContinuousOn g (points hWin))
    (φ : Test hWin) : Integrable fun z => g z * φ z := by
  have h1 : IntegrableOn (fun z => g z * φ z) (tsupport φ) :=
    ((hg.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans (subset_tsupport _))).1 h1

theorem coneField_apply (α : ℝ) (h : HField) (φ : Test hWin) :
    coneField α h φ = h φ + ∫ z, -α * z.arg * φ z := by
  have e : asTest hWin (fun z => φ z) = φ :=
    DFunLike.ext _ _ (Classical.epsilon_spec (p := fun ψ : Test hWin => ∀ z, ψ z = φ z)
      ⟨φ, fun _ => rfl⟩)
  have := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_id_apply (U := hWin) (V := hWin) le_rfl
    (continuousOn_coneTerm α) h φ
  rw [e] at this
  exact this

private theorem mean_continuousOn {b : Steps} (hb : b.valid) :
    ContinuousOn b.mean (points hWin) := fun z hz =>
  ((IGBlueprint.Lib.N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt

/-- `h - α arg` is the field with the boundary data `coneSteps b α`. -/
theorem cone_gff {b : Steps} (hb : b.valid) (α : ℝ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) :
    InteractingSLE.IsGFFWithBoundaryData P (fun ω => coneField α (h ω))
      (coneSteps b α).value (coneSteps b α).changes := by
  have hm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  refine ⟨?_, fun u' hu' => ?_⟩
  · refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [coneField_apply]
    exact ((LQGMetric.measurable_distOn_apply φ).comp hh.1).add_const _
  · have he : EqOn u' (fun z => b.mean z - α * z.arg) QuantumZipper.H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension
        (coneSteps b α).changes.finite_toSet (coneExt hm) hu'
    have e : (fun (φ : Test hWin) ω => coneField α (h ω) φ - ∫ z, u' z * φ z) =
        fun φ ω => h ω φ - ∫ z, b.mean z * φ z := by
      funext φ ω
      have h1 : ∫ z, u' z * φ z = (∫ z, b.mean z * φ z) + ∫ z, -α * z.arg * φ z := by
        rw [← integral_add (integrable_mul_test (mean_continuousOn hb) φ)
          (integrable_mul_test (continuousOn_coneTerm α) φ)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ QuantumZipper.H
        · simp only [he hz]; ring
        · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (φ.tsupport_subset hs)
          simp only [this, mul_zero, add_zero]
      rw [coneField_apply, h1]; ring
    have h0 := hh.2 b.mean hm
    exact cast (congrArg (fun F => LQGMetric.IsZBGFFProcess hWin F P) e.symm) h0

/-- A field with step data has the law attached to that data. -/
theorem law_of_stepData {c : Steps} (hc : c.valid) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h c.value c.changes) : HasLawOn P h c.law := by
  have hm := IGBlueprint.Lib.N25_6Fin.mean_spec hc
  have hL : LocallyIntegrableOn c.mean (points hWin) :=
    (mean_continuousOn hc).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hg : GFF P h c.mean := ⟨inferInstance, hh.1, hh.2 c.mean hm⟩
  have h1 := ((IGBlueprint.Lib.N25_2.gff_iff hL).1 hg).2.2
  have h2 := IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero IGBlueprint.Lib.N37_3.hWin_adm h1
  have h3 := IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero IGBlueprint.Lib.N37_3.hWin_adm
    (IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw IGBlueprint.Lib.N37_3.hWin_adm hL)
  refine ⟨hh.1.aemeasurable, ?_⟩
  have key : ∀ {Q : Type} [MeasurableSpace Q] (μ : Measure Q) (f : Q → HField), Measurable f →
      μ.map f = (μ.map fun x => f x - regular hWin c.mean).map
        (fun T => T + regular hWin c.mean) := by
    intro Q _ μ f hf
    have hsub : Measurable fun x => f x - regular hWin c.mean :=
      (IGBlueprint.Lib.N25_2.measurable_sub_fld (regular hWin c.mean)).comp hf
    rw [Measure.map_map (IGBlueprint.Lib.N25_2.measurable_add_fld (regular hWin c.mean)) hsub]
    congr 1
    funext x
    simp only [Function.comp_apply, sub_add_cancel]
  rw [key P h hh.1, h2, ← h3]
  exact (key c.law id measurable_id).symm.trans Measure.map_id

private theorem selfCrossings_of_pos {a : Passage}
    (h : ∀ s t, a.localArc s → a.localArc t → a.pos s = a.pos t → s = t) :
    a.selfCrossings = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨⟨e, ⟨hs, ht, hp⟩, -⟩, hlt⟩ := hq
  exact absurd (h _ _ hs ht hp) (ne_of_lt hlt)

/-- A flow line from the real line does not cross itself. -/
theorem boundary_selfCrossings (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (hlaw : HasLawOn P h b.law) (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    ∀ᵐ ω ∂P, (boundaryPassage k θ (X ω)).selfCrossings = ∅ := by
  have main : ∀ᵐ f ∂b.law, (boundaryPassage k θ (b.line k x θ f)).selfCrossings = ∅ := by
    have := IGBlueprint.Lib.N42_1Fin.prob_law hk hb
    obtain ⟨Γ, ζ, hF⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ)
      (IGBlueprint.Lib.N27_4Fin.gff_law hb)
    by_cases hw : (b.word k x θ).ready
    · filter_upwards [IGBlueprint.Lib.N27_4Fin.line_facts hk hb hw hF] with f hf
      obtain ⟨⟨τ, R⟩, -, -⟩ := hf
      refine selfCrossings_of_pos fun s t hs ht he => ?_
      have mem : ∀ r, (boundaryPassage k θ (b.line k x θ f)).localArc r → r ∈ Ico (0 : ℝ) 1 := by
        rintro r ⟨d, hd, hI, -⟩
        have h1 := hI (show r ∈ Icc (r - d) (r + d) from ⟨by linarith, by linarith⟩)
        rw [R.I] at h1
        exact Ioo_subset_Ico_self h1
      have hs' := mem s hs
      have ht' := mem t ht
      rw [R.pos s hs', R.pos t ht'] at he
      exact R.mono.injOn hs' ht' (R.inj (R.lt s hs') (R.lt t ht') he)
    · obtain ⟨h', Y, hT, -, -, hlaw', -, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
      have hord : (b.word k x θ).ordered := IGBlueprint.Lib.N5_2.word_ordered b k x θ
      have a1 : ∀ᵐ y ∂coupled k (b.word k x θ), graphPath k (b.word k x θ) y.2 = y.1.path :=
        ae_of_ae_map (IGBlueprint.Lib.N37_3.aemeasurable_pathPair hk.1 hord)
          (IGBlueprint.Lib.N15_6.fieldGraph_graphPath hk.1 hord).2
      rw [← hlaw'.2] at a1
      filter_upwards [ae_of_ae_map hlaw'.1 a1, hae] with f h1 ⟨_, hgen, _, _, β, hpath⟩
      -- the lifetime is zero
      have hlife : (Y f).life = 0 := by
        by_contra hne
        have ht : (((0 : ℝ≥0) : ℝ≥0∞)) < (Y f).life := by
          rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
        obtain ⟨hw0, hl, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := id hpath
        refine hw ⟨hord, ?_⟩
        have h2 := hn 0 ht
        simp only [hw0, hl, hr] at h2
        exact h2
      have h0 : (Y f).η 0 = 0 := by
        obtain ⟨⟨h0, -, -⟩, -⟩ := hgen
        simpa using h0
      have hstop : ∀ t : ℝ≥0, (Y f).η t = 0 := fun t => by
        obtain ⟨-, -, hs, -⟩ := hgen
        rw [hs t (by rw [hlife]; exact bot_le), hlife]
        exact h0
      have hfun : (Y f).fromTime = fun _ => pt 0 := by
        funext u
        unfold Stage.fromTime Stage.endPoint
        split
        · rw [hstop]
        · rw [ite_eq_right (by rw [hlife]; exact ENNReal.zero_ne_top), hstop]
      have hY : (Y f).path = Curve.const (pt 0) := congrArg Curve.ofFun hfun
      have he : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) f = h' f :=
        IGBlueprint.Lib.N27_4Fin.translate_eq (hT f)
      have hline : b.line k x θ f = Curve.const (translate (x : ℂ) (pt 0)) := by
        unfold Steps.line
        dsimp only
        rw [he, h1, hY]
        refine congrArg Curve.ofFun (funext fun u => ?_)
        rw [Function.comp_apply, IGBlueprint.Lib.N7_3Base.curve_const_run]
      have hpos : ∀ r, (boundaryPassage k θ (b.line k x θ f)).pos r = (x : ℂ) := fun r => by
        show value ((b.line k x θ f).run r) = (x : ℂ)
        rw [hline, IGBlueprint.Lib.N7_3Base.curve_const_run]
        show (0 : ℂ) + (x : ℂ) = (x : ℂ)
        rw [zero_add]
      refine selfCrossings_of_pos fun s t hs _ _ => ?_
      obtain ⟨d, hd, -, -, hi, -⟩ := hs
      have h3 := hi (show s - d ∈ Icc (s - d) (s + d) from ⟨le_rfl, by linarith⟩)
        (show s ∈ Icc (s - d) (s + d) from ⟨by linarith, by linarith⟩)
        (by rw [hpos, hpos])
      linarith
  have h1 := (line_graph hk.1 hX).2
  rw [← hlaw.2] at main
  filter_upwards [h1, ae_of_ae_map hlaw.1 main] with ω e hm
  rw [e]
  exact hm

/-- A ray from a point of the domain does not cross itself. -/
theorem ray_selfCrossings (k : ℝ) (hk : flowing k) (b : Background) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (z : ℂ) (θ : ℝ)
    (h : Ω → Fld b.U) (γ : Ω → Ray) (hb : b.fits (.flow k 0 0)) (hlaw : HasLawOn P h b.law)
    (hs : RaySample b (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, (Passage.ray b.U z (γ ω) k θ).selfCrossings = ∅ := by
  have hf : SameField b k P (fun _ : Fin 2 => z) (fun _ => θ) h (fun ω _ => γ ω) :=
    ⟨hk, hb, inferInstance, hlaw, fun _ => hs⟩
  filter_upwards [n29_11 b k P _ _ h _ hf] with ω h1
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨hc, hlt⟩ := hq
  have e := Set.encard_le_one_iff.1 h1 _ _ hc (mem_crossPairs_swap hc)
  exact absurd (congrArg Prod.fst e) (ne_of_lt hlt)

/-- **Theorem 1.9 with the cone point `0` on the boundary.** The field `h - α arg` has step
data and no line crosses itself.  Two lines cross at most once, for two lines from the real line
when the angle gap is below `π`.  The hypothesis `CoverShared` is used only for the bound for a
ray and a line from the real line. -/
theorem theorem_1_9_apex_boundary_of (k α : ℝ) (hk : flowing k) (hcov : CoverShared)
    (b : Steps) (hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) :
    let b' := coneSteps b α
    let h' := fun ω => coneField α (h ω)
    (b'.valid ∧ InteractingSLE.IsGFFWithBoundaryData P h' b'.value b'.changes ∧
      HasLawOn P h' b'.law) ∧
    (∀ (y θ φ : ℝ) (X Y : Ω → Curve), BoundaryLine k b' 0 θ P h' X →
      BoundaryLine k b' y φ P h' Y →
      ∀ᵐ ω ∂P,
        let A := boundaryPassage k θ (X ω)
        let B := boundaryPassage k φ (Y ω)
        ((0 < y → φ - θ < π) → (y < 0 → θ - φ < π) →
          (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1) ∧
          A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) ∧
    (∀ (θ φ : ℝ) (z : ℂ) (X : Ω → Curve) (γ : Ω → Ray), BoundaryLine k b' 0 θ P h' X →
      RaySample (.proper hWin b'.mean) (.flow k 0 0) P z φ h' γ →
      ∀ᵐ ω ∂P,
        let A := boundaryPassage k θ (X ω)
        let B := Passage.ray hWin z (γ ω) k φ
        (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
          A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) := by
  intro b' h'
  have hb' : b'.valid := coneSteps_valid b α hb
  have hh' : InteractingSLE.IsGFFWithBoundaryData P h' b'.value b'.changes := cone_gff hb α hh
  have hl' : HasLawOn P h' b'.law := law_of_stepData hb' hh'
  refine ⟨⟨hb', hh', hl'⟩, ?_, ?_⟩
  · intro y θ φ X Y hX hY
    have hcross : (0 < y → φ - θ < π) → (y < 0 → θ - φ < π) → ∀ᵐ ω ∂P,
        ((boundaryPassage k θ (X ω)).crossPairs (boundaryPassage k φ (Y ω))).encard ≤ 1 ∧
        ((boundaryPassage k φ (Y ω)).crossPairs (boundaryPassage k θ (X ω))).encard ≤ 1 :=
      fun g1 g2 => by
        have g : NarrowGap 0 y θ φ :=
          ⟨fun h => by linarith [g2 h], fun h => by linarith [g1 h]⟩
        exact (boundaryCrossOnce k hk P 0 y θ φ b' hb' h' hh' g X Y hX hY).and
          (boundaryCrossOnce k hk P y 0 φ θ b' hb' h' hh' ⟨g.2, g.1⟩ Y X hY hX)
    have hgap : ∀ᵐ ω ∂P, (0 < y → φ - θ < π) → (y < 0 → θ - φ < π) →
        ((boundaryPassage k θ (X ω)).crossPairs (boundaryPassage k φ (Y ω))).encard ≤ 1 ∧
        ((boundaryPassage k φ (Y ω)).crossPairs (boundaryPassage k θ (X ω))).encard ≤ 1 := by
      by_cases g : (0 < y → φ - θ < π) ∧ (y < 0 → θ - φ < π)
      · filter_upwards [hcross g.1 g.2] with ω h1 _ _
        exact h1
      · exact Eventually.of_forall fun ω g1 g2 => absurd ⟨g1, g2⟩ g
    filter_upwards [hgap, boundary_selfCrossings k hk b' hb' 0 θ P h' hl' X hX,
      boundary_selfCrossings k hk b' hb' y φ P h' hl' Y hY] with ω h1 h3 h4
    exact ⟨h1, h3, h4⟩
  · intro θ φ z X γ hX hγ
    have hlaw : HasLawOn P h' (Background.proper hWin b'.mean).law := by
      have e : (Background.proper hWin b'.mean).law = b'.law :=
        ite_eq_right IGBlueprint.Lib.N25_6Fin.hWin_ne_top
      rw [e]
      exact hl'
    filter_upwards [mixedCrossOnce_of k hk hcov P 0 φ θ z b' hb' h' hh' hl' γ hγ X hX,
      boundary_selfCrossings k hk b' hb' 0 θ P h' hl' X hX,
      ray_selfCrossings k hk (.proper hWin b'.mean) P z φ h' γ
        (IGBlueprint.Lib.N43_1Fin.half_fits hb') hlaw hγ] with ω h1 h2 h3
    exact ⟨h1.2, h1.1, h2, h3⟩

end IGBlueprint.PrintedIV
