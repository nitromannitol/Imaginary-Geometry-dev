import IGBlueprint.Lib.PrintedIV19ConeApexClosed
import IGBlueprint.Lib.PrintedP4Domain

/-!
# Theorem 1.9, cone point on the boundary, in a simply connected domain given by a chart

`theorem_1_9_apex_boundary` carried to the domain `c.D`. The first start is the boundary point of `D`
which the chart takes from `0`. The singular term is `α arg` of the chart variable: it is `0` on the
boundary arc which comes from `(0, ∞)` and `απ` on the arc which comes from `(-∞, 0)`. Lines, starting
points and crossings are read in the chart; the fields are fields on `D`.

**Not claimed:** two starts on the boundary with
(angle at the right start) - (angle at the left start) `≥ π`, and `β ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.PrintedIV.Domain

/-- The field `h - α arg` on `D`, the argument being that of the chart variable. -/
def chartConeField (c : Chart) (α : ℝ) (h : Fld c.D) : Fld c.D :=
  pullAdd c.D (fun w => w) (fun w => -α * (c.inv w).arg) h

/-- The singular term on `D` is continuous. -/
theorem continuousOn_chartConeTerm (c : Chart)
    (hf : SupercriticalConformalCovariance.IsConformalBijection c.f (points hWin) (points c.D))
    (α : ℝ) : ContinuousOn (fun w => -α * (c.inv w).arg) (points c.D) := by
  have h0 : ContinuousOn (fun z : ℂ => -α * z.arg) (points hWin) := fun _ hz =>
    (continuousAt_const.mul (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))))).continuousWithinAt
  exact h0.comp (SupercriticalConformalCovariance.Reversal.inverse_conformal hf).1.continuousOn
    hf.2.surjOn.mapsTo_invFunOn

/-- Reading `h - α arg` in the chart is subtracting `α arg` from the pull back of `h`. -/
theorem pull_chartConeField (c : Chart) (hc : c.good) (k α : ℝ) (h : Fld c.D) :
    c.pull k (chartConeField c α h) = coneField α (c.pull k h) := by
  obtain ⟨-, hf, hl⟩ := hc
  have hgc : ContinuousOn (fun z => -chi k * c.a z) (points hWin) := continuousOn_const.mul hl.1
  have hcone := continuousOn_chartConeTerm c hf α
  ext φ
  rw [coneField_apply]
  show pullAdd hWin c.f (fun z => -chi k * c.a z) (chartConeField c α h) φ =
    pullAdd hWin c.f (fun z => -chi k * c.a z) h φ + ∫ z, -α * z.arg * φ z
  rw [Lib.N9_5Fin.pull_eq hf hgc, Lib.N9_5Fin.pull_eq hf hgc]
  have h1 : chartConeField c α h (SupercriticalConformalCovariance.confPushTest hf φ) = h (SupercriticalConformalCovariance.confPushTest hf φ) +
      ∫ w, -α * (c.inv w).arg * SupercriticalConformalCovariance.confPushTest hf φ w := by
    have e : asTest c.D (fun w => SupercriticalConformalCovariance.confPushTest hf φ w) = SupercriticalConformalCovariance.confPushTest hf φ :=
      DFunLike.ext _ _ (Classical.epsilon_spec
        (p := fun ψ : Test c.D => ∀ w, ψ w = SupercriticalConformalCovariance.confPushTest hf φ w) ⟨_, fun _ => rfl⟩)
    have := Lib.N27_1.Q025.Items.Transfer.pullAdd_id_apply (U := c.D) (V := c.D) le_rfl hcone h
      (SupercriticalConformalCovariance.confPushTest hf φ)
    rw [e] at this
    exact this
  have h2 : ∫ w, -α * (c.inv w).arg * SupercriticalConformalCovariance.confPushTest hf φ w = ∫ z, -α * z.arg * φ z := by
    rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hf φ
      (fun w => -α * (c.inv w).arg)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points hWin
    · have hz' : c.inv (c.f z) = z := hf.2.injOn.leftInvOn_invFunOn hz
      simp only [hz']
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (φ.tsupport_subset hs)
      simp only [this, mul_zero]
  rw [h1, h2]
  ring

/-- With the cone point at a boundary point of `D` there is no self-crossing, and there is at most
one crossing, for two lines from the boundary when the angle gap is below `π`. -/
theorem theorem_1_9_apex_boundary_domain (k α : ℝ) (hk : flowing k) (c : Chart) (hc : c.good)
    (b : Steps) (hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld c.D) (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b))) :
    let b' := coneSteps b α
    let h₁ := fun ω => chartConeField c α (h ω)
    let h' := fun ω => c.pull k (h₁ ω)
    -- the field with the cone is a field of the domain with step data in the chart
    (b'.valid ∧ Measurable h₁ ∧ HasLawOn P h₁ (gffLaw c.D (c.mean k b')) ∧
      InteractingSLE.IsGFFWithBoundaryData P h' b'.value b'.changes ∧ HasLawOn P h' b'.law) ∧
    -- the line from the cone point and a line from a boundary point (chart point y, y = 0 allowed)
    (∀ (y θ φ : ℝ) (X Y : Ω → Curve), BoundaryLine k b' 0 θ P h' X →
      BoundaryLine k b' y φ P h' Y →
      ∀ᵐ ω ∂P,
        let A := boundaryPassage k θ (X ω)
        let B := boundaryPassage k φ (Y ω)
        ((0 < y → φ - θ < π) → (y < 0 → θ - φ < π) →
          (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1) ∧
          A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) ∧
    -- the line from the cone point and a line from an interior point (chart point z)
    (∀ (θ φ : ℝ) (z : ℂ) (X : Ω → Curve) (γ : Ω → Ray), BoundaryLine k b' 0 θ P h' X →
      RaySample (.proper hWin b'.mean) (.flow k 0 0) P z φ h' γ →
      ∀ᵐ ω ∂P,
        let A := boundaryPassage k θ (X ω)
        let B := Passage.ray hWin z (γ ω) k φ
        (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
          A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) := by
  intro b' h₁ h'
  have hb' : b'.valid := coneSteps_valid b α hb
  obtain ⟨-, hh⟩ := chart_field c hc k b hb P h hm hlaw
  have e : h' = fun ω => coneField α (c.pull k (h ω)) :=
    funext fun ω => pull_chartConeField c hc k α (h ω)
  obtain ⟨⟨-, hg', hl'⟩, hlines, hmix⟩ :=
    theorem_1_9_apex_boundary k α hk b hb P (fun ω => c.pull k (h ω)) hh
  obtain ⟨hgr, hf, hl⟩ := hc
  have hmaps : MapsTo c.inv (points c.D) (points hWin) := hf.2.surjOn.mapsTo_invFunOn
  have hinv : ContinuousOn c.inv (points c.D) :=
    (SupercriticalConformalCovariance.Reversal.inverse_conformal hf).1.continuousOn
  have hmean : ContinuousOn b.mean (points hWin) := fun z hz =>
    ((Lib.N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt
  have hm' : ContinuousOn (c.mean k b) (points c.D) :=
    (hmean.comp hinv hmaps).add (continuousOn_const.mul (hl.1.comp hinv hmaps))
  have hcone := continuousOn_chartConeTerm c hf α
  have hid : SupercriticalConformalCovariance.IsConformalBijection (fun w : ℂ => w)
      (points c.D) (points c.D) := ⟨differentiableOn_id, bijOn_id _⟩
  have hT : Measurable
      (pullAdd c.D (fun w => w) (fun w => -α * (c.inv w).arg) : Fld c.D → Fld c.D) :=
    Lib.N9_5Fin.meas_pull hid hcone
  have hm₁ : Measurable h₁ := hT.comp hm
  have hlaw₁ : HasLawOn P h₁ (gffLaw c.D (c.mean k b')) := by
    refine ⟨hm₁.aemeasurable, ?_⟩
    have h1 : P.map h₁ =
        (P.map h).map (pullAdd c.D (fun w => w) fun w => -α * (c.inv w).arg) :=
      (Measure.map_map hT hm).symm
    rw [h1, hlaw.2, Lib.N9_5Fin.pull_law hgr.2 hgr.2 hid hm' hcone]
    refine Lib.N15_6.gffLaw_congr fun x hx => ?_
    have he : b'.mean (c.inv x) = b.mean (c.inv x) - α * (c.inv x).arg :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension
        (coneSteps b α).changes.finite_toSet (coneExt (Lib.N25_6Fin.mean_spec hb))
        (Lib.N25_6Fin.mean_spec hb') (hmaps hx)
    simp only [Chart.mean, he]
    ring
  rw [e]
  exact ⟨⟨hb', hm₁, hlaw₁, hg', hl'⟩, hlines, hmix⟩

end IGBlueprint.PrintedIV.Domain
