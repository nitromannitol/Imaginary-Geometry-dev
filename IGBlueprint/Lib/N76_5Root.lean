import IGBlueprint.S76LimitData
import IGBlueprint.S76Welding
import IGBlueprint.Lib.N76_5Facts

/-! The root of Lemma 76.5.  The assembly `n76_5_of` is proved from `n76_4`, the statements of
`N76_5Facts` and the five statements below, which are the steps of the lemma's own proof.  The only
`sorry`s are in the theorems that assert these statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

/-- The hypotheses of `n76_5`, without the bump function. -/
structure Setup (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField))
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve) : Prop where
  hγ : γ ∈ Ioo 0 2
  hW : W ∈ Ioo 0 (γ^2/2)
  hP : thinCone γ W P
  hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P)
  hWeld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1
  hField : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2
  hLaw : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D)
  hq : hasBeadDensities γ (((zipperOrientedLaw γ W).prod P).map D) q
  hK : ∀ T ℓ, T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
    ∃ R A, bridgeBeads γ T ℓ (((zipperOrientedLaw γ W).prod P).map D) q R ∧
      K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂ R, diagonalWeld γ ℓ X T (A X)

def square : Set (ℝ × ℝ) := Icc 1 2 ×ˢ Icc 1 2

/-- The density of the mixing variables `(T,ℓ)`. -/
def mixing (q : ℝ → ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  normalize (weight (volume.restrict square) (fun u => q u.1 (u.2,u.2)))

/-- The cone sample with an independent uniform length mark. -/
def marked (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField)) : Measure MarkedConeSample :=
  ((zipperOrientedLaw γ W).prod P).prod (normalize (volume.restrict (Icc (1 : ℝ) 2)))

def event (γ r : ℝ) (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) : Set MarkedConeSample :=
  {x | smallBead γ r (D x.1) x.2}

/-- The marked sample conditioned on the event. -/
def conditioned (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField))
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (r : ℝ) : Measure MarkedConeSample :=
  normalize ((marked γ W P).restrict (event γ r D))

/-- The bead `n` qualifies in the event of `smallBead`. -/
def beadAt (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) (n : ℕ) : Prop :=
  let δ := Real.exp (-γ*r/2)
  let T := (D n).1
  let z := beadTotals γ D (Ioo 0 T)
  let B := (D n).2
  let j := (B.length γ .left univ).toReal
  let k := (B.length γ .right univ).toReal
  T ∈ Icc 1 2 ∧ (ℓ-z.1)/δ ∈ Ioo 1 2 ∧ (z.2-ℓ)/δ ∈ Ioo 0 (1/2) ∧ j/δ ∈ Ioo 4 5 ∧ k/δ ∈ Ioo 8 9

example (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) : smallBead γ r D ℓ ↔ ∃ n, beadAt γ r D ℓ n := Iff.rfl

/-- The time of a qualifying bead (there is at most one when the clocks increase). -/
def beadTime (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) : ℝ := (D (Classical.epsilon (beadAt γ r D ℓ))).1

/-- The mixing variables and the prefix of the beads through `κ T`. -/
def markedPrefix (γ r κ : ℝ) (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (x : MarkedConeSample) :
    (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) :=
  ((beadTime γ r (D x.1) x.2, x.2), bridgeConfiguration (κ * beadTime γ r (D x.1) x.2) (D x.1))

/-- The same pair for the diagonal bridge, the mixing variables drawn from `mixing q`. -/
def diagonalPrefix (γ κ : ℝ) (B : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    Measure ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) :=
  ((weight B (prefixDensity γ q p.1 (κ*p.1) (p.2,p.2))).map (bridgeConfiguration (κ*p.1))).map (Prod.mk p)

def PrefixesConverge (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField))
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ κ ∈ Ioo (0 : ℝ) 1,
    (∀ᶠ r in atTop, AEMeasurable (markedPrefix γ r κ D) (conditioned γ W P D r)) ∧
    AEMeasurable (diagonalPrefix γ κ (((zipperOrientedLaw γ W).prod P).map D) q) (mixing q) ∧
    Tendsto (fun r => tv ((conditioned γ W P D r).map (markedPrefix γ r κ D))
      (Measure.bind (mixing q) (diagonalPrefix γ κ (((zipperOrientedLaw γ W).prod P).map D) q))) atTop (𝓝 0)

/-- (d) The kernel of the diagonal welds is measurable on the square. -/
def KernelMeasurable : Prop := ∀ γ W P D q K, Setup γ W P D q K →
  ∃ L : ℝ × ℝ → Measure Curve, Measurable L ∧ EqOn L K square

/-- (e) Poisson compensation: the probability of the event. -/
def MarkProbability : Prop := ∀ γ W P D q K, Setup γ W P D q K →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
    c*(Real.exp (-γ*r/2))^(1+2*W/γ^2) ≤ (marked γ W P (event γ r D)).toReal ∧
    (marked γ W P (event γ r D)).toReal ≤ C*(Real.exp (-γ*r/2))^(1+2*W/γ^2)

/-- (f) The marked prefix converges in total variation to the diagonal bridge. -/
def MarkedPrefixLimit : Prop := ∀ γ W P D q K, Setup γ W P D q K → PrefixContinuity →
  PrefixesConverge γ W P D q

/-- (g) Directed convergence of the normalized seam. -/
def SeamLimit : Prop := ∀ γ W P D q K, Setup γ W P D q K → ExhaustingLoops → InitialSideAgreement →
  PrefixesConverge γ W P D q →
  WeakFor Curve.fd atTop
    (fun r => (conditioned γ W P D r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2))
    (Measure.bind (mixing q) K)

def nearBound (γ C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) : Prop :=
  let m := -Real.log ‖value (x.1.1.run (markClock γ D (x.2/2)))‖
  ∀ y ∈ Icc (m-1) (m+1), |smoothedAxis φ x.1.2.1 y| ≤ C

def farBound (γ r C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) : Prop :=
  let m := -Real.log ‖value (x.1.1.run (markClock γ D (x.2/2)))‖
  ∃ a < m-4, ∀ y ∈ Icc a (a+1), |smoothedAxis φ x.1.2.1 y+r| ≤ C ∧
    |shoreClock γ D .left (x.1.1.firstRadius (Real.exp (-y)))-x.2| ≤ C*Real.exp (-γ*r/2)

example (γ r C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) :
    beadBounds γ r C φ D x ↔ nearBound γ C φ D x ∧ farBound γ r C φ D x := Iff.rfl

def Bump (φ : ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
  HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1 ∧ ∫ x, φ x = 1

/-- (h) The field bound around the mark. -/
def NearFieldBound : Prop := ∀ γ W P D q K, Setup γ W P D q K → ExhaustingLoops → InitialSideAgreement →
  PrefixesConverge γ W P D q → ∀ φ, Bump φ → ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
    conditioned γ W P D r {x | ¬ nearBound γ C φ (D x.1) x} ≤ ENNReal.ofReal ε

/-- (i) The interval further out. -/
def FarFieldBound : Prop := ∀ γ W P D q K, Setup γ W P D q K → TailAgreement →
  ∀ φ, Bump φ → ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
    conditioned γ W P D r {x | ¬ farBound γ r C φ (D x.1) x} ≤ ENNReal.ofReal ε

def Stmt76_4 : Prop := ∀ (γ W T ℓ : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
  ∀ (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ), quantumWedge γ W P → hasBeadDensities γ P q →
  ∀ R, bridgeBeads γ T ℓ P q R → ∀ A : BeadSequence → Curve, (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) →
    AEMeasurable A R

theorem stmt76_4 : Stmt76_4 := fun γ W T ℓ hγ hW hT hℓ P q hP hq R hR A hA =>
  (((n76_4 γ W T ℓ hγ hW hT hℓ P q hP hq).2.1 R hR).2 A hA).1

/-- **The assembly.** -/
theorem n76_5_of (h4 : Stmt76_4) (ha : PrefixContinuity) (hb : ExhaustingLoops) (hb' : InitialSideAgreement)
    (hc : TailAgreement) (hd : KernelMeasurable) (he : MarkProbability) (hf : MarkedPrefixLimit)
    (hg : SeamLimit) (hh : NearFieldBound) (hi : FarFieldBound)
    (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField)) (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve) (S : Setup γ W P D q K) (φ : ℝ → ℝ) (hφ : Bump φ) :
    ProbKernelOn square K ∧ AEMeasurable K (mixing q) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      c*(Real.exp (-γ*r/2))^(1+2*W/γ^2) ≤ (marked γ W P (event γ r D)).toReal ∧
      (marked γ W P (event γ r D)).toReal ≤ C*(Real.exp (-γ*r/2))^(1+2*W/γ^2)) ∧
    WeakFor Curve.fd atTop
      (fun r => (conditioned γ W P D r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2))
      (Measure.bind (mixing q) K) ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
      ENNReal.ofReal (1-ε) ≤ conditioned γ W P D r {x | beadBounds γ r C φ (D x.1) x} := by
  obtain ⟨L, hL, hLK⟩ := hd γ W P D q K S
  have hprob : ∀ p ∈ square, IsProbabilityMeasure (K p) := by
    rintro ⟨T, ℓ⟩ ⟨hT, hℓ⟩
    obtain ⟨R, A, hR, hKe, hA⟩ := S.hK T ℓ hT hℓ
    haveI := hR.1
    rw [hKe]
    exact Measure.isProbabilityMeasure_map (h4 γ W T ℓ S.hγ S.hW hT hℓ _ q S.hLaw S.hq R hR A hA)
  have hsq : ∀ᵐ p ∂mixing q, p ∈ square :=
    (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).ae_le
      (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
  have hP := he γ W P D q K S
  have hpre := hf γ W P D q K S ha
  refine ⟨⟨⟨L, hL, hLK⟩, hprob⟩, ⟨L, hL, hsq.mono fun p hp => (hLK hp).symm⟩, hP,
    hg γ W P D q K S hb hb' hpre, fun ε hε => ?_⟩
  have hε2 : ε/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨C1, hC1, h1⟩ := hh γ W P D q K S hb hb' hpre φ hφ _ hε2
  obtain ⟨C2, _, h2⟩ := hi γ W P D q K S hc φ hφ _ hε2
  obtain ⟨c, _, hc0, _, hbd⟩ := hP
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  filter_upwards [h1, h2, hbd] with r h1 h2 hbd
  have hpos : 0 < (marked γ W P (event γ r D)).toReal :=
    lt_of_lt_of_le (mul_pos hc0 (Real.rpow_pos_of_pos (Real.exp_pos _) _)) hbd.1
  have h0 := (ENNReal.toReal_pos_iff.1 hpos)
  have huniv : conditioned γ W P D r univ = 1 := by
    unfold conditioned normalize
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h0.1.ne' h0.2.ne]
  have hbad : conditioned γ W P D r {x | beadBounds γ r (max C1 C2) φ (D x.1) x}ᶜ ≤ ENNReal.ofReal ε := by
    have hsub : {x : MarkedConeSample | beadBounds γ r (max C1 C2) φ (D x.1) x}ᶜ ⊆
        {x | ¬ nearBound γ C1 φ (D x.1) x} ∪ {x | ¬ farBound γ r C2 φ (D x.1) x} := by
      intro x hx
      by_contra h
      simp only [mem_union, mem_setOf_eq, not_or, not_not] at h
      obtain ⟨hn, a, ha', hfar⟩ := h
      exact hx ⟨fun y hy => (hn y hy).trans (le_max_left _ _), a, ha', fun y hy =>
        ⟨(hfar y hy).1.trans (le_max_right _ _),
          (hfar y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
    rw [← ENNReal.ofReal_add hε2.1.le hε2.1.le, add_halves]
  rw [ENNReal.ofReal_sub 1 hε.1.le, ENNReal.ofReal_one, tsub_le_iff_right, ← huniv]
  exact (measure_univ_le_add_compl _).trans (add_le_add le_rfl hbad)

theorem open_PrefixContinuity : PrefixContinuity := by
  sorry

theorem open_ExhaustingLoops : ExhaustingLoops := by
  sorry

theorem open_InitialSideAgreement : InitialSideAgreement := by
  sorry

theorem open_TailAgreement : TailAgreement := by
  sorry

theorem open_KernelMeasurable : KernelMeasurable := by
  sorry

theorem open_MarkProbability : MarkProbability := by
  sorry

theorem open_MarkedPrefixLimit : MarkedPrefixLimit := by
  sorry

theorem open_SeamLimit : SeamLimit := by
  sorry

theorem open_NearFieldBound : NearFieldBound := by
  sorry

theorem open_FarFieldBound : FarFieldBound := by
  sorry

end IGBlueprint.N765

namespace IGBlueprint

/-- The statement of `n76_5`, the bump being smooth and not analytic. -/
theorem n76_5_root (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P)
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve)
    (hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P))
    (hWeld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1)
    (hField : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2)
    (hLaw : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D))
    (hq : hasBeadDensities γ (((zipperOrientedLaw γ W).prod P).map D) q)
    (hK : ∀ T ℓ, T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
      ∃ R A, bridgeBeads γ T ℓ (((zipperOrientedLaw γ W).prod P).map D) q R ∧
        K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂ R, diagonalWeld γ ℓ X T (A X))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1 ∧ ∫ x, φ x = 1) :
    let J := ((zipperOrientedLaw γ W).prod P).prod (normalize (volume.restrict (Icc 1 2)))
    let E := fun r => {x : MarkedConeSample | smallBead γ r (D x.1) x.2}
    let R := fun r => normalize (J.restrict (E r))
    let δ := fun r => Real.exp (-γ*r/2)
    let p := 2*W/γ^2
    let B := normalize (weight (volume.restrict (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2))
      (fun u => q u.1 (u.2,u.2)))
    let Q := Measure.bind B K
    ProbKernelOn (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) K ∧ AEMeasurable K B ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      c*(δ r)^(1+p) ≤ (J (E r)).toReal ∧ (J (E r)).toReal ≤ C*(δ r)^(1+p)) ∧
    WeakFor Curve.fd atTop
      (fun r => (R r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2)) Q ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
      ENNReal.ofReal (1-ε) ≤ R r {x | beadBounds γ r C φ (D x.1) x} := by
  intro J E R δ p B Q
  exact N765.n76_5_of N765.stmt76_4 N765.open_PrefixContinuity N765.open_ExhaustingLoops
    N765.open_InitialSideAgreement N765.open_TailAgreement N765.open_KernelMeasurable N765.open_MarkProbability
    N765.open_MarkedPrefixLimit N765.open_SeamLimit N765.open_NearFieldBound N765.open_FarFieldBound
    γ W P D q K ⟨hγ, hW, hP, hD, hWeld, hField, hLaw, hq, hK⟩ φ hφ

end IGBlueprint
