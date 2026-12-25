import IGBlueprint.Lib.PrintedP4CoveredBeforeCut
import IGBlueprint.PrintedR4ADriveJointStmt
import IGBlueprint.Lib.AeOfMapEq
import IGBlueprint.Lib.PrintedR4ACurveUnique
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-!
# From one covered coupling to every coupling

If the field, the drive and the lifetime have one joint law, then a covering which holds in one
coupling on a standard Borel space holds in every coupling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.PrintedIV
open QuantumZipper (H fwdHull)
open InteractingSLE

/-- The clause of `CoveredBeforeCut` at one sample: a property of the field, the line and the
lifetime. -/
def CovAt (κ α β : ℝ) (b : Steps) (x θ : ℝ) (z : ℂ) (u : ℕ → ℂ) (f : HField) (g : ℝ≥0 → ℂ)
    (Z : ℝ≥0∞) : Prop :=
  let p := Seed.flow κ α β
  let V := around hWin z
  let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
  let C := fun i => offGraph moved p (u i) (θ * chi κ) (moveField V z 0 f)
  ∃ L : ℝ → ℂ, ContinuousOn L {q | 0 ≤ q ∧ ENNReal.ofReal q < Z} ∧
    L 0 = Complex.log ((x : ℂ) - z) ∧
    (∀ q : ℝ, 0 ≤ q → ENNReal.ofReal q < Z → Complex.exp (L q) = g q.toNNReal - z) ∧
    ∀ s t : ℝ, 0 < s → s < t → ENNReal.ofReal t < Z →
      (∀ q ∈ Icc s t, 0 < (g q.toNNReal).im) →
      ∃ (i : ℕ) (ψ : ℝ → ℝ), StrictMonoOn ψ (Icc s t) ∧ ContinuousOn ψ (Icc s t) ∧
        0 < ψ s ∧ ∀ q ∈ Icc s t, (C i).u (ψ q) = L q

/-- The clause reads the line before the lifetime only. -/
theorem covAt_congr {κ α β : ℝ} {b : Steps} {x θ : ℝ} {z : ℂ} {u : ℕ → ℂ} {f : HField}
    {g g' : ℝ≥0 → ℂ} {Z : ℝ≥0∞} (e : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → g t = g' t)
    (h : CovAt κ α β b x θ z u f g Z) : CovAt κ α β b x θ z u f g' Z := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L, h1, h2, fun q hq hZ => ?_, fun s t hs hst hZ him => ?_⟩
  · rw [← e q.toNNReal hZ]; exact h3 q hq hZ
  · refine h4 s t hs hst hZ fun q hq => ?_
    have hqZ : (q.toNNReal : ℝ≥0∞) < Z :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hq.2) hZ
    rw [e _ hqZ]; exact him q hq

theorem dense_nnrat : Dense (range fun q : ℚ≥0 => (q : ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast (a.coe_nonneg.trans_lt haq).le
  have e : ((q.toNNRat : ℝ≥0) : ℝ) = (q : ℝ) :=
    (map_nnratCast NNReal.toRealHom q.toNNRat).trans
      ((Rat.cast_nnratCast (K := ℝ) q.toNNRat).symm.trans
        (congrArg (fun r : ℚ => (r : ℝ)) (Rat.coe_toNNRat q hq)))
  refine ⟨_, ⟨q.toNNRat, rfl⟩, ?_, ?_⟩
  · exact NNReal.coe_lt_coe.1 (lt_of_lt_of_eq haq e.symm)
  · exact NNReal.coe_lt_coe.1 (lt_of_eq_of_lt e hqb)

theorem exists_nnrat_between {a b : ℝ≥0∞} (h : a < b) :
    ∃ q : ℚ≥0, a < ((q : ℝ≥0) : ℝ≥0∞) ∧ ((q : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨c, hac, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨d, hcd, hdb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcb
  obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ :=
    dense_nnrat.exists_between (ENNReal.coe_lt_coe.1 hcd)
  exact ⟨q, hac.trans (ENNReal.coe_lt_coe.2 h1), (ENNReal.coe_lt_coe.2 h2).trans hdb⟩

/-- The drive at rational times before the lifetime, with a mark for "before". -/
def code {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : ℚ≥0 → ℝ × Bool :=
  fun q => if ((q : ℝ≥0) : ℝ≥0∞) < ζ ω then (W q ω, true) else (0, false)

theorem measurable_killed {Ω : Type} [MeasurableSpace Ω] {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ) (r : ℝ≥0) :
    MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω} ∧
      Measurable (fun ω => if (r : ℝ≥0∞) < ζ ω then W r ω else 0) := by
  have h1 : MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω} := by
    simpa using hX r univ MeasurableSet.univ
  refine ⟨h1, fun B hB => ?_⟩
  have h2 := hX r (Prod.fst ⁻¹' B) (measurable_fst hB)
  have e : (fun ω => if (r : ℝ≥0∞) < ζ ω then W r ω else 0) ⁻¹' B
      = {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ Prod.fst ⁻¹' B}
        ∪ ({ω | (r : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ B}) := by
    ext ω
    by_cases h : (r : ℝ≥0∞) < ζ ω <;> simp [h]
  rw [e]
  exact h2.union (h1.compl.inter (MeasurableSet.const _))

theorem measurable_code {Ω : Type} [MeasurableSpace Ω] {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ) : Measurable (code W ζ) := by
  refine Measurable.of_eval fun q => ?_
  obtain ⟨h1, h2⟩ := measurable_killed hX (q : ℝ≥0)
  have e : (fun ω => code W ζ ω q) = fun ω =>
      (if ((q : ℝ≥0) : ℝ≥0∞) < ζ ω then W q ω else 0,
        if ((q : ℝ≥0) : ℝ≥0∞) < ζ ω then true else false) := by
    funext ω
    by_cases h : ((q : ℝ≥0) : ℝ≥0∞) < ζ ω <;> simp [code, h]
  rw [e]
  exact h2.prodMk (Measurable.ite h1 measurable_const measurable_const)

/-- The event that the drive lives beyond all times of `R` and lies with the field in `E`. -/
def cyl {Ω : Type} (h : Ω → HField) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (R : Finset ℚ≥0)
    (E : Set (HField × (R → ℝ))) : Set Ω :=
  {ω | (h ω, fun q : R => W ((q : ℚ≥0) : ℝ≥0) ω) ∈ E ∧
    ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω}

/-- The killed version of the field and the drive on `R`, which is measurable. -/
def killedOn {Ω : Type} (h : Ω → HField) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (R : Finset ℚ≥0)
    (ω : Ω) : HField × (R → ℝ) :=
  (h ω, fun q => if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ ω then W ((q : ℚ≥0) : ℝ≥0) ω else 0)

theorem cyl_eq {Ω : Type} (h : Ω → HField) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (R : Finset ℚ≥0)
    (E : Set (HField × (R → ℝ))) :
    cyl h W ζ R E = killedOn h W ζ R ⁻¹' E ∩ {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω} := by
  ext ω
  have key : (∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω) →
      killedOn h W ζ R ω = (h ω, fun q : R => W ((q : ℚ≥0) : ℝ≥0) ω) := by
    intro hR
    unfold killedOn
    congr 1
    funext q
    rw [if_pos (hR q q.2)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [mem_preimage, key h2]; exact h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [mem_preimage, key h2] at h1; exact h1, h2⟩

section Law

variable {κ α β x θ : ℝ} {z : ℂ} {b : Steps}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
  {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin (flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
  {VR : Fin (flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {h' : Ω' → HField}
  {η' : Ω' → ℝ≥0 → ℂ} {ζ' : Ω' → ℝ≥0∞} {W' : ℝ≥0 → Ω' → ℝ}
  {VL' : Fin (flowLineNL b.value b.changes x) → ℝ≥0 → Ω' → ℝ}
  {VR' : Fin (flowLineNR b.value b.changes x) → ℝ≥0 → Ω' → ℝ}

theorem cyl_law (hJ : SingularDriveJointLaw κ α β x θ z b)
    (hm : Measurable h) (hl : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (hm' : Measurable h') (hl' : HasLawOn P' h' (gffLaw hWin (mirrorMean b α β z)))
    (hd : SingularDrive κ α β b x θ z P h η ζ W VL VR)
    (hd' : SingularDrive κ α β b x θ z P' h' η' ζ' W' VL' VR')
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hX' : IsMeasurableKilledDriving W' VL' VR' ζ')
    (R : Finset ℚ≥0) {E : Set (HField × (R → ℝ))} (hE : MeasurableSet E) :
    P (cyl h W ζ R E) = P' (cyl h' W' ζ' R E) := by
  set G : Set Ω := {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω} with hG
  set G' : Set Ω' := {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ' ω} with hG'
  have hF : Measurable (killedOn h W ζ R) :=
    hm.prodMk (Measurable.of_eval fun q => (measurable_killed hX _).2)
  have hF' : Measurable (killedOn h' W' ζ' R) :=
    hm'.prodMk (Measurable.of_eval fun q => (measurable_killed hX' _).2)
  have key : (P.restrict G).map (killedOn h W ζ R) = (P'.restrict G').map (killedOn h' W' ζ' R)
      := by
    refine Measure.ext_prod fun {B A} hB hA => ?_
    rw [Measure.map_apply hF (hB.prod hA), Measure.map_apply hF' (hB.prod hA),
      Measure.restrict_apply (hF (hB.prod hA)), Measure.restrict_apply (hF' (hB.prod hA)),
      hG, hG', ← cyl_eq, ← cyl_eq]
    set e := R.equivFin with he
    have hA2 : MeasurableSet {v : Fin R.card → ℝ | (fun q => v (e q)) ∈ A} :=
      (Measurable.of_eval fun q => measurable_pi_apply (e q)) hA
    have := hJ Ω P h η ζ W VL VR Ω' P' h' η' ζ' W' VL' VR' hm hl hm' hl' hd hd' R.card
      (fun i => (((e.symm i : R) : ℚ≥0) : ℝ≥0)) _ B hA2 hB
    have conv : ∀ {Ω₀ : Type} (h₀ : Ω₀ → HField) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
        cyl h₀ W₀ ζ₀ R (B ×ˢ A) = {ω | h₀ ω ∈ B ∧
          (∀ i, ((((e.symm i : R) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω) ∧
          (fun i => W₀ (((e.symm i : R) : ℚ≥0) : ℝ≥0) ω) ∈
            {v : Fin R.card → ℝ | (fun q => v (e q)) ∈ A}} := by
      intro Ω₀ h₀ W₀ ζ₀
      ext ω
      have e1 : (∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω) ↔
          ∀ i, ((((e.symm i : R) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
        constructor
        · exact fun H i => H _ (e.symm i).2
        · intro H q hq
          simpa using H (e ⟨q, hq⟩)
      simp only [cyl, mem_prod, mem_ofPred_eq, Equiv.symm_apply_apply, e1]
      tauto
    rw [conv, conv]
    exact this
  have := congrArg (fun μ : Measure (HField × (R → ℝ)) => μ E) key
  simp only [Measure.map_apply hF hE, Measure.map_apply hF' hE,
    Measure.restrict_apply (hF hE), Measure.restrict_apply (hF' hE)] at this
  rwa [cyl_eq, cyl_eq]

theorem measurableSet_cyl (hm : Measurable h) (hX : IsMeasurableKilledDriving W VL VR ζ)
    (R : Finset ℚ≥0) {E : Set (HField × (R → ℝ))} (hE : MeasurableSet E) :
    MeasurableSet (cyl h W ζ R E) := by
  rw [cyl_eq]
  have hF : Measurable (killedOn h W ζ R) :=
    hm.prodMk (Measurable.of_eval fun q => (measurable_killed hX _).2)
  refine (hF hE).inter ?_
  have e : {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω}
      = ⋂ q ∈ R, {ω | ((q : ℝ≥0) : ℝ≥0∞) < ζ ω} := by
    ext; simp
  rw [e]
  exact R.measurableSet_biInter fun q _ => (measurable_killed hX _).1

/-- The law of the field and the code is the same in the two couplings. -/
theorem code_law (hJ : SingularDriveJointLaw κ α β x θ z b)
    (hm : Measurable h) (hl : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (hm' : Measurable h') (hl' : HasLawOn P' h' (gffLaw hWin (mirrorMean b α β z)))
    (hd : SingularDrive κ α β b x θ z P h η ζ W VL VR)
    (hd' : SingularDrive κ α β b x θ z P' h' η' ζ' W' VL' VR')
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hX' : IsMeasurableKilledDriving W' VL' VR' ζ') :
    P'.map (fun ω => (h' ω, code W' ζ' ω)) = P.map (fun ω => (h ω, code W ζ ω)) := by
  have hc : Measurable (fun ω => (h ω, code W ζ ω)) := hm.prodMk (measurable_code hX)
  have hc' : Measurable (fun ω => (h' ω, code W' ζ' ω)) := hm'.prodMk (measurable_code hX')
  -- finitely many times
  have fin : ∀ U : Finset ℚ≥0,
      P'.map (fun ω => (h' ω, fun q : U => code W' ζ' ω q))
        = P.map (fun ω => (h ω, fun q : U => code W ζ ω q)) := by
    intro U
    have hu : Measurable (fun y : HField × (ℚ≥0 → ℝ × Bool) => (y.1, fun q : U => y.2 q)) :=
      measurable_fst.prodMk (Measurable.of_eval fun q =>
        (measurable_pi_apply (q : ℚ≥0)).comp measurable_snd)
    have hΦ : Measurable (fun ω => (h ω, fun q : U => code W ζ ω q)) := hu.comp hc
    have hΦ' : Measurable (fun ω => (h' ω, fun q : U => code W' ζ' ω q)) := hu.comp hc'
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply hΦ' hE, Measure.map_apply hΦ hE]
    let flags : HField × (U → ℝ × Bool) → (U → Bool) := fun y q => (y.2 q).2
    have hfl : Measurable flags :=
      Measurable.of_eval fun q => ((measurable_pi_apply q).comp measurable_snd).snd
    have split : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
        (Φ : Ω₀ → HField × (U → ℝ × Bool)), Measurable Φ →
        μ (Φ ⁻¹' E) = ∑ p : U → Bool, μ (Φ ⁻¹' (E ∩ flags ⁻¹' {p})) := by
      intro Ω₀ _ μ Φ hΦ
      rw [← measure_biUnion_finset]
      · congr 1
        ext ω
        simp
      · intro p _ p' _ hpp'
        exact Disjoint.preimage _ (Disjoint.mono inter_subset_right inter_subset_right
          ((disjoint_singleton.2 hpp').preimage _))
      · exact fun p _ => hΦ (hE.inter (hfl (measurableSet_singleton p)))
    rw [split P' _ hΦ', split P _ hΦ]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hmono : ∀ q q' : U, (q : ℚ≥0) ≤ q' → p q' = true → p q = true
    swap
    · have empty : ∀ {Ω₀ : Type} (h₀ : Ω₀ → HField) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
          (fun ω => (h₀ ω, fun q : U => code W₀ ζ₀ ω q)) ⁻¹' (E ∩ flags ⁻¹' {p}) = ∅ := by
        intro Ω₀ h₀ W₀ ζ₀
        refine eq_empty_of_forall_notMem fun ω hω => hmono fun q q' hqq' hq' => ?_
        have hf : ∀ r : U, p r = true ↔ (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
          intro r
          have := congrFun (show flags (h₀ ω, fun q : U => code W₀ ζ₀ ω q) = p from hω.2) r
          rw [← this]
          by_cases hr : (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω <;> simp [flags, code, hr]
        rw [hf] at hq' ⊢
        exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (NNRat.cast_le.2 hqq')) hq'
      rw [empty, empty, measure_empty, measure_empty]
    set R : Finset ℚ≥0 := U.filter (fun q => ∃ hq : q ∈ U, p ⟨q, hq⟩ = true) with hR
    have hRU : ∀ q ∈ R, q ∈ U := fun q hq => (Finset.mem_filter.1 hq).1
    have hRp : ∀ q : U, (q : ℚ≥0) ∈ R ↔ p q = true := by
      intro q
      simp only [hR, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨q.2, q.2, h⟩⟩
    let ext0 : HField × (R → ℝ) → HField × (U → ℝ × Bool) := fun y =>
      (y.1, fun q => if hq : (q : ℚ≥0) ∈ R then (y.2 ⟨q, hq⟩, true) else (0, false))
    have hext : Measurable ext0 := by
      refine measurable_fst.prodMk (Measurable.of_eval fun q => ?_)
      by_cases hq : (q : ℚ≥0) ∈ R
      · simp only [dif_pos hq]
        exact ((measurable_pi_apply (⟨q, hq⟩ : R)).comp measurable_snd).prodMk measurable_const
      · simp only [dif_neg hq]
        exact measurable_const
    set E1 : Set (HField × (R → ℝ)) := ext0 ⁻¹' (E ∩ flags ⁻¹' {p}) with hE1
    have hE1m : MeasurableSet E1 := hext (hE.inter (hfl (measurableSet_singleton p)))
    -- the event with these marks
    have ev : ∀ {Ω₀ : Type} (h₀ : Ω₀ → HField) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
        (fun ω => (h₀ ω, fun q : U => code W₀ ζ₀ ω q)) ⁻¹' (E ∩ flags ⁻¹' {p})
          = cyl h₀ W₀ ζ₀ R E1 ∩ {ω | ∀ q : U, p q = false →
              ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω} := by
      intro Ω₀ h₀ W₀ ζ₀
      ext ω
      have hf : ∀ r : U, flags (h₀ ω, fun q : U => code W₀ ζ₀ ω q) r = true ↔
          (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
        intro r
        by_cases hr : (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω <;> simp [flags, code, hr]
      have glue : (∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω) →
          (∀ q : U, p q = false → ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω) →
          ext0 (h₀ ω, fun q : R => W₀ ((q : ℚ≥0) : ℝ≥0) ω)
            = (h₀ ω, fun q : U => code W₀ ζ₀ ω q) := by
        intro h1 h2
        refine Prod.ext rfl (funext fun q => ?_)
        by_cases hq : (q : ℚ≥0) ∈ R
        · simp only [ext0, dif_pos hq, code, if_pos (h1 _ hq)]
        · have hpq : p q = false := by
            simpa using mt (hRp q).2 hq
          simp only [ext0, dif_neg hq, code, if_neg (h2 q hpq)]
      constructor
      · intro hω
        have hp : flags (h₀ ω, fun q : U => code W₀ ζ₀ ω q) = p := hω.2
        have h1 : ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
          intro q hq
          have := (hRp ⟨q, hRU q hq⟩).1 hq
          rw [← hp, hf] at this
          exact this
        have h2 : ∀ q : U, p q = false → ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
          intro q hq hlt
          rw [← hf, hp, hq] at hlt
          exact Bool.false_ne_true hlt
        refine ⟨⟨?_, h1⟩, h2⟩
        rw [hE1, mem_preimage, glue h1 h2]
        exact hω
      · rintro ⟨⟨hω, h1⟩, h2⟩
        rw [hE1, mem_preimage, glue h1 h2] at hω
        exact hω
    rw [ev, ev]
    by_cases hall : ∀ q : U, p q = true
    · have triv : ∀ {Ω₀ : Type} (ζ₀ : Ω₀ → ℝ≥0∞), {ω | ∀ q : U, p q = false →
          ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω} = univ := by
        intro Ω₀ ζ₀
        refine eq_univ_of_forall fun ω q hq => ?_
        rw [hall q] at hq
        exact absurd hq (by simp)
      rw [triv, triv, inter_univ, inter_univ]
      exact cyl_law hJ hm' hl' hm hl hd' hd hX' hX R hE1m
    · -- the first time without a mark
      set N : Finset U := Finset.univ.filter (fun q => p q = false) with hN
      have hNne : N.Nonempty := by
        obtain ⟨q, hq⟩ := not_forall.1 hall
        exact ⟨q, by simpa [hN] using hq⟩
      set m : U := N.min' hNne with hmdef
      have hmN : p m = false := (Finset.mem_filter.1 (N.min'_mem hNne)).2
      set R2 : Finset ℚ≥0 := insert (m : ℚ≥0) R with hR2
      let res : HField × (R2 → ℝ) → HField × (R → ℝ) := fun y =>
        (y.1, fun q => y.2 ⟨q, Finset.mem_insert_of_mem q.2⟩)
      have hres : Measurable res :=
        measurable_fst.prodMk (Measurable.of_eval fun q =>
          (measurable_pi_apply _).comp measurable_snd)
      have ev2 : ∀ {Ω₀ : Type} (h₀ : Ω₀ → HField) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
          cyl h₀ W₀ ζ₀ R E1 ∩ {ω | ∀ q : U, p q = false →
              ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω}
            = cyl h₀ W₀ ζ₀ R E1 \ cyl h₀ W₀ ζ₀ R2 (res ⁻¹' E1) := by
        intro Ω₀ h₀ W₀ ζ₀
        ext ω
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h3 => h2 m hmN (h3.2 _ (Finset.mem_insert_self _ _))⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun q hq hlt => h2 ⟨h1.1, fun r hr => ?_⟩⟩
          rcases Finset.mem_insert.1 hr with rfl | hr
          · have hmq : (m : ℚ≥0) ≤ q :=
              Subtype.coe_le_coe.2 (N.min'_le q (by simpa [hN] using hq))
            exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (NNRat.cast_le.2 hmq)) hlt
          · exact h1.2 r hr
      have sub : ∀ {Ω₀ : Type} (h₀ : Ω₀ → HField) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
          cyl h₀ W₀ ζ₀ R2 (res ⁻¹' E1) ⊆ cyl h₀ W₀ ζ₀ R E1 := by
        intro Ω₀ h₀ W₀ ζ₀ ω hω
        exact ⟨hω.1, fun q hq => hω.2 q (Finset.mem_insert_of_mem hq)⟩
      rw [ev2, ev2, measure_sdiff (sub _ _ _)
          (measurableSet_cyl hm' hX' R2 (hres hE1m)).nullMeasurableSet (measure_ne_top _ _),
        measure_sdiff (sub _ _ _)
          (measurableSet_cyl hm hX R2 (hres hE1m)).nullMeasurableSet (measure_ne_top _ _),
        cyl_law hJ hm hl hm' hl' hd hd' hX hX' R hE1m,
        cyl_law hJ hm hl hm' hl' hd hd' hX hX' R2 (hres hE1m)]
  -- all times
  let S : Set (Set (HField × (ℚ≥0 → ℝ × Bool))) :=
    {s | ∃ (U : Finset ℚ≥0) (E : Set (HField × (U → ℝ × Bool))), MeasurableSet E ∧
      s = (fun y => (y.1, fun q : U => y.2 q)) ⁻¹' E}
  have hu : ∀ U : Finset ℚ≥0,
      Measurable (fun y : HField × (ℚ≥0 → ℝ × Bool) => (y.1, fun q : U => y.2 q)) := fun U =>
    measurable_fst.prodMk (Measurable.of_eval fun q =>
      (measurable_pi_apply (q : ℚ≥0)).comp measurable_snd)
  have hgen : (inferInstance : MeasurableSpace (HField × (ℚ≥0 → ℝ × Bool)))
      = MeasurableSpace.generateFrom S := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨∅, Prod.fst ⁻¹' B, measurable_fst hB, rfl⟩
    · refine Measurable.comap_le ?_
      refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom S) _ _ fun q A hA => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{q}, {y | y.2 ⟨q, Finset.mem_singleton_self q⟩ ∈ A},
          ((measurable_pi_apply _).comp measurable_snd) hA, rfl⟩
    · rintro s ⟨U, E, hE, rfl⟩
      exact hu U hE
  have hpi : IsPiSystem S := by
    rintro _ ⟨U, E, hE, rfl⟩ _ ⟨V, F, hF, rfl⟩ _
    have r1 : Measurable (fun y : HField × ((U ∪ V : Finset ℚ≥0) → ℝ × Bool) =>
        (y.1, fun q : U => y.2 ⟨q, Finset.mem_union_left _ q.2⟩)) :=
      measurable_fst.prodMk (Measurable.of_eval fun q =>
        (measurable_pi_apply _).comp measurable_snd)
    have r2 : Measurable (fun y : HField × ((U ∪ V : Finset ℚ≥0) → ℝ × Bool) =>
        (y.1, fun q : V => y.2 ⟨q, Finset.mem_union_right _ q.2⟩)) :=
      measurable_fst.prodMk (Measurable.of_eval fun q =>
        (measurable_pi_apply _).comp measurable_snd)
    exact ⟨U ∪ V, _, (r1 hE).inter (r2 hF), rfl⟩
  haveI : IsProbabilityMeasure (P'.map (fun ω => (h' ω, code W' ζ' ω))) :=
    inferInstance
  haveI : IsProbabilityMeasure (P.map (fun ω => (h ω, code W ζ ω))) :=
    inferInstance
  refine ext_of_generate_finite S hgen hpi ?_ (by simp)
  rintro s ⟨U, E, hE, rfl⟩
  have := congrArg (fun μ : Measure (HField × (U → ℝ × Bool)) => μ E) (fin U)
  have m1 : Measurable (fun ω => (h' ω, fun q : U => code W' ζ' ω q)) := (hu U).comp hc'
  have m2 : Measurable (fun ω => (h ω, fun q : U => code W ζ ω q)) := (hu U).comp hc
  simp only [Measure.map_apply m1 hE, Measure.map_apply m2 hE] at this
  rw [Measure.map_apply hc' (hu U hE), Measure.map_apply hc (hu U hE)]
  exact this

end Law

/-- **Every coupling is covered**, given one joint law of field, drive and lifetime, and one
covered coupling on a standard Borel space. -/
theorem covered_of_jointLaw (κ α β x θ : ℝ) (z : ℂ) (b : Steps)
    (hJ : SingularDriveJointLaw κ α β x θ z b)
    (hE : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
        SingularLine κ α β b x θ z P h η ζ ∧ CoveredBeforeCut κ α β b x θ z P h η ζ)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (h' : Ω' → HField)
    (η' : Ω' → ℝ≥0 → ℂ) (ζ' : Ω' → ℝ≥0∞) (hm' : Measurable h')
    (hl' : HasLawOn P' h' (gffLaw hWin (mirrorMean b α β z)))
    (hs' : SingularLine κ α β b x θ z P' h' η' ζ') :
    CoveredBeforeCut κ α β b x θ z P' h' η' ζ' := by
  obtain ⟨Ω, _, _, P, _, h, η, ζ, hm, hl, hs, u, hu, hc⟩ := hE
  obtain ⟨W, VL, VR, hd⟩ := (singularLine_iff_drive ..).1 hs
  obtain ⟨W', VL', VR', hd'⟩ := (singularLine_iff_drive ..).1 hs'
  have hX : IsMeasurableKilledDriving W VL VR ζ := by
    obtain ⟨_, _, _, _, hX, _⟩ := hd; exact hX
  have hX' : IsMeasurableKilledDriving W' VL' VR' ζ' := by
    obtain ⟨_, _, _, _, hX, _⟩ := hd'; exact hX
  have law := code_law hJ hm hl hm' hl' hd hd' hX hX'
  -- the covering as a set of fields and codes
  set S : Set (HField × (ℚ≥0 → ℝ × Bool)) :=
    {y | ∃ (f : ℝ≥0 → ℝ) (g : ℝ≥0 → ℂ) (Z : ℝ≥0∞), y.2 = code (fun t (_ : Unit) => f t)
        (fun _ => Z) () ∧ ContinuousOn f {t : ℝ≥0 | (t : ℝ≥0∞) < Z} ∧
      ContinuousOn g {t : ℝ≥0 | (t : ℝ≥0∞) < Z} ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → IsFilling (fwdHull (fun s : ℝ => f s.toNNReal) t)
        ((fun s => g s - x) '' Icc 0 t)) ∧
      CovAt κ α β b x θ z u y.1 g Z} with hS
  have hmem : ∀ᵐ ω ∂P, (h ω, code W ζ ω) ∈ S := by
    obtain ⟨_, _, _, hae, _⟩ := hd
    filter_upwards [hae, hc] with ω h1 h2
    exact ⟨fun t => W t ω, η ω, ζ ω, rfl, h1.1.2.2.2.1, h1.2.2.1, h1.2.2.2, h2⟩
  haveI : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have htr := IGBlueprint.Lib.ae_mem_of_map_eq_standardBorel (μ := P) (μ' := P')
    (hm.prodMk (measurable_code hX)).aemeasurable
    (hm'.prodMk (measurable_code hX')).aemeasurable law hmem
  refine ⟨u, hu, ?_⟩
  obtain ⟨_, _, _, hae', _⟩ := hd'
  filter_upwards [htr, hae'] with ω hω h1
  obtain ⟨f, g, Z, hcode, hf, hg, hfill, hcov⟩ := hω
  have hflag : ∀ q : ℚ≥0, (((q : ℝ≥0) : ℝ≥0∞) < ζ' ω ↔ ((q : ℝ≥0) : ℝ≥0∞) < Z) ∧
      (((q : ℝ≥0) : ℝ≥0∞) < ζ' ω → W' q ω = f q) := by
    intro q
    have := congrFun hcode q
    simp only [code] at this
    by_cases h2 : ((q : ℝ≥0) : ℝ≥0∞) < ζ' ω <;> by_cases h3 : ((q : ℝ≥0) : ℝ≥0∞) < Z <;>
      simp [h2, h3] at this ⊢
    exact this
  have hZ : Z = ζ' ω := by
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
    · obtain ⟨q, h2, h3⟩ := exists_nnrat_between hlt
      exact lt_irrefl _ (((hflag q).1.2 h3).trans h2)
    · obtain ⟨q, h2, h3⟩ := exists_nnrat_between hlt
      exact lt_irrefl _ (((hflag q).1.1 h3).trans h2)
  subst hZ
  change CovAt κ α β b x θ z u (h' ω) (η' ω) (ζ' ω)
  refine covAt_congr (g := g) (fun t ht => ?_) hcov
  -- the two drives agree before the lifetime
  have hW : ContinuousOn (fun s => W' s ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} := h1.1.2.2.2.1
  have hopen : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  have hWf : EqOn (fun s => W' s ω) f {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} := by
    refine EqOn.of_subset_closure (s := {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∩
      range (fun q : ℚ≥0 => (q : ℝ≥0))) ?_ hW hf inter_subset_left
      (dense_nnrat.open_subset_closure_inter hopen)
    rintro _ ⟨h2, q, rfl⟩
    exact (hflag q).2 h2
  obtain ⟨M, htM, hMZ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htM' : t < M := ENNReal.coe_lt_coe.1 htM
  have hbelow : ∀ s : ℝ≥0, s ≤ M → (s : ℝ≥0∞) < ζ' ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hMZ
  set w : ℝ → ℝ := fun s => W' (min s.toNNReal M) ω with hw
  have hwc : Continuous w :=
    hW.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun s => hbelow _ (min_le_right _ _)
  have hw0 : w 0 = 0 := by
    simpa [hw] using h1.1.1
  have hhull : ∀ r : ℝ, 0 ≤ r → r < M →
      fwdHull w r = fwdHull (fun s : ℝ => W' s.toNNReal ω) r ∧
      fwdHull w r = fwdHull (fun s : ℝ => f s.toNNReal) r := by
    intro r hr hrM
    have e1 : EqOn w (fun s : ℝ => W' s.toNNReal ω) (Icc 0 (M : ℝ)) := by
      intro s hs
      have : s.toNNReal ≤ M := Real.toNNReal_le_iff_le_coe.2 hs.2
      simp only [hw, min_eq_left this]
    have e2 : EqOn w (fun s : ℝ => f s.toNNReal) (Icc 0 (M : ℝ)) := by
      intro s hs
      have : s.toNNReal ≤ M := Real.toNNReal_le_iff_le_coe.2 hs.2
      rw [e1 hs]
      exact hWf (hbelow _ this)
    exact ⟨LocalExt.fwdHull_congr_of_eqOn_of_lt hr hrM e1,
      LocalExt.fwdHull_congr_of_eqOn_of_lt hr hrM e2⟩
  have himg : ∀ (k : ℝ≥0 → ℂ) (r : ℝ), 0 ≤ r →
      (fun s : ℝ => k s.toNNReal - x) '' Icc 0 r = (fun s => k s - x) '' Icc 0 r.toNNReal := by
    intro k r hr
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal hs.2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, ⟨s.coe_nonneg, ?_⟩, by simp⟩
      have := NNReal.coe_le_coe.2 hs.2
      rwa [Real.coe_toNNReal r hr] at this
  have hcont : ∀ k : ℝ≥0 → ℂ, ContinuousOn k {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} →
      ContinuousOn (fun s : ℝ => k s.toNNReal - x) (Ico 0 (M : ℝ)) := by
    intro k hk
    refine (hk.comp continuous_real_toNNReal.continuousOn fun s hs => ?_).sub continuousOn_const
    exact hbelow _ (Real.toNNReal_le_iff_le_coe.2 hs.2.le)
  have hrM : ∀ r ∈ Ico (0 : ℝ) M, (r.toNNReal : ℝ≥0∞) < ζ' ω := fun r hr =>
    hbelow _ (Real.toNNReal_le_iff_le_coe.2 hr.2.le)
  have key := curve_eq_of_fillings hwc hw0 (hcont g hg) (hcont (η' ω) h1.2.2.1)
    (fun r hr => by
      rw [(hhull r hr.1 hr.2).2, himg g r hr.1]
      have := hfill r.toNNReal (hrM r hr)
      rwa [Real.coe_toNNReal r hr.1] at this)
    (fun r hr => by
      rw [(hhull r hr.1 hr.2).1, himg (η' ω) r hr.1]
      have := h1.2.2.2 r.toNNReal (hrM r hr)
      rwa [Real.coe_toNNReal r hr.1] at this)
  have := key (show (t : ℝ) ∈ Ico (0 : ℝ) M from ⟨t.coe_nonneg, NNReal.coe_lt_coe.2 htM'⟩)
  simpa using this

end IGBlueprint.PrintedIV.R4A
