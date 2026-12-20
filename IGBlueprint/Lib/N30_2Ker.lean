import IGBlueprint.Lib.N30_2H1
import IGBlueprint.S25Germ

/-!
# Card 10 (node 30.2), item 2: the Gaussian kernel of the marked record

`GreenGiven` for the record alone follows from a Green-Gaussian split given the record together
with the pinned mean (the germ mean of 25.1), once that mean is read off the record
(`greenGiven_of_split`). The field and its mean may both be shifted by the same quantity.
This file stays below `S30Marked`; statements use the unfolded run data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N30_2Ker

open IGBlueprint

/-! ## The σ-field of what is read (as in `Lib.N30_4`) -/

section ReadSigma

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω}

lemma readSigma_le (F : Ω → X) : readSigma P F ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

lemma readSigma_mono {F : Ω → X} {G : Ω → Y} {f : Y → X} (hf : Measurable f)
    (hFG : ∀ᵐ x ∂P, f (G x) = F x) : readSigma P F ≤ readSigma P G := by
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  obtain ⟨hsm, B, hB, hsB⟩ := hs
  obtain ⟨C, hC, rfl⟩ := hB
  refine MeasurableSpace.measurableSet_generateFrom ⟨hsm, ?_⟩
  refine ⟨G ⁻¹' (f ⁻¹' C), ⟨_, hf hC, rfl⟩, ?_⟩
  filter_upwards [hsB, hFG] with x h1 h2
  simp only [mem_preimage, h2]
  exact h1

/-- A measurable version of a read variable is measurable for what is read. -/
lemma measurable_mk_readSigma {F : Ω → X} (hF : AEMeasurable F P) :
    Measurable[readSigma P F] (hF.mk F) := by
  intro S hS
  refine MeasurableSpace.measurableSet_generateFrom ⟨hF.measurable_mk hS, F ⁻¹' S, ⟨S, hS, rfl⟩, ?_⟩
  filter_upwards [hF.ae_eq_mk] with x hx
  simp only [mem_preimage, hx]

/-- Reading `F` together with a variable read off `F` is reading `F`. -/
lemma readSigma_pair_eq {F : Ω → X} {G : Ω → Y} {g : X → Y} (hg : Measurable g)
    (hFG : ∀ᵐ x ∂P, g (F x) = G x) :
    readSigma P (fun x => (F x, G x)) = readSigma P F := by
  refine le_antisymm (readSigma_mono (f := fun y => (y, g y)) (measurable_id.prodMk hg) ?_)
    (readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl))
  filter_upwards [hFG] with x hx
  rw [hx]

end ReadSigma

lemma measurable_eval_fld {U : Window} (φ : Test U) : Measurable fun T : Fld U => T φ :=
  (measurable_pi_apply φ).comp (comap_measurable _)

lemma fld_sub_apply {U : Window} (T S : Fld U) (φ : Test U) : (T - S) φ = T φ - S φ := rfl

lemma norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  rw [Complex.norm_exp_ofReal_mul_I]

lemma cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma charGaussian_eq (m v : ℝ) : charGaussian m v = charGaussian 0 v * cis m := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## The kernel given the record alone -/

section Kernel

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {U : Window}

/-- **`GreenGiven` for the record alone.** Suppose that, given the record `R` and a pinned
mean `pin ∘ M`, the residual `h - M` is Green-Gaussian with zero mean, that `pin ∘ M` and a mean
`M'` are read off `R`, and that `F - M' = h - M`. Then `F` is Green-Gaussian with mean `M'`
given `R`. -/
theorem greenGiven_of_split {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → X}
    {pin : Fld U → Y} {h M M' F : Ω → Fld U} {A : Ω → Set ℂ}
    (hsplit : GreenGiven P (readSigma P (fun x => (R x, pin (M x))))
      (fun x => h x - M x) (fun _ => 0) A)
    (hpin : Recovers P R (fun x => pin (M x))) (hrec : Recovers P R M')
    (hF : ∀ x, F x - M' x = h x - M x) (hh : AEMeasurable h P) (hMm : AEMeasurable M P) :
    GreenGiven P (readSigma P R) F M' A := by
  obtain ⟨hR, g, hg, hgR⟩ := hpin
  obtain ⟨-, f, hf, hfR⟩ := hrec
  have hG : readSigma P (fun x => (R x, pin (M x))) = readSigma P R :=
    readSigma_pair_eq hg hgR
  rw [hG] at hsplit
  obtain ⟨-, -, hcond⟩ := hsplit
  have hmk := measurable_mk_readSigma hR
  have hfmk : Measurable[readSigma P R] (fun x => f (hR.mk R x)) := hf.comp hmk
  have hM'ae : M' =ᵐ[P] fun x => f (hR.mk R x) := by
    filter_upwards [hfR, hR.ae_eq_mk] with x h1 h2
    rw [← h1, h2]
  have hM'm : AEMeasurable M' P :=
    (hf.comp (hR.measurable_mk)).aemeasurable.congr hM'ae.symm
  refine ⟨hM'm, fun B hB => ⟨_, hfmk hB, ?_⟩, fun φ => ?_⟩
  · filter_upwards [hM'ae] with x hx
    simp only [mem_preimage, hx]
  · -- the factor read off the record
    set k : Ω → ℂ := fun x => cis ((h x - M x) φ)
    set q : Ω → ℂ := fun x => cis (M' x φ)
    have hqG : AEStronglyMeasurable[readSigma P R] q P := by
      have : Measurable[readSigma P R] (fun x => cis (f (hR.mk R x) φ)) :=
        (by unfold cis; fun_prop : Continuous fun u : ℝ => cis u).measurable.comp
          ((measurable_eval_fld φ).comp hfmk)
      refine this.aestronglyMeasurable.congr ?_
      filter_upwards [hM'ae] with x hx
      simp only [q, hx]
    have hkm : AEStronglyMeasurable k P := by
      have h1 : AEMeasurable (fun x => (h x) φ - (M x) φ) P :=
        ((measurable_eval_fld φ).comp_aemeasurable hh).sub
          ((measurable_eval_fld φ).comp_aemeasurable hMm)
      have : AEMeasurable k P := by
        have hc : Continuous fun u : ℝ => cis u := by unfold cis; fun_prop
        refine (hc.measurable.comp_aemeasurable h1).congr (ae_of_all _ fun x => ?_)
        simp only [k, Function.comp]
        rfl
      exact this.aestronglyMeasurable
    have hqm : AEStronglyMeasurable q P := hqG.mono (readSigma_le R)
    have hkI : Integrable k P :=
      Integrable.of_bound hkm 1 (ae_of_all _ fun x => (norm_cis _).le)
    have hkqI : Integrable (fun x => (ContinuousLinearMap.mul ℝ ℂ) (k x) (q x)) P := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
      · simp only [ContinuousLinearMap.mul_apply']
        exact hkm.mul hqm
      · simp only [ContinuousLinearMap.mul_apply', k, q, norm_mul, norm_cis, mul_one, le_refl]
    have hsplitF : (fun x => cis (F x φ)) = fun x => (ContinuousLinearMap.mul ℝ ℂ) (k x) (q x) := by
      funext x
      simp only [ContinuousLinearMap.mul_apply', k, q]
      rw [← cis_add]
      congr 1
      have e := congrArg (fun T : Fld U => T φ) (hF x)
      simp only [fld_sub_apply] at e
      show F x φ = (h x - M x) φ + M' x φ
      rw [fld_sub_apply]
      linarith
    rw [hsplitF]
    have hpull := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
      hqG hkqI hkI
    filter_upwards [hpull, hcond φ] with x h1 h2
    rw [h1]
    simp only [ContinuousLinearMap.mul_apply']
    rw [show (fun ω => cis ((h ω - M ω) φ)) = k from rfl] at h2
    rw [h2, charGaussian_eq (M' x φ)]
    simp only [q]
    rfl

end Kernel

/-! ## Shifting a mean by a constant -/

section Shift

variable {U : Window}

lemma regular_const (c : ℝ) (φ : Test U) : regular U (fun _ => c) φ = c * ∫ z, φ z := by
  have hex : ∃ k : Fld U, ∀ ψ : Test U, k ψ = ∫ z, (fun _ : ℂ => c) z * ψ z := by
    refine ⟨Distribution.ofFun U (fun _ : ℂ => c) volume ⊤, fun ψ => ?_⟩
    rw [Distribution.ofFun_apply (locallyIntegrableOn_const c)]
    simp only [smul_eq_mul, mul_comm]
  have := Classical.epsilon_spec hex φ
  rw [regular, this]
  exact integral_const_mul c _

lemma shift_apply (T : Fld U) (c : ℝ) (φ : Test U) : shift T c φ = T φ + c * ∫ z, φ z := by
  rw [shift, ← regular_const]
  rfl

lemma shift_zero (T : Fld U) : shift T 0 = T := by
  have : regular U (fun _ => (0 : ℝ)) = 0 := by
    ext φ
    rw [regular_const]
    simp
  rw [shift, this, add_zero]

lemma shift_sub_shift (T S : Fld U) (c : ℝ) : shift T c - shift S c = T - S := by
  unfold shift
  abel

/-- A function harmonic near the support of a test pairs integrably with it. -/
lemma integrable_mul_test {A : Set ℂ} {g : ℂ → ℝ} (hg : Harmonic A g) (φ : Test U)
    (hφ : tsupport φ ⊆ A) : Integrable (fun z => g z * φ z) := by
  have hc : Continuous fun z => g z * φ z := by
    refine continuous_of_tsupport fun x hx => ?_
    have hxA : x ∈ A := hφ (tsupport_mul_subset_right hx)
    exact ((hg x hxA).1.continuousAt).mul φ.continuous.continuousAt
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- Adding a constant keeps a harmonic distribution harmonic. -/
lemma harmonicDist_shift {T : Fld U} {A : Set ℂ} (hT : HarmonicDist T A) (c : ℝ) :
    HarmonicDist (shift T c) A := by
  obtain ⟨g, hg, hr⟩ := hT
  refine ⟨fun z => g z + c, hg.add (InnerProductSpace.harmonicOnNhd_const c), fun φ hφ => ?_⟩
  rw [shift_apply, hr φ hφ]
  simp only [add_mul]
  rw [integral_add (integrable_mul_test hg φ hφ) (φ.continuous.integrable_of_hasCompactSupport
    φ.hasCompactSupport |>.const_mul c), integral_const_mul]

end Shift

/-! ## The Gaussian clauses of `marked` from a split mean -/

section Clauses

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **The Gaussian clauses of `marked`.** Given a split mean `M` of the field for the record `R`
together with the pinned mean (the germ mean of 25.1), suppose that the pinned mean and the
mean `shift M c` are read off `R`. Then `shift M c` is a mean of the shifted field
`shift h c`: it is read off `R`, it is a.s. harmonic off the observed set, and the shifted field
is Green-Gaussian with this mean given `R`. -/
theorem clauses_of_split (b : Background) {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → X}
    {h M : Ω → Fld b.U} {A : Ω → Window} {c : Ω → ℝ}
    (hsplit : SplitMean b P (readSigma P (fun x => (R x, b.gauge.pin (M x)))) h A M)
    (hpin : Recovers P R (fun x => b.gauge.pin (M x)))
    (hmean : Recovers P R (fun x => shift (M x) (c x)))
    (hh : AEMeasurable h P) :
    Recovers P R (fun x => shift (M x) (c x)) ∧
      (∀ᵐ x ∂P, HarmonicDist (shift (M x) (c x)) (points (A x))) ∧
      GreenGiven P (readSigma P R) (fun x => shift (h x) (c x)) (fun x => shift (M x) (c x))
        (points ∘ A) := by
  obtain ⟨-, hMm, -, hharm, hG⟩ := hsplit
  refine ⟨hmean, ?_, greenGiven_of_split hG hpin hmean (fun x => shift_sub_shift _ _ _) hh hMm⟩
  filter_upwards [hharm] with x hx
  exact harmonicDist_shift hx (c x)

end Clauses

/-! ## The split mean from 25.1, and the Gaussian clauses of a run -/

section Run

variable {n m : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- For an ordinary survey whose schedule is adapted with all integers (the `held` case of a
legal run), 25.1 gives a split mean for the record with all integers and the pinned mean on the
positive part. -/
theorem split_of_n25_1 (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ) (ho : d.ordinary)
    (ha : Schedule.adapted d.b.U d.z P γ s .all) :
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all
    let A := fun x => Schedule.outside d.b.U d.z (γ x) (s x)
    let P₁ := P.restrict {x | Schedule.positive (s x)}
    ∃ M, SplitMean d.b P₁ (readSigma P₁ (fun x => (R x, d.b.gauge.pin (M x)))) h A M := by
  obtain ⟨hg, hq, -, hfam⟩ := hf
  have hO : OrdinaryFamily d.b d.p.q P d.z d.θ h γ := by
    refine ⟨⟨hg.1, hq⟩, ?_⟩
    have : d.p = Seed.flow d.p.q 0 0 := ho
    rw [← this]
    exact hfam
  obtain ⟨-, -, ⟨M, -, hM⟩, -⟩ := n25_1 d.b d.p.q P n m d.z d.θ h γ s hO ha .all
  exact ⟨M, hM⟩

/-- **The Gaussian clauses of `marked` for a run.** For an ordinary survey adapted with all
integers, once the mean of 25.1 is read off the record with all integers (its pinned form and
its lift at the shift by the reference integer), the clauses of `marked` that involve `M` hold
for the shifted field. -/
theorem clauses_of_read (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ) (ho : d.ordinary)
    (ha : Schedule.adapted d.b.U d.z P γ s .all) :
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all
    let A := fun x => Schedule.outside d.b.U d.z (γ x) (s x)
    let P₁ := P.restrict {x | Schedule.positive (s x)}
    let c := fun x => -((Request.origin d.b.U d.z (γ x) (List.ofFn (s x)) : ℤ) : ℝ) * d.p.r
    (∀ M, SplitMean d.b P₁ (readSigma P₁ (fun x => (R x, d.b.gauge.pin (M x)))) h A M →
      Recovers P₁ R (fun x => d.b.gauge.pin (M x)) ∧
      Recovers P₁ R (fun x => shift (M x) (c x))) →
    ∃ M', Recovers P₁ R M' ∧ (∀ᵐ x ∂P₁, HarmonicDist (M' x) (points (A x))) ∧
      GreenGiven P₁ (readSigma P₁ R) (fun x => shift (h x) (c x)) M' (points ∘ A) := by
  intro R A P₁ c hread
  have hP : IsProbabilityMeasure P := hf.2.2.2.2.1
  obtain ⟨M, hM⟩ := split_of_n25_1 d hf ho ha
  obtain ⟨hpin, hmean⟩ := hread M hM
  have hh : AEMeasurable h P₁ := hf.2.2.2.2.2.1.1.restrict
  exact ⟨_, clauses_of_split d.b hM hpin hmean hh⟩

/-- **The proper-domain form.** In a proper domain the gauge is absolute and the reference
integer is `0`, so the field is not shifted and only `Recovers P₁ R M` is asked of the mean. -/
theorem clauses_of_read_proper (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ) (ho : d.ordinary)
    (ha : Schedule.adapted d.b.U d.z P γ s .all) (hU : d.b.U ≠ ⊤) :
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all
    let A := fun x => Schedule.outside d.b.U d.z (γ x) (s x)
    let P₁ := P.restrict {x | Schedule.positive (s x)}
    let c := fun x => -((Request.origin d.b.U d.z (γ x) (List.ofFn (s x)) : ℤ) : ℝ) * d.p.r
    (∀ M, SplitMean d.b P₁ (readSigma P₁ (fun x => (R x, M x))) h A M → Recovers P₁ R M) →
    ∃ M', Recovers P₁ R M' ∧ (∀ᵐ x ∂P₁, HarmonicDist (M' x) (points (A x))) ∧
      GreenGiven P₁ (readSigma P₁ R) (fun x => shift (h x) (c x)) M' (points ∘ A) := by
  intro R A P₁ c hread
  have hgauge : d.b.gauge = .absolute := by
    rcases hf.2.2.2.1.1 with h1 | h1
    · exact h1.2.2.2
    · exact absurd h1.1 hU
  have hc : ∀ x, c x = 0 := fun x => by
    simp only [c, Request.origin, hU, ↓reduceIte, Int.cast_zero, neg_zero, zero_mul]
  have hpin : ∀ T : Fld d.b.U, d.b.gauge.pin T = T := fun T => by rw [hgauge]; rfl
  refine clauses_of_read d hf ho ha fun M hM => ?_
  simp only [hpin] at hM ⊢
  have hR := hread M hM
  refine ⟨hR, ?_⟩
  convert hR using 2 with x
  show shift (M x) (c x) = M x
  rw [hc x, shift_zero]

end Run

end IGBlueprint.Lib.N30_2Ker
