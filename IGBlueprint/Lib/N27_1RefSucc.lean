import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1RefLaw
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_3Cross

/-! Node 27.1 (board draft, igc-c2): **Part B, step (S3): the unit-scale success probability is
read from Part A.** The `WallTrial` law `wallLaw k e` lives on `around hWin i`, the half-plane
shifted down by `i`. Its field is moved to the half-plane by `moveI = moveField hWin (-i) 0`,
`h ↦ h(· - i)`. Then:
* `exists_transI`: `moveI` reads a test `φ` as `φ(· + i)`;
* `isZBGFFProcess_transI`: a zero-boundary process on `around hWin i` read through the
  translation is one on the half-plane (`N21_3.zeroGFFTestCov_translate_cross`);
* **`map_moveI_gffLaw`**: `(gffLaw (around hWin i) (const)).map moveI = gffLaw hWin (const)`;
* `map_wallLaw`: so the field marginal of `wallLaw k e`, moved, is the half-plane law with mean
  `e.sign * lam k` (`wall_field`, under `H22`);
* **`refSucc_spec`**: the reference success probability `refSucc k e S D`, the density on the
  field near `D` of the part of `wallLaw k e` on `S` against that law, capped at `1`, is
  measurable for the field near `D`, at most `1`, and its integral over each event `B` of the
  field near `D` is `wallLaw k e (moveI⁻¹ B ∩ S)`. That is, it is the conditional success
  probability given the field near `D`;
* `lintegral_refSucc`, **`lintegral_refSucc_ne_zero`**: its reference mean is `wallLaw k e S`,
  which is nonzero for `S = wallSet k e J` when `WallTrial k e J` holds (Part A). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace RefSucc

open LQGMetric RefLaw

/-- The field of `around hWin i` read on the half-plane, `h ↦ h(· - i)`. -/
def moveI (T : Fld (around hWin Complex.I)) : Fld hWin := moveField hWin (-Complex.I) 0 T

/-- **The translation on tests.** `moveI` reads `φ` as `φ(· + i)`. -/
theorem exists_transI : ∃ P : Test hWin → Test (around hWin Complex.I),
    (∀ φ u, P φ u = φ (u + Complex.I)) ∧ (∀ T φ, moveI T φ = T (P φ)) ∧
      ∀ (m : ℝ) φ, ∫ z, m * P φ z = ∫ z, m * φ z := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + -Complex.I) (points hWin) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun w : ℂ => w + -Complex.I) (points hWin) :=
    fun a _ b _ h => add_right_cancel h
  have hm : MapsTo (fun w : ℂ => w + -Complex.I) (points hWin)
      (points (around hWin Complex.I)) := by
    intro w hw
    rw [mem_aroundI]
    have h0 : 0 < w.im := hw
    simp only [Complex.add_im, Complex.neg_im, Complex.I_im]
    linarith
  obtain ⟨P, hPs, hPv, hPi, hPd⟩ := N4_6FieldCompose.pullAdd_rule
    (U := around hWin Complex.I) (b := fun _ => (0 : ℝ)) hd hi hm continuousOn_const
  have hder : ∀ z : ℂ, deriv (fun w : ℂ => w + -Complex.I) z = 1 := fun z => by simp
  refine ⟨P, fun φ u => ?_, fun T φ => ?_, fun m φ => hPi (fun _ => m) φ⟩
  · by_cases hu : u ∈ points (around hWin Complex.I)
    · have hmem : u + Complex.I ∈ points hWin := by
        rw [mem_aroundI] at hu
        show 0 < (u + Complex.I).im
        simp only [Complex.add_im, Complex.I_im]
        linarith
      have h := hPd φ (u + Complex.I) hmem
      rw [hder, norm_one, one_pow, mul_one, add_neg_cancel_right] at h
      exact h
    · have h1 : u ∉ tsupport (P φ : ℂ → ℝ) := fun h => hu (by
        obtain ⟨w, hw, rfl⟩ := hPs φ h
        exact hm hw)
      have h2 : u + Complex.I ∉ tsupport (φ : ℂ → ℝ) := fun h => hu (by
        have h3 : 0 < (u + Complex.I).im := φ.tsupport_subset h
        rw [mem_aroundI]
        simp only [Complex.add_im, Complex.I_im] at h3
        linarith)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  · have h := hPv T φ
    simp only [zero_mul, integral_zero, add_zero] at h
    exact h

/-- **A zero-boundary process on `around hWin i` read through the translation is one on the
half-plane.** -/
theorem isZBGFFProcess_transI {P : Test hWin → Test (around hWin Complex.I)}
    (hP : ∀ φ u, P φ u = φ (u + Complex.I))
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {X : TestOn (around hWin Complex.I) → Ω → ℝ}
    (hX : IsZBGFFProcess (around hWin Complex.I) X Q) :
    IsZBGFFProcess hWin (fun φ => X (P φ)) Q := by
  refine ⟨fun φ => hX.measurable _, hX.gaussian.comp_right P, fun φ => hX.centered _,
    fun φ ψ => ?_⟩
  rw [hX.covariance_eq]
  have hU : ((around hWin Complex.I : Window) : Set ℂ) =
      (fun z => z - -Complex.I) ⁻¹' (hWin : Set ℂ) := by
    have h : points (around hWin Complex.I) = (· + Complex.I) ⁻¹' points hWin := points_aroundI
    simp only [sub_neg_eq_add]
    exact h
  have hf : ∀ χ : Test hWin, (P χ : ℂ → ℝ) = fun z => χ (z - -Complex.I) := fun χ =>
    funext fun z => by rw [hP, sub_neg_eq_add]
  rw [hU, hf φ, hf ψ]
  exact N21_3.zeroGFFTestCov_translate_cross _ _ φ.contDiff.continuous ψ.contDiff.continuous

theorem measurable_moveI : Measurable moveI := by
  obtain ⟨P, -, hPv, -⟩ := exists_transI
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun T : Fld (around hWin Complex.I) => moveI T φ) = fun T => T (P φ) :=
    funext fun T => hPv T φ
  rw [e]
  exact measurable_distOn_apply (P φ)

/-- **The translation carries the constant-mean law of `around hWin i` to the half-plane
one.** -/
theorem map_moveI_gffLaw (m : ℝ) :
    (gffLaw (around hWin Complex.I) fun _ => m).map moveI = gffLaw hWin fun _ => m := by
  obtain ⟨P, hP, hPv, hint⟩ := exists_transI
  have hadm : ZBAdmissible (around hWin Complex.I) := (properData_aroundI m).1.2
  have hmA : LocallyIntegrableOn (fun _ : ℂ => m) (points (around hWin Complex.I)) :=
    locallyIntegrableOn_const m
  have hmH : LocallyIntegrableOn (fun _ : ℂ => m) (points hWin) := locallyIntegrableOn_const m
  have hZA := N25_2.isZeroBoundaryGFF_gffLaw hadm hmA
  have hZH := N25_2.isZeroBoundaryGFF_gffLaw RefTail.hWin_adm hmH
  have hpm := measurable_moveI
  have hsub := N25_2.measurable_sub_fld (W := hWin) (regular hWin fun _ => m)
  have hadd := N25_2.measurable_add_fld (W := hWin) (regular hWin fun _ => m)
  have hZ' : IsZeroBoundaryGFF hWin (fun T => moveI T - regular hWin fun _ => m)
      (gffLaw (around hWin Complex.I) fun _ => m) := by
    refine ⟨hsub.comp hpm, ?_⟩
    have h := isZBGFFProcess_transI hP hZA.process
    have e : (fun (φ : TestOn hWin) (T : Fld (around hWin Complex.I)) =>
        (moveI T - regular hWin fun _ => m) φ) =
        fun φ T => (T - regular (around hWin Complex.I) fun _ => m) (P φ) := by
      funext φ T
      show moveI T φ - regular hWin (fun _ => m) φ =
        T (P φ) - regular (around hWin Complex.I) (fun _ => m) (P φ)
      rw [hPv, N25_2.regular_apply hmH, N25_2.regular_apply hmA, hint]
    show IsZBGFFProcess hWin (fun (φ : TestOn hWin) (T : Fld (around hWin Complex.I)) =>
        (moveI T - regular hWin fun _ => m) φ) (gffLaw (around hWin Complex.I) fun _ => m)
    rw [e]
    exact h
  have e1 := hZ'.map_eq hZH
  calc (gffLaw (around hWin Complex.I) fun _ => m).map moveI
      = ((gffLaw (around hWin Complex.I) fun _ => m).map
          fun T => moveI T - regular hWin fun _ => m).map
          fun T => T + regular hWin fun _ => m := by
        rw [Measure.map_map hadd (f := fun T => moveI T - regular hWin fun _ => m)
          (hsub.comp hpm)]
        congr 1
        funext T
        simp
    _ = ((gffLaw hWin fun _ => m).map fun T => T - regular hWin fun _ => m).map
          fun T => T + regular hWin fun _ => m := by rw [e1]
    _ = gffLaw hWin fun _ => m := by
        rw [Measure.map_map hadd hsub]
        have hid : ((fun T : Fld hWin => T + regular hWin fun _ => m) ∘
            fun T => T - regular hWin fun _ => m) = id := funext fun T => by simp
        rw [hid, Measure.map_id]

theorem measurable_moveI_snd :
    Measurable (moveI ∘ Prod.snd : MaxPair (around hWin Complex.I) → Fld hWin) :=
  measurable_moveI.comp measurable_snd

/-- **The moved field marginal of the `WallTrial` law** is the half-plane law with mean
`e.sign * lam k`. -/
theorem map_wallLaw (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) :
    (wallLaw k e).map (moveI ∘ Prod.snd) = gffLaw hWin fun _ => e.sign * lam k := by
  have h := wall_field h22 hk (e.sign * lam k)
  rw [← map_moveI_gffLaw (e.sign * lam k), ← h,
    Measure.map_map measurable_moveI measurable_snd]

/-- the part of `wallLaw k e` on `S`, as a law of the half-plane field -/
def succMeas (k : ℝ) (e : Side) (S : Set (MaxPair (around hWin Complex.I))) :
    Measure (Fld hWin) :=
  ((wallLaw k e).restrict S).map (moveI ∘ Prod.snd)

/-- the density of the success part on the field near `D` -/
def succDens (k : ℝ) (e : Side) (S : Set (MaxPair (around hWin Complex.I))) (D : Set ℂ) :
    Fld hWin → ℝ≥0∞ :=
  ((succMeas k e S).trim (nearFld_le D)).rnDeriv
    ((gffLaw hWin fun _ => e.sign * lam k).trim (nearFld_le D))

/-- **The reference success probability given the field near `D`.** -/
def refSucc (k : ℝ) (e : Side) (S : Set (MaxPair (around hWin Complex.I))) (D : Set ℂ) :
    Fld hWin → ℝ≥0∞ :=
  fun T => min 1 (succDens k e S D T)

theorem succMeas_le (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    (S : Set (MaxPair (around hWin Complex.I))) :
    succMeas k e S ≤ gffLaw hWin fun _ => e.sign * lam k := by
  rw [← map_wallLaw h22 hk e]
  exact Measure.map_mono Measure.restrict_le_self measurable_moveI_snd

/-- **The reference success probability is the conditional success probability given the
field near `D`.** -/
theorem refSucc_spec (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    (S : Set (MaxPair (around hWin Complex.I))) (D : Set ℂ) :
    Measurable[nearFld D] (refSucc k e S D) ∧ (∀ T, refSucc k e S D T ≤ 1) ∧
      ∀ B, MeasurableSet[nearFld D] B →
        ∫⁻ T in B, refSucc k e S D T ∂gffLaw hWin (fun _ => e.sign * lam k) =
          wallLaw k e ((moveI ∘ Prod.snd) ⁻¹' B ∩ S) := by
  have : IsProbabilityMeasure (gffLaw hWin fun _ => e.sign * lam k) :=
    N25_2.isProbabilityMeasure_gffLaw RefTail.hWin_adm (locallyIntegrableOn_const _)
  have hle := succMeas_le h22 hk e S
  have : IsFiniteMeasure (succMeas k e S) := isFiniteMeasure_of_le _ hle
  have hD := nearFld_le D
  have htle : (succMeas k e S).trim hD ≤ (gffLaw hWin fun _ => e.sign * lam k).trim hD := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [trim_measurableSet_eq hD hs, trim_measurableSet_eq hD hs]
    exact Measure.le_iff'.1 hle s
  have hac : (succMeas k e S).trim hD ≪ (gffLaw hWin fun _ => e.sign * lam k).trim hD :=
    Measure.absolutelyContinuous_of_le htle
  have hr : Measurable[nearFld D] (succDens k e S D) := Measure.measurable_rnDeriv _ _
  have hm : Measurable[nearFld D] (refSucc k e S D) := measurable_const.min hr
  have hae : (refSucc k e S D) =ᵐ[(gffLaw hWin fun _ => e.sign * lam k).trim hD]
      succDens k e S D := by
    filter_upwards [Measure.rnDeriv_le_one_of_le htle] with T hT
    exact min_eq_right hT
  refine ⟨hm, fun T => min_le_left _ _, fun B hB => ?_⟩
  have hB' : MeasurableSet B := hD B hB
  calc ∫⁻ T in B, refSucc k e S D T ∂gffLaw hWin (fun _ => e.sign * lam k)
      = ∫⁻ T in B, refSucc k e S D T ∂(gffLaw hWin fun _ => e.sign * lam k).trim hD :=
        (setLIntegral_trim hD hm hB).symm
    _ = ∫⁻ T in B, succDens k e S D T ∂(gffLaw hWin fun _ => e.sign * lam k).trim hD :=
        lintegral_congr_ae (ae_restrict_of_ae hae)
    _ = (succMeas k e S).trim hD B := Measure.setLIntegral_rnDeriv' hac hB
    _ = succMeas k e S B := trim_measurableSet_eq hD hB
    _ = wallLaw k e ((moveI ∘ Prod.snd) ⁻¹' B ∩ S) := by
        rw [succMeas, Measure.map_apply measurable_moveI_snd hB',
          Measure.restrict_apply (measurable_moveI_snd hB')]

/-- **The reference mean of the success probability** is the success probability. -/
theorem lintegral_refSucc (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    (S : Set (MaxPair (around hWin Complex.I))) (D : Set ℂ) :
    ∫⁻ T, refSucc k e S D T ∂gffLaw hWin (fun _ => e.sign * lam k) = wallLaw k e S := by
  have h := (refSucc_spec h22 hk e S D).2.2 univ (@MeasurableSet.univ _ (nearFld D))
  rwa [setLIntegral_univ, preimage_univ, univ_inter] at h

/-- **Part A gives a positive reference mean.** -/
theorem lintegral_refSucc_ne_zero (h22 : H22) {k : ℝ} (hk : flowing k) {e : Side}
    {J : Set ℝ} (hA : WallTrial k e J) (D : Set ℂ) :
    ∫⁻ T, refSucc k e (wallSet k e J) D T ∂gffLaw hWin (fun _ => e.sign * lam k) ≠ 0 := by
  rw [lintegral_refSucc h22 hk]
  obtain ⟨B, -, hBS, hB⟩ := wallTrial_iff.1 hA
  exact (hB.trans_le (measure_mono hBS)).ne'

end RefSucc

end IGBlueprint.Lib.N27_1
