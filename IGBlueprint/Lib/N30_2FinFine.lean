import IGBlueprint.Lib.N30_2FinRepl
import IGBlueprint.Lib.N30_2FinArc
import IGBlueprint.Lib.N27_3K1

/-!
# Node 30.2: a good sample

`Fine d f m γ s M`: the properties of one sample which the proof uses. `m i q k` is the mean of the ray `i`, cut at `q` or
at the exit of the stage `k`, `f i q k` its function of the geometric record. Also: values of harmonic distributions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N25_1Fin

/-! ### Values -/

section Values

variable {U : Window} {M N : Fld U} {A : Set ℂ}

theorem HD.sub (hM : HarmonicDist M A) (hN : HarmonicDist N A) : HarmonicDist (M - N) A := by
  obtain ⟨g, hg, hr⟩ := hM
  obtain ⟨g', hg', hr'⟩ := hN
  refine ⟨fun w => g w - g' w, fun w hw => (hg w hw).sub (hg' w hw), fun φ hφ => ?_⟩
  have c1 := N27_1Fin.integrable_harm (fun w hw => (hg w hw).1.continuousAt.continuousWithinAt) φ hφ
  have c2 := N27_1Fin.integrable_harm (fun w hw => (hg' w hw).1.continuousAt.continuousWithinAt) φ hφ
  show M φ - N φ = _
  rw [hr φ hφ, hr' φ hφ, ← integral_sub c1 c2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce; ring

theorem HD.mono {B : Set ℂ} (hM : HarmonicDist M A) (h : B ⊆ A) : HarmonicDist M B := by
  obtain ⟨g, hg, hr⟩ := hM
  exact ⟨g, fun w hw => hg w (h hw), fun φ hφ => hr φ (hφ.trans h)⟩

theorem HD.value (hA : IsOpen A) (hAU : A ⊆ points U) (hM : HarmonicDist M A) :
    Harmonic A (hvalue M) ∧ Represents M A (hvalue M) := by
  obtain ⟨g, hg, hr⟩ := hM
  have he : EqOn (hvalue M) g A := fun w hw => N26_2.hvalue_eq hA hAU hg hr hw
  refine ⟨fun w hw => (InnerProductSpace.harmonicAt_congr_nhds (he.eventuallyEq_of_mem (hA.mem_nhds hw))).2 (hg w hw),
    fun φ hφ => ?_⟩
  rw [hr φ hφ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ A
  · show g w * φ w = hvalue M w * φ w
    rw [he hw]
  · show g w * φ w = hvalue M w * φ w
    rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ h), mul_zero, mul_zero]

theorem HD.value_sub (hA : IsOpen A) (hAU : A ⊆ points U) (hM : HarmonicDist M A) (hN : HarmonicDist N A) {w : ℂ}
    (hw : w ∈ A) : hvalue (M - N) w = hvalue M w - hvalue N w := by
  have h1 := HD.value hA hAU hM
  have h2 := HD.value hA hAU hN
  exact N27_3K1.hvalue_sub hA hAU h1.1 h2.1 h1.2 h2.2 hw

theorem HD.value_shift (hA : IsOpen A) (hAU : A ⊆ points U) (hM : HarmonicDist M A) (c : ℝ) {w : ℂ}
    (hw : w ∈ A) : hvalue (shift M c) w = hvalue M w + c := by
  have h1 := HD.value hA hAU hM
  refine N26_2.hvalue_eq hA hAU (g := fun w => hvalue M w + c) (fun w hw => ?_) (fun φ hφ => ?_) hw
  · exact (h1.1 w hw).add (InnerProductSpace.harmonicAt_const (x := w) c)
  · have c1 := N27_1Fin.integrable_harm (fun w hw => (h1.1 w hw).1.continuousAt.continuousWithinAt) φ hφ
    have c2 : Integrable (fun w => c * φ w) := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    rw [N30_2Ker.shift_apply, h1.2 φ hφ, ← integral_const_mul, ← integral_add c1 c2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce; ring

theorem chartBound_of {f g h : ℂ → ℝ} {r c : ℝ} (hf : chartBound f r) (hg : chartBound g r)
    (he : EqOn h (fun w => f w - g w + c) (halfDisk r)) : chartBound h r := by
  intro u hu
  obtain ⟨C, hC, h1⟩ := hf u hu
  obtain ⟨C', hC', h2⟩ := hg u hu
  refine ⟨C + C' + |c|, by positivity, fun z hz => ?_⟩
  have hzr : z ∈ halfDisk r := ⟨hz.1, ball_subset_ball hu.2.le hz.2⟩
  have h3 : (0:ℝ) ≤ max 0 (-Real.log z.im) := le_max_left _ _
  rw [he hzr]
  calc |f z - g z + c| ≤ |f z| + |g z| + |c| := by
        have := abs_add_le (f z - g z) c
        have := abs_sub (f z) (g z)
        linarith
    _ ≤ _ := by
        have := h1 z hz
        have := h2 z hz
        nlinarith [abs_nonneg c]

end Values

/-! ### Good samples -/

variable {n m : ℕ}

/-- The union of the positive requests. -/
def cutSet (d : Survey n) (γ : Fin n → Ray) (s : Schedule n m) : Set ℂ :=
  ⋃ j : {j // (s j).atCut ≠ .seed}, (s j).seen d.b.U d.z γ

/-- The ray `i`, cut at `q` or at the exit from the stage `k`. -/
def ore (d : Survey n) (i : Fin n) (q : ℚ) (k : ℕ) (γ : Fin n → Ray) : Schedule n 1 :=
  oneCut i (some (q : ℝ)) (exhauster (around d.b.U (d.z i)) k) k γ

/-- A good sample. -/
structure Fine (d : Survey n) (f : Fin n → ℚ → ℕ → Reports n → Fld d.b.U) (μ : Fin n → ℚ → ℕ → Fld d.b.U)
    (γ : Fin n → Ray) (s : Schedule n m) (M : Fld d.b.U) : Prop where
  rg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ i)
  fits : d.cutsFit γ s
  full : Schedule.noFull s
  pos : Schedule.positive s
  thin : ∀ (m : ℕ) (s : Schedule n m), d.cutsFit γ s → Schedule.noFull s →
      let K := ⋃ i, (s i).seen d.b.U d.z γ
      IsCompact K ∧ K ⊆ points d.b.U ∧ Schedule.union d.b.U d.z γ s = K ∧
        dimH K < ENNReal.ofReal (7/4 : ℝ) ∧
        ∀ i, (s i).atCut ≠ .seed → IsConnected ((s i).seen d.b.U d.z γ) ∧
          d.z (s i).label ∈ (s i).seen d.b.U d.z γ ∧ ∃ w ∈ (s i).seen d.b.U d.z γ, w ≠ d.z (s i).label
  exc : ∀ (l : ℕ) (s : Schedule n l), d.cutsFit γ s → (∀ j, ∃ t, (s j).atCut = .cut t) →
      let K := Schedule.union d.b.U d.z γ s
      ∀ V, insideCompactly V d.b.U → smoothBoundary V → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (d.arc γ ∘ s) V A
  form : ∀ i q k g, (d.b.U ≠ ⊤ → plateau (d.b.wall (Schedule.outside d.b.U d.z γ (ore d i q k γ))) d.b.U g 1) →
      μ i q k = f i q k (Schedule.record d.b.U d.z γ (ore d i q k γ) .geometric) +
        (((ore d i q k γ 0).index d.b.U d.z γ : ℝ) * d.p.r) •
          turnMean d.b.U (d.b.wall (Schedule.outside d.b.U d.z γ (ore d i q k γ))) g
  harm₁ : ∀ i q k, HarmonicDist (μ i q k) (points (Schedule.outside d.b.U d.z γ (ore d i q k γ)))
  bank : ∀ i q k, points (Schedule.outside d.b.U d.z γ s) ⊆ points (Schedule.outside d.b.U d.z γ (ore d i q k γ)) →
      ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ (ore d i q k γ 0).seen d.b.U d.z γ →
        F '' (IGBlueprint.H ∩ D) ⊆ points (Schedule.outside d.b.U d.z γ s) → ∀ t ∈ Ioo (-1 : ℝ) 1,
          Tendsto (hvalue (M - μ i q k)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0)
  harm : HarmonicDist M (points d.b.U \ cutSet d γ s)
  log : ∀ L ⊆ points d.b.U, IsCompact L → ∀ g r, bankChart (points d.b.U \ cutSet d γ s) r g →
      MapsTo g (halfDisk r) L → chartBound (hvalue M ∘ g) r

end IGBlueprint.Lib.N30_2Fin
