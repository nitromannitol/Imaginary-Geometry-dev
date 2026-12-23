import IGBlueprint.Lib.N25_6FinLog
import IGBlueprint.Lib.N25_6FinPotA
import IGBlueprint.Lib.N24_1FinCut
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Node 25.6: the cutoff of the profile of the pole with an arbitrary branch

`prof` is the profile of the pole written with a branch of the logarithm. It is odd, harmonic, and
equal to the principal profile up to a multiple of the period (`prof_mod`). `exists_cut` cuts it off
outside a neighbourhood of a compact symmetric set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open scoped NNReal ENNReal ComplexConjugate Interval Manifold ContDiff

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

/-- The holomorphic function of the profile. -/
def profHol (l : ℂ → ℂ) (α b : ℝ) (w : ℂ) : ℂ :=
  (α : ℂ) * (l w + conj (l (conj w))) + Complex.I * b * (l w - conj (l (conj w)))

/-- The profile of the pole with a branch of the logarithm. -/
def prof (l : ℂ → ℂ) (α b : ℝ) (w : ℂ) : ℝ := (profHol l α b w).im

theorem prof_eq (l : ℂ → ℂ) (α b : ℝ) (w : ℂ) : prof l α b w =
    α * ((l w).im - (l (conj w)).im) + b * ((l w).re - (l (conj w)).re) := by
  unfold prof profHol
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem prof_conj (l : ℂ → ℂ) (α b : ℝ) (w : ℂ) : prof l α b (conj w) = -prof l α b w := by
  rw [prof_eq, prof_eq, Complex.conj_conj]; ring

theorem prof_mod {l : ℂ → ℂ} {z w : ℂ} (h : Complex.exp (l w) = 1 - w / z)
    (h' : Complex.exp (l (conj w)) = 1 - conj w / z) (α b : ℝ) :
    ∃ k : ℤ, prof l α b w = poleFun α b z w + 2 * Real.pi * α * k := by
  have h1 : (1 : ℂ) - w / z ≠ 0 := by rw [← h]; exact Complex.exp_ne_zero _
  have e2 : Complex.exp (conj (l (conj w))) = 1 - w / conj z := by
    rw [Complex.exp_conj, h']; simp
  have h2 : (1 : ℂ) - w / conj z ≠ 0 := by rw [← e2]; exact Complex.exp_ne_zero _
  obtain ⟨k1, l1⟩ := Tube.exists_log (x := Complex.exp (l w)) (y := 1) one_ne_zero (by rw [one_mul])
  obtain ⟨k2, l2⟩ := Tube.exists_log (x := Complex.exp (conj (l (conj w)))) (y := 1) one_ne_zero
    (by rw [one_mul])
  rw [Complex.log_one, zero_add, h] at l1
  rw [Complex.log_one, zero_add, e2] at l2
  refine ⟨-(k1 + k2), ?_⟩
  unfold prof profHol poleFun poleLog
  rw [l1, l2]
  have p1 : ((k1 : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * k1 := by simp; ring
  have p2 : ((k2 : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * k2 := by simp; ring
  have p3 : ((k1 : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
  have p4 : ((k2 : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
  generalize (k1 : ℂ) * (2 * Real.pi * Complex.I) = P1 at p1 p3 ⊢
  generalize (k2 : ℂ) * (2 * Real.pi * Complex.I) = P2 at p2 p4 ⊢
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_re, Complex.sub_im, p1, p2, p3, p4]
  push_cast
  ring

theorem analyticAt_profHol {l : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hs : ∀ w ∈ O, conj w ∈ O)
    (hl : ∀ w ∈ O, AnalyticAt ℂ l w) (α b : ℝ) {w : ℂ} (hw : w ∈ O) :
    AnalyticAt ℂ (profHol l α b) w := by
  have h2 : AnalyticAt ℂ (fun w => conj (l (conj w))) w := by
    refine DifferentiableOn.analyticAt (s := O) (fun v hv => ?_) (hO.mem_nhds hw)
    have := (hl _ (hs v hv)).differentiableAt.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  exact (analyticAt_const.mul ((hl w hw).add h2)).add (analyticAt_const.mul ((hl w hw).sub h2))

/-- **The cutoff of the profile.** -/
theorem exists_cut {l : ℂ → ℂ} {O Kc : Set ℂ} (hO : IsOpen O) (hs : ∀ w ∈ O, conj w ∈ O)
    (hl : ∀ w ∈ O, AnalyticAt ℂ l w) (hKc : IsCompact Kc) (hKs : ∀ w ∈ Kc, conj w ∈ Kc)
    (hKO : Kc ⊆ O) (α b : ℝ) :
    ∃ F : CMCut, ∀ w ∈ interior Kc, F.f w = prof l α b w ∧
      QuantumZipper.K3.greenDensity F.f w = 0 := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁O⟩ := exists_compact_between hKc hO hKO
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ)
    hKc.isClosed hKK₁
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := χ.contMDiff.contDiff
  have hχ1 : ∀ w ∈ Kc, χ w = 1 := fun w hw => h1.self_of_nhdsSet w hw
  -- the symmetric cutoff
  set K₂ : Set ℂ := K₁ ∪ (conj : ℂ → ℂ) '' K₁ with hK₂
  have hK₂c : IsCompact K₂ := hK₁.union (hK₁.image Complex.continuous_conj)
  have hK₂O : K₂ ⊆ O := by
    rintro w (hw | ⟨v, hv, rfl⟩)
    · exact hK₁O hw
    · exact hs _ (hK₁O hv)
  set f : ℂ → ℝ := fun w => (χ w + χ (conj w)) / 2 * prof l α b w with hf
  have hzero : ∀ w ∉ K₂, χ w + χ (conj w) = 0 := fun w hw => by
    rw [h0 w fun h => hw (Or.inl h), h0 (conj w) fun h => hw (Or.inr ⟨_, h, Complex.conj_conj w⟩),
      add_zero]
  have hfsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ O
    · have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (profHol l α b) w :=
        ((analyticAt_profHol hO hs hl α b hw).contDiffAt).restrict_scalars ℝ
      have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w => (χ w + χ (conj w)) / 2 :=
        (hχ.add (hχ.comp Complex.conjCLE.contDiff)).div_const 2
      exact h3.contDiffAt.mul (Complex.imCLM.contDiff.contDiffAt.comp w h2)
    · have h4 : f =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hK₂c.isClosed.isOpen_compl.mem_nhds fun h => hw (hK₂O h)] with v hv
        rw [hf]; simp only []; rw [hzero v hv, zero_div, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h4
  have hfc : HasCompactSupport f := HasCompactSupport.intro hK₂c fun w hw => by
    rw [hf]; simp only []; rw [hzero w hw, zero_div, zero_mul]
  refine ⟨⟨f, hfsm, hfc, fun w => ?_⟩, fun w hw => ?_⟩
  · rw [hf]; simp only []; rw [prof_conj, Complex.conj_conj]; ring
  · have hval : ∀ v ∈ Kc, f v = prof l α b v := fun v hv => by
      rw [hf]; simp only []; rw [hχ1 v hv, hχ1 _ (hKs v hv)]; ring
    refine ⟨hval w (interior_subset hw), ?_⟩
    have h5 : f =ᶠ[𝓝 w] prof l α b := by
      filter_upwards [isOpen_interior.mem_nhds hw] with v hv using hval v (interior_subset hv)
    have h6 : Laplacian.laplacian (prof l α b) w = 0 :=
      (analyticAt_profHol hO hs hl α b (hKO (interior_subset hw))).harmonicAt_im.2.self_of_nhds
    show QuantumZipper.K3.greenDensity f w = 0
    unfold QuantumZipper.K3.greenDensity
    rw [Filter.EventuallyEq.eq_of_nhds (InnerProductSpace.laplacian_congr_nhds h5), h6, mul_zero]

end IGBlueprint.Lib.N25_6Fin
