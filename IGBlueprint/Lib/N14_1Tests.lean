import IGBlueprint.Lib.N14_1Assembly
import IGBlueprint.Lib.N14_1Hahn

/-!
# Node 14.1, uniqueness from the tests of the two sampling orders

IG.tex, proof of Theorem 4.1, "Uniqueness". The geometry of the proof produces, at every strip
level `n`, finitely many left records, one right record, reference kernels between them which do
not depend on the candidate law, and bounds in both sampling orders. `Frame` holds what is common
to all candidate laws, `Tested` what one candidate law provides, and `limitBound_of_tests` is the
conclusion: one of the two left marginals is dominated, up to mass `δ < 1`, by the other.
`n14_1_of_tests` is node 14.1 from this and the existence at four for words which are not raywise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- What the tests of all candidate laws share: labels, record spaces, the two reference kernels
and the overlap of the forward kernels. -/
structure Frame where
  m : ℕ
  δ : ℝ
  c : ℝ≥0∞
  C : ℝ≥0∞
  δ_nonneg : 0 ≤ δ
  δ_lt : δ < 1
  c_ne_zero : c ≠ 0
  c_ne_top : c ≠ ∞
  C_ne_top : C ≠ ∞
  X : ℕ → Fin m → Type
  Y : ℕ → Type
  mX : ∀ n i, MeasurableSpace (X n i)
  mY : ∀ n, MeasurableSpace (Y n)
  /-- the curve seen by a left record -/
  r : ∀ n i, X n i → Curve
  measurable_r : ∀ n i, Measurable (r n i)
  B : ∀ n i, Kernel (X n i) (Y n)
  B' : ∀ n i, Kernel (Y n) (X n i)
  finB : ∀ n i, IsFiniteKernel (B n i)
  finB' : ∀ n i, IsFiniteKernel (B' n i)
  /-- the longer left records -/
  G : ∀ n i, Set (X n i)
  overlap : ∀ n i j, ∀ x ∈ G n i, ∀ x' ∈ G n j, ¬ B n i x ⟂ₘ B n j x'

attribute [instance] Frame.mX Frame.mY Frame.finB Frame.finB'

/-- What one candidate law with left marginal `ρ` provides over a `Frame`. -/
structure Tested (F : Frame) (ρ : Measure Curve) where
  /-- longer left records -/
  E : ∀ n i, Measure (F.X n i)
  /-- shorter left records -/
  A : ∀ n i, Measure (F.X n i)
  /-- right records -/
  D : ∀ n, Measure (F.Y n)
  /-- joint records -/
  Q : ∀ n i, Measure (F.X n i × F.Y n)
  finE : ∀ n i, IsFiniteMeasure (E n i)
  finA : ∀ n i, IsFiniteMeasure (A n i)
  finD : ∀ n, IsFiniteMeasure (D n)
  forward_low : ∀ n i, F.c • (E n i ⊗ₘ F.B n i) ≤ Q n i
  forward_up : ∀ n i, Q n i ≤ F.C • (A n i ⊗ₘ F.B n i)
  back_low : ∀ n i, F.c • (D n ⊗ₘ F.B' n i).map Prod.swap ≤ Q n i
  back_up : ∀ n i, Q n i ≤ F.C • (D n ⊗ₘ F.B' n i).map Prod.swap
  longer : ∀ n i, ∀ᵐ x ∂E n i, x ∈ F.G n i
  /-- the labels miss mass at most `δ` and the omitted ends are small -/
  cover : ∀ f : Curve → ℝ, (∃ L, LipschitzWith L f) → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n,
      ∫ x, f x ∂ρ ≤ F.δ + ∑ i, ∫ x, f (F.r n i x) ∂E n i + e n ∧
      ∀ i, ∫ x, f (F.r n i x) ∂A n i ≤ ∫ x, f x ∂ρ + e n

attribute [instance] Tested.finE Tested.finA Tested.finD

/-- At one level the Hahn set `S` of the two right records bounds the longer left records of `ν`
by the shorter ones of `π`, as soon as the forward kernels of the longer records charge `Sᶜ`. -/
private theorem dominate {F : Frame} {ν π : Measure Curve} (hν : Tested F ν) (hπ : Tested F π)
    (n : ℕ) {S : Set (F.Y n)} (hS : MeasurableSet S)
    (hD : (hν.D n).restrict Sᶜ ≤ (hπ.D n).restrict Sᶜ)
    (i : Fin F.m) (hpos : ∀ x ∈ F.G n i, F.B n i x Sᶜ ≠ 0) :
    hν.E n i ≤ (F.C / F.c) ^ 2 • hπ.A n i := by
  have h := hahn_step (F.B n i) (F.B' n i) F.c_ne_zero F.c_ne_top (hν.forward_low n i)
    (hν.back_up n i) (hπ.back_low n i) (hπ.forward_up n i) hS hD
  have hg : Measurable fun x => F.B n i x Sᶜ := Kernel.measurable_coe _ hS.compl
  have h' := restrict_le_of_withDensity_le hg (fun x => measure_ne_top _ _) h
  have hae : ∀ᵐ x ∂hν.E n i, x ∈ {x | 0 < F.B n i x Sᶜ} :=
    (hν.longer n i).mono fun x hx => pos_iff_ne_zero.2 (hpos x hx)
  rw [Measure.restrict_eq_self_of_ae_mem hae] at h'
  refine h'.trans (Measure.le_iff.2 fun U _ => ?_)
  rw [Measure.smul_apply, Measure.smul_apply]
  exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)

/-- The limit of the bounds along the levels at which the same order holds. -/
private theorem bound_of_frequently {F : Frame} {ν π : Measure Curve} (hν : Tested F ν)
    (hπ : Tested F π)
    (h : ∃ᶠ n in atTop, ∀ i, hν.E n i ≤ (F.C / F.c) ^ 2 • hπ.A n i) :
    N14_1.LimitBound ν π := by
  set a : ℝ≥0∞ := (F.C / F.c) ^ 2 with ha
  have hat : a ≠ ∞ := ENNReal.pow_ne_top (ENNReal.div_ne_top F.C_ne_top F.c_ne_zero)
  refine ⟨F.δ, F.m * a.toReal, F.δ_nonneg, F.δ_lt, fun f hf hf01 => ?_⟩
  obtain ⟨e, he, hb⟩ := hν.cover f hf hf01
  obtain ⟨e', he', hb'⟩ := hπ.cover f hf hf01
  obtain ⟨L, hL⟩ := hf
  have hfm : Measurable f := hL.continuous.measurable
  have hbound : ∃ᶠ n in atTop, ∫ x, f x ∂ν
      ≤ F.δ + F.m * a.toReal * (∫ x, f x ∂π + e' n) + e n := by
    refine h.mono fun n hn => ?_
    refine (hb n).1.trans ?_
    have hi : ∀ i, ∫ x, f (F.r n i x) ∂hν.E n i ≤ a.toReal * (∫ x, f x ∂π + e' n) := by
      intro i
      have hint : Integrable (fun x => f (F.r n i x)) (a • hπ.A n i) := by
        refine Integrable.smul_measure ?_ hat
        refine Integrable.of_bound (hfm.comp (F.measurable_r n i)).aestronglyMeasurable 1
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]
        exact (hf01 _).2
      refine (integral_mono_measure (hn i) (ae_of_all _ fun x => (hf01 _).1) hint).trans ?_
      rw [integral_smul_measure, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((hb' n).2 i) ENNReal.toReal_nonneg
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [mul_assoc]
    linarith
  have hlim : Tendsto (fun n => F.δ + F.m * a.toReal * (∫ x, f x ∂π + e' n) + e n) atTop
      (𝓝 (F.δ + F.m * a.toReal * (∫ x, f x ∂π + 0) + 0)) :=
    ((tendsto_const_nhds.add he').const_mul _ |>.const_add _).add he
  rw [add_zero, add_zero] at hlim
  exact ge_of_tendsto_of_frequently hlim hbound

/-- **One of the two left marginals is dominated by the other**, up to mass `δ < 1`. -/
theorem limitBound_of_tests {F : Frame} {ν π : Measure Curve} (hν : Tested F ν)
    (hπ : Tested F π) : LimitBound ν π ∨ LimitBound π ν := by
  -- the two orders at one level
  have hlevel : ∀ n, (∀ i, hν.E n i ≤ (F.C / F.c) ^ 2 • hπ.A n i) ∨
      (∀ i, hπ.E n i ≤ (F.C / F.c) ^ 2 • hν.A n i) := by
    intro n
    obtain ⟨S, hS, h1, h2⟩ := hahn_decomposition (hν.D n) (hπ.D n)
    have hD1 : (hν.D n).restrict Sᶜ ≤ (hπ.D n).restrict Sᶜ := by
      refine Measure.le_iff.2 fun t ht => ?_
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
      exact h2 _ (ht.inter hS.compl) inter_subset_right
    have hD2 : (hπ.D n).restrict Sᶜᶜ ≤ (hν.D n).restrict Sᶜᶜ := by
      rw [compl_compl]
      refine Measure.le_iff.2 fun t ht => ?_
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
      exact h1 _ (ht.inter hS) inter_subset_right
    by_cases hP : ∀ i, ∀ x ∈ F.G n i, F.B n i x Sᶜ ≠ 0
    · exact Or.inl fun i => dominate hν hπ n hS hD1 i (hP i)
    · push_neg at hP
      obtain ⟨i, x, hx, h0⟩ := hP
      refine Or.inr fun j => dominate hπ hν n hS.compl hD2 j fun x' hx' h0' => ?_
      exact F.overlap n i j x hx x' hx' ⟨Sᶜ, hS.compl, h0, h0'⟩
  rcases frequently_or_distrib.1
      (Frequently.of_forall (f := atTop) hlevel) with h | h
  · exact Or.inl (bound_of_frequently hν hπ h)
  · exact Or.inr (bound_of_frequently hπ hν h)

/-- **Node 14.1 from the tests** and, at four, the existence for words which are not raywise. -/
theorem n14_1_of_tests {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {U : Region} {a b : Sph} {f : SphereMap} (hf : StripChart f U a b)
    (h4 : k = 4 → ¬ Raywise w → ∃ ν, Bichord 4 w ν ∧ ν.map Prod.fst = chordal 4 (w.more 0 2) ∧
      ν.map Prod.snd = chordal 4 (w.more 2 0))
    (htests : ∀ ν π, Bichord k w ν → Bichord k w π →
      ∃ F : Frame, Nonempty (Tested F (ν.map Prod.fst)) ∧ Nonempty (Tested F (π.map Prod.fst))) :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧ μ.map Prod.snd = chordIn f k (w.more 2 0) := by
  have hU : ∀ ν π, Bichord k w ν → Bichord k w π → ν = π := by
    refine bichord_unique_of_bound fun ν π hν hπ => ?_
    obtain ⟨F, ⟨tν⟩, ⟨tπ⟩⟩ := htests ν π hν hπ
    exact limitBound_of_tests tν tπ
  by_cases hr : k = 4 ∧ ¬ Raywise w
  · obtain ⟨rfl, hr⟩ := hr
    exact n14_1_of hk.1 hw.1 hf.1.1.2 (h4 rfl hr) hU
  · have h4' : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0) := by
      intro h
      have hrw : Raywise w := by
        by_contra h'
        exact hr ⟨h, h'⟩
      exact ⟨(raywise_more_iff w 0 2).2 hrw, (raywise_more_iff w 2 0).2 hrw⟩
    exact n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord hk hw h4') hU

end IGBlueprint.Lib.N14_1
