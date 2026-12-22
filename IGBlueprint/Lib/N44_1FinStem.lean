import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N43_4FinRay
import IGBlueprint.Lib.N43_4FinShp
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 44.1: the first arc is read from the complete arm

`Stem c J`: the curve `c` is the part of `J` up to its first exit from the half-plane. It is determined by `J`
(`Stem.unique`). The first arc of a complete arm is its stem: a join of two curves which do not fit is one fixed curve
(`junk`), which the arm of 43.3 avoids almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp)

/-- The value of a join of two curves which do not fit. -/
def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem join_junk (c d : Curve) : c.join d = junk ∨ c.finish = d.start := by
  by_cases h : ∃ p : RawCurve, ∀ u, p u = if (u : ℝ) ≤ 1 / 2 then c.run (2 * u) else d.run (2 * u - 1)
  · right
    obtain ⟨p, hp⟩ := h
    let T : ℕ → unitInterval := fun n => ⟨1 / 2 + 1 / (n + 3 : ℝ), by positivity, by
      have : (1 : ℝ) / (n + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
      linarith⟩
    have hs : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]; push_cast; ring_nf
    have hT : Tendsto T atTop (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) := by
      refine tendsto_subtype_rng.2 ?_
      have := hs.const_add (1 / 2)
      rw [add_zero] at this
      exact this
    have h1 := (p.continuous.tendsto _).comp hT
    have h2 : Tendsto (fun n : ℕ => d.run (2 * (1 / (n + 3 : ℝ)))) atTop (𝓝 (d.run 0)) := by
      have := ((N17_2Window.continuous_run d).tendsto (2 * 0)).comp (hs.const_mul 2)
      rw [mul_zero] at this
      exact this
    have h3 : ∀ n, p (T n) = d.run (2 * (1 / (n + 3 : ℝ))) := fun n => by
      rw [hp]
      have h4 : ¬ ((T n : ℝ) ≤ 1 / 2) := by
        show ¬ (1 / 2 + 1 / (n + 3 : ℝ) ≤ 1 / 2)
        have : 0 < 1 / (n + 3 : ℝ) := by positivity
        linarith
      rw [ite_eq_right h4]
      congr 1
      show 2 * (1 / 2 + 1 / (n + 3 : ℝ)) - 1 = _
      ring
    have h4 := tendsto_nhds_unique h1 (h2.congr fun n => (h3 n).symm)
    rw [hp] at h4
    simp only [le_refl, ite_true] at h4
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h4
    exact h4
  · left
    unfold Curve.join Curve.ofFun junk
    congr 2
    funext p
    exact propext ⟨fun hp => h ⟨p, hp⟩, False.elim⟩

/-- The curve `c` is the part of `J` up to the first exit from the half-plane. -/
def Stem (c J : Curve) : Prop :=
  c.Simple ∧ c.start = J.start ∧ ∃ τ ∈ Icc (0 : ℝ) 1, c.trace = J.run '' Icc 0 τ ∧ c.finish = J.run τ ∧
    J.run '' Ico 0 τ ⊆ half ∧ J.run τ ∉ half

theorem Stem.sub {c J : Curve} (h : Stem c J) : c.trace ⊆ J.trace := by
  obtain ⟨-, -, τ, hτ, h1, -⟩ := h
  rw [h1]
  exact image_mono (Icc_subset_Icc_right hτ.2)

theorem Stem.unique {c c' J : Curve} (h : Stem c J) (h' : Stem c' J) : c = c' := by
  obtain ⟨a1, a2, τ, hτ, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, σ, hσ, b3, b4, b5, b6⟩ := h'
  have e : τ = σ := by
    rcases lt_trichotomy τ σ with h | h | h
    · exact absurd (b5 ⟨τ, ⟨hτ.1, h⟩, rfl⟩) a6
    · exact h
    · exact absurd (a5 ⟨σ, ⟨hσ.1, h⟩, rfl⟩) b6
  subst e
  exact N9_4Fin.simple_eq a1 b1 (a3.trans b3.symm) (a2.trans b2.symm) (a4.trans b4.symm)

/-- A ray in the half-plane is its own stem. -/
theorem stem_self {c : Curve} (h1 : c.Simple) (h2 : c.start ∈ half) (h3 : c.openTrace ⊆ half) (h4 : c.finish ∉ half) :
    Stem c c := by
  refine ⟨h1, rfl, 1, ⟨zero_le_one, le_rfl⟩, rfl, rfl, ?_, h4⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; exact h2
  · exact h3 ⟨t, ⟨h, ht.2⟩, rfl⟩

theorem stem_join {c d : Curve} (hcd : c.finish = d.start) (h1 : c.Simple) (h2 : c.start ∈ half) (h3 : c.openTrace ⊆ half)
    (h4 : c.finish ∉ half) (hJ : (c.join d).start ≠ (c.join d).finish) : Stem c (c.join d) := by
  have e := WindSwap.join_eq hcd
  set p := WindSwap.pj hcd
  have hL : 0 < Curve.clock p 1 := N15_1.clock_pos_of fun h => hJ (by
    rw [e, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw, h])
  have hr := N15_1.run_ofRaw_Phi hL
  have hp1 : ∀ u : unitInterval, (u : ℝ) ≤ 1 / 2 → p u = c.run (2 * u) := fun u hu => by
    rw [N7_3Fin.pj_apply]; exact ite_eq_left hu
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : p m = c.finish := by
    rw [hp1 m le_rfl]; show c.run (2 * (1 / 2)) = c.run 1; norm_num
  have hin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∈ half := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact h2
    · exact h3 ⟨t, ⟨h, ht.2⟩, rfl⟩
  have hlt : ∀ t : ℝ, 0 ≤ t → t < N4_3Rep.Phi p m → ∃ u : unitInterval, (u : ℝ) < 1 / 2 ∧ (N4_3Rep.Phi p u : ℝ) = t := by
    intro t h0 ht
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨t, h0, ht.le.trans (N4_3Rep.Phi p m).2.2⟩
    refine ⟨u, ?_, by rw [hu]⟩
    by_contra h
    have h5 : N4_3Rep.Phi p m ≤ N4_3Rep.Phi p u := N4_3Rep.Phi_mono p (show m ≤ u from not_lt.1 h)
    rw [hu] at h5
    exact absurd ht (not_lt.2 h5)
  refine ⟨h1, ?_, N4_3Rep.Phi p m, (N4_3Rep.Phi p m).2, ?_, ?_, ?_, ?_⟩
  · rw [e, N4_3Rep.start_ofRaw, hp1 0 (by norm_num)]
    show c.run 0 = c.run (2 * 0)
    rw [mul_zero]
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      let u : unitInterval := ⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩
      have hu : (u : ℝ) ≤ 1 / 2 := by show t / 2 ≤ 1 / 2; linarith [ht.2]
      refine ⟨N4_3Rep.Phi p u, ⟨(N4_3Rep.Phi p u).2.1, N4_3Rep.Phi_mono p (show u ≤ m from hu)⟩, ?_⟩
      rw [e, hr, hp1 u hu]
      congr 1
      show 2 * (t / 2) = t
      ring
    · rintro ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h | h
      · obtain ⟨u, hu, rfl⟩ := hlt t ht.1 h
        rw [e, hr, hp1 u hu.le]
        exact ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
      · rw [h, e, hr, hm]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rw [e, hr, hm]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hlt t ht.1 ht.2
    rw [e, hr, hp1 u hu.le]
    exact hin _ ⟨by linarith [u.2.1], by linarith⟩
  · rw [e, hr, hm]; exact h4

variable {K : ℝ} {w : Word}

/-- The first arc in the signed field. -/
def first (K : ℝ) (w : Word) (s : Side) (v : ℂ) (g : HField) : Curve := halfPath (dual K) s.θ (w.unsigned K) v (-g)

theorem ae_signed {p : HField → Prop} (h : ∀ᵐ h ∂(w.unsigned K).law, p h) : ∀ᵐ g ∂w.field K, p (-g) := by
  rw [← N43_3Fin.field_unsigned K w] at h
  exact ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable h

/-- **What 43.3 says about the complete arms.** -/
theorem ae_shape (h43 : N43_3Fin.Statement flip) (hK : 8 ≤ K) (hw : w.twoEnded K) {v : ℂ} (hv : v ∈ H) (S : Finset ℝ) :
    ∀ᵐ g ∂w.field K, ∀ s : Side, (leg K w s v g).Simple ∧ (leg K w s v g).start = pt v ∧
      (leg K w s v g).finish ∈ s.physicalRay ∧ (leg K w s v g).openTrace ⊆ half ∪ s.opp.physicalRay ∧
      Disjoint (leg K w s v g).trace (realPt '' (S : Set ℝ)) := by
  obtain ⟨f, p, q, hf⟩ := N43_4Fin.exists_strip
  filter_upwards [(h43 K w _ p q f v S hK hw hv N43_4Fin.bounded_disc hf).2.2.2.2] with g hg s
  obtain ⟨⟨-, a1, a2, a3, a4, a5⟩, -⟩ := hg s
  refine ⟨a1, a2, a3, a4, a5.mono_right ?_⟩
  refine Subset.trans (image_mono ?_) (subset_insert _ _)
  exact_mod_cast Finset.subset_union_right

/-- **The first arc is the stem of the complete arm.** -/
theorem ae_stem (h43 : N43_3Fin.Statement flip) (hK : 8 ≤ K) (hw : w.twoEnded K) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ s : Side, Stem (first K w s v g) (leg K w s v g) := by
  obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hK
  have h1 : ∀ s : Side, _ := fun s => ae_signed (K := K) (w := w)
    (N43_4Fin.rayStep (dual K) s.θ (w.unsigned K) v hk.1 hk2 (N43_3Fin.steps_valid K w) hv)
  filter_upwards [h1 .left, h1 .right, ae_shape h43 hK hw hv {(value junk.finish).re}] with g hl hr hs s
  have h2 : (first K w s v g).Simple ∧ (first K w s v g).start = pt v ∧ (first K w s v g).openTrace ⊆ half ∧
      (first K w s v g).finish ∉ half := by cases s; exacts [hl, hr]
  obtain ⟨a1, a2, a3, a4⟩ := h2
  obtain ⟨b1, b2, b3, b4, b5⟩ := hs s
  have hstart : (first K w s v g).start ∈ half := by rw [a2]; exact ⟨v, hv, rfl⟩
  have hnj : leg K w s v g ≠ junk := fun e => by
    rw [e] at b3 b5
    obtain ⟨x, -, hx⟩ := b3
    refine disjoint_left.1 b5 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨x, ?_, hx⟩
    show x ∈ (({(value junk.finish).re} : Finset ℝ) : Set ℝ)
    rw [← hx]
    simp [realPt, value, pt]
  by_cases hs : (atLabel K w v g).land s ∈ s.ray
  · have e : leg K w s v g = first K w s v g := by
      unfold leg N43_3Fin.arm
      simp only [hs, ite_true]
      rfl
    rw [e]; exact stem_self a1 hstart a3 a4
  · have e : ∃ d, leg K w s v g = (first K w s v g).join d := by
      unfold leg N43_3Fin.arm
      simp only [hs, ite_false]
      exact ⟨_, rfl⟩
    obtain ⟨d, e⟩ := e
    rcases join_junk (first K w s v g) d with h | h
    · exact absurd (e.trans h) hnj
    · rw [e]
      refine stem_join h a1 hstart a3 a4 ?_
      rw [← e]
      exact fun h' => absurd (b1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h') zero_ne_one

end IGBlueprint.Lib.N44_1Fin
