import IGBlueprint.Lib.N65_4FinT3
import IGBlueprint.Lib.N65_4FinT4
import IGBlueprint.Lib.N65_4FinT5
import IGBlueprint.Lib.N59_1FinTss
import IGBlueprint.Lib.N59_1FinAsm
import IGBlueprint.Lib.N67_1FinGlu

/-!
# Node 65.4: two banks at a common real point

`RealAt'`: the description `RealAt` of a bank at a real point, with the heights on both banks and with the same number of turns at the real points just before.
`turn_walk`: two walks which land together, in fields which agree near the point, are on the same side of their roots and have the same number of turns.
`real_go`: two curves with `RealAt'` in two such fields, which arrive together at a real point, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N67_1Fin (RealTurn LandBoth)

/-- `RealAt` with the heights on both banks, and with the same number `m` of turns and the same side `σ` at the real points just before. -/
def RealAt' (C : Set Sample) (K : ℝ) (b : Steps) (s : Side) (g : HField) (X : Curve) (t y : ℝ) : Prop :=
  ∃ (m : ℕ) (σ : Side), RealTurn C K b s g X t y m σ ∧ ∃ a < t, ∀ u ∈ Ioo a t, 0 < u → ∀ x : ℝ, X.run u = realPt x → RealTurn C K b s g X u x m σ

variable {C : Set Sample} {K : ℝ} {b : Steps} {s σ σ' : Side} {g h : HField} {A B S S' X Y : Curve} {t v y r r' : ℝ} {m m' : ℕ} {O : Set ℂ}

/-- The field with the angle of a walk with `m` turns to the side `σ`. -/
abbrev turned (K : ℝ) (s σ : Side) (m : ℕ) (g : HField) : HField := shift (centeredOut (dual K) g) (turnAngle s σ m * chi (dual K))

/-- The points and the pieces close to a common landing. -/
theorem near_land (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet A B t v) (hl : LandsAt A t) (hy : A.run t = realPt y)
    (hS : realPt y ∉ S.trace) (hS' : realPt y ∉ S'.trace) (hr : 0 < σ.sign * (y - r)) (hr' : 0 < σ'.sign * (y - r')) (hO : IsOpen O) (hyO : (y : ℂ) ∈ O) :
    ∃ a ∈ Ico (0 : ℝ) t, ∃ c ∈ Ico (0 : ℝ) v, A.part a t = B.part c v ∧ (A.part a t).openTrace ⊆ half ∧ (∀ u ∈ Ioo a t, A.run u ∈ half) ∧
      ∃ ρ > 0, ball (y : ℂ) ρ ⊆ O ∧
        (∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ pt z ∉ S'.trace ∧ pt z ∉ B.run '' Icc 0 c) ∧
        ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r) ∧ 0 < σ'.sign * (w - r') := by
  obtain ⟨a, ha, b₀, hb, h1⟩ := hm
  obtain ⟨a₁, ha₁, h₁⟩ := (landsAt_iff hA ht.2.le).1 hl
  obtain ⟨c, hc, -, h3, -⟩ := arc_cut hB hA hb.1 hb.2 hv.2.le ha.1 ha.2 ht.2.le h1.symm (c := max a a₁) ⟨le_max_left _ _, max_lt ha.2 ha₁.2⟩
  have hmA : max a a₁ ∈ Ico 0 t := ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 ha₁.2⟩
  have hc' : c ∈ Ico 0 v := ⟨hb.1.trans hc.1, hc.2⟩
  have hopA : ∀ u ∈ Ioo (max a a₁) t, A.run u ∈ half := fun u hu => h₁ u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩
  have hy' : B.run v = realPt y := (arc_run h1).2 ▸ hy
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w => (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 (max a a₁) := by
    rintro ⟨s, hs, h1⟩
    have := hA ⟨hs.1, hs.2.trans (hmA.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, hmA.2]
  have n2 : realPt y ∉ B.run '' Icc 0 c := by
    rintro ⟨s, hs, h1⟩
    have := hB ⟨hs.1, hs.2.trans (hc'.2.le.trans hv.2.le)⟩ ⟨hv.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hc'.2]
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) ∧ 0 < σ'.sign * (z.re - r') := by
    have c1 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => σ'.sign * (z.re - r')) (y : ℂ) := by fun_prop
    exact (c1.eventually (lt_mem_nhds hr)).and (c2.eventually (lt_mem_nhds hr'))
  obtain ⟨ρ, hρ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 ((far_of (N4_1.isCompact_trace S).isClosed hS).and
    ((far_of (N4_1.isCompact_trace S').isClosed hS').and ((far_of (hcl A _) n1).and ((far_of (hcl B c) n2).and (e5.and (hO.mem_nhds hyO))))))
  refine ⟨_, hmA, c, hc', h3.symm, ?_, hopA, ρ, hρ, fun z hz => (hb' z hz).2.2.2.2.2, fun z hz => ?_, fun w hw => (hb' w hw).2.2.2.2.1⟩
  · rw [arc_open hA hmA.1 hmA.2 ht.2.le]
    rintro _ ⟨u, hu, rfl⟩; exact hopA u hu
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb' z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩

/-- **The turns of two walks which land together.** -/
theorem turn_walk (hK : flowing (dual K)) (hO : IsOpen O) (hs : Same O (centeredOut (dual K) g) (centeredOut (dual K) h)) (hyO : (y : ℂ) ∈ O)
    (SA : Spot C (dual K) (turnAngle s σ m) b (turned K s σ m g) r S A σ t y) (LA : LandBoth (dual K) (turned K s σ m g) r σ S A t y)
    (SB : Spot C (dual K) (turnAngle s σ' m') b (turned K s σ' m' h) r' S' B σ' v y) (LB : LandBoth (dual K) (turned K s σ' m' h) r' σ' S' B v y)
    (hm : Meet A B t v) (hl : LandsAt A t) : σ = σ' ∧ m = m' := by
  have ht := SA.time
  have hv := SB.time
  have hχ := N27_3K7.chi_pos hK
  obtain ⟨a, ha, c, hc, e, hopA, hop, ρ, hρ, hρO, hfar, hside⟩ := near_land (σ := σ) (σ' := σ') (r := r) (r' := r') SA.simple SB.simple ht hv hm hl SA.real SA.off SB.off
    SA.side SB.side hO hyO
  obtain ⟨fA, θA, tA, cA⟩ := LA a ha hopA
  obtain ⟨fB, θB, tB, cB⟩ := LB c hc (e ▸ hopA)
  have himg : A.run '' Icc a t = B.run '' Icc c v := arc_image ha.1 ha.2.le ht.2.le hc.1 hc.2.le hv.2.le e
  have hopB : ∀ u ∈ Ioo c v, B.run u ∈ half := fun u hu => (e ▸ hopA : (B.part c v).openTrace ⊆ half) (by
    rw [arc_open SB.simple hc.1 hc.2 hv.2.le]; exact mem_image_of_mem _ hu)
  have hle : ∀ m m' : ℕ, turnAngle s .left m' * chi (dual K) ≤ turnAngle s .right m * chi (dual K) := fun m m' => by
    refine mul_le_mul_of_nonneg_right ?_ hχ.le
    unfold turnAngle
    simp only [Side.sign]
    have h1 : (0 : ℝ) ≤ 2 * π * m := by positivity
    have h2 : (0 : ℝ) ≤ 2 * π * m' := by positivity
    linarith
  by_cases hσ : σ = σ'
  · subst hσ
    refine ⟨rfl, ?_⟩
    have h1 := same_side hO hs SA.simple SB.simple ht.2.le hv.2.le ha hc e hop SA.real hρ hρO hfar hside tA cA tB cB
    have h2 := mul_right_cancel₀ hχ.ne' h1
    unfold turnAngle at h2
    have h3 : (σ.sign * (2 * π)) * m = (σ.sign * (2 * π)) * m' := by linarith
    have h4 : σ.sign * (2 * π) ≠ 0 := mul_ne_zero (by cases σ <;> simp [Side.sign]) (by positivity)
    exact_mod_cast mul_left_cancel₀ h4 h3
  · exfalso
    cases σ <;> cases σ' <;> first | exact hσ rfl | skip
    · refine two_sides hK (hle m' m) hO hs.symm SB.simple SA.simple hv ht hc ha e.symm hopB SB.real hρ hρO (fun z hz => ?_) (fun w hw => ?_) tB
        (fun t₀ h0 => ?_) tA (fun t₀ h0 => ?_)
      · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hfar z hz; exact ⟨⟨h3, h4⟩, h1, h2⟩
      · obtain ⟨h1, h2⟩ := hside w hw; simp only [Side.sign] at h1 h2; constructor <;> linarith
      · obtain ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2⟩ := cB t₀ h0; exact ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2.toCut⟩
      · obtain ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2⟩ := cA t₀ h0; exact ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2.toCut⟩
    · refine two_sides hK (hle m m') hO hs SA.simple SB.simple ht hv ha hc e hop SA.real hρ hρO hfar (fun w hw => ?_) tA
        (fun t₀ h0 => ?_) tB (fun t₀ h0 => ?_)
      · obtain ⟨h1, h2⟩ := hside w hw; simp only [Side.sign] at h1 h2; constructor <;> linarith
      · obtain ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2⟩ := cA t₀ h0; exact ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2.toCut⟩
      · obtain ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2⟩ := cB t₀ h0; exact ⟨u, hu, h1, x1, x2, x3, x4, x5, x6, h2.toCut⟩

/-- A time of a walk just before a common arrival is a time of the other curve. -/
theorem time_before (hX : 0 < N1_1.Lc X) (hA : A.Simple) (ht1 : t ≤ 1) (hv : v ≤ 1) (hm : Meet X A t v) {a₀ : ℝ} (ha₀ : a₀ < t) :
    ∃ b₀ < v, ∀ u ∈ Ioo b₀ v, 0 < u ∧ ∃ u' ∈ Ioo a₀ t, 0 < u' ∧ Meet X A u' u := by
  obtain ⟨a, ha, b, hb, e⟩ := hm
  obtain ⟨c, hc, -, h1, -⟩ := N67_1Fin.arc_cut' hX hb.2 ha.1 ha.2 ht1 e.symm (c := max a a₀) ⟨le_max_left _ _, max_lt ha.2 ha₀⟩
  have hm0 : 0 ≤ max a a₀ := ha.1.trans (le_max_left _ _)
  refine ⟨c, hc.2, fun u hu => ⟨(hb.1.trans hc.1).trans_lt hu.1, ?_⟩⟩
  obtain ⟨u', hu', -, -, h3⟩ := N67_1Fin.arc_cut' (N67_1Fin.len_simple hA) (max_lt ha.2 ha₀) (hb.1.trans hc.1) hc.2 hv h1.symm (c := u) ⟨hu.1.le, hu.2⟩
  obtain ⟨h4, h5⟩ := h3 hu.1
  exact ⟨u', ⟨(le_max_right _ _).trans_lt h4, hu'.2⟩, hm0.trans_lt h4, _, ⟨hm0, h4⟩, c, ⟨hb.1.trans hc.1, hu.1⟩, h5⟩

end IGBlueprint.Lib.N65_4Fin
