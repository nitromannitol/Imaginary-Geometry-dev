import IGBlueprint.Lib.N34_5FinDsk
import IGBlueprint.Lib.N48_3FinDrx
import IGBlueprint.Lib.N48_3FinDry
import IGBlueprint.Lib.N48_3FinChdDefs
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N10_7FinGlu

/-!
# Node 48.3, `DriveStep`: the colors of a boundary interval

`side_dich`: on an interval of the real line on one side of the mark, the boundary values are for a while on the physical ray of this side,
or on one ray of this side. `clash`: so the two readings of a common boundary piece cannot be on different sides of their marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin

local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {s t : ℝ≥0} {K : ℝ} {g : HField} {z : SeedList}

/-- The ray `i` of the side `d` in the field `-g`. -/
abbrev rayTr (K : ℝ) (z : SeedList) (g : HField) (d : Side) (i n : ℕ) : Set Sph :=
  (Ray.geometry hWin (z i) (halfRay (dual K) d.θ ((criticalPair K).unsigned K) (z i) (-g)) n).trace

theorem f_real (ha : a.valid) (t : ℝ≥0) (x : ℝ) : a.f t (realPt x) = pt (Fi a t x) := by
  have hE := (hydro ha t).1
  have hne : (𝓝[QH] (x : ℂ)).NeBot := N29_3R.neBot x
  have h1 : Tendsto (fun v : ℂ => a.f t (pt v)) (𝓝[QH] (x : ℂ)) (𝓝 (a.f t (pt x))) := by
    refine (hE.2 (pt x) (N4_5.pt_mem_closure_half (by simp))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact subset_closure ⟨v, hv, rfl⟩
  refine tendsto_nhds_unique h1 (((OnePoint.continuous_coe.tendsto _).comp (Fi_lim ha t x)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨w, hw, he⟩ := hE.1.2.2.1.mapsTo (show pt v ∈ half from ⟨v, hv, rfl⟩)
  show pt (Fi a t v) = _
  rw [← he, show Fi a t v = w from Hydro.localCoord_pt he.symm]

theorem fi_cont (ha : a.valid) (t : ℝ≥0) : Continuous fun x : ℝ => Fi a t x :=
  (Fi_nearId ha t).cont.comp_continuous Complex.continuous_ofReal fun x => by simp

theorem fi_im (ha : a.valid) (t : ℝ≥0) (x : ℝ) : 0 ≤ (Fi a t x).im := by
  have h1 : closure (QH \ Kf a t) ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun z hz => le_of_lt (show 0 < z.im from hz.1)) (isClosed_le continuous_const Complex.continuous_im)
  exact h1 (Fi_bdry ha x).1

/-- **What a side of the mark sees.** -/
theorem side_dich (ha : a.valid) {W : ℝ} {d : Side} (hC : Colored K a t W g z d) {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (h : ∀ x ∈ Icc x₁ x₂, 0 < d.sign * (x - W)) : ∃ y₁ y₂, y₁ < y₂ ∧ Icc y₁ y₂ ⊆ Icc x₁ x₂ ∧
      ((∀ x ∈ Icc y₁ y₂, (Fi a t x).im = 0 ∧ 0 ≤ d.sign * (Fi a t x).re) ∨
        ∃ i n, ∀ x ∈ Icc y₁ y₂, 0 < (Fi a t x).im ∧ pt (Fi a t x) ∈ rayTr K z g d i n) := by
  classical
  -- a part beyond the edge
  by_cases hout : ∃ y₁ y₂, y₁ < y₂ ∧ Icc y₁ y₂ ⊆ Icc x₁ x₂ ∧ ∀ x ∈ Icc y₁ y₂, d.sign * a.edge d t < d.sign * x
  · obtain ⟨y₁, y₂, h1, h2, h3⟩ := hout
    refine ⟨y₁, y₂, h1, h2, Or.inl fun x hx => ?_⟩
    obtain ⟨x', h4, h5, -⟩ := Fi_out ha (h3 x hx)
    rw [h5]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact (extent_nonneg ha d t).trans h4.le⟩
  -- the interval is between the mark and the edge
  have hin : ∀ x ∈ Icc x₁ x₂, x ∈ uIcc W (a.edge d t) := fun x hx' => by
    have h0 := h x hx'
    have h1 : d.sign * x ≤ d.sign * a.edge d t := by
      by_contra hlt
      push Not at hlt
      refine hout ?_
      cases d
      · simp only [Side.sign] at hlt
        exact ⟨x₁, min x₂ ((x + a.edge .left t) / 2), lt_min hx (by linarith [hx'.1]), Icc_subset_Icc le_rfl (min_le_left _ _), fun y hy => by
          have := hy.2.trans (min_le_right _ _)
          simp only [Side.sign]; linarith⟩
      · simp only [Side.sign] at hlt
        exact ⟨max x₁ ((x + a.edge .right t) / 2), x₂, max_lt hx (by linarith [hx'.2]), Icc_subset_Icc (le_max_left _ _) le_rfl, fun y hy => by
          have := (le_max_right _ _).trans hy.1
          simp only [Side.sign]; linarith⟩
    cases d
    · simp only [Side.sign] at h0 h1
      exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    · simp only [Side.sign] at h0 h1
      exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  have htr : ∀ u v : ℝ, ((linePiece u v).map (a.f t)).trace = (fun x : ℝ => pt (Fi a t x)) '' uIcc u v := fun u v => by
    have h1 : (linePiece u v).trace ⊆ closure half := by
      rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨x, -, rfl⟩; exact N4_5.pt_mem_closure_half (by simp)
    rw [N19_2.trace_map_eq h1 (hydro ha t).1.2, N62_7Fin.Slit.line_trace, image_image]
    exact image_congr fun x _ => f_real ha t x
  have col : ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Icc x₁ x₂ → ∃ u v : ℝ, uIcc u v = Icc y₁ y₂ ∧
      (let c := (linePiece u v).map (a.f t)
       (c.trace ⊆ frontier half → c.trace ⊆ closure d.physicalRay) ∧ (c.trace ⊆ half → ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ∃ i n,
          let Y := halfRay (dual K) d.θ ((criticalPair K).unsigned K) (z i) (-g)
          ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, (Ray.geometry hWin (z i) Y n).part r t = c.part p q)) := fun y₁ y₂ hy hsub => by
    have m1 := hin y₁ (hsub (left_mem_Icc.2 hy.le))
    have m2 := hin y₂ (hsub (right_mem_Icc.2 hy.le))
    cases d
    · exact ⟨y₂, y₁, uIcc_of_ge hy.le, hC y₂ y₁ m2 m1 (by simp only [Side.sign]; linarith)⟩
    · exact ⟨y₁, y₂, uIcc_of_le hy.le, hC y₁ y₂ m1 m2 (by simp only [Side.sign]; linarith)⟩
  have hF := fi_cont ha t
  by_cases hH : ∃ x ∈ Ioo x₁ x₂, 0 < (Fi a t x).im
  · -- a part in the half-plane
    obtain ⟨x, hx1, hx2⟩ := hH
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((isOpen_lt continuous_const (Complex.continuous_im.comp hF)).inter isOpen_Ioo) x ⟨hx2, hx1⟩
    have hb' : ∀ y ∈ Icc (x - ε / 2) (x + ε / 2), 0 < (Fi a t y).im ∧ y ∈ Ioo x₁ x₂ := fun y hy =>
      hb (show y ∈ ball x ε by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hlt : x - ε / 2 < x + ε / 2 := by linarith
    have hs1 : Icc (x - ε / 2) (x + ε / 2) ⊆ Icc x₁ x₂ := fun y hy => Ioo_subset_Icc_self (hb' y hy).2
    obtain ⟨u, v, huv, -, h2⟩ := col _ _ hlt hs1
    set c := (linePiece u v).map (a.f t) with hc
    have hct : c.trace = (fun x : ℝ => pt (Fi a t x)) '' Icc (x - ε / 2) (x + ε / 2) := by rw [hc, htr, huv]
    have h3 := h2 (by rw [hct]; rintro _ ⟨y, hy, rfl⟩; exact ⟨_, (hb' y hy).1, rfl⟩)
    have hcl : ∀ j : Option (Bool ⊕ (ℕ × ℕ)), IsClosed (Option.elim j ∅ (Sum.elim (fun b => {w : ℂ | pt w = c.run (if b then 0 else 1)})
        fun p => pt ⁻¹' rayTr K z g d p.1 p.2) : Set ℂ) := fun j => by
      rcases j with _ | b | p
      · exact isClosed_empty
      · exact isClosed_singleton.preimage OnePoint.continuous_coe
      · exact (N19_2.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
    obtain ⟨j, y₁, y₂, hy, hsub, hj⟩ := stay_one hlt hF.continuousOn hcl fun y hy => by
      have h4 : pt (Fi a t y) ∈ c.trace := by rw [hct]; exact ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hwy⟩ : pt (Fi a t y) ∈ c.run '' Icc 0 1 := h4
      rcases hw.1.eq_or_lt with h0 | h0
      · exact ⟨some (.inl true), by show pt _ = c.run _; rw [← hwy, ← h0]; rfl⟩
      rcases hw.2.eq_or_lt with h1 | h1
      · exact ⟨some (.inl false), by show pt _ = c.run _; rw [← hwy, h1]; rfl⟩
      obtain ⟨i, n, r, hr, r', hr', he⟩ := h3 (w / 2) ⟨by linarith, by linarith⟩ ((w + 1) / 2) ⟨by linarith, by linarith⟩
      refine ⟨some (.inr (i, n)), ?_⟩
      show pt (Fi a t y) ∈ rayTr K z g d i n
      have h5 : pt (Fi a t y) ∈ (c.part (w / 2) ((w + 1) / 2)).trace := by
        rw [N15_1.trace_part c (by linarith) (by linarith) (by linarith), ← hwy]
        exact ⟨w, ⟨by linarith, by linarith⟩, rfl⟩
      rw [← he] at h5
      exact N30_1Subparts.trace_part_subset hr.1 hr'.1.le hr'.2 h5
    rcases j with _ | b | ⟨i, n⟩
    · exact absurd (hj y₁ (left_mem_Icc.2 hy.le)) (notMem_empty _)
    · refine absurd (fun x hx => ?_) (fi_ncst ha (t := t) hy (Fi a t y₁))
      have h6 : pt (Fi a t x) = c.run (if b then 0 else 1) := hj x hx
      have h7 : pt (Fi a t y₁) = c.run (if b then 0 else 1) := hj y₁ (left_mem_Icc.2 hy.le)
      exact OnePoint.coe_injective (h6.trans h7.symm)
    · exact ⟨y₁, y₂, hy, hsub.trans hs1, Or.inr ⟨i, n, fun x hx => ⟨(hb' x (hsub hx)).1, hj x hx⟩⟩⟩
  · -- a part on the real line
    push Not at hH
    have h0 : ∀ x ∈ Ioo x₁ x₂, (Fi a t x).im = 0 := fun x hx => le_antisymm (hH x hx) (fi_im ha t x)
    have hs1 : Icc ((2 * x₁ + x₂) / 3) ((x₁ + 2 * x₂) / 3) ⊆ Ioo x₁ x₂ := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlt : (2 * x₁ + x₂) / 3 < (x₁ + 2 * x₂) / 3 := by linarith
    obtain ⟨u, v, huv, h1, -⟩ := col _ _ hlt (hs1.trans Ioo_subset_Icc_self)
    simp only [htr, huv] at h1
    have h2 := h1 (by
      rintro _ ⟨y, hy, rfl⟩
      rw [N17_2Far.isOpen_half.frontier_eq]
      refine ⟨N4_5.pt_mem_closure_half (fi_im ha t y), ?_⟩
      rintro ⟨w, hw, he⟩
      have h3 : w = Fi a t y := OnePoint.coe_injective he
      have h4 : 0 < w.im := hw
      rw [h3, h0 y (hs1 hy)] at h4
      exact lt_irrefl _ h4)
    refine ⟨_, _, hlt, hs1.trans Ioo_subset_Icc_self, Or.inl fun x hx => ⟨h0 x (hs1 hx), ?_⟩⟩
    have h3 : pt (Fi a t x) ∈ closure d.physicalRay := h2 ⟨x, hx, rfl⟩
    rcases N14_1.closure_physicalRay d h3 with h4 | ⟨y, hy, h4⟩
    · exact absurd h4 (OnePoint.coe_ne_infty _)
    · have h5 : (y : ℂ) = Fi a t x := OnePoint.coe_injective h4
      rw [← h5, Complex.ofReal_re]; exact hy

/-- No ray of the one side has a common continuum with a ray of the other side. -/
def Apart (K : ℝ) (z : SeedList) (g : HField) : Prop := ∀ (d : Side) (i j n m : ℕ) (F : ℝ → ℂ) (x₁ x₂ : ℝ), x₁ < x₂ → ContinuousOn F (Icc x₁ x₂) →
  (∀ y₁ y₂, y₁ < y₂ → Icc y₁ y₂ ⊆ Icc x₁ x₂ → ∀ c, ¬ ∀ x ∈ Icc y₁ y₂, F x = c) →
    ¬ ∀ x ∈ Icc x₁ x₂, pt (F x) ∈ rayTr K z g d i n ∧ pt (F x) ∈ rayTr K z g d.opp j m

/-- **A common boundary piece is not on different sides of the two marks.** -/
theorem clash (ha : a.valid) (hA : Apart K z g) {d : Side} {V W : ℝ} (cV : Colored K a s V g z d) (cW : Colored K a t W g z d.opp) {q : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (hq : StrictMonoOn q (Icc x₁ x₂)) (hqc : ContinuousOn q (Icc x₁ x₂)) (he : ∀ x ∈ Icc x₁ x₂, Fi a s (q x) = Fi a t x)
    (h1 : ∀ x ∈ Icc x₁ x₂, 0 < d.opp.sign * (x - W)) (h2 : ∀ x ∈ Icc x₁ x₂, 0 < d.sign * (q x - V)) : False := by
  obtain ⟨y₁, y₂, hy, hsub, D1⟩ := side_dich ha cW hx h1
  have ly := left_mem_Icc.2 hy.le
  have ry := right_mem_Icc.2 hy.le
  have hiv := intermediate_value_Icc hy.le (hqc.mono hsub)
  obtain ⟨w₁, w₂, hw, hsub', D2⟩ := side_dich ha cV (hq (hsub ly) (hsub ry) hy) fun x hx => by
    obtain ⟨x', hx', rfl⟩ := hiv hx; exact h2 x' (hsub hx')
  obtain ⟨c₁, hc₁, rfl⟩ := hiv (hsub' (left_mem_Icc.2 hw.le))
  obtain ⟨c₂, hc₂, rfl⟩ := hiv (hsub' (right_mem_Icc.2 hw.le))
  have hc : c₁ < c₂ := (hq.lt_iff_lt (hsub hc₁) (hsub hc₂)).1 hw
  have hs1 : Icc c₁ c₂ ⊆ Icc y₁ y₂ := Icc_subset_Icc hc₁.1 hc₂.2
  have hs2 : ∀ x ∈ Icc c₁ c₂, q x ∈ Icc (q c₁) (q c₂) := fun x hx =>
    ⟨hq.monotoneOn (hsub hc₁) (hsub (hs1 hx)) hx.1, hq.monotoneOn (hsub (hs1 hx)) (hsub hc₂) hx.2⟩
  have lc := left_mem_Icc.2 hc.le
  have he' : ∀ x ∈ Icc c₁ c₂, Fi a s (q x) = Fi a t x := fun x hx => he x (hsub (hs1 hx))
  rcases D1 with D1 | ⟨i, n, D1⟩ <;> rcases D2 with D2 | ⟨j, m, D2⟩
  · refine fi_ncst ha (t := t) hc 0 fun x hx => ?_
    obtain ⟨a1, a2⟩ := D1 x (hs1 hx)
    have b2 := (D2 (q x) (hs2 x hx)).2
    rw [he' x hx] at b2
    refine Complex.ext ?_ a1
    cases d <;> simp only [Side.sign, Side.opp] at a2 b2 <;> simp only [Complex.zero_re] <;> linarith
  · have a1 := (D1 c₁ (hs1 lc)).1
    have b1 := (D2 (q c₁) (hs2 c₁ lc)).1
    rw [he' c₁ lc, a1] at b1; exact lt_irrefl _ b1
  · have a1 := (D1 c₁ (hs1 lc)).1
    have b1 := (D2 (q c₁) (hs2 c₁ lc)).1
    rw [he' c₁ lc] at b1; rw [b1] at a1; exact lt_irrefl _ a1
  · refine hA d j i m n (fun x => Fi a t x) c₁ c₂ hc (fi_cont ha t).continuousOn (fun _ _ h _ c => fi_ncst ha h c) fun x hx => ⟨?_, (D1 x (hs1 hx)).2⟩
    have := (D2 (q x) (hs2 x hx)).2
    rwa [he' x hx] at this

/-- **31.5 for the rays of the reversed field.** -/
theorem ae_apart (hK : narrow K) (hz : inHalf z) : ∀ᵐ g ∂JJ K, Apart K z g := by
  have hk := (⟨N15_1.dual_pos hK.1, N15_1.dual_lt_four hK.1⟩ : flowing (dual K))
  have hzi : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have key : ∀ (d : Side) (i j : ℕ), ∀ᵐ h ∂((criticalPair K).unsigned K).law, ∀ (n m : ℕ) (F : ℝ → ℂ) (x₁ x₂ : ℝ), x₁ < x₂ → ContinuousOn F (Icc x₁ x₂) →
      (∀ y₁ y₂, y₁ < y₂ → Icc y₁ y₂ ⊆ Icc x₁ x₂ → ∀ c, ¬ ∀ x ∈ Icc y₁ y₂, F x = c) →
      ¬ ∀ x ∈ Icc x₁ x₂, pt (F x) ∈ (Ray.geometry hWin (z i) (halfRay (dual K) d.θ ((criticalPair K).unsigned K) (z i) h) n).trace ∧
        pt (F x) ∈ (Ray.geometry hWin (z j) (halfRay (dual K) d.opp.θ ((criticalPair K).unsigned K) (z j) h) m).trace := fun d i j =>
    opp_rays hk (N43_3Fin.steps_valid K _) (hzi i) (hzi j) (by
      rintro ⟨n, hn⟩
      have h1 : (n : ℝ) * fullTurn = Real.pi ∨ (n : ℝ) * fullTurn = -Real.pi := by
        rw [← hn]; cases d
        · right; simp only [Side.θ, Side.sign, Side.opp]; ring
        · left; simp only [Side.θ, Side.sign, Side.opp]; ring
      have h2 : (2 * n : ℝ) = 1 ∨ (2 * n : ℝ) = -1 := by
        have hp := Real.pi_pos.ne'
        rcases h1 with h1 | h1
        · left; refine mul_right_cancel₀ hp ?_; unfold fullTurn at h1; linarith
        · right; refine mul_right_cancel₀ hp ?_; unfold fullTurn at h1; linarith
      have h3 : 2 * n = 1 ∨ 2 * n = -1 := by exact_mod_cast h2
      omega)
  have h1 : ∀ᵐ h ∂((criticalPair K).unsigned K).law, ∀ d i j, _ := ae_all_iff.2 fun d => ae_all_iff.2 fun i => ae_all_iff.2 fun j => key d i j
  have h2 : JJ K = (criticalPair K).field K := rfl
  rw [← N43_3Fin.field_unsigned K (criticalPair K)] at h1
  have h3 := ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h1
  rw [h2]
  filter_upwards [h3] with g hg d i j n m
  exact hg d i j n m

end IGBlueprint.Lib.N48_3Fin
