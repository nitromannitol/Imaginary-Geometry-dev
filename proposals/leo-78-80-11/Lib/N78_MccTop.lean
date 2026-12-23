import IGBlueprint.Lib.N78_MccTie
import IGBlueprint.Lib.N72_4FinPrbTop

/-!
# Node 78.1, `CatchContStep`: the plane argument

`trap`: the path `c` from the origin visits the point `y₁` of the free ray at the time `T`, and `J`, its piece until `T`, is small and off the other ray. The line `D` from a point
`x` between the origin and `y₁` has to meet `J`; until then it is in a small disc and off the other ray, and from there it runs along `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (Lk run_c)

variable {c D : Curve} {x y₁ T ρ : ℝ} {σ : Side}

/-- The points of the closed half-plane near the origin which are not on the closed ray of the other side. -/
def Clear (σ : Side) (R : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ < R ∧ (w.im = 0 → 0 < σ.sign * w.re)}

theorem sgn_sq (σ : Side) : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]

/-- The small piece of the path. -/
structure Arc (σ : Side) (c : Curve) (y₁ T ρ : ℝ) : Prop where
  time : T ∈ Ioo (0:ℝ) 1
  hit : c.run T = realPt y₁
  side : 0 < σ.sign * y₁
  small : c.run '' Icc 0 T ⊆ pt '' ball (0:ℂ) ρ
  off : ∀ y : ℝ, σ.sign * y < 0 → realPt y ∉ c.run '' Icc 0 T

/-- **A connected set from `x` to a far point meets the piece.** -/
theorem meet (hA : Arc σ c y₁ T ρ) (h0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) (hx : 0 < σ.sign * x) (hxy : |x| < |y₁|) {K : Set Sph}
    (hK : IsPreconnected K) (hKh : K ⊆ closure half) (hKp : pole ∉ K) (mx : realPt x ∈ K) {β : ℂ} (mβ : pt β ∈ K) (hβ : 3 * ρ ≤ ‖β‖) :
    (K ∩ c.run '' Icc 0 T).Nonempty := by
  have hT := hA.time
  have hI : Icc 0 T ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hT.2.le
  have hnorm : ∀ z, pt z ∈ c.run '' Icc 0 T → ‖z‖ < ρ := fun z hz => by
    obtain ⟨w, hw, e⟩ := hA.small hz
    rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hw
  have m0 : realPt 0 ∈ c.run '' Icc 0 T := ⟨0, ⟨le_rfl, hT.1.le⟩, by rw [h0]; simp [realPt]⟩
  have m1 : realPt y₁ ∈ c.run '' Icc 0 T := ⟨T, ⟨hT.1.le, le_rfl⟩, hA.hit⟩
  have hy1 : |y₁| < ρ := by
    have := hnorm (y₁ : ℂ) m1
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have a1 := sgn_abs σ hx
  have a2 := sgn_abs σ hA.side
  have hfar : ∀ z, pt z ∈ c.run '' Icc 0 T → ‖z - x‖ < ‖β - x‖ := fun z hz => by
    have b1 := norm_sub_le z (x : ℂ)
    have b2 := norm_sub_norm_le β (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at b1 b2
    have := hnorm z hz
    linarith
  have hJc : IsCompact (c.run '' Icc 0 T) := isCompact_Icc.image (run_c c)
  have hJp : IsPreconnected (c.run '' Icc 0 T) := isPreconnected_Icc.image _ (run_c c).continuousOn
  have hJh : c.run '' Icc 0 T ⊆ closure half := (image_mono hI).trans hc
  have hJq : pole ∉ c.run '' Icc 0 T := fun h => by obtain ⟨w, -, e⟩ := hA.small h; exact OnePoint.coe_ne_infty w e
  cases σ
  · have a1 : (-1:ℝ) * x = |x| := a1
    have a2 : (-1:ℝ) * y₁ = |y₁| := a2
    have hx : 0 < (-1:ℝ) * x := hx
    exact N72_4Fin.Prb.cross_sph hJc hJp hJh hJq (xb := y₁) (xa := 0) (by linarith) (by linarith) m1 m0 hK hKh hKp mx mβ hfar
  · have a1 : (1:ℝ) * x = |x| := a1
    have a2 : (1:ℝ) * y₁ = |y₁| := a2
    have hx : 0 < (1:ℝ) * x := hx
    exact N72_4Fin.Prb.cross_sph hJc hJp hJh hJq (xb := 0) (xa := y₁) (by linarith) (by linarith) m0 m1 hK hKh hKp mx mβ hfar

/-- Before the line meets the piece it is in the small clear set. -/
theorem before (hN : Near c x D) (hA : Arc σ c y₁ T ρ) (hx : 0 < σ.sign * x) (hxy : |x| < |y₁|) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (hd : ∀ s ∈ Icc 0 t, D.run s ∉ c.run '' Icc 0 T) : D.run t ∈ pt '' Clear σ (3 * ρ) := by
  have hI : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2.le
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hKp : pole ∉ D.run '' Icc 0 t := by
    rintro ⟨s, hs, e⟩
    exact (hs.2.trans_lt ht.2).ne (hN.simple (hI hs) i1 (e.trans hN.fin.symm))
  have hKh : D.run '' Icc 0 t ⊆ closure half := (image_mono hI).trans hN.upper
  have hKc : IsPreconnected (D.run '' Icc 0 t) := isPreconnected_Icc.image _ (run_c D).continuousOn
  have mx : realPt x ∈ D.run '' Icc 0 t := ⟨0, ⟨le_rfl, ht.1⟩, hN.start⟩
  have mt : D.run t ∈ D.run '' Icc 0 t := ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
  have hdis : ¬ (D.run '' Icc 0 t ∩ c.run '' Icc 0 T).Nonempty := by rintro ⟨_, ⟨s, hs, rfl⟩, h⟩; exact hd s hs h
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (fun e : D.run t = pole => hKp (e ▸ mt))
  have him : 0 ≤ w.im := N10_8Fin.mem_closed.1 (hKh (by rw [show pt w = D.run t from hw]; exact mt))
  refine ⟨w, ⟨him, ?_, fun h0 => ?_⟩, hw⟩
  · by_contra hn
    exact hdis (meet hA hN.good.2.1 hN.good.2.2.2 hx hxy hKc hKh hKp mx (β := w) (by rw [show pt w = D.run t from hw]; exact mt) (not_lt.1 hn))
  · -- a point of the other ray
    by_contra hn
    have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
    have hwt : D.run t = realPt w.re := by rw [← hw]; exact congrArg pt hwr
    have hne : w.re ≠ 0 := fun h => hN.root (by
      have : pt 0 = D.run t := by rw [hwt, h]; simp [realPt]
      rw [this]; exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    have hs : σ.sign ≠ 0 := fun h => by have := sgn_sq σ; rw [h] at this; norm_num at this
    have hneg : σ.sign * w.re < 0 := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero hs hne)
    set Q : Set Sph := realPt '' {y : ℝ | σ.sign * y ≤ σ.sign * w.re} with hQ
    have hQc : IsPreconnected Q := by
      refine IsPreconnected.image ?_ _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
      exact (convex_halfSpace_le (IsLinearMap.mk (fun a b => mul_add _ a b) fun a b => by simp only [smul_eq_mul]; ring) _).isPreconnected
    have mQ : D.run t ∈ Q := ⟨w.re, show σ.sign * w.re ≤ σ.sign * w.re from le_rfl, hwt.symm⟩
    set M : ℝ := |w.re| + |3 * ρ| with hM
    have hbeta : pt (((-σ.sign * M : ℝ)) : ℂ) ∈ Q := by
      refine ⟨-σ.sign * M, ?_, rfl⟩
      show σ.sign * (-σ.sign * M) ≤ _
      have e : σ.sign * (-σ.sign * M) = -M := by linear_combination (-M) * sgn_sq σ
      have h3 := neg_abs_le (σ.sign * w.re)
      rw [abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul] at h3
      rw [e, hM]; linarith [abs_nonneg (3 * ρ)]
    have hU := hKc.union (D.run t) mt mQ hQc
    obtain ⟨p, hp, hp'⟩ := meet hA hN.good.2.1 hN.good.2.2.2 hx hxy hU (union_subset hKh (by
        rintro _ ⟨y, -, rfl⟩; exact N10_8Fin.mem_closed.2 (by simp)))
      (by rintro (h | ⟨y, -, h⟩); exacts [hKp h, OnePoint.coe_ne_infty _ h]) (.inl mx) (β := ((-σ.sign * M : ℝ) : ℂ)) (.inr hbeta) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul, abs_of_nonneg (by positivity)]
        linarith [le_abs_self (3 * ρ), abs_nonneg w.re])
    rcases hp with hp | ⟨y, hy, rfl⟩
    · exact hdis ⟨p, hp, hp'⟩
    · exact hA.off y (lt_of_le_of_lt hy hneg) hp'

/-- **The line from `x` runs into the path in a small clear set.** -/
theorem trap (hN : Near c x D) (hA : Arc σ c y₁ T ρ) (hx : 0 < σ.sign * x) (hxy : |x| < |y₁|) :
    ∃ r s₁ u u₁ : ℝ, 0 ≤ r ∧ r < s₁ ∧ s₁ < 1 ∧ 0 ≤ u ∧ u < u₁ ∧ u₁ ≤ 1 ∧ Lk D.run c.run r u s₁ u₁ ∧ ∀ t ∈ Icc 0 s₁, D.run t ∈ pt '' Clear σ (3 * ρ) := by
  have hT := hA.time
  have hI : Icc 0 T ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hT.2.le
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hJ : IsClosed (c.run '' Icc 0 T) := (isCompact_Icc.image (run_c c)).isClosed
  have hρ : 0 < ρ := by
    obtain ⟨w, hw, -⟩ := hA.small ⟨T, ⟨hT.1.le, le_rfl⟩, rfl⟩
    exact (norm_nonneg w).trans_lt (mem_ball_zero_iff.1 hw)
  -- the first meeting
  have hne : ∃ t ∈ Ico (0:ℝ) 1, D.run t ∈ c.run '' Icc 0 T := by
    by_contra! hn
    have h1 : Tendsto D.run (𝓝[<] 1) (𝓝 pole) := by
      have := (run_c D).tendsto 1
      rw [hN.fin] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : (pt '' closedBall (0:ℂ) (3 * ρ))ᶜ ∈ 𝓝 pole := by
      refine ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
    obtain ⟨t, ht, ht2⟩ := ((h1.eventually h2).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    obtain ⟨w, hw, e⟩ := before hN hA hx hxy ⟨ht2.1.le, ht2.2⟩ fun s hs => hn s ⟨hs.1, hs.2.trans_lt ht2.2⟩
    exact ht ⟨w, mem_closedBall_zero_iff.2 hw.2.1.le, e⟩
  obtain ⟨t', ht', hm⟩ := hne
  have hS : IsCompact (Icc 0 t' ∩ D.run ⁻¹' (c.run '' Icc 0 T)) := isCompact_Icc.inter_right (hJ.preimage (run_c D))
  obtain ⟨r, ⟨hr, u, hu, hur⟩, hmin⟩ := hS.exists_isLeast ⟨t', ⟨ht'.1, le_rfl⟩, hm⟩
  have hr1 : r < 1 := hr.2.trans_lt ht'.2
  have hu1 : u < 1 := hu.2.trans_lt hT.2
  have hbef : ∀ t ∈ Icc 0 r, D.run t ∈ pt '' Clear σ (3 * ρ) := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · refine before hN hA hx hxy ⟨ht.1, h.trans hr1⟩ fun s hs hs' => ?_
      exact absurd (hmin ⟨⟨hs.1, (hs.2.trans ht.2).trans hr.2⟩, hs'⟩) (not_le.2 (hs.2.trans_lt h))
    · subst h
      obtain ⟨w, hw, e⟩ := hA.small ⟨u, hu, rfl⟩
      rw [hur] at e
      have hmem : D.run t ∈ D.trace := ⟨t, ⟨hr.1, hr1.le⟩, rfl⟩
      refine ⟨w, ⟨N10_8Fin.mem_closed.1 (e ▸ hN.upper hmem), by linarith [mem_ball_zero_iff.1 hw], fun h0 => ?_⟩, e⟩
      have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
      have hwt : D.run t = realPt w.re := by rw [← e]; exact congrArg pt hwr
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h | h
      · exact hA.off _ h ⟨u, hu, hur.trans hwt⟩
      · have hs : σ.sign ≠ 0 := fun h => by have := sgn_sq σ; rw [h] at this; norm_num at this
        have h3 : w.re = 0 := (mul_eq_zero.1 h).resolve_left hs
        refine hN.root ?_
        have : pt 0 = D.run t := by rw [hwt, h3]; simp [realPt]
        rw [this]; exact hmem
  -- a little further
  set G : Set ℂ := {w | ‖w‖ < 3 * ρ} ∩ {w | w.im = 0 ∧ σ.sign * w.re ≤ 0}ᶜ with hG
  have hGo : IsOpen (pt '' G) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    ((isOpen_lt continuous_norm continuous_const).inter ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le (continuous_const.mul Complex.continuous_re) continuous_const)).isOpen_compl)
  have hrG : D.run r ∈ pt '' G := by
    obtain ⟨w, hw, e⟩ := hbef r ⟨hr.1, le_rfl⟩
    exact ⟨w, ⟨hw.2.1, fun h => absurd (hw.2.2 h.1) (not_lt.2 h.2)⟩, e⟩
  obtain ⟨η, hη, hη2⟩ := Metric.mem_nhds_iff.1 ((run_c D).continuousAt.preimage_mem_nhds (hGo.mem_nhds hrG))
  set s₁ : ℝ := min (r + η / 2) ((r + 1) / 2) with hs₁
  have k1 : r < s₁ := lt_min (by linarith) (by linarith)
  have k2 : s₁ < 1 := (min_le_right _ _).trans_lt (by linarith)
  have k3 : s₁ ≤ r + η / 2 := min_le_left _ _
  have L := (hN.rest.lk ⟨hu.1, hu1⟩ ⟨hr.1, hr1⟩ hur).symm
  obtain ⟨u₁, hu₁, L1, -⟩ := L.cut (run_c D).continuousOn (InjOn.mono (Icc_subset_Icc hr.1 le_rfl) hN.simple) (run_c c).continuousOn
    (InjOn.mono (Icc_subset_Icc hu.1 le_rfl) hN.good.1) (s := s₁) ⟨k1.le, k2.le⟩
  refine ⟨r, s₁, u, u₁, hr.1, k1, k2, hu.1, lt_of_le_of_ne hu₁.1 fun h => ?_, hu₁.2, L1, fun t ht => ?_⟩
  · have h1 : D.run s₁ = D.run r := by rw [L1.top, L1.bot, h]
    exact k1.ne' (hN.simple ⟨hr.1.trans k1.le, k2.le⟩ ⟨hr.1, hr1.le⟩ h1)
  · rcases le_total t r with h | h
    · exact hbef t ⟨ht.1, h⟩
    · have h1 : t ∈ ball r η := by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2]
      obtain ⟨w, hw, e⟩ := hη2 h1
      refine ⟨w, ⟨N10_8Fin.mem_closed.1 (e ▸ hN.upper ⟨t, ⟨ht.1, ht.2.trans k2.le⟩, rfl⟩), hw.1, fun h0 => ?_⟩, e⟩
      by_contra hn
      exact hw.2 ⟨h0, not_lt.1 hn⟩

end IGBlueprint.Lib.N78_Mcc
