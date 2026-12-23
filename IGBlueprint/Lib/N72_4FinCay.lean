import IGBlueprint.Lib.N72_4FinCayCrv
import IGBlueprint.Lib.N72_4FinHrdAsm

/-!
# Node 72.4, part 7: `CarryStep`

At a contact `A.run t = realPt x` of the wall in a view: the neighbourhood `O` of the image of `x` misses the chord until a time `τ t'` shortly before `τ t`, and its
points in the closed half plane are images of points of the window in a disc at `x` which misses the wall until `ta`. Then `ChdOk.near` and `ChdOk.one`, for the image
of the null set, give the lines, and `jl_of_cl` carries them to the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (run_c)

variable {k h m : ℝ} {U U' : TestFamily} {V : Window} {J : Set ℝ} {f : Fld V} {A : Curve} {ta tb : ℝ} {c : Curve} {F : HField} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {τ : ℝ → ℝ}

/-- The arc of the chord in the clock of the wall. -/
theorem arc_of (hv : View k h m U' J f A ta tb c F Θ θ τ) {t t' : ℝ} (ht : t ∈ Ioc ta tb) (ht' : t' ∈ Ioo ta t) {a b v : ℝ} (hbt : b ≤ τ t)
    (hv1 : v ∈ Ioo t' t) (hv2 : τ v ∈ Ioo a b) :
    ∃ a' b', t' ≤ a' ∧ a' < b' ∧ b' ≤ t ∧ (∀ q ∈ Ioo t' t, τ q ∈ Ioo a b → q ∈ Ioo a' b') ∧ ∀ q ∈ Ioo a' b', τ q ∈ Ioo a b := by
  have m1 : t' ∈ Ioc ta tb := ⟨ht'.1, ht'.2.le.trans ht.2⟩
  have sub : Icc t' t ⊆ Ioc ta tb := fun r hr => ⟨ht'.1.trans_le hr.1, hr.2.trans ht.2⟩
  have hc := hv.cont.mono sub
  have hm := hv.mono.mono sub
  have i1 : t' ∈ Icc t' t := ⟨le_rfl, ht'.2.le⟩
  have i2 : t ∈ Icc t' t := ⟨ht'.2.le, le_rfl⟩
  have iv : v ∈ Icc t' t := ⟨hv1.1.le, hv1.2.le⟩
  have h1 := hm i1 iv hv1.1
  have h2 := hm iv i2 hv1.2
  obtain ⟨a', ha', ea⟩ := intermediate_value_Icc ht'.2.le hc (show max a (τ t') ∈ Icc (τ t') (τ t) from ⟨le_max_right _ _, max_le (hv2.1.trans h2).le (h1.trans h2).le⟩)
  obtain ⟨b', hb', eb⟩ := intermediate_value_Icc ht'.2.le hc (show b ∈ Icc (τ t') (τ t) from ⟨(h1.trans hv2.2).le, hbt⟩)
  refine ⟨a', b', ha'.1, (hm.lt_iff_lt ha' hb').1 (by rw [ea, eb]; exact max_lt (hv2.1.trans hv2.2) (h1.trans hv2.2)), hb'.2, fun q hq h3 => ?_, fun q hq => ?_⟩
  · have iq : q ∈ Icc t' t := ⟨hq.1.le, hq.2.le⟩
    exact ⟨(hm.lt_iff_lt ha' iq).1 (by rw [ea]; exact max_lt h3.1 (hm i1 iq hq.1)), (hm.lt_iff_lt iq hb').1 (by rw [eb]; exact h3.2)⟩
  · have iq : q ∈ Icc t' t := ⟨ha'.1.trans hq.1.le, hq.2.le.trans hb'.2⟩
    exact ⟨(le_max_left _ _).trans_lt (ea ▸ hm ha' iq hq.1), eb ▸ hm iq hb' hq.2⟩

/-- The coordinate is continuous along the flat side. -/
theorem Crd.cont_re (hc : Crd k J f Θ θ F) {x : ℝ} (hx : x ∈ J) : ContinuousAt (fun y : ℝ => Θ y) x := by
  have h1 : ContinuousWithinAt (fun y : ℝ => Θ y) J x :=
    (hc.cont (x:ℂ) (.inr ⟨x, hx, rfl⟩)).comp Complex.continuous_ofReal.continuousWithinAt fun y hy => .inr ⟨y, hy, rfl⟩
  exact h1.continuousAt (hc.flt.op.mem_nhds hx)

/-- **Part 7.** -/
theorem carryStep : CarryStep := by
  intro k h m U U' V J f A ta tb c F Θ θ τ hok hv hA hAh t ht x hx hAt ε hε
  have hc := hv.crd
  have iA : InjOn A.run (Icc 0 1) := hA
  have ic : InjOn c.run (Icc 0 1) := hok.simple
  have ht1 : t < 1 := ht.2.trans_lt hv.hi
  have ht0 : 0 < t := hv.lo.trans_lt ht.1
  obtain ⟨hτ, w, hw, e1, e2⟩ := hv.track t ht
  obtain rfl : w = (x:ℂ) := OnePoint.coe_injective (e1.symm.trans hAt)
  have hy₀ : c.run (τ t) = realPt (Θ x).re := e2.trans (by rw [hc.eq_re hx]; rfl)
  -- the time `t'`, the disc and the neighbourhood
  obtain ⟨t', ht'⟩ := exists_between ht.1
  have m1 : t' ∈ Ioc ta tb := ⟨ht'.1, ht'.2.le.trans ht.2⟩
  obtain ⟨ε₁, h1, h2⟩ := miss_ball (z := (x:ℂ)) ((isCompact_Icc (a := (0:ℝ)) (b := ta)).image (run_c A)).isClosed (by
    rintro ⟨q, hq, e⟩
    have := iA ⟨hq.1, hq.2.trans (ht.1.trans ht1).le⟩ ⟨ht0.le, ht1.le⟩ (e.trans hAt.symm)
    linarith [hq.2, ht.1])
  set ε₂ := min ε ε₁ with hε₂
  have hε0 : 0 < ε₂ := lt_min hε h1
  have hfar : ∀ q ∈ Icc 0 ta, A.run q ∉ bl x ε₂ := fun q hq h3 =>
    disjoint_left.1 h2 (image_mono ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall) h3) ⟨q, hq, rfl⟩
  obtain ⟨O₁, h3, h4, h5⟩ := hc.sph hw hε0
  have hK : IsClosed (c.run '' Icc 0 (τ t')) := (isCompact_Icc.image (run_c c)).isClosed
  set O := O₁ ∩ (c.run '' Icc 0 (τ t'))ᶜ with hOd
  have hττ : τ t' < τ t := hv.mono m1 ht ht'.2
  have hO : O ∈ 𝓝 (realPt (Θ x).re) := by
    refine (h3.inter hK.isOpen_compl).mem_nhds ⟨by rw [← hy₀, e2]; exact h4, ?_⟩
    rintro ⟨r, hr, e⟩
    have := ic ⟨hr.1, hr.2.trans (hττ.trans hτ.2).le⟩ ⟨hτ.1.le, hτ.2.le⟩ (e.trans hy₀.symm)
    linarith [hr.2]
  have hO1 : ∀ p ∈ O, p ∈ closure half → ∃ z ∈ dJ V J, z ∈ ball (x:ℂ) ε₂ ∧ p = pt (Θ z) := fun p hp => h5 p hp.1
  have hO2 : ∀ r ∈ Icc 0 (τ t'), c.run r ∉ O := fun r hr h6 => h6.2 ⟨r, hr, rfl⟩
  have hbl : bl x ε₂ ⊆ bl x ε := image_mono (ball_subset_ball (min_le_left _ _))
  have hjl : ∀ {a b y : ℝ}, Jl k h U J f A x ε₂ tb a b y → Jl k h U J f A x ε tb a b y := by
    rintro a b y ⟨E, s, v, s₁, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    exact ⟨E, s, v, s₁, g1, g2, g3, g4, g5, g6, g7, g8.trans hbl, g9⟩
  have hnul := fun (N : Set ℝ) (hN : volume N = 0) => hc.null hN
  have hoffN : ∀ {N : Set ℝ} {y ξ : ℝ}, y ∈ J → Θ y = (ξ:ℂ) → ξ ∉ (fun y : ℝ => (Θ y).re) '' (N ∩ J) → y ∉ N := fun hy e hξ hN =>
    hξ ⟨_, ⟨hN, hy⟩, by simp [e]⟩
  have hlt : ∀ {y y' ξ : ℝ}, y ∈ J → y' ∈ J → Θ y' = (ξ:ℂ) → ((Θ y).re < ξ ↔ y < y') := fun hy hy' e => by
    rw [← hc.mono.lt_iff_lt hy hy']; simp [e]
  have hgt : ∀ {y y' ξ : ℝ}, y ∈ J → y' ∈ J → Θ y' = (ξ:ℂ) → (ξ < (Θ y).re ↔ y' < y) := fun hy hy' e => by
    rw [← hc.mono.lt_iff_lt hy' hy]; simp [e]
  constructor
  · obtain ⟨δ₀, hδ₀, hnear⟩ := hok.near (τ t) hτ _ (hv.left x hx) hy₀ O hO
    have hcx := hc.cont_re hx
    have e3 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ J ∧ (Θ y).re < (Θ x).re + δ₀ ∧ pt (Θ y) ∈ O := by
      refine (hc.flt.op.eventually_mem hx).and (((Complex.continuous_re.continuousAt.comp hcx).eventually (gt_mem_nhds (by simp [hδ₀]))).and ?_)
      refine (OnePoint.continuous_coe.continuousAt.comp hcx).preimage_mem_nhds ?_
      show O ∈ 𝓝 (pt (Θ x))
      rw [← e2, hy₀]; exact hO
    obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 e3
    refine ⟨δ, hδ, fun z hz hzA N hN => ?_⟩
    obtain ⟨hzJ, h7, h8⟩ := h6 (y := z) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
    have hzr := hc.eq_re hzJ
    obtain ⟨a, b, ha, hab, hb, harc, ⟨ξ', hξ', hN', C'⟩, ξ, hξ, hNξ, C₀⟩ := hnear (Θ z).re ⟨hc.mono hx hzJ hz.1, h7⟩ (by
      rintro ⟨r, hr, e⟩
      rw [show realPt (Θ z).re = pt (Θ z) by rw [hzr]; simp [realPt]] at e
      rcases le_or_gt r (τ t') with h9 | h9
      · exact hO2 r ⟨hr.1, h9⟩ (e ▸ h8)
      · obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc ht'.2.le (hv.cont.mono fun r hr => ⟨ht'.1.trans_le hr.1, hr.2.trans ht.2⟩) ⟨h9.le, hr.2⟩
        obtain ⟨-, w', h10, h11, h12⟩ := hv.track q ⟨ht'.1.trans_le hq.1, hq.2.trans ht.2⟩
        have h13 := hc.inj h10 (.inr ⟨z, hzJ, rfl⟩) (OnePoint.coe_injective (h12.symm.trans e))
        rw [h13] at h11
        exact hzA ⟨q, ⟨(hv.lo.trans_lt (ht'.1.trans_le hq.1)).le, hq.2.trans ht1.le⟩, h11⟩) _ (hnul N hN)
    obtain ⟨y', hy', ey', v', k1, k2, k3⟩ := jl_of_cl hv hx ht ht' hO1 hO2 hfar ha hb C'
    obtain ⟨y, hy, ey, v, l1, l2, l3⟩ := jl_of_cl hv hx ht ht' hO1 hO2 hfar ha hb C₀
    obtain ⟨a', b', n1, n2, n3, n4, n5⟩ := arc_of hv ht ht' hb k1 k2
    refine ⟨a', b', (hv.lo.trans_lt (ht'.1.trans_le n1)).le, n2, n3, fun q hq => ?_, ⟨y', ⟨(hlt hx hy' ey').1 hξ'.1, (hgt hzJ hy' ey').1 hξ'.2⟩,
      hoffN hy' ey' hN', hjl (k3 a' b' (n4 v' k1 k2))⟩, y, (hlt hzJ hy ey).1 hξ, hoffN hy ey hNξ, hjl (l3 a' b' (n4 v l1 l2))⟩
    obtain ⟨-, w', h10, h11, h12⟩ := hv.track q ⟨ht'.1.trans_le (n1.trans hq.1.le), (hq.2.le.trans n3).trans ht.2⟩
    obtain ⟨u, hu, e⟩ := harc _ (n5 q hq)
    have h13 : u = Θ w' := OnePoint.coe_injective (e.trans h12)
    rcases h10 with h10 | ⟨y₁, hy₁, rfl⟩
    · rw [h11]; exact ⟨w', hc.flt.up h10, rfl⟩
    · have h14 : (0:ℝ) < u.im := hu
      rw [h13, hc.real y₁ hy₁] at h14
      exact absurd h14 (lt_irrefl _)
  · intro N hN
    obtain ⟨a, b, ha, hab, hb, -, ξ, hξ, hNξ, C₀⟩ := hok.one (τ t) hτ _ (hv.left x hx) hy₀ O hO _ (hnul N hN)
    obtain ⟨y, hy, ey, v, l1, l2, l3⟩ := jl_of_cl hv hx ht ht' hO1 hO2 hfar ha hb C₀
    obtain ⟨a', b', n1, n2, n3, n4, -⟩ := arc_of hv ht ht' hb l1 l2
    exact ⟨a', b', (hv.lo.trans_lt (ht'.1.trans_le n1)).le, n2, n3, y, (hlt hx hy ey).1 hξ, hoffN hy ey hNξ, hjl (l3 a' b' (n4 v l1 l2))⟩

end IGBlueprint.Lib.N72_4Fin.Mg

