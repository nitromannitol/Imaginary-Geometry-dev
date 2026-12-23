import IGBlueprint.Lib.N14_1FinTrcRomFar
import IGBlueprint.Lib.N14_1FinTrcRomPck
import IGBlueprint.Lib.N14_1FinTrcRomBox

/-!
# Node 14.1, room at a tip: the scene

`Scn`: the fixed sets. The box `F` with the tip on its line `re = 0`, the slab, the inner region `N` above the level `h₂`, the tube `O` with a simple path
from a point in front of the tip to a point of the slab, a closed set `A` in `N`. `Fit`: a slit and a set `X` which leave them free.

* `Fit.inN`, `Fit.inO`: the fixed sets are in the region.
* `Fit.outer`: points with images in `N` are closer to the origin than those with images in the slab.
* `Fit.pock`: points with images off the box part `bxB` are farther than those with images in front of the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (Zp eA)
open IGBlueprint.Lib.N9_3Fin (ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- The part of the box for the pockets at the tip. -/
def bxR (β : ℝ) : Set ℂ := Icc (-(1 / 5)) β ×ℂ Icc (-(3 / 4)) (3 / 4)

def bxB (F : ℂ → ℂ) (β : ℝ) : Set ℂ := F '' bxR β

/-- **The fixed sets.** -/
structure Scn (F : ℂ → ℂ) (σ : Side) (α β h₂ h₃ φ₁ φ₃ s₀ s₁ : ℝ) (O N : Set ℂ) (A : Set Sph) : Prop where
  cont : ContinuousOn F fr
  inj : InjOn F fr
  up : MapsTo F fr H
  hα : 0 < α ∧ α ≤ 1 / 4 ∧ α ≤ β ∧ β ≤ 1 / 2
  hs : 0 < s₁ ∧ s₁ < s₀
  oO : IsOpen O
  cO : IsPreconnected O
  uO : O ⊆ H
  cN : IsPreconnected N
  uN : N ⊆ H
  lN : ∀ z ∈ N, ¬ low h₂ (pt z)
  front : ∀ z : ℂ, -s₀ < z.re → z.re < 0 → |z.im| < 3 / 4 → F z ∈ N
  cA : IsClosed A
  sA : A ⊆ pt '' N
  ang : 0 < φ₃ ∧ φ₃ < φ₁ ∧ φ₁ < π
  wide : 1 < h₂ - h₃ ∧ eA / (h₂ - h₃ - 1) ≤ 1 / 100
  path : ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ InjOn l (Icc 0 1) ∧ MapsTo l (Icc 0 1) O ∧ l 1 = hz σ h₃ φ₃ ∧
    ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ t ∈ Icc (0 : ℝ) 1, l t = F ⟨-s₁, y⟩

/-- **A slit in the scene.** -/
structure Fit (F : ℂ → ℂ) (σ : Side) (α β h₂ h₃ φ₁ : ℝ) (O N : Set ℂ) (Φ : SphereMap) (j : Side) (X S : Set Sph) (y₀ : ℝ) (S₀ K₁ : Set ℂ) : Prop where
  slt : Slt Φ j σ X S (pt (F ⟨0, y₀⟩))
  hy : y₀ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
  mem : pt (F ⟨0, y₀⟩) ∈ S
  high : ∀ p ∈ S, ¬ low h₂ p
  free : ∀ h φ, |h - h₃| < 1 → 0 ≤ φ → φ < φ₁ → pt (hz σ h φ) ∉ X
  eq : pt ⁻¹' S = S₀ ∪ K₁
  cpt : IsCompact S₀
  cl : IsClosed (Hᶜ ∪ (K₁ ∪ pt ⁻¹' X))
  one : (S₀ ∩ (K₁ ∪ pt ⁻¹' X)).Subsingleton
  s0 : S₀ ⊆ F '' (Icc 0 β ×ℂ Icc (-(1 / 2)) (1 / 2))
  k1 : ∀ z ∈ fr, z.re < α → |z.im| < 1 → F z ∉ K₁ ∪ pt ⁻¹' X
  oS : ∀ z ∈ O, pt z ∉ S ∧ pt z ∉ X
  nS : ∀ z ∈ N, pt z ∉ S ∧ pt z ∉ X

variable {F : ℂ → ℂ} {σ j : Side} {α β h₂ h₃ φ₁ φ₃ s₀ s₁ : ℝ} {O N : Set ℂ} {A : Set Sph} {Φ : SphereMap} {X S : Set Sph} {y₀ : ℝ} {S₀ K₁ : Set ℂ}

theorem cvx {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) : Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage Complex.reLm).inter (ht.linear_preimage Complex.imLm)

theorem bxR_fr (h1 : β ≤ 1 / 2) : bxR β ⊆ fr := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

theorem Fit.slb (H : Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁) (K : Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A) :
    Slb Φ j σ X S (pt (F ⟨0, y₀⟩)) h₂ h₃ φ₁ :=
  ⟨H.slt, H.mem, H.high, H.free, K.wide.1, K.ang.1.trans K.ang.2.1, K.ang.2.2⟩

theorem Fit.inO (H : Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁) (K : Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A) : pt '' O ⊆ Φ '' half := by
  refine H.slt.stay H.mem (K.cO.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact H_iff.1 (K.uO hz)
  · refine disjoint_left.2 ?_; rintro _ ⟨z, hz, rfl⟩; exact (H.oS z hz).1
  · refine disjoint_left.2 ?_; rintro _ ⟨z, hz, rfl⟩; exact (H.oS z hz).2
  · obtain ⟨l, -, -, l3, l4, -⟩ := K.path
    refine ⟨pt (hz σ h₃ φ₃), ⟨_, l4 ▸ l3 ⟨zero_le_one, le_rfl⟩, rfl⟩, (H.slb K).slab_in (by simp) K.ang.1 K.ang.2.1⟩

theorem Fit.inN (H : Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁) (K : Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A) : pt '' N ⊆ Φ '' half := by
  refine H.slt.stay H.mem (K.cN.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact H_iff.1 (K.uN hz)
  · refine disjoint_left.2 ?_; rintro _ ⟨z, hz, rfl⟩; exact (H.nS z hz).1
  · refine disjoint_left.2 ?_; rintro _ ⟨z, hz, rfl⟩; exact (H.nS z hz).2
  · obtain ⟨l, -, -, l3, l4, l5⟩ := K.path
    obtain ⟨t, ht, e⟩ := l5 0 ⟨by norm_num, by norm_num⟩
    refine ⟨pt (F ⟨-s₁, 0⟩), ⟨_, K.front _ ?_ ?_ (by norm_num), rfl⟩, H.inO K ⟨_, e ▸ l3 ht, rfl⟩⟩
    · show -s₀ < -s₁; linarith [K.hs.2]
    · show -s₁ < 0; linarith [K.hs.1]

/-- The path to the tip. -/
theorem Fit.tipp (H : Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁) (K : Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A) {Q : Set ℂ} (hQ : IsPreconnected Q) (hQN : Q ⊆ N)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hin : ∀ r ∈ Ioc 0 s, F ⟨-r, y₀⟩ ∈ Q) :
    ∃ I : Set Sph, IsPreconnected I ∧ I ⊆ closure half ∧ pt 0 ∈ I ∧ iv Φ '' (pt '' Q) ⊆ I ∧ ∀ p ∈ I, Φ p ∈ insert (pt (F ⟨0, y₀⟩)) (pt '' Q) := by
  have hy := abs_le.2 ⟨by linarith [H.hy.1], H.hy.2⟩
  refine H.slt.front (hQ.image _ OnePoint.continuous_coe.continuousOn) ((image_mono hQN).trans (H.inN K)) (γ := fun t => pt (F ⟨-(s * (1 - t)), y₀⟩)) ?_ ?_ ?_
  · refine OnePoint.continuous_coe.comp_continuousOn (K.cont.comp ?_ fun t ht => ?_)
    · have : Continuous fun t : ℝ => (⟨-(s * (1 - t)), y₀⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
      exact this.continuousOn
    · have h1 : 0 ≤ s * (1 - t) := mul_nonneg hs.le (by linarith [ht.2])
      have h2 : s * (1 - t) ≤ 1 := by nlinarith [ht.1]
      exact ⟨⟨by show -3 < -(s * (1 - t)); linarith, by show -(s * (1 - t)) < 5; linarith⟩, by show -4 < y₀; linarith [H.hy.1], by
        show y₀ < 4; linarith [H.hy.2]⟩
  · intro t ht
    exact ⟨_, hin _ ⟨mul_pos hs (by linarith [ht.2]), by nlinarith [ht.1]⟩, rfl⟩
  · simp

theorem Fit.outer (H : Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁) (K : Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A) {h φ : ℝ} (h1 : |h - h₃| < 1) (h0 : 0 < φ)
    (h2 : φ < φ₁) {n : ℂ} (hn : n ∈ N) : ‖zc Φ n‖ < ‖zc Φ (hz σ h φ)‖ := by
  have hs := K.hs.1.trans K.hs.2
  obtain ⟨I, i1, i2, i3, i4, i5⟩ := H.tipp K K.cN subset_rfl (s := min (s₀ / 2) 1) (by positivity) (min_le_right _ _) fun r hr => by
    have h1 := hr.2.trans (min_le_left _ _)
    have h2 : |y₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [H.hy.1], H.hy.2⟩
    exact K.front _ (by show -s₀ < -r; linarith) (by show -r < 0; linarith [hr.1]) (by show |y₀| < _; linarith)
  refine ((H.slb K).far_outer K.wide.2 i1 i2 i3 (fun p hp => ?_) h1 h0 h2).1 _ ?_
  · rcases i5 p hp with e | ⟨z, hz, e⟩
    · rw [e]; exact H.high _ H.mem
    · rw [← e]; exact K.lN z hz
  · rw [show pt (zc Φ n) = _ from (zc_spec (H.inN K ⟨n, hn, rfl⟩)).1]; exact i4 ⟨_, ⟨n, hn, rfl⟩, rfl⟩

/-- **The pockets**, uniformly. -/
theorem pock_unif (hc : ContinuousOn F fr) (hi : InjOn F fr) (hα : 0 < α ∧ α ≤ 1 / 4 ∧ α ≤ β ∧ β ≤ 1 / 2) (hs : 0 < s₀) :
    ∃ s, 0 < s ∧ s ≤ 1 / 4 ∧ s ≤ s₀ ∧ ∀ σ h₂ h₃ φ₁ φ₃ s₁ O N A, Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A → ∀ Φ j X S y₀ S₀ K₁,
    Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁ → ∀ q ∈ sq ⟨0, y₀⟩ s, q.re < 0 → ∀ z : ℂ, 0 ≤ z.im → (∀ w ∈ bxB F β, Φ (pt z) ≠ pt w) → ‖zc Φ (F q)‖ ≤ ‖z‖ := by
  obtain ⟨a1, a2, a3, a4⟩ := hα
  obtain ⟨r₀, hr₀, r1⟩ := rad_unif hc hi (x := 0) (s := α / 2) (by simp) (by positivity) (by linarith)
  obtain ⟨η, h1, h2, h3⟩ := N9_3Fin.exists_cut (E := 1 / 100) (by norm_num)
  obtain ⟨s₂, hs₂, hs₂1, s1⟩ := size_unif hc (r := η * r₀) (by positivity)
  have m1 : min s₂ (min s₀ (1 / 4)) ≤ s₂ := min_le_left _ _
  have m2 : min s₂ (min s₀ (1 / 4)) ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min s₂ (min s₀ (1 / 4)) ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have m0 : 0 < min s₂ (min s₀ (1 / 4)) := by positivity
  set s := min s₂ (min s₀ (1 / 4))
  refine ⟨s, m0, m3, m2, fun σ h₂ h₃ φ₁ φ₃ s₁ O N A K Φ j X S y₀ S₀ K₁ H q hq hq0 z hz hzB => ?_⟩
  have hy : |y₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [H.hy.1], H.hy.2⟩
  obtain ⟨u, u1, u2, u3, u4, u5⟩ := h3 (F ⟨0, y₀⟩) r₀ hr₀
  set Q : Set ℂ := F '' (sq ⟨0, y₀⟩ s ∩ {z | z.re < 0})
  have hsq : sq ⟨0, y₀⟩ s ⊆ fr := sq_fr (by simp) hy (by linarith)
  have hQ : IsPreconnected Q := by
    have e : sq ⟨0, y₀⟩ s = Ioo (-s) s ×ℂ Ioo (y₀ - s) (y₀ + s) := by
      ext w; constructor
      · rintro ⟨h1, h2⟩
        rw [abs_lt] at h1 h2; simp only at h1 h2
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨abs_lt.2 ⟨by show -s < w.re - 0; linarith [h1.1], by show w.re - 0 < s; linarith [h1.2]⟩,
          abs_lt.2 ⟨by show -s < w.im - y₀; linarith [h2.1], by show w.im - y₀ < s; linarith [h2.2]⟩⟩
    refine IsPreconnected.image (Convex.isPreconnected ?_) _ (K.cont.mono (inter_subset_left.trans hsq))
    rw [e]; exact (cvx (convex_Ioo _ _) (convex_Ioo _ _)).inter (convex_halfSpace_re_lt 0)
  have hQN : Q ⊆ N := by
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    have b1 := abs_lt.1 h1.1
    have b2 := abs_lt.1 h1.2
    have b3 := abs_le.1 hy
    simp only at b1 b2
    exact K.front w (by linarith [b1.1]) h2 (abs_lt.2 ⟨by linarith [b2.1, b3.1], by linarith [b2.2, b3.2]⟩)
  obtain ⟨I, i1, i2, i3, i4, i5⟩ := H.tipp K hQ hQN (s := s / 2) (by positivity) (by linarith) fun r hr =>
    ⟨_, ⟨⟨by show |-r - 0| < s; rw [sub_zero, abs_neg, abs_of_pos hr.1]; linarith [hr.2], by show |y₀ - y₀| < s; simpa using m0⟩,
      by show -r < 0; linarith [hr.1]⟩, rfl⟩
  have hP : Prt X S S₀ K₁ (bxB F β) (closedBall (F ⟨0, y₀⟩) r₀) := by
    have hD : closedBall (F ⟨0, y₀⟩) r₀ ⊆ F '' (sq ⟨0, y₀⟩ (α / 2)) := by have := r1 y₀ H.hy; exact this
    have hsq' : sq ⟨0, y₀⟩ (α / 2) ⊆ fr := sq_fr (by simp) hy (by linarith)
    refine ⟨H.eq, H.cpt, H.cl, H.one, isCompact_closedBall _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨v, hv, rfl⟩ := hD hw
      have b1 := abs_lt.1 hv.1
      have b2 := abs_lt.1 hv.2
      have b3 := abs_le.1 hy
      simp only at b1 b2
      exact H.k1 v (hsq' hv) (by linarith [b1.2]) (abs_lt.2 ⟨by linarith [b2.1, b3.1], by linarith [b2.2, b3.2]⟩) hw'
    · exact H.s0.trans (image_mono fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩)
    · refine hD.trans (image_mono fun v hv => ?_)
      have b1 := abs_lt.1 hv.1
      have b2 := abs_lt.1 hv.2
      have b3 := abs_le.1 hy
      simp only at b1 b2
      exact ⟨⟨by linarith [b1.1], by linarith [b1.2]⟩, by linarith [b2.1, b3.1], by linarith [b2.2, b3.2]⟩
    · rintro _ ⟨w, hw, rfl⟩; exact K.up (bxR_fr a4 hw)
    · exact (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (K.cont.mono (bxR_fr a4))
    · refine compl_conn (isCompact_Icc.reProdIm isCompact_Icc) (cvx (convex_Icc _ _) (convex_Icc _ _)) ⟨0, ?_⟩ (K.cont.mono (bxR_fr a4))
        (K.inj.mono (bxR_fr a4))
      show (0 : ℂ) ∈ interior (Icc (-(1 / 5)) β ×ℂ Icc (-(3 / 4)) (3 / 4))
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact ⟨⟨by norm_num, by show (0 : ℝ) < β; linarith⟩, by norm_num, by norm_num⟩
  refine pocket H.slt H.mem hP ⟨u1, u2, u5⟩ le_rfl (fun w hw => u4 w fun h => hw (ball_subset_closedBall h)) i1 i2 i3 (fun p hp => ?_) ?_ hz hzB
  · rcases i5 p hp with e | ⟨_, ⟨w, hw, rfl⟩, e⟩
    · rw [e]; exact u3 _ (mem_closedBall_self (by positivity))
    · rw [← e]
      refine u3 _ (by rw [mem_closedBall, dist_eq_norm]; exact s1 y₀ H.hy w ⟨hw.1.1.trans_le m1, hw.1.2.trans_le m1⟩)
  · have hqQ : F q ∈ Q := ⟨q, ⟨hq, hq0⟩, rfl⟩
    rw [show pt (zc Φ (F q)) = _ from (zc_spec (H.inN K ⟨_, hQN hqQ, rfl⟩)).1]; exact i4 ⟨_, ⟨_, hqQ, rfl⟩, rfl⟩

end IGBlueprint.Lib.N14_1FinTrcRom
