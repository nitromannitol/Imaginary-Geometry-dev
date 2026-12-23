import IGBlueprint.Lib.S2_N11_4FrVLen
import IGBlueprint.Lib.S2_N11_4FrVSide

/-!
# Node 11.4, the comparison of the reversed chord: a chord near the launch point

`Meet E r₀ d`: the chord `d` starts at the middle of the right side of the rectangle `-1 < re < r₀`, `|im| < 5/4` of the
box; its region contains the rectangle, its chart has one point over each point of the rectangle and its right side, and
its reading over the right side is `0`. Both the reversed chord and the fixed chord are such chords.
`Mid E r₀ m`: the chord of the rectangle itself.
`exists_change`: the change of charts from the second to the first.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fre

/-- The rectangle together with its right side. -/
def vb (r₀ : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Ioc (-1) r₀ ∧ |z.im| < 5 / 4}

structure Meet (E : EndBox) (r₀ : ℝ) (d : ChordData) : Prop where
  good : d.good
  launch : d.launch = E.F ⟨r₀, 0⟩
  inner : E.F '' bx (-1) r₀ (5 / 4) ⊆ d.region
  wall : ∀ z ∈ wl r₀ (5 / 4), E.F z ∉ d.region
  uniq : ∀ z ∈ vb r₀, ∀ u ∈ closure half, d.f u = E.F z → ∀ v ∈ closure half, d.f v = E.F z → v = u
  line : ∀ u ∈ closure half, d.f u ∈ E.F '' wl r₀ (5 / 4) →
    u = pt 0 ∨ ∃ s : Side, ∃ x ∈ s.ray, u = realPt x ∧ d.w.cum s |x| = 0 ∧ x ∉ d.w.marks
  last : d.f pole ∉ E.F '' vb r₀
  side : ∀ u ∈ closure half, ∀ z ∈ EndBox.frame, z.re ∈ Ioo r₀ (9 / 2) → |z.im| < 1 → d.f u ≠ E.F z

/-- The chord of the rectangle. -/
structure Mid (E : EndBox) (r₀ : ℝ) (m : ChordData) : Prop where
  good : m.good
  bare : m.w = Word.bare
  region : m.region = E.F '' bx (-1) r₀ (5 / 4)
  launch : m.launch = E.F ⟨r₀, 0⟩
  goal : m.goal = E.F ⟨-1, 0⟩

theorem rc {r₀ : ℝ} (h : r₀ ∈ Ioo (5 / 2 : ℝ) 4) : Rc (-1) r₀ (5 / 4) :=
  ⟨by norm_num, by linarith [h.1], by linarith [h.2], by norm_num, by norm_num⟩

variable {E : EndBox} {r₀ : ℝ} {d m : ChordData} {ℓ : Side → ℝ}

theorem vb_sub (r₀ : ℝ) : vb r₀ ⊆ cb (-1) r₀ (5 / 4) := fun _ hz => ⟨Ioc_subset_Icc_self hz.1, hz.2.le⟩

theorem vb_cases {z : ℂ} (hz : z ∈ vb r₀) : z ∈ bx (-1) r₀ (5 / 4) ∨ z ∈ wl r₀ (5 / 4) := by
  rcases lt_or_eq_of_le hz.1.2 with k | k
  · exact Or.inl ⟨⟨hz.1.1, k⟩, hz.2⟩
  · exact Or.inr ⟨k, hz.2⟩

theorem wl_vb (h : r₀ ∈ Ioo (5 / 2 : ℝ) 4) : wl r₀ (5 / 4) ⊆ vb r₀ := fun z hz =>
  ⟨⟨by rw [hz.1]; linarith [h.1], hz.1.le⟩, hz.2⟩

theorem bx_vb : bx (-1) r₀ (5 / 4) ⊆ vb r₀ := fun _ hz => ⟨Ioo_subset_Ioc_self hz.1, hz.2⟩

theorem seg_cl {ℓ : Side → ℝ} {u : Sph} (h : u ∈ half ∪ seg ℓ) : u ∈ closure half := by
  rcases h with h | ⟨x, -, rfl⟩
  · exact subset_closure h
  · exact N2_9.realPt_mem_closure_half x

theorem seg_off {ℓ : Side → ℝ} {u : Sph} (h : u ∈ seg ℓ) : u ∉ half := by
  obtain ⟨x, -, rfl⟩ := h
  exact realPt_notMem x

theorem ray_side {s t : Side} {x : ℝ} (h1 : x ∈ s.ray) (h2 : x ∈ t.ray) : s = t := by
  have k1 : 0 < s.sign * x := h1
  have k2 : 0 < t.sign * x := h2
  cases s <;> cases t <;> first | rfl | (simp only [Side.sign] at k1 k2; linarith)

/-- The rectangle chord sends the half plane with the short segment to the rectangle with its right side. -/
theorem Mid.maps (M : Mid E r₀ m) (hseg : ∀ u ∈ closure half, (m.f u ∈ E.F '' wl r₀ (5 / 4) ↔ u ∈ seg ℓ))
    (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) {u : Sph} (hu : u ∈ half ∪ seg ℓ) : m.f u ∈ E.F '' vb r₀ := by
  by_cases k : u ∈ half
  · exact image_mono bx_vb (M.region ▸ mem_image_of_mem _ k)
  · exact image_mono (wl_vb hr) ((hseg u (seg_cl hu)).2 (hu.resolve_left k))

/-- What is needed of a change of charts. -/
structure Chg (d m : ChordData) (ℓ : Side → ℝ) (φ : SphereMap) : Prop where
  cont : ContinuousOn φ (half ∪ seg ℓ)
  agree : ∀ u ∈ half ∪ seg ℓ, d.f (φ u) = m.f u
  int : MapsTo φ half half
  maps : MapsTo φ (half ∪ seg ℓ) (closure half)
  diff : ∀ z, pt z ∈ half → DifferentiableAt ℂ (localCoord φ) z
  inj : InjOn φ (half ∪ seg ℓ)
  zero : φ (pt 0) = pt 0
  out : ∀ u ∈ seg ℓ, φ u ∉ half
  line : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ seg ℓ →
    ∃ x ∈ s.ray, φ (realPt y) = realPt x ∧ d.w.cum s |x| = 0 ∧ x ∉ d.w.marks

/-- **The change of charts.** -/
theorem exists_chg (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) (D : Meet E r₀ d) (M : Mid E r₀ m)
    (hℓ : ∀ s, 0 < ℓ s) (hseg : ∀ u ∈ closure half, (m.f u ∈ E.F '' wl r₀ (5 / 4) ↔ u ∈ seg ℓ)) :
    ∃ φ, Chg d m ℓ φ := by
  have R := rc hr
  have hmd : MapsTo m.f half d.region := fun z hz => D.inner (M.region ▸ mem_image_of_mem _ hz)
  have hmf : ContinuousOn m.f (closure half) := M.good.2.1.2
  have hinj : InjOn m.f (closure half) := (rect_chart hE R (M.region ▸ M.good.2.1)).1
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := chart_change D.good.2.1 D.good.2.2 hmf (fun z hz => by
      refine M.good.2.1.1.2.2.2.2 z hz.1 fun h => ?_
      exact N17_2Comp.pole_not_mem_half (h ▸ M.good.2.2 (mem_image_of_mem _ hz.1)))
    (S := half ∪ seg ℓ) (fun u hu => seg_cl hu) fun q _ => by
      filter_upwards [self_mem_nhdsWithin] with z hz using hmd hz
  have hsub : half ⊆ half ∩ m.f ⁻¹' d.region := fun z hz => ⟨hz, hmd hz⟩
  have ha : ∀ u ∈ half ∪ seg ℓ, d.f (φ u) = m.f u := fun u hu => h2 (Or.inl hu)
  have hi : InjOn φ (half ∪ seg ℓ) := fun u hu v hv e =>
    hinj (seg_cl hu) (seg_cl hv) (by rw [← ha u hu, ← ha v hv, e])
  have h0s : pt 0 ∈ seg ℓ := ⟨0, ⟨by linarith [hℓ .left], hℓ .right⟩, by simp [realPt]⟩
  have hr0 : (⟨r₀, 0⟩ : ℂ) ∈ wl r₀ (5 / 4) := ⟨rfl, by show |(0 : ℝ)| < 5 / 4; norm_num⟩
  have h0 : φ (pt 0) = pt 0 := D.uniq _ (wl_vb hr hr0) _ zero_mem_closure_half D.launch _ (h4 (Or.inr h0s))
    ((ha _ (Or.inr h0s)).trans M.launch)
  have hout : ∀ u ∈ seg ℓ, φ u ∉ half := fun u hu k => by
    obtain ⟨z, hz, e⟩ := (hseg u (seg_cl (Or.inr hu))).2 hu
    exact D.wall z hz (e ▸ ha u (Or.inr hu) ▸ mem_image_of_mem _ k)
  have hln : ∀ t : ℝ, realPt t ∈ seg ℓ → φ (realPt t) = pt 0 ∨ ∃ s : Side, ∃ x ∈ s.ray,
      φ (realPt t) = realPt x ∧ d.w.cum s |x| = 0 ∧ x ∉ d.w.marks := fun t ht =>
    D.line _ (h4 (Or.inr ht)) (by
      rw [ha _ (Or.inr ht)]
      exact (hseg _ (seg_cl (Or.inr ht))).2 ht)
  refine ⟨φ, h1.mono subset_union_left, ha, h3.mono_left hsub, h4, fun z hz => h5 z (hsub hz), hi, h0, hout, ?_⟩
  intro s y hy hys
  have hyI : y ∈ Ioo (-ℓ .left) (ℓ .right) := by
    obtain ⟨x, hx, e⟩ := hys
    exact realPt_inj e ▸ hx
  obtain ⟨x, hx, e⟩ := keep_side (α := -ℓ .left) (β := ℓ .right) (by linarith [hℓ .left]) (hℓ .right)
    (h1.mono subset_union_left) (h3.mono_left hsub) (fun z hz => h5 z (hsub hz)) h0 (fun t ht => by
      rcases hln t ⟨t, ht, rfl⟩ with k | ⟨-, x, -, k, -⟩
      · exact ⟨0, k.trans (by simp [realPt])⟩
      · exact ⟨x, k⟩) (hi.mono subset_union_right) hy hyI
  rcases hln y hys with k | ⟨t, x', hx', k, k1, k2⟩
  · have : y = 0 := realPt_inj ((hi (Or.inr hys) (Or.inr h0s) (k.trans h0.symm)).trans (by simp [realPt]))
    rw [this] at hy
    have k' : 0 < s.sign * (0 : ℝ) := hy
    rw [mul_zero] at k'
    exact absurd k' (lt_irrefl _)
  · obtain rfl := realPt_inj (e.symm.trans k)
    obtain rfl := ray_side hx hx'
    exact ⟨x, hx, e, k1, k2⟩

end Lib.N11_4FrV
end IGBlueprint
