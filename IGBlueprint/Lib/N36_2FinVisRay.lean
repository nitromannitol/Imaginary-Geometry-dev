import IGBlueprint.Lib.N36_2FinReaNear
import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N34_5FinWal

/-!
# Node 36.2, step `VisitStep`: a point which is visited twice

`twice_ray`: a point `u` which the contour visits at the time `t₁` for the first time and again later is on a ray from a seed close to
`u`, and the ray is close to `u` up to its passage through `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N31_7Fin (Fork tr)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u : ℂ}

/-- The point `u` is on the path from `m`, which is in `O` up to this passage. -/
def Pass (e : ℂ → PlaneRay) (O : Set ℂ) (m u : ℂ) : Prop := ∃ r, pth e m r = u ∧ ∀ r' ≤ r, pth e m r' ∈ O

/-- A point of the ray from `m` off the past of the seed `b` is close to `m` in the contour. -/
theorem pass_of (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hf : ∀ v ∈ S, Fork (pth e v) (pth e)) {m b : ℂ} (hm : m ∈ S) (hb : b ∈ S)
    (hmb : m ≠ b) {B : Set ℂ} (hB : IsClosed B) (hz : ∀ z ∈ S, (Lt e m z ∧ Lt e z b) ∨ (Lt e b z ∧ Lt e z m) → z ∈ B)
    (hu : u ∉ range (pth e b)) {r : ℝ} (hr : pth e m r = u) : Pass e B m u := by
  obtain ⟨s₀, t₀, ⟨i, hi⟩, hl⟩ := least W hm hb hmb
  have h1 : r ≤ s₀ := by
    by_contra h
    exact hu ⟨i ⟨r, (not_le.1 h).le⟩, (hi ⟨r, (not_le.1 h).le⟩).trans hr⟩
  exact ⟨r, hr, fun r' h' => ray_between W hS (hf m hm) hm hb hmb hB hz (fun s t h => (hl s t h).1) r' (h'.trans h1)⟩

/-- **A point which is visited twice is on a ray from a seed close to it.** -/
theorem twice_ray (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) (hf : ∀ v ∈ S, Fork (pth e v) (pth e))
    (hf' : ∀ v ∈ S, Fork (pth e' v) (pth e')) (hu : u ∉ S) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h1 : c.η t₁ = u) (h2 : c.η t₂ = u)
    (h0 : ∀ t < t₁, c.η t ≠ u) {O : Set ℂ} (hO : O ∈ 𝓝 u) : ∃ m ∈ S, m ∈ O ∧ (Pass e O m u ∨ Pass e' O m u) := by
  have hc := F.thru.cont
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (by rw [h1]; exact hO) : c.η ⁻¹' O ∈ 𝓝 t₁)
  have seed : ∀ {a b : ℝ}, a < b → ∃ v ∈ S, T v ∈ Ioo a b := fun {a b} hab => by
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := F.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
    exact ⟨v, hv, h⟩
  obtain ⟨b, hb, hb1, hb2⟩ := seed (show t₁ - δ / 2 < t₁ by linarith)
  obtain ⟨m, hm, hm1, hm2⟩ := seed (show t₁ < min t₂ (t₁ + δ / 2) from lt_min h12 (by linarith))
  have hm3 := hm2.trans_le (min_le_left _ _)
  have hm4 := hm2.trans_le (min_le_right _ _)
  have hne : m ≠ b := fun h => by rw [h] at hm1; linarith
  set B := c.η '' Icc (T b) (T m) with hBd
  have hBO : B ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    refine h3 ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hBc : IsClosed B := (isCompact_Icc.image hc).isClosed
  have hz : ∀ z ∈ S, (Lt e m z ∧ Lt e z b) ∨ (Lt e b z ∧ Lt e z m) → z ∈ B := by
    intro z hzS h
    refine ⟨T z, ?_, F.thru.val z hzS⟩
    rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have := (F.thru.lt m hm z hzS).1 h4
      have := (F.thru.lt z hzS b hb).1 h5
      linarith
    · exact ⟨((F.thru.lt b hb z hzS).1 h4).le, ((F.thru.lt z hzS m hm).1 h5).le⟩
  have hub : u ∉ c.η '' Iic (T b) := by
    rintro ⟨t, ht, h⟩
    exact h0 t (lt_of_le_of_lt ht hb2) h
  -- the point is on both sides of `m`
  obtain ⟨d, hd⟩ := W.alt m hm
  have p1 : u ∈ closure (Lf e e' d m) := by
    rw [← N32_3Fin.past_eq W (dense_dy.mono hS) F hm hd]; exact ⟨t₁, hm1.le, h1⟩
  have p2 : u ∈ closure (Rt e e' d m) := by
    rw [← N32_3Fin.future_eq W (dense_dy.mono hS) F hm hd]; exact ⟨t₂, hm3.le, h2⟩
  have hD := N32_3Fin.disj_sides W hm hd
  have p3 : u ∈ tr (pth e m) m ∪ tr (pth e' m) m := by
    by_contra h
    have h4 : u ∈ Lf e e' d m ∪ Rt e e' d m := by rw [N32_3Fin.cover_sides W hm hd]; exact h
    rcases h4 with h4 | h4
    · exact (hD.closure_right (open_lf W hm d)).le_bot ⟨h4, p2⟩
    · exact (hD.closure_left (open_rt W hm d)).le_bot ⟨p1, h4⟩
  have hum : u ≠ m := fun h => hu (h ▸ hm)
  have wid : ∀ {E : ℂ → PlaneRay}, Pass E B m u → Pass E O m u := fun ⟨r, h4, h5⟩ => ⟨r, h4, fun r' h => hBO (h5 r' h)⟩
  refine ⟨m, hm, hBO ⟨T m, ⟨by linarith, le_rfl⟩, F.thru.val m hm⟩, ?_⟩
  have key : ∀ r, pth e b r ≠ u ∧ pth e' b r ≠ u := fun r =>
    ⟨fun h => hub (h ▸ (N34_5Fin.ray_past W hS F hb r).1), fun h => hub (h ▸ (N34_5Fin.ray_past W hS F hb r).2)⟩
  rcases p3 with h4 | h4
  · obtain ⟨r, hr⟩ := h4.resolve_left hum
    exact Or.inl (wid (pass_of W hS hf hm hb hne hBc hz (fun ⟨r, h⟩ => (key r).1 h) hr))
  · obtain ⟨r, hr⟩ := h4.resolve_left hum
    refine Or.inr (wid (pass_of W.swap hS hf' hm hb hne hBc (fun z hzS h => hz z hzS ?_) (fun ⟨r, h⟩ => (key r).2 h) hr))
    rw [lt_swap W hm hzS, lt_swap W hzS hb, lt_swap W hb hzS, lt_swap W hzS hm] at h
    exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

end IGBlueprint.Lib.N36_2Fin
