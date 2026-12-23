import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Node 46.3, `ReadStep`: two paths which fill a line

`inj_of_loc`: a continuous function which is injective near each inner time is injective. **`two_fill`**: if two paths from one point fill the image of an
embedded line and are injective near each time, then they are injective, they meet at the start only, and near each point of one of them the line is a
piece of this path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N46_3Fin.RdX

/-- Injective near a time. -/
def Lnj {X : Type*} (a : ℝ → X) (t : ℝ) : Prop := ∃ d > 0, InjOn a (Icc (t - d) (t + d))

/-- An injective continuous function has no local extremum. -/
theorem no_extr {g : ℝ → ℝ} {c : ℝ} (hg : ∀ᶠ t in 𝓝 c, ContinuousAt g t) (hl : Lnj g c) : ¬ IsLocalMax g c := fun hm => by
  obtain ⟨d, hd, hi⟩ := hl
  obtain ⟨e, he, h1⟩ := Metric.eventually_nhds_iff.1 (hg.and hm)
  set m := min d (e / 2) with hmd
  have m0 : 0 < m := lt_min hd (half_pos he)
  have m1 : m ≤ d := min_le_left _ _
  have m2 : m < e := (min_le_right _ _).trans_lt (by linarith)
  have h2 : ∀ t ∈ Icc (c - m) (c + m), ContinuousAt g t ∧ g t ≤ g c := fun t ht => h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hin : ∀ t ∈ Icc (c - m) (c + m), t ∈ Icc (c - d) (c + d) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : c ∈ Icc (c - m) (c + m) := ⟨by linarith, by linarith⟩
  have ha : c - m ∈ Icc (c - m) (c + m) := ⟨le_rfl, by linarith⟩
  have hb : c + m ∈ Icc (c - m) (c + m) := ⟨by linarith, le_rfl⟩
  have cL : ContinuousOn g (Icc (c - m) c) := fun t ht => (h2 t ⟨ht.1, by linarith [ht.2]⟩).1.continuousWithinAt
  have cR : ContinuousOn g (Icc c (c + m)) := fun t ht => (h2 t ⟨by linarith [ht.1], ht.2⟩).1.continuousWithinAt
  have la : g (c - m) < g c := lt_of_le_of_ne (h2 _ ha).2 fun h => by have := hi (hin _ ha) (hin _ hc) h; linarith
  have lb : g (c + m) < g c := lt_of_le_of_ne (h2 _ hb).2 fun h => by have := hi (hin _ hb) (hin _ hc) h; linarith
  rcases le_total (g (c - m)) (g (c + m)) with h | h
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith) cL (show g (c + m) ∈ Icc (g (c - m)) (g c) from ⟨h, lb.le⟩)
    have := hi (hin t ⟨ht.1, by linarith [ht.2]⟩) (hin _ hb) e
    linarith [ht.2]
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (by linarith) cR (show g (c - m) ∈ Icc (g (c + m)) (g c) from ⟨h, la.le⟩)
    have := hi (hin t ⟨by linarith [ht.1], ht.2⟩) (hin _ ha) e
    linarith [ht.1]

theorem inj_of_loc {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0)) (hl : ∀ t > 0, Lnj g t) : InjOn g (Ici 0) := by
  have key : ∀ s ≥ 0, ∀ t, s < t → g s ≠ g t := fun s hs t hst e => by
    obtain ⟨c, hcI, hx⟩ := exists_isLocalExtr_Ioo hst (hc.mono fun x hx => (hs.trans hx.1 : (0 : ℝ) ≤ x)) e
    have hc0 : 0 < c := hs.trans_lt hcI.1
    have hg : ∀ᶠ t in 𝓝 c, ContinuousAt g t := by
      filter_upwards [Ioi_mem_nhds hc0] with t ht using hc.continuousAt (Ici_mem_nhds ht)
    rcases hx with h | h
    · refine no_extr (g := fun t => -g t) (hg.mono fun t ht => ht.neg) ?_ h.neg
      obtain ⟨d, hd, hi⟩ := hl c hc0
      exact ⟨d, hd, fun x hx y hy e => hi hx hy (neg_injective e)⟩
    · exact no_extr hg (hl c hc0) h
  intro s hs t ht e
  rcases lt_trichotomy s t with h | h | h
  · exact absurd e (key s hs t h)
  · exact h
  · exact absurd e.symm (key t ht s h)

theorem mono_or {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0)) (hi : InjOn g (Ici 0)) : StrictMonoOn g (Ici 0) ∨ StrictAntiOn g (Ici 0) := by
  have h1 : Continuous fun t : ℝ≥0 => g t := hc.comp_continuous NNReal.continuous_coe fun t => t.2
  have h2 : Function.Injective fun t : ℝ≥0 => g t := fun s t e => NNReal.coe_injective (hi s.2 t.2 e)
  exact (h1.strictMono_of_inj h2).imp (fun h s hs t ht hst => h (show (⟨s, hs⟩ : ℝ≥0) < ⟨t, ht⟩ from hst))
    fun h s hs t ht hst => h (show (⟨s, hs⟩ : ℝ≥0) < ⟨t, ht⟩ from hst)

/-- Near an inner value all values are values at near times. -/
theorem near_val {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0)) (hm : StrictMonoOn g (Ici 0) ∨ StrictAntiOn g (Ici 0)) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (g s), y ∈ g '' Ioo (s - ε) (s + ε) := by
  set m := min (s / 2) (ε / 2) with hmd
  have m0 : 0 < m := lt_min (half_pos hs) (half_pos hε)
  have m1 : m ≤ s / 2 := min_le_left _ _
  have m2 : m ≤ ε / 2 := min_le_right _ _
  have h0 : ∀ t, s - m ≤ t → t ∈ Ici (0 : ℝ) := fun t ht => by show 0 ≤ t; linarith
  have hc' : ContinuousOn g (Icc (s - m) (s + m)) := hc.mono fun t ht => h0 t ht.1
  have hsub : g '' Icc (s - m) (s + m) ⊆ g '' Ioo (s - ε) (s + ε) := image_mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases hm with hm | hm
  · filter_upwards [Ioo_mem_nhds (hm (h0 _ le_rfl) (h0 s (by linarith)) (by linarith)) (hm (h0 s (by linarith)) (h0 (s + m) (by linarith)) (by linarith))] with y hy
    exact hsub (intermediate_value_Icc (by linarith) hc' ⟨hy.1.le, hy.2.le⟩)
  · filter_upwards [Ioo_mem_nhds (hm (h0 s (by linarith)) (h0 (s + m) (by linarith)) (by linarith)) (hm (h0 _ le_rfl) (h0 s (by linarith)) (by linarith))] with y hy
    exact hsub (intermediate_value_Icc' (by linarith) hc' ⟨hy.1.le, hy.2.le⟩)

/-- What is known about two paths which fill a line. -/
structure Fill (F : Set ℂ) (a b : ℝ → ℂ) : Prop where
  inj : InjOn a (Ici 0)
  dis : ∀ t > 0, ∀ s ≥ 0, a t ≠ b s
  near : ∀ s > 0, ∀ ε > 0, ∀ᶠ z in 𝓝 (a s), z ∈ F → z ∈ a '' Ioo (s - ε) (s + ε)

/-- **Two paths which fill a line.** -/
theorem two_fill {Ψ : ℝ → ℂ} (hΨ : IsEmbedding Ψ) {a b : ℝ → ℂ} (ca : ContinuousOn a (Ici 0)) (cb : ContinuousOn b (Ici 0)) (h0 : a 0 = b 0)
    (ma : ∀ t ≥ 0, a t ∈ range Ψ) (mb : ∀ t ≥ 0, b t ∈ range Ψ) (hF : range Ψ ⊆ a '' Ici 0 ∪ b '' Ici 0) (la : ∀ t > 0, Lnj a t) (lb : ∀ t > 0, Lnj b t) :
    Fill (range Ψ) a b := by
  have lft : ∀ {a : ℝ → ℂ}, ContinuousOn a (Ici 0) → (∀ t ≥ 0, a t ∈ range Ψ) → (∀ t > 0, Lnj a t) → ∃ g : ℝ → ℝ, (∀ t ≥ 0, Ψ (g t) = a t) ∧
      ContinuousOn g (Ici 0) ∧ InjOn g (Ici 0) := fun {a} ca ma la => by
    have h1 : ∀ t, ∃ y, 0 ≤ t → Ψ y = a t := fun t => by
      by_cases ht : 0 ≤ t
      · obtain ⟨y, hy⟩ := ma t ht; exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose g hg using h1
    have hgc : ContinuousOn g (Ici 0) := by
      rw [hΨ.continuousOn_iff]
      exact ca.congr fun t ht => hg t ht
    refine ⟨g, hg, hgc, inj_of_loc hgc fun t ht => ?_⟩
    obtain ⟨d, hd, hi⟩ := la t ht
    have hmin : 0 < min d t := lt_min hd ht
    refine ⟨min d t, hmin, fun x hx y hy e => hi ⟨by linarith [hx.1, min_le_left d t], by linarith [hx.2, min_le_left d t]⟩
      ⟨by linarith [hy.1, min_le_left d t], by linarith [hy.2, min_le_left d t]⟩ ?_⟩
    rw [← hg x (by linarith [hx.1, min_le_right d t]), ← hg y (by linarith [hy.1, min_le_right d t]), e]
  obtain ⟨g, g1, g2, g3⟩ := lft ca ma la
  obtain ⟨k, k1, k2, k3⟩ := lft cb mb lb
  have e0 : g 0 = k 0 := hΨ.injective (by rw [g1 0 le_rfl, k1 0 le_rfl, h0])
  have cov : ∀ y, y ∈ g '' Ici 0 ∪ k '' Ici 0 := fun y => by
    rcases hF ⟨y, rfl⟩ with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · exact .inl ⟨t, ht, hΨ.injective (by rw [g1 t ht, e])⟩
    · exact .inr ⟨t, ht, hΨ.injective (by rw [k1 t ht, e])⟩
  have hg := mono_or g2 g3
  have hk := mono_or k2 k3
  have z0 : (0 : ℝ) ∈ Ici (0 : ℝ) := self_mem_Ici
  have hne : ∀ t > 0, ∀ s ≥ 0, g t ≠ k s := fun t ht s hs e => by
    have ht0 : t ∈ Ici (0 : ℝ) := le_of_lt ht
    rcases hg with hg | hg <;> rcases hk with hk | hk
    · rcases cov (g 0 - 1) with ⟨r, hr, e'⟩ | ⟨r, hr, e'⟩
      · linarith [hg.monotoneOn z0 hr hr]
      · linarith [hk.monotoneOn z0 hr hr]
    · linarith [hg z0 ht0 ht, hk.antitoneOn z0 hs hs]
    · linarith [hg z0 ht0 ht, hk.monotoneOn z0 hs hs]
    · rcases cov (g 0 + 1) with ⟨r, hr, e'⟩ | ⟨r, hr, e'⟩
      · linarith [hg.antitoneOn z0 hr hr]
      · linarith [hk.antitoneOn z0 hr hr]
  refine ⟨fun s hs t ht e => g3 hs ht (hΨ.injective (by rw [g1 s hs, g1 t ht, e])), fun t ht s hs e => hne t ht s hs (hΨ.injective (by rw [g1 t (le_of_lt ht), k1 s hs, e])),
    fun s hs ε hε => ?_⟩
  have hmin : 0 < min ε s := lt_min hε hs
  have h2 := near_val g2 hg hs hmin
  rw [← g1 s hs.le]
  have h3 : ∀ᶠ z in 𝓝 (Ψ (g s)), ∀ y, Ψ y = z → y ∈ g '' Ioo (s - min ε s) (s + min ε s) := by
    rw [hΨ.nhds_eq_comap] at h2
    exact Filter.eventually_comap.1 h2
  filter_upwards [h3] with z hz ⟨y, hy⟩
  obtain ⟨t, ht, rfl⟩ := hz y hy
  exact ⟨t, ⟨by linarith [ht.1, min_le_left ε s], by linarith [ht.2, min_le_left ε s]⟩, by rw [← g1 t (by linarith [ht.1, min_le_right ε s]), hy]⟩

end IGBlueprint.Lib.N46_3Fin.RdX
