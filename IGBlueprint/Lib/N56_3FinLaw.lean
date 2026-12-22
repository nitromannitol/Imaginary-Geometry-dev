import IGBlueprint.Lib.N56_3FinFace
import IGBlueprint.Lib.N29_1Capacity

/-!
# Node 56.3, step 4: from the cells to the charts

`rimLaw`. From above: near a contact with an earlier contact in its cell the cell gives the bound. If a contact has no earlier
contact in its cell, all other contacts near it have one, so a neighbourhood has the right dimension as well. From below: a small
cell contains a contact at which the dimension is large, and this contact is a value of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

/-- A set which has dimension at most `D` near each of its points has dimension at most `D`. -/
theorem dimH_le_local {E : Set ℝ} {D : ℝ≥0∞} (h : ∀ x ∈ E, ∃ ρ > 0, dimH (E ∩ ball x ρ) ≤ D) : dimH E ≤ D := by
  by_contra h1
  obtain ⟨x, hx, h2⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH (not_le.1 h1)
  obtain ⟨ρ, hρ, h3⟩ := h x hx
  exact absurd h3 (not_le.2 (h2 _ (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ)))))

theorem re_mem {x y ρ : ℝ} (hy : |y - x| < ρ) : ((y : ℝ) : ℂ) ∈ Hc ∩ ball (x : ℂ) ρ :=
  ⟨by show 0 ≤ ((y : ℝ) : ℂ).im; simp, by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hy⟩

/-- On the real line a chart takes all values of the line near one of its values. -/
theorem chart_onto {a : ℝ → ℂ} (ha : ProperLine a) {f : ℂ → ℂ} {x s δx : ℝ} (hδx : 0 < δx)
    (f2 : ContinuousOn f (Hc ∩ ball (x : ℂ) δx)) (f3 : InjOn f (Hc ∩ ball (x : ℂ) δx))
    (f4 : ∀ y : ℝ, |y - x| < δx → f y ∈ range a) (hx : f x = a s) {I : Set ℝ} (hI : I ∈ 𝓝 x) :
    ∃ η > 0, ∀ r, |r - s| < η → ∃ y ∈ I, f y = a r := by
  obtain ⟨κ, hκ, hκI⟩ := Metric.mem_nhds_iff.1 hI
  set m := min κ δx / 2 with hm
  have hm0 : 0 < m := by have := lt_min hκ hδx; positivity
  have hm1 : m < κ := by have := min_le_left κ δx; have := lt_min hκ hδx; linarith
  have hm2 : m < δx := by have := min_le_right κ δx; have := lt_min hκ hδx; linarith
  have hsm : ∀ y ∈ Icc (x - m) (x + m), |y - x| ≤ m := fun y hy => abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set ω : ℝ → ℝ := fun y => Function.invFun a (f y) with hω
  have inv : ∀ r, Function.invFun a (a r) = r := Function.leftInverse_invFun ha.inj
  have hωa : ∀ y ∈ Icc (x - m) (x + m), a (ω y) = f y := fun y hy =>
    Function.invFun_eq (f4 y ((hsm y hy).trans_lt hm2))
  have hc : ContinuousOn ω (Icc (x - m) (x + m)) := by
    refine (N29_1.continuousOn_time ha).comp (f2.comp Complex.continuous_ofReal.continuousOn fun y hy => ?_) fun y hy => ?_
    · exact re_mem ((hsm y hy).trans_lt hm2)
    · exact f4 y ((hsm y hy).trans_lt hm2)
  have hi : InjOn ω (Icc (x - m) (x + m)) := fun y hy z hz h => by
    have h1 : f y = f z := by rw [← hωa y hy, ← hωa z hz, h]
    exact Complex.ofReal_injective (f3 (re_mem ((hsm y hy).trans_lt hm2)) (re_mem ((hsm z hz).trans_lt hm2)) h1)
  have i0 : x ∈ Icc (x - m) (x + m) := ⟨by linarith, by linarith⟩
  have i1 : x - m ∈ Icc (x - m) (x + m) := ⟨le_rfl, by linarith⟩
  have i2 : x + m ∈ Icc (x - m) (x + m) := ⟨by linarith, le_rfl⟩
  have hxs : ω x = s := by show Function.invFun a (f x) = s; rw [hx, inv]
  have hnh : uIcc (ω (x - m)) (ω (x + m)) ∈ 𝓝 s := by
    rw [← hxs]
    rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hi with h | h
    · have h1 := h i1 i0 (by linarith)
      have h2 := h i0 i2 (by linarith)
      rw [uIcc_of_le (h1.trans h2).le]; exact Icc_mem_nhds h1 h2
    · have h1 := h i1 i0 (by linarith)
      have h2 := h i0 i2 (by linarith)
      rw [uIcc_of_ge (h2.trans h1).le]; exact Icc_mem_nhds h2 h1
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 hnh
  have hle : x - m ≤ x + m := by linarith
  refine ⟨η, hη, fun r hr => ?_⟩
  have h1 := intermediate_value_uIcc (f := ω) (a := x - m) (b := x + m) (by rw [uIcc_of_le hle]; exact hc)
    (hsub (show r ∈ ball s η from hr))
  obtain ⟨y, hy, he⟩ := h1
  rw [uIcc_of_le hle] at hy
  exact ⟨y, hκI ((hsm y hy).trans_lt hm1), by rw [← hωa y hy, he]⟩

/-- **Step 4.** -/
theorem rimLaw : RimLaw := by
  intro D a b S S' ha hb hS hbS hcell I J hI hJ f hf
  set E : Set ℝ := {x ∈ I | f x ∈ b '' J} with hE
  -- a contact with an earlier contact in its cell
  have later : ∀ {s t δ c d C V φ s₀ s₁ t₀ t₁ τ σ}, RimCell D a b s t δ c d C V φ s₀ s₁ t₀ t₁ τ σ →
      ∀ r ∈ Ioo s₀ s₁, ∀ r' ∈ Ioo t₀ t₁, a r = b r' → (∃ u ∈ Ioo s₀ s₁, ∃ u' ∈ Ioo t₀ t₁, a u = b u' ∧ u < r) →
        ∀ x ∈ I, f x = a r → ∃ ρ > 0, dimH (E ∩ ball x ρ) ≤ D := by
    intro s t δ c d C V φ s₀ s₁ t₀ t₁ τ σ K r hr r' hr' hab hu x hxI hx
    obtain ⟨δx, hδx, f1, f2, f3, f4, f5⟩ := hf x hxI
    obtain ⟨δ₂, hδ₂, hface⟩ := K.faces ha hb hS hbS hr hr' hab hδx f1 f2 f3 f4 f5 hx
    obtain ⟨δ₀, hδ₀, hle⟩ := K.le r hr r' hr' hab hu
    have h0 := lt_min hδ₂ hδ₀
    have q1 : min δ₂ δ₀ / 2 < δ₂ := by have := min_le_left δ₂ δ₀; linarith
    have q2 : min δ₂ δ₀ / 2 < δ₀ := by have := min_le_right δ₂ δ₀; linarith
    obtain ⟨ε, hε, h1⟩ := hle (min δ₂ δ₀ / 2) (by linarith) q2
    obtain ⟨ρ, hρ, -, M, q, hF, -, h2, -⟩ := hface (min δ₂ δ₀ / 2) (by linarith) q1 ε hε 1 one_pos
    refine ⟨ρ, hρ, (dimH_mono ?_).trans (h1 M q x ρ hF)⟩
    rintro y ⟨⟨-, u, -, hu⟩, hy⟩
    exact h2 y hy u hu
  have hup : dimH E ≤ D := by
    refine dimH_le_local fun x hx => ?_
    obtain ⟨hxI, t, -, ht⟩ := id hx
    obtain ⟨δx, hδx, f1, f2, f3, f4, f5⟩ := hf x hxI
    obtain ⟨s, hs⟩ := f4 x (by rw [sub_self, abs_zero]; exact hδx)
    have hst : a s = b t := hs.trans ht.symm
    obtain ⟨c, d, C, V, φ, s₀, s₁, t₀, t₁, τ, σ, K⟩ := hcell s t hst 1 one_pos
    have is : s ∈ Ioo s₀ s₁ := ⟨K.s₀s, K.ss₁⟩
    have it : t ∈ Ioo t₀ t₁ := ⟨K.t₀t, K.tt₁⟩
    by_cases hu : ∃ u ∈ Ioo s₀ s₁, ∃ u' ∈ Ioo t₀ t₁, a u = b u' ∧ u < s
    · exact later K s is t it hst hu x hxI hs.symm
    -- the first contact of the cell
    obtain ⟨Q₁, hQ₁, k1⟩ := line_near ha (Ioo_mem_nhds K.s₀s K.ss₁)
    obtain ⟨Q₂, hQ₂, k2⟩ := line_near hb (Ioo_mem_nhds K.t₀t K.tt₁)
    have hU : Q₁ ∩ Q₂ ∈ 𝓝 (f x) := by
      refine inter_mem ?_ ?_
      · rw [← hs]; exact hQ₁
      · rw [← ht]; exact hQ₂
    obtain ⟨ρ₁, hρ₁, hnear⟩ := Metric.mem_nhdsWithin_iff.1 (f2 _ (re_mem (by rw [sub_self, abs_zero]; exact hδx)) hU)
    set ρ := min ρ₁ δx with hρ
    have hρ0 : 0 < ρ := lt_min hρ₁ hδx
    refine ⟨ρ, hρ0, ?_⟩
    have hsplit : E ∩ ball x ρ ⊆ {x} ∪ (E ∩ ball x ρ) \ {x} := fun y hy => by
      by_cases h : y = x
      exacts [Or.inl h, Or.inr ⟨hy, h⟩]
    refine (dimH_mono hsplit).trans ?_
    rw [dimH_union, dimH_singleton, max_eq_right zero_le]
    refine dimH_le_local fun y hy => ?_
    obtain ⟨⟨⟨hyI, r', -, hr'⟩, hyρ⟩, hyx⟩ := id hy
    have hyρ' : |y - x| < ρ := hyρ
    have hyδ := hyρ'.trans_le (min_le_right ρ₁ δx)
    obtain ⟨r, hr⟩ := f4 y hyδ
    have h1 : f y ∈ Q₁ ∩ Q₂ := hnear ⟨(re_mem (hyρ'.trans_le (min_le_left ρ₁ δx))).2, re_mem hyδ⟩
    have ir : r ∈ Ioo s₀ s₁ := k1 r (by rw [hr]; exact h1.1)
    have ir' : r' ∈ Ioo t₀ t₁ := k2 r' (by rw [hr']; exact h1.2)
    have hrr : a r = b r' := hr.trans hr'.symm
    have hsr : s < r := by
      rcases lt_trichotomy s r with h | h | h
      · exact h
      · refine absurd (Complex.ofReal_injective (f3 (re_mem hyδ) (re_mem (by rw [sub_self, abs_zero]; exact hδx)) ?_)) hyx
        rw [← hr, ← hs, h]
      · exact absurd ⟨r, ir, r', ir', hrr, h⟩ hu
    obtain ⟨ρ', hρ', h2⟩ := later K r ir r' ir' hrr ⟨s, is, t, it, hst, hsr⟩ y hyI hr.symm
    exact ⟨ρ', hρ', (dimH_mono (inter_subset_inter_left _ fun z hz => hz.1.1)).trans h2⟩
  refine ⟨hup, ?_⟩
  rintro ⟨x, hxI, t, htJ, ht⟩
  refine le_antisymm hup (le_of_forall_lt fun D' hD' => ?_)
  obtain ⟨D₁, hD₁, hD₁'⟩ := exists_between hD'
  refine hD₁.trans_le ?_
  obtain ⟨δx, hδx, f1, f2, f3, f4, f5⟩ := hf x hxI
  obtain ⟨s, hs⟩ := f4 x (by rw [sub_self, abs_zero]; exact hδx)
  have hst : a s = b t := hs.trans ht.symm
  -- a small cell
  obtain ⟨η₁, hη₁, k1⟩ := chart_onto ha hδx f2 f3 f4 hs.symm (hI.mem_nhds hxI)
  obtain ⟨η₂, hη₂, k2⟩ := Metric.isOpen_iff.1 hJ t htJ
  obtain ⟨c, d, C, V, φ, s₀, s₁, t₀, t₁, τ, σ, K⟩ := hcell s t hst (min η₁ η₂) (lt_min hη₁ hη₂)
  have e1 := min_le_left η₁ η₂
  have e2 := min_le_right η₁ η₂
  obtain ⟨r, hr, r', hr', hab, δ₀, hδ₀, hge⟩ := K.ge D₁ hD₁'
  obtain ⟨y, hyI, hy⟩ := k1 r (abs_lt.2 ⟨by linarith [hr.1, K.s₀l], by linarith [hr.2, K.s₁l]⟩)
  -- the chart at the good contact
  obtain ⟨δy, hδy, g1, g2, g3, g4, g5⟩ := hf y hyI
  obtain ⟨δ₂, hδ₂, hface⟩ := K.faces ha hb hS hbS hr hr' hab hδy g1 g2 g3 g4 g5 hy
  have h0 := lt_min hδ₂ hδ₀
  have q1 : min δ₂ δ₀ / 2 < δ₂ := by have := min_le_left δ₂ δ₀; linarith
  have q2 : min δ₂ δ₀ / 2 < δ₀ := by have := min_le_right δ₂ δ₀; linarith
  obtain ⟨ε, hε, h1⟩ := hge (min δ₂ δ₀ / 2) (by linarith) q2
  obtain ⟨κ, hκ, hκI⟩ := Metric.isOpen_iff.1 hI y hyI
  obtain ⟨ρ, hρ, hρκ, M, q, hF, hq, -, h2⟩ := hface (min δ₂ δ₀ / 2) (by linarith) q1 ε hε κ hκ
  refine (h1 M q y ρ hF hq).trans (dimH_mono fun z hz => ?_)
  obtain ⟨u, hu, hbu⟩ := h2 z hz
  have hzy : |z - y| < ρ := hz.1
  refine ⟨hκI (show |z - y| < κ from hzy.trans_le hρκ), u, k2 (show |u - t| < η₂ from ?_), hbu⟩
  exact abs_lt.2 ⟨by linarith [hu.1, K.t₀l], by linarith [hu.2, K.t₁l]⟩

end IGBlueprint.Lib.N56_3Fin
