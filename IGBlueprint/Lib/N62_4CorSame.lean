import IGBlueprint.Lib.N4_6BoundaryContinuation

/-! Two curves that follow each other from their starting points, each seen through its own chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_4Cor

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6ProperTail

/-- Up to the times `t` and `q` the curves `c` and `d` are the images under `Φ` and `Γ` of one directed
curve in `S`. The clock change is `e`. -/
def Same (Φ Γ : SphereMap) (S : Region) (c d : Curve) (e : ℝ → ℝ) (t q : ℝ) : Prop :=
  StrictMonoOn e (Icc 0 t) ∧ e '' Icc 0 t = Icc 0 q ∧
    ∀ τ ∈ Icc 0 t, ∃ p ∈ S, c.run τ = Φ p ∧ d.run (e τ) = Γ p

theorem image_Icc_of_strict {e : ℝ → ℝ} {a t b q : ℝ} (hm : StrictMonoOn e (Icc a t))
    (hi : e '' Icc a t = Icc b q) {s : ℝ} (hs : s ∈ Icc a t) : e '' Icc a s = Icc b (e s) := by
  have hes : e s ∈ Icc b q := hi ▸ mem_image_of_mem e hs
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Icc a t := ⟨hx.1, hx.2.trans hs.2⟩
    exact ⟨(hi ▸ mem_image_of_mem e hx' : e x ∈ Icc b q).1, hm.monotoneOn hx' hs hx.2⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ : y ∈ e '' Icc a t := hi ▸ ⟨hy.1, hy.2.trans hes.2⟩
    exact ⟨x, ⟨hx.1, (hm.le_iff_le hx hs).1 hy.2⟩, rfl⟩

theorem Same.mono {Φ Γ : SphereMap} {S : Region} {c d : Curve} {e : ℝ → ℝ} {t q s : ℝ}
    (h : Same Φ Γ S c d e t q) (hs : s ∈ Icc 0 t) : Same Φ Γ S c d e s (e s) :=
  ⟨h.1.mono (Icc_subset_Icc_right hs.2), image_Icc_of_strict h.1 h.2.1 hs,
    fun τ hτ => h.2.2 τ ⟨hτ.1, hτ.2.trans hs.2⟩⟩

theorem Same.zero {Φ Γ : SphereMap} {S : Region} {c d : Curve} {e : ℝ → ℝ} {t q : ℝ}
    (h : Same Φ Γ S c d e t q) (ht : 0 ≤ t) : e 0 = 0 ∧ e t = q ∧ 0 ≤ q := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hq : e 0 ∈ Icc 0 q := h.2.1 ▸ mem_image_of_mem e h0
  have hq0 : 0 ≤ q := hq.1.trans hq.2
  obtain ⟨x, hx, hx0⟩ : (0 : ℝ) ∈ e '' Icc 0 t := h.2.1 ▸ ⟨le_rfl, hq0⟩
  obtain ⟨y, hy, hyq⟩ : q ∈ e '' Icc 0 t := h.2.1 ▸ ⟨hq0, le_rfl⟩
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  refine ⟨le_antisymm (hx0 ▸ h.1.monotoneOn h0 hx hx.1) hq.1, le_antisymm ?_ ?_, hq0⟩
  · exact (h.2.1 ▸ mem_image_of_mem e ht' : e t ∈ Icc 0 q).2
  · exact hyq ▸ h.1.monotoneOn hy ht' hy.2

/-- The value of a raw curve at a real parameter. -/
def at' (p : RawCurve) (x : ℝ) : Sph := p (projIcc 0 1 zero_le_one x)

theorem ofRaw_phr {p : RawCurve} (hL : 0 < Curve.clock p 1) (x : ℝ) :
    (Curve.ofRaw p).run (phr p x) = at' p x := by
  unfold phr at'
  rw [N1_2.run_eq_rep]
  exact IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL _

theorem phr_strict {p : RawCurve} (hp : InjOn p {θ : unitInterval | θ < 1}) :
    StrictMonoOn (phr p) (Ico 0 1) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (monotone_phr p hxy.le) fun he => hxy.ne ?_
  have h := hp (show projIcc 0 1 zero_le_one x < 1 by
      rw [projIcc_of_mem zero_le_one ⟨hx.1, hx.2.le⟩]; exact hx.2)
    (show projIcc 0 1 zero_le_one y < 1 by
      rw [projIcc_of_mem zero_le_one ⟨hy.1, hy.2.le⟩]; exact hy.2)
    (IGBlueprint.Lib.N4_3Rep.eq_of_Phi_eq p (clock_pos_of_proper_inj hp) (Subtype.ext he))
  rw [projIcc_of_mem zero_le_one ⟨hx.1, hx.2.le⟩, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.le⟩] at h
  exact congrArg Subtype.val h

theorem phr_lt_one {p : RawCurve} (hp : InjOn p {θ : unitInterval | θ < 1}) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : phr p x < 1 := by
  have hy : (x + 1) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (phr_strict hp hx hy (by linarith [hx.2])).trans_le (phr_mem p _).2

/-- Two raw representatives of one curve, both injective before the end, differ by a clock change. -/
theorem clock_match {p p' : RawCurve} (he : Curve.ofRaw p = Curve.ofRaw p')
    (hp : InjOn p {θ : unitInterval | θ < 1}) (hp' : InjOn p' {θ : unitInterval | θ < 1}) :
    ∃ ε : ℝ → ℝ, StrictMonoOn ε (Ico 0 1) ∧ ∀ α ∈ Ico (0 : ℝ) 1, ε α < 1 ∧
      ε '' Icc 0 α = Icc 0 (ε α) ∧ at' p α = at' p' (ε α) := by
  have hL := clock_pos_of_proper_inj hp
  have hL' := clock_pos_of_proper_inj hp'
  have hsurj (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : ∃ x ∈ Icc (0 : ℝ) 1, phr p' x = y := by
    have := intermediate_value_Icc zero_le_one (continuous_phr p').continuousOn
    rw [phr_zero hL', phr_one hL'] at this
    exact this hy
  choose! ε hε hεe using fun x : ℝ => hsurj (phr p x) (phr_mem p x)
  have hlt (α : ℝ) (hα : α ∈ Ico (0 : ℝ) 1) : ε α < 1 := by
    refine lt_of_le_of_ne (hε α).2 fun h => ?_
    have h1 := hεe α
    rw [h, phr_one hL'] at h1
    exact (phr_lt_one hp hα).ne h1.symm
  have hmono : StrictMonoOn ε (Ico 0 1) := by
    intro x hx y hy hxy
    by_contra! hn
    have h := monotone_phr p' hn
    rw [hεe, hεe] at h
    exact h.not_gt (phr_strict hp hx hy hxy)
  refine ⟨ε, hmono, fun α hα => ⟨hlt α hα, ?_, ?_⟩⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hε x).1, hmono.monotoneOn ⟨hx.1, hx.2.trans_lt hα.2⟩ hα hx.2⟩
    · intro hy
      have hyI : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt (hlt α hα)⟩
      have h1 : phr p' y ∈ Icc (phr p 0) (phr p α) := by
        rw [phr_zero hL, ← hεe α]
        exact ⟨(phr_mem p' y).1, monotone_phr p' hy.2⟩
      obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hα.1 (continuous_phr p).continuousOn h1
      have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt hα.2⟩
      exact ⟨x, hx, (phr_strict hp').injOn ⟨(hε x).1, hlt x hxI⟩ hyI ((hεe x).trans hxe)⟩
  · rw [← ofRaw_phr hL, ← ofRaw_phr hL', hεe, he]

/-- Agreement up to `(t, q)` followed by equal pieces on `[t, D]` and `[q, Q]` gives agreement up to every
time before `D`. -/
theorem Same.glue {Φ Γ : SphereMap} {S : Region} {c d : Curve} {e : ℝ → ℝ} {t q D Q : ℝ}
    (h : Same Φ Γ S c d e t q) (ht : 0 ≤ t) (htD : t < D) (hqQ : q < Q)
    {p p' : RawCurve} (he : Curve.ofRaw p = Curve.ofRaw p')
    (hp : InjOn p {θ : unitInterval | θ < 1}) (hp' : InjOn p' {θ : unitInterval | θ < 1})
    {g : SphereMap}
    (hc : ∀ θ ∈ Icc (0 : ℝ) 1, g (at' p θ) ∈ S ∧ c.run (t + (D - t) * θ) = Φ (g (at' p θ)))
    (hd : ∀ θ ∈ Icc (0 : ℝ) 1, d.run (q + (Q - q) * θ) = Γ (g (at' p' θ)))
    {s : ℝ} (hs : s ∈ Ico t D) :
    ∃ e' q', q ≤ q' ∧ q' < Q ∧ Same Φ Γ S c d e' s q' := by
  obtain ⟨ε, hεm, hε⟩ := clock_match he hp hp'
  obtain ⟨-, het, hq0⟩ := h.zero ht
  have hDt : 0 < D - t := sub_pos.2 htD
  have hQq : 0 < Q - q := sub_pos.2 hqQ
  let r := fun τ : ℝ => (τ - t) / (D - t)
  have hr (τ : ℝ) (hτ : τ ∈ Icc t s) : r τ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hτ.1) hDt.le, (div_lt_one hDt).2 (by linarith [hτ.2, hs.2])⟩
  have hε0 : ε 0 = 0 := by
    have h0 := (hε 0 ⟨le_rfl, one_pos⟩).2.1
    rw [Icc_self, image_singleton] at h0
    exact (h0 ▸ (⟨le_rfl, by
      have : ε 0 ∈ Icc 0 (ε 0) := h0 ▸ mem_singleton _
      exact this.1⟩ : (0 : ℝ) ∈ Icc 0 (ε 0)) : (0 : ℝ) ∈ ({ε 0} : Set ℝ)).symm
  let e' := fun τ : ℝ => if τ ≤ t then e τ else q + (Q - q) * ε (r τ)
  have hrt : r t = 0 := by simp [r]
  have he1 (τ : ℝ) (hτ : τ ≤ t) : e' τ = e τ := ite_eq_left hτ
  have he2 (τ : ℝ) (hτ : t ≤ τ) : e' τ = q + (Q - q) * ε (r τ) := by
    rcases hτ.eq_or_lt with rfl | h'
    · rw [he1 _ le_rfl, het, hrt, hε0]; ring
    · exact ite_eq_right h'.not_ge
  have hrm {x y : ℝ} (hxy : x < y) : r x < r y := div_lt_div_of_pos_right (by linarith) hDt
  have hεs := hε _ (hr s ⟨hs.1, le_rfl⟩)
  have hεs0 : 0 ≤ ε (r s) := by
    rw [← hε0]
    exact hεm.monotoneOn ⟨le_rfl, one_pos⟩ (hr s ⟨hs.1, le_rfl⟩) (hr s ⟨hs.1, le_rfl⟩).1
  have hmono2 : StrictMonoOn e' (Icc t s) := by
    intro x hx y hy hxy
    rw [he2 x hx.1, he2 y hy.1]
    have := hεm (hr x hx) (hr y hy) (hrm hxy)
    nlinarith
  have hmono1 : StrictMonoOn e' (Icc 0 t) := h.1.congr fun τ hτ => (he1 τ hτ.2).symm
  have hmono : StrictMonoOn e' (Icc 0 s) := by
    rw [← Icc_union_Icc_eq_Icc ht hs.1]
    exact hmono1.union hmono2 (isGreatest_Icc ht) (isLeast_Icc hs.1)
  have hes : e' s = q + (Q - q) * ε (r s) := he2 s hs.1
  have hqs : q ≤ e' s := by rw [hes]; nlinarith
  refine ⟨e', e' s, hqs, by rw [hes]; nlinarith [hεs.1], hmono, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc ht hs.1, image_union, ← Icc_union_Icc_eq_Icc hq0 hqs]
    congr 1
    · rw [← h.2.1]
      exact image_congr fun τ hτ => he1 τ hτ.2
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, hmono2.monotoneOn hx ⟨hs.1, le_rfl⟩ hx.2⟩
        have := hmono2.monotoneOn ⟨le_rfl, hs.1⟩ hx hx.1
        rwa [he1 t le_rfl, het] at this
      · intro hy
        have h1 : (y - q) / (Q - q) ∈ Icc 0 (ε (r s)) := by
          refine ⟨div_nonneg (sub_nonneg.2 hy.1) hQq.le, (div_le_iff₀ hQq).2 ?_⟩
          have := hy.2
          rw [hes] at this
          linarith
        rw [← hεs.2.1] at h1
        obtain ⟨x, hx, hxe⟩ := h1
        have hxr : r (t + (D - t) * x) = x := by simp [r, hDt.ne']
        have hx1 : t ≤ t + (D - t) * x := by nlinarith [hx.1]
        refine ⟨t + (D - t) * x, ⟨hx1, ?_⟩, ?_⟩
        · have := hx.2
          simp only [r] at this
          have := (le_div_iff₀ hDt).1 this
          linarith
        · rw [he2 _ hx1, hxr, hxe, mul_div_cancel₀ _ hQq.ne']; ring
  · intro τ hτ
    rcases le_total τ t with hle | hle
    · rw [he1 τ hle]
      exact h.2.2 τ ⟨hτ.1, hle⟩
    · have hrτ := hr τ ⟨hle, hτ.2⟩
      have hετ := hε _ hrτ
      have h0 : 0 ≤ ε (r τ) := by
        rw [← hε0]; exact hεm.monotoneOn ⟨le_rfl, one_pos⟩ hrτ hrτ.1
      have h1 := hc (r τ) ⟨hrτ.1, hrτ.2.le⟩
      have h2 := hd (ε (r τ)) ⟨h0, hετ.1.le⟩
      rw [show t + (D - t) * r τ = τ by simp only [r]; rw [mul_div_cancel₀ _ hDt.ne']; ring] at h1
      exact ⟨_, h1.1, h1.2, by rw [he2 τ hle, h2, ← hετ.2.2]⟩

end IGBlueprint.Lib.N62_4Cor
