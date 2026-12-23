import IGBlueprint.Lib.N14_1FinTrcLstOut
import IGBlueprint.Lib.N14_1FinTrcChnDefs

/-!
# The chart of the outer side of two crosscuts, one on each ray

`Two K lo hi φ g` is `Out` for two disjoint crosscuts, one with its ends on the left ray and one with its ends on the right ray.
`exists_two`: such a chart exists. It is the outer chart of the left crosscut after the outer chart of the preimage of the right one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLst
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N14_1FinTrcFwd (half_cases real_closed real_not)
open IGBlueprint.Lib.N9_3Fin (Cht)

local notation "I" => unitInterval

/-- The chart of the outer side of two crosscuts. -/
structure Two (K : Side → Set Sph) (lo hi : Side → ℝ) (φ : SphereMap) (g : ℝ → ℝ) : Prop where
  cht : Cht φ
  zero : φ (pt 0) = pt 0
  top : φ pole = pole
  mono : Monotone g
  org : g 0 = 0
  eq : ∀ y, (∀ j, y ∉ Ioo (lo j) (hi j)) → φ (realPt (g y)) = realPt y
  pin : ∀ j, ∀ y ∈ Ioo (lo j) (hi j), φ (realPt (g y)) ∈ K j ∩ half
  real : ∀ x, (∀ j, x ∉ Ioo (g (lo j)) (g (hi j))) → ∃ y, (∀ j, y ∉ Ioo (lo j) (hi j)) ∧ φ (realPt x) = realPt y
  cut : ∀ j, ∀ x ∈ Ioo (g (lo j)) (g (hi j)), φ (realPt x) ∈ K j ∩ half
  off : ∀ j, Disjoint (φ '' half) (K j)
  miss : ∀ j, ∀ y ∈ Ioo (lo j) (hi j), realPt y ∉ φ '' closure half
  stay : ∀ S : Set Sph, IsPreconnected S → S ⊆ closure half → (∀ j, Disjoint S (K j)) → (S ∩ φ '' closure half).Nonempty → S ⊆ φ '' closure half

theorem Out.lt {K : Set Sph} {lo hi : ℝ} {ψ : SphereMap} {g : ℝ → ℝ} (h : Out K lo hi ψ g) {y y' : ℝ} (hy : y ∉ Ioo lo hi) (hy' : y' ∉ Ioo lo hi)
    (hlt : y < y') : g y < g y' := lt_of_le_of_ne (h.mono hlt.le) fun e => hlt.ne (real_inj ((h.eq y hy).symm.trans ((congrArg (fun z => ψ (realPt z)) e).trans (h.eq y' hy'))))

theorem _root_.IGBlueprint.Lib.N14_1FinTrc.Sct.nonneg {j : Side} {κ : ℝ → ℂ} {b c t : ℝ} (h : Sct j κ b c) (ht : t ∈ I) : 0 ≤ (κ t).im := by
  rcases ht.1.eq_or_lt with rfl | h1
  · rw [h.zero]; simp
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [h.one]; simp
  · exact (h.up t ⟨h1, h2⟩).le

theorem sct_left {κ : ℝ → ℂ} {b c : ℝ} (h : Sct .left κ b c) : b < c ∧ c < 0 := by
  have h1 : 0 < (-1 : ℝ) * b := h.out
  have h2 : 0 < (-1 : ℝ) * c := h.inn
  have h3 := h.lt
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h3
  constructor <;> linarith

theorem sct_right {κ : ℝ → ℂ} {b c : ℝ} (h : Sct .right κ b c) : 0 < c ∧ c < b := by
  have h1 : 0 < (1 : ℝ) * b := h.out
  have h2 : 0 < (1 : ℝ) * c := h.inn
  have h3 := h.lt
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
  constructor <;> linarith

/-- A point of the closed half plane which the chart puts in the half plane off the cut is in the half plane. -/
theorem Out.pre {K : Set Sph} {lo hi : ℝ} {ψ : SphereMap} {g : ℝ → ℝ} (h : Out K lo hi ψ g) {q : Sph} (hq : q ∈ closure half) (h1 : ψ q ∈ half)
    (h2 : ψ q ∉ K) : q ∈ half := by
  rcases half_cases hq with h3 | rfl | ⟨x, rfl⟩
  · exact h3
  · rw [h.top] at h1; exact absurd h1 N14_1FinTrcFwd.pole_not
  · by_cases hx : x ∈ Ioo (g lo) (g hi)
    · exact absurd (h.cut x hx).1 h2
    · obtain ⟨y, _, e⟩ := h.real x hx
      rw [e] at h1; exact absurd h1 (real_not y)

theorem exists_two {κ : Side → ℝ → ℂ} {b c : Side → ℝ} (h : ∀ j, Sct j (κ j) (b j) (c j)) (hd : Disjoint (κ .left '' I) (κ .right '' I)) :
    ∃ φ g, Two (fun j => pt '' (κ j '' I)) (fun j => min (b j) (c j)) (fun j => max (b j) (c j)) φ g := by
  have hL := sct_left (h .left)
  have hR := sct_right (h .right)
  obtain ⟨ψ, g, O⟩ := exists_out (h .left).cont (h .left).inj (h .left).zero (h .left).one (h .left).up (.inr hL)
  rw [min_eq_left hL.1.le, max_eq_right hL.1.le] at O
  set KL := pt '' (κ .left '' I) with hKL
  set KR := pt '' (κ .right '' I) with hKR
  have hdK : Disjoint KR KL := ((disjoint_image_iff OnePoint.coe_injective).2 hd).symm
  have nn : ∀ {y : ℝ}, 0 ≤ y → y ∉ Ioo (b .left) (c .left) := fun hy hn => by linarith [hn.2, hL.2]
  have hc0 : 0 < g (c .right) := O.org ▸ O.lt (nn le_rfl) (nn hR.1.le) hR.1
  have hcb : g (c .right) < g (b .right) := O.lt (nn hR.1.le) (nn (hR.1.trans hR.2).le) hR.2
  -- the right crosscut in the chart of the left one
  have hKc : KR ⊆ closure half := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact N6_1.pt_mem_closure_half' ((h .right).nonneg ht)
  have hKi : KR ⊆ ψ '' closure half := by
    refine O.stay KR ((isPreconnected_Icc.image _ (h .right).cont).image _ OnePoint.continuous_coe.continuousOn) hKc hdK
      ⟨realPt (b .right), ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, (h .right).zero⟩, rfl⟩, _, real_closed _, O.eq _ (nn (hR.1.trans hR.2).le)⟩
  set q : ℝ → Sph := fun t => inv ψ (pt (κ .right t)) with hq
  have hqs : ∀ t ∈ I, q t ∈ closure half ∧ ψ (q t) = pt (κ .right t) := fun t ht => inv_spec (hKi ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
  have hqp : ∀ t ∈ I, q t ≠ pole := fun t ht e => by
    have := (hqs t ht).2; rw [e, O.top] at this; exact OnePoint.coe_ne_infty _ this.symm
  set κ' : ℝ → ℂ := fun t => value (q t) with hκ
  have pκ : ∀ t ∈ I, pt (κ' t) = q t := fun t ht => N17_2Chart.pt_value (hqp t ht)
  have hqc : ContinuousOn q I := (inv_cont O.cht).comp (OnePoint.continuous_coe.comp_continuousOn (h .right).cont)
    fun t ht => hKi ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have c0 : ContinuousOn κ' I := fun t ht => (N4_5.continuousAt_value (hqp t ht)).comp_continuousWithinAt (hqc t ht)
  have c1 : InjOn κ' I := fun t ht r hr e => by
    have e1 := congrArg pt e
    rw [pκ t ht, pκ r hr] at e1
    have e2 := congrArg ψ e1
    rw [(hqs t ht).2, (hqs r hr).2] at e2
    exact (h .right).inj ht hr (OnePoint.coe_injective e2)
  have ce : ∀ t ∈ I, ∀ y : ℝ, 0 ≤ y → κ .right t = y → κ' t = g y := fun t ht y hy e => by
    refine OnePoint.coe_injective (?_ : pt _ = realPt _)
    rw [pκ t ht]
    refine O.cht.inj (hqs t ht).1 (real_closed _) ?_
    rw [(hqs t ht).2, O.eq y (nn hy), e]; rfl
  have c4 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ' t).im := fun t ht => by
    have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    have e := (hqs t ht').2
    have h1 := O.pre (hqs t ht').1 (by rw [e]; exact ⟨_, (h .right).up t ht, rfl⟩)
      (by rw [e]; exact disjoint_left.1 hdK ⟨_, ⟨t, ht', rfl⟩, rfl⟩)
    rw [← pκ t ht'] at h1
    exact N17_2Chart.mem_half.1 h1
  obtain ⟨χ, f, P⟩ := exists_out c0 c1 (ce 0 ⟨le_rfl, zero_le_one⟩ _ (hR.1.trans hR.2).le (h .right).zero)
    (ce 1 ⟨zero_le_one, le_rfl⟩ _ hR.1.le (h .right).one) c4 (.inl ⟨hc0, hcb⟩)
  rw [min_eq_right hcb.le, max_eq_left hcb.le] at P
  set K' := pt '' (κ' '' I) with hK'
  have KK : ∀ {p : Sph}, p ∈ K' → ψ p ∈ KR := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [pκ t ht, (hqs t ht).2]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have KK' : ∀ {p : Sph}, p ∈ closure half → ψ p ∈ KR → p ∈ K' := by
    rintro p hp ⟨_, ⟨t, ht, rfl⟩, e⟩
    rw [← (hqs t ht).2] at e
    rw [← O.cht.inj (hqs t ht).1 hp e, ← pκ t ht]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have np : ∀ {y : ℝ}, y ≤ 0 → y ∉ Ioo (g (c .right)) (g (b .right)) := fun hy hn => by linarith [hn.1]
  have gn : ∀ {y : ℝ}, y ≤ 0 → g y ≤ 0 := fun hy => (O.mono hy).trans O.org.le
  have fn : ∀ {y : ℝ}, y ≤ 0 → f y ≤ 0 := fun hy => (P.mono hy).trans P.org.le
  have f0 : 0 < f (g (c .right)) := P.org ▸ P.lt (np le_rfl) (fun hn => lt_irrefl _ hn.1) hc0
  have nb : b .left ∉ Ioo (b .left) (c .left) := fun hn => lt_irrefl _ hn.1
  have nc : c .left ∉ Ioo (b .left) (c .left) := fun hn => lt_irrefl _ hn.2
  have gR : ∀ {y : ℝ}, (y ∈ Ioo (c .right) (b .right) → g y ∈ Ioo (g (c .right)) (g (b .right))) ∧
      (y ∉ Ioo (c .right) (b .right) → g y ∉ Ioo (g (c .right)) (g (b .right))) := fun {y} =>
    ⟨fun hy => ⟨O.lt (nn hR.1.le) (nn (hR.1.trans hy.1).le) hy.1, O.lt (nn (hR.1.trans hy.1).le) (nn (hR.1.trans hR.2).le) hy.2⟩,
      fun hy hn => hy ⟨not_le.1 fun hle => absurd (O.mono hle) (not_le.2 hn.1), not_le.1 fun hle => absurd (O.mono hle) (not_le.2 hn.2)⟩⟩
  -- the left interval in the second chart
  have fL : ∀ {x : ℝ}, x ∉ Ioo (f (g (c .right))) (f (g (b .right))) → ∀ {y : ℝ}, y ∉ Ioo (g (c .right)) (g (b .right)) → χ (realPt x) = realPt y →
      f y = x := fun {x} _ {y} hy e => real_inj (P.cht.inj (real_closed _) (real_closed _) ((P.eq y hy).trans e.symm))
  have elo : ∀ j : Side, (fun j => min (b j) (c j)) j = j.select (b .left) (c .right) := by
    intro j; cases j
    · exact min_eq_left hL.1.le
    · exact min_eq_right hR.2.le
  have ehi : ∀ j : Side, (fun j => max (b j) (c j)) j = j.select (c .left) (b .right) := by
    intro j; cases j
    · exact max_eq_right hL.1.le
    · exact max_eq_left hR.2.le
  rw [funext elo, funext ehi]
  refine ⟨ψ ∘ χ, f ∘ g, ⟨O.cht.comp P.cht, ?_, ?_, P.mono.comp O.mono, ?_, fun y hy => ?_, fun j y hy => ?_, fun x hx => ?_, fun j x hx => ?_, fun j => ?_,
    fun j y hy => ?_, fun S hS hSc hSd hn => ?_⟩⟩
  · show ψ (χ (pt 0)) = _; rw [P.zero, O.zero]
  · show ψ (χ pole) = _; rw [P.top, O.top]
  · show f (g 0) = 0; rw [O.org, P.org]
  · show ψ (χ (realPt (f (g y)))) = _
    rw [P.eq _ (gR.2 (hy .right)), O.eq y (hy .left)]
  · show ψ (χ (realPt (f (g y)))) ∈ _
    cases j
    · have hy' : y ∈ Ioo (b .left) (c .left) := hy
      rw [P.eq _ (np (gn (hy'.2.trans hL.2).le))]; exact O.pin y hy'
    · have h1 := P.pin _ (gR.1 hy)
      exact ⟨KK h1.1, O.cht.up h1.2⟩
  · have hxl : x ∉ Ioo (f (g (b .left))) (f (g (c .left))) := hx .left
    have hxr : x ∉ Ioo (f (g (c .right))) (f (g (b .right))) := hx .right
    obtain ⟨y, hy, e⟩ := P.real x hxr
    have e2 := fL hxr hy e
    obtain ⟨y', hy', e'⟩ := O.real y fun hn => by
      have h1 : y ≤ 0 := hn.2.le.trans (gn hL.2.le)
      exact hxl (e2 ▸ ⟨P.lt (np (gn (hL.1.trans hL.2).le)) (np h1) hn.1, P.lt (np h1) (np (gn hL.2.le)) hn.2⟩)
    refine ⟨y', fun j => ?_, by show ψ (χ (realPt x)) = _; rw [e, e']⟩
    cases j
    · exact hy'
    · intro hn
      have h1 : g y' = y := real_inj (O.cht.inj (real_closed _) (real_closed _) ((O.eq y' hy').trans e'.symm))
      exact hy (h1 ▸ gR.1 hn)
  · show ψ (χ (realPt x)) ∈ _
    cases j
    · have hx' : x ∈ Ioo (f (g (b .left))) (f (g (c .left))) := hx
      have hxr : x ∉ Ioo (f (g (c .right))) (f (g (b .right))) := fun hn => by
        have h1 := hx'.2.trans_le (fn (gn hL.2.le))
        linarith [hn.1]
      obtain ⟨y, hy, e⟩ := P.real x hxr
      have e2 := fL hxr hy e
      rw [e]
      refine O.cut y ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
      · exact absurd (P.mono hle) (not_le.2 (e2.symm ▸ hx'.1))
      · exact absurd (P.mono hle) (not_le.2 (e2.symm ▸ hx'.2))
    · have h1 := P.cut x hx
      exact ⟨KK h1.1, O.cht.up h1.2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h1
    cases j
    · exact disjoint_left.1 O.off ⟨χ p, P.cht.up hp, rfl⟩ h1
    · exact disjoint_left.1 P.off ⟨p, hp, rfl⟩ (KK' (P.cht.maps (subset_closure hp)) h1)
  · rintro ⟨p, hp, e⟩
    cases j
    · exact O.miss y hy ⟨χ p, P.cht.maps hp, e⟩
    · have hy' : y ∈ Ioo (c .right) (b .right) := hy
      refine P.miss _ (gR.1 hy') ⟨p, hp, O.cht.inj (P.cht.maps hp) (real_closed _) ?_⟩
      rw [O.eq y (nn (hR.1.trans hy'.1).le)]; exact e
  · obtain ⟨p, hp, ⟨r, hr, e⟩⟩ := hn
    have h1 : S ⊆ ψ '' closure half := O.stay S hS hSc (hSd .left) ⟨p, hp, χ r, P.cht.maps hr, e⟩
    have h2 : inv ψ '' S ⊆ χ '' closure half := by
      refine P.stay _ (back O.cht hS h1) ?_ (disjoint_left.2 ?_) ⟨inv ψ p, ⟨p, hp, rfl⟩, r, hr, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩; exact (inv_spec (h1 hz)).1
      · rintro _ ⟨z, hz, rfl⟩ h3
        have h4 := KK h3
        rw [(inv_spec (h1 hz)).2] at h4
        exact disjoint_left.1 (hSd .right) hz h4
      · rw [← e]; exact (inv_eq O.cht (P.cht.maps hr)).symm
    intro z hz
    obtain ⟨p', hp', e'⟩ := h2 ⟨z, hz, rfl⟩
    exact ⟨p', hp', by show ψ (χ p') = z; rw [e']; exact (inv_spec (h1 hz)).2⟩

end IGBlueprint.Lib.N14_1FinTrcLst
