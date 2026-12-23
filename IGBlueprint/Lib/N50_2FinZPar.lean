import IGBlueprint.Lib.N50_2FinZLnk
import IGBlueprint.Lib.N31_6FinGeo

/-!
# Node 50.2, step `LastStep`: the lines of the two paths from `p`

`Nb 𝒱 e p A`: the path `A` from `p` is joined close to `p` to almost all rays `e w`. `Nb.lift`: its logarithm is a proper line, linked with the lines of
these rays. `Nb.below`: it is below its translate. `alt_pair`: the lines of two such paths alternate, if those of the rays alternate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N29_11Fin (line properLine line_deck)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_6Fin (exp_line)

variable {f h g : ℝ → ℂ} {a ζ p w : ℂ} {r₀ R : ℝ} {𝒱 : Ultrafilter ℂ} {e e' : ℂ → PlaneRay} {A B : ℝ → ℂ}

/-- The path `A` from `p` is joined to the rays from almost all points. -/
structure Nb (𝒱 : Ultrafilter ℂ) (e : ℂ → PlaneRay) (p : ℂ) (A : ℝ → ℂ) : Prop where
  cont : Continuous A
  bot : Tendsto A atBot (𝓝 p)
  top : Tendsto A atTop (Bornology.cobounded ℂ)
  ne : ∀ t, A t ≠ p
  lim : (𝒱 : Filter ℂ) ≤ 𝓝 p
  nice : ∀ᶠ w in (𝒱 : Filter ℂ), Nice (e w)
  join : ∀ ε > 0, ∀ᶠ w in (𝒱 : Filter ℂ), Joined A (pos (e w) w) (ball p ε)

/-- The logarithm of a path from `p`. -/
structure Lg (𝒱 : Ultrafilter ℂ) (e : ℂ → PlaneRay) (p : ℂ) (A f : ℝ → ℂ) : Prop where
  exp : ∀ t, Complex.exp (f t) = A t - p
  prop : ProperLine f
  link : ∀ r₀ R, (∀ t ≤ r₀, (f t).re < R) → ∀ᶠ w in (𝒱 : Filter ℂ), ∃ n, Lk f (line (e w) n) (p - w) r₀ R

theorem line_eq_deck (e : PlaneRay) (n : ℤ) : line e n = deck n ∘ line e 0 := funext fun t => line_deck e n t

theorem exists_left {f : ℝ → ℂ} (hf : ProperLine f) (R b : ℝ) : ∃ r₀ ≤ b, ∀ t ≤ r₀, (f t).re < R := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot R)
  exact ⟨min r b, min_le_right _ _, fun t ht => hr t (ht.trans (min_le_left _ _))⟩

theorem Nb.lift_of (N : Nb 𝒱 e p A) (hf : Continuous f) (he : ∀ t, Complex.exp (f t) = A t - p) : Lg 𝒱 e p A f := by
  have hre : ∀ t, (f t).re = Real.log ‖A t - p‖ := fun t => by rw [← he, Complex.norm_exp, Real.log_exp]
  have hlo : Tendsto (Complex.re ∘ f) atBot atBot := by
    have h1 : Tendsto (fun t => ‖A t - p‖) atBot (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (norm_pos_iff.2 (sub_ne_zero.2 (N.ne t))).ne'⟩
      have := (N.bot.sub_const p).norm
      rwa [sub_self, norm_zero] at this
    exact (Real.tendsto_log_nhdsNE_zero.comp h1).congr fun t => (hre t).symm
  have hhi : Tendsto (Complex.re ∘ f) atTop atTop := by
    have h1 : Tendsto (fun t => ‖A t - p‖) atTop atTop := by
      have h2 := tendsto_atTop_add_const_right _ (-‖p‖) (tendsto_norm_cobounded_atTop.comp N.top)
      refine tendsto_atTop_mono (fun t => ?_) h2
      have := norm_sub_norm_le (A t) p
      show ‖A t‖ + -‖p‖ ≤ _; linarith
    exact (Real.tendsto_log_atTop.comp h1).congr fun t => (hre t).symm
  have hlink : ∀ r₀ R, (∀ t ≤ r₀, (f t).re < R) → ∀ᶠ w in (𝒱 : Filter ℂ), ∃ n, Lk f (line (e w) n) (p - w) r₀ R := fun r₀ R h1 => by
    obtain ⟨ε, hε, H⟩ := exists_lk N.cont N.ne N.top hf he hlo h1
    filter_upwards [N.lim (ball_mem_nhds p hε), N.join ε hε, N.nice] with w h2 h3 h4
    obtain ⟨n, hn⟩ := H w (by rwa [mem_ball, dist_comm, dist_eq_norm] at h2) _ h3 (line (e w) 0) (properLine h4 0).cont fun s => by
      rw [← exp_line (v := w) h4 0 s]; ring
    exact ⟨n, by rw [line_eq_deck]; exact hn⟩
  refine ⟨he, ⟨hf, fun t t' h => ?_, hlo, hhi⟩, hlink⟩
  obtain ⟨r, hr⟩ := eventually_atBot.1 (hlo.eventually_lt_atBot 0)
  obtain ⟨w, ⟨n, -, s₀, φ, -, h3⟩, h4⟩ := ((hlink (min r (min t t')) 0 fun u hu => hr u (hu.trans (min_le_left _ _))).and N.nice).exists
  have h5 : min r (min t t') ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have h6 : min r (min t t') ≤ t' := (min_le_right _ _).trans (min_le_right _ _)
  have h7 := (h3 ⟨t, h5⟩).2
  have h8 := (h3 ⟨t', h6⟩).2
  have h9 := (properLine h4 n).inj (h7.trans ((congrArg _ h).trans h8.symm))
  exact congrArg Subtype.val (φ.injective (Subtype.ext h9))

theorem Nb.lift (N : Nb 𝒱 e p A) : ∃ f, Lg 𝒱 e p A f := by
  obtain ⟨f, hf, he⟩ := N23_1.exists_logLift (N.cont.sub continuous_const) (fun t => sub_ne_zero.2 (N.ne t))
  exact ⟨f, N.lift_of hf he⟩

/-- **One point of a line on one side of another line.** -/
theorem Lk.point {f₁ f₂ h₁ h₂ : ℝ → ℂ} {t : ℝ} (H₁ : Lk f₁ h₁ a r₀ R) (H₂ : Lk f₂ h₂ a r₀ R) (p₁ : ProperLine f₁) (q₁ : ProperLine h₁) (ht : r₀ ≤ t)
    (hR : R + 1 / 2 ≤ (f₂ t).re) : ∃ u, (f₂ t ∈ range f₁ → h₂ u ∈ range h₁) ∧ (f₂ t ∈ upSet f₁ → h₂ u ∈ upSet h₁) ∧ (f₂ t ∈ downSet f₁ → h₂ u ∈ downSet h₁) := by
  obtain ⟨-, s₀, φ, -, h3⟩ := H₂
  obtain ⟨k1, k2⟩ := h3 ⟨t, ht⟩
  have hd := p₁.sides.2.2.2.1
  refine ⟨φ ⟨t, ht⟩, ?_, fun h => ?_, fun h => ?_⟩
  · rintro ⟨v, hv⟩
    obtain ⟨h1, s₁, ψ, -, h4⟩ := H₁
    have hv0 : r₀ ≤ v := by
      by_contra hn
      have := h1 v (not_le.1 hn).le
      rw [hv] at this; linarith
    obtain ⟨-, m2⟩ := h4 ⟨v, hv0⟩
    exact ⟨ψ ⟨v, hv0⟩, by rw [m2, k2]; exact congrArg _ hv⟩
  · rw [k2]
    exact (H₁.side p₁ q₁ k1 hR (hd ▸ (.inl h : f₂ t ∈ upSet f₁ ∪ downSet f₁) : f₂ t ∈ (range f₁)ᶜ)).2.1.1 h
  · rw [k2]
    exact (H₁.side p₁ q₁ k1 hR (hd ▸ (.inr h : f₂ t ∈ upSet f₁ ∪ downSet f₁) : f₂ t ∈ (range f₁)ᶜ)).2.2.1 h

theorem properLine_deck' {f : ℝ → ℂ} (hf : ProperLine f) (n : ℤ) : ProperLine (deck n ∘ f) := N29_2.properLine_deck hf n

/-- The index of a link is unique. -/
theorem Lk.uniq {r₁ R₁ : ℝ} {n n' : ℤ} (hh : ProperLine h) (H : Lk f (IGBlueprint.deck n ∘ h) a r₀ R) (H' : Lk f (IGBlueprint.deck n' ∘ h) a r₁ R₁) : n = n' := by
  obtain ⟨-, s₀, φ, h2, h3⟩ := H
  obtain ⟨-, s₁, φ', h2', h3'⟩ := H'
  have hre : Continuous fun t => (h t).re := Complex.continuous_re.comp hh.cont
  -- a level to the right of all early parts
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, R ≤ c ∧ R₁ ≤ c ∧ ∃ b ≥ max s₀ s₁, b ≥ (φ ⟨max r₀ r₁, mem_Ici.2 (le_max_left _ _)⟩ : ℝ) ∧ b ≥ (φ' ⟨max r₀ r₁, mem_Ici.2 (le_max_right _ _)⟩ : ℝ) ∧
      ∀ s ≤ b, (h s).re ≤ c := by
    set b := max (max s₀ s₁) (max (φ ⟨max r₀ r₁, mem_Ici.2 (le_max_left _ _)⟩ : ℝ) (φ' ⟨max r₀ r₁, mem_Ici.2 (le_max_right _ _)⟩ : ℝ))
    obtain ⟨l, hl⟩ := eventually_atBot.1 (hh.lo.eventually_le_atBot 0)
    obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (min_le_right l b)) hre.continuousOn
    refine ⟨max (max R R₁) (max 0 (h m).re), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), b, le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), fun s hs => ?_⟩
    rcases le_total s l with h' | h'
    · exact (hl s h').trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (isMaxOn_iff.1 hm s ⟨(min_le_left _ _).trans h', hs⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨b, b1, b2, b3, b4⟩ := hc3
  -- the last time at this level
  obtain ⟨u, hu⟩ := eventually_atTop.1 (hh.hi.eventually_gt_atTop c)
  have hbu : b ≤ u := by
    by_contra hn
    exact absurd (hu b (not_le.1 hn).le) (not_lt.2 (b4 b le_rfl))
  obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc hbu hre.continuousOn ⟨b4 b le_rfl, (hu u le_rfl).le⟩
  have hK : IsCompact (Icc b u ∩ {s | (h s).re = c}) := isCompact_Icc.inter_right (isClosed_eq hre continuous_const)
  obtain ⟨z, ⟨hz, hzc⟩, hzm⟩ := hK.exists_isGreatest ⟨v, hv, hvc⟩
  have last : ∀ s, (h s).re = c → s ≤ z := fun s hs => by
    rcases le_total s b with h' | h'
    · exact h'.trans hz.1
    · refine hzm ⟨⟨h', ?_⟩, hs⟩
      by_contra hn
      exact absurd (hu s (not_le.1 hn).le) (by rw [show (Complex.re ∘ h) s = c from hs]; exact lt_irrefl _)
  have z0 : s₀ ≤ z := (le_max_left _ _).trans (b1.trans hz.1)
  have z1 : s₁ ≤ z := (le_max_right _ _).trans (b1.trans hz.1)
  set t := φ.symm ⟨z, z0⟩ with ht
  set t' := φ'.symm ⟨z, z1⟩ with ht'
  have et : φ t = ⟨z, z0⟩ := φ.apply_symm_apply _
  have et' : φ' t' = ⟨z, z1⟩ := φ'.apply_symm_apply _
  have q1 : max r₀ r₁ ≤ (t : ℝ) := by
    have : (⟨max r₀ r₁, mem_Ici.2 (le_max_left _ _)⟩ : Ici r₀) ≤ t := by rw [← φ.le_iff_le, et]; exact b2.trans hz.1
    exact this
  have q2 : max r₀ r₁ ≤ (t' : ℝ) := by
    have : (⟨max r₀ r₁, mem_Ici.2 (le_max_right _ _)⟩ : Ici r₁) ≤ t' := by rw [← φ'.le_iff_le, et']; exact b3.trans hz.1
    exact this
  have r1 : (t : ℝ) ∈ Ici r₁ := (le_max_right _ _).trans q1
  have r2 : (t' : ℝ) ∈ Ici r₀ := (le_max_left _ _).trans q2
  have same : ∀ (q : ℝ) (i : q ∈ Ici r₀) (j : q ∈ Ici r₁), IGBlueprint.deck n (h (φ ⟨q, i⟩)) = IGBlueprint.deck n' (h (φ' ⟨q, j⟩)) := fun q i j =>
    (h3 ⟨q, i⟩).2.trans (h3' ⟨q, j⟩).2.symm
  have e1 := same t t.2 r1
  have e2 := same t' r2 t'.2
  have e3 : (φ' ⟨t, r1⟩ : ℝ) ≤ z := last _ (by
    have := congrArg Complex.re e1
    rw [deck_re, deck_re, Subtype.coe_eta, et] at this; rw [← this]; exact hzc)
  have e4 : (φ ⟨t', r2⟩ : ℝ) ≤ z := last _ (by
    have := congrArg Complex.re e2
    rw [deck_re, deck_re, Subtype.coe_eta, et'] at this; rw [this]; exact hzc)
  have e5 : (t' : ℝ) ≤ t := by
    have : (⟨t', r2⟩ : Ici r₀) ≤ t := by rw [← φ.le_iff_le, et]; exact e4
    exact this
  have e6 : (φ' ⟨t, r1⟩ : ℝ) = z := le_antisymm e3 (by
    have : φ' t' ≤ φ' ⟨t, r1⟩ := φ'.monotone (show t' ≤ ⟨t, r1⟩ from e5)
    rw [et'] at this; exact this)
  rw [Subtype.coe_eta, et, e6] at e1
  by_contra hne
  exact N29_5Fin.deck_ne hne (h z) e1

/-- The index of the lift for the ray `x`. -/
def Ix (f : ℝ → ℂ) (x : PlaneRay) (a : ℂ) (n : ℤ) : Prop := ∃ r₀ R, Lk f (line x n) a r₀ R

theorem Ix.uniq {x : PlaneRay} {n n' : ℤ} (hx : Nice x) (h : Ix f x a n) (h' : Ix f x a n') : n = n' := by
  obtain ⟨r, R, h⟩ := h
  obtain ⟨r', R', h'⟩ := h'
  rw [line_eq_deck] at h h'
  exact Lk.uniq (properLine hx 0) h h'

theorem line_shift (x : PlaneRay) (m n : ℤ) : line x (m + n) = deck m ∘ line x n := by
  rw [line_eq_deck x n, line_eq_deck x (m + n)]
  funext u; exact (N29_5Fin.deck_add m n _).symm

/-- **The links at one time**: both lines have links with the same early part. -/
theorem Lg.both (L : Lg 𝒱 e p A f) (L' : Lg 𝒱 e' p B g) (R b : ℝ) : ∃ r₀ ≤ b, ∀ᶠ w in (𝒱 : Filter ℂ), ∃ n n' : ℤ,
    Lk f (line (e w) n) (p - w) r₀ R ∧ Lk g (line (e' w) n') (p - w) r₀ R := by
  obtain ⟨r₁, h1, h2⟩ := exists_left L.prop R b
  obtain ⟨r₀, h3, h4⟩ := exists_left L'.prop R r₁
  refine ⟨r₀, h3.trans h1, ?_⟩
  filter_upwards [L.link r₀ R fun u hu => h2 u (hu.trans h3), L'.link r₀ R h4] with w ⟨n, k⟩ ⟨n', k'⟩
  exact ⟨n, n', k, k'⟩

theorem Lk.shift {x : PlaneRay} {n : ℤ} (H : Lk f (line x n) a r₀ R) (m : ℤ) : Lk (IGBlueprint.deck m ∘ f) (line x (m + n)) a r₀ R := by
  rw [line_shift]; exact H.deck m

/-- **One point of the lines of the two paths.** -/
theorem Lg.point (L : Lg 𝒱 e p A f) (L' : Lg 𝒱 e' p B g) (hN : ∀ᶠ w in (𝒱 : Filter ℂ), Nice (e w) ∧ Nice (e' w)) (t : ℝ) :
    ∀ᶠ w in (𝒱 : Filter ℂ), (∃ n n', Ix f (e w) (p - w) n ∧ Ix g (e' w) (p - w) n') ∧
      ∀ n n', Ix f (e w) (p - w) n → Ix g (e' w) (p - w) n' → ∀ m m' : ℤ, ∃ u,
      (deck m' (g t) ∈ range (deck m ∘ f) → line (e' w) (m' + n') u ∈ range (line (e w) (m + n))) ∧
      (deck m' (g t) ∈ upSet (deck m ∘ f) → line (e' w) (m' + n') u ∈ upSet (line (e w) (m + n))) ∧
      (deck m' (g t) ∈ downSet (deck m ∘ f) → line (e' w) (m' + n') u ∈ downSet (line (e w) (m + n))) := by
  obtain ⟨r₀, h1, h2⟩ := L.both L' ((g t).re - 1 / 2) t
  filter_upwards [h2, hN] with w ⟨n, n', k, k'⟩ hw
  refine ⟨⟨n, n', ⟨_, _, k⟩, _, _, k'⟩, fun i i' hi hi' m m' => ?_⟩
  obtain rfl := hi.uniq hw.1 ⟨_, _, k⟩
  obtain rfl := hi'.uniq hw.2 ⟨_, _, k'⟩
  exact Lk.point (f₂ := deck m' ∘ g) (t := t) (k.shift m) (k'.shift m') (properLine_deck' L.prop m) (properLine hw.1 _) h1
    (by show _ ≤ (deck m' (g t)).re; rw [deck_re]; linarith)

end IGBlueprint.Lib.N50_2Fin.LastZ
