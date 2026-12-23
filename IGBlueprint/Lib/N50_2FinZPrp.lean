import IGBlueprint.Lib.N50_2FinZPar
import IGBlueprint.Lib.N77_2FinPas

/-!
# Node 50.2, step `LastStep`: the lines of the two paths from `p` alternate

`exists_alt`: there is one shift for which the lines of the two paths alternate. `no_share`: they have no common arc. `cuts_pair`: hence both have
`Cuts`, the hypothesis of the construction of a generated ray from its path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below range_notMem_sides)
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N29_11Fin (line properLine line_deck Alt)
open IGBlueprint.Lib.N77_2Fin (Cuts cuts_of)

variable {f h g : ℝ → ℂ} {a ζ p w : ℂ} {r₀ R : ℝ} {𝒱 : Ultrafilter ℂ} {e e' : ℂ → PlaneRay} {A B : ℝ → ℂ}

theorem deck_side (hf : ProperLine f) (n : ℤ) (z : ℂ) : (deck n z ∈ upSet (deck n ∘ f) ↔ z ∈ upSet f) ∧ (deck n z ∈ downSet (deck n ∘ f) ↔ z ∈ downSet f) :=
  N29_1.sides_translate hf (properLine_deck' hf n) (w := fullTurn * n * Complex.I) (by rw [range_comp]; rfl) z

theorem deck_im (n : ℤ) (z : ℂ) : (deck n z).im = z.im + 2 * π * n := by unfold deck fullTurn; simp

/-- Low translates of a point are below a line. -/
theorem deck_low (hf : ProperLine f) (z : ℂ) : ∃ N : ℤ, ∀ n ≤ N, deck n z ∈ downSet f := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound z.re z.re
  obtain ⟨N, hN⟩ := exists_int_lt ((-H - z.im) / (2 * π))
  refine ⟨N, fun n hn => ?_⟩
  have hp := Real.two_pi_pos
  have h1 : (deck n z).im < -H := by
    rw [deck_im]
    have h2 : (n : ℝ) ≤ N := by exact_mod_cast hn
    have h3 : (N : ℝ) * (2 * π) < -H - z.im := (lt_div_iff₀ hp).1 hN
    nlinarith
  have key : ∀ (t s : ℝ), 0 ≤ s → f t - deck n z ≠ ((-1 : ℤ) : ℂ) * s * Complex.I := fun t s hs e => by
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [deck_re] at e1 e2
    have := hH t ⟨by linarith, by linarith⟩
    linarith [(abs_lt.1 this).1]
  have hr : deck n z ∉ range f := by
    rintro ⟨t, ht⟩; exact key t 0 le_rfl (by rw [ht]; simp)
  have := trn_free hf (-1) (Or.inr rfl) key
  exact (down_iff hf hr).2 (by simpa using this)

/-- The properties of the two rays from one point which are used. -/
structure Two2 (x y : PlaneRay) : Prop where
  nice : Nice x
  nice' : Nice y
  alt : ∃ d, Alt x y d
  sep : ∀ i j s t, s < t → ¬ line x i '' Icc s t ⊆ range (line y j)
  sep' : ∀ i j s t, s < t → ¬ line y i '' Icc s t ⊆ range (line x j)

/-- The shift read from the rays of one point. -/
def Sh (f g : ℝ → ℂ) (x y : PlaneRay) (a : ℂ) (D : ℤ) : Prop := ∃ n n' d, Ix f x a n ∧ Ix g y a n' ∧ Alt x y d ∧ D = n' + d - n

theorem Lg.shift_at (L : Lg 𝒱 e p A f) (L' : Lg 𝒱 e' p B g) (hW : ∀ᶠ w in (𝒱 : Filter ℂ), Two2 (e w) (e' w)) (t : ℝ) :
    ∀ᶠ w in (𝒱 : Filter ℂ), (∃ D, Sh f g (e w) (e' w) (p - w) D) ∧ ∀ D, Sh f g (e w) (e' w) (p - w) D → ∀ j : ℤ,
      deck (j + D) (f t) ∉ downSet (deck j ∘ g) ∧ deck (j + 1) (g t) ∉ downSet (deck (j + D) ∘ f) := by
  filter_upwards [L.point L' (hW.mono fun w h => ⟨h.nice, h.nice'⟩) t, L'.point L (hW.mono fun w h => ⟨h.nice', h.nice⟩) t, hW]
    with w ⟨⟨n, n', hn, hn'⟩, h1⟩ h2 hw
  replace h2 := h2.2
  obtain ⟨d, hd⟩ := hw.alt
  refine ⟨⟨_, n, n', d, hn, hn', hd, rfl⟩, ?_⟩
  rintro D ⟨m, m', d', hm, hm', ha, rfl⟩ j
  constructor <;> intro h
  · obtain ⟨u, -, -, h3⟩ := h2 m' m hm' hm j (j + (m' + d' - m))
    have h4 := (ha (j + m')).1 (h3 h)
    rw [show j + m' + d' = j + (m' + d' - m) + m by ring] at h4
    exact (range_notMem_sides (properLine hw.nice _) u).2 h4
  · obtain ⟨u, -, -, h3⟩ := h1 m m' hm hm' (j + (m' + d' - m)) (j + 1)
    have h4 := (ha (j + m')).2 (by rw [show j + m' + d' = j + (m' + d' - m) + m by ring]; exact h3 h)
    rw [show j + m' + 1 = j + 1 + m' by ring] at h4
    exact (range_notMem_sides (properLine hw.nice' _) u).2 h4

/-- **The lines of the two paths alternate.** -/
theorem exists_alt (L : Lg 𝒱 e p A f) (L' : Lg 𝒱 e' p B g) (hW : ∀ᶠ w in (𝒱 : Filter ℂ), Two2 (e w) (e' w)) :
    ∃ D : ℤ, (∀ᶠ w in (𝒱 : Filter ℂ), Sh f g (e w) (e' w) (p - w) D) ∧ ∀ j : ℤ, Below (deck j ∘ g) (deck (j + D) ∘ f) ∧ Below (deck (j + D) ∘ f) (deck (j + 1) ∘ g) := by
  obtain ⟨N, hN⟩ := deck_low L'.prop (f 0)
  obtain ⟨M, hM⟩ := deck_low L.prop (g 0)
  have h0 := L.shift_at L' hW 0
  have h1 : ⋃ D ∈ Icc N (1 - M), {w | Sh f g (e w) (e' w) (p - w) D} ∈ 𝒱 := by
    filter_upwards [h0] with w ⟨⟨D, hD⟩, h⟩
    obtain ⟨h2, h3⟩ := h D hD 0
    refine mem_biUnion (x := D) ⟨?_, ?_⟩ hD
    · by_contra hn
      refine h2 ?_
      rw [zero_add, N29_5Fin.deck_zero_comp]
      exact hN D (not_le.1 hn).le
    · by_contra hn
      refine h3 ?_
      have h4 := (deck_side L.prop D (deck (1 - D) (g 0))).2.2 (hM _ (by omega))
      rw [N29_5Fin.deck_add, show D + (1 - D) = 0 + 1 by ring] at h4
      rw [zero_add D]; exact h4
  obtain ⟨D, -, hD⟩ := (Ultrafilter.finite_biUnion_mem_iff (finite_Icc _ _)).1 h1
  have hD : ∀ᶠ w in (𝒱 : Filter ℂ), Sh f g (e w) (e' w) (p - w) D := hD
  refine ⟨D, hD, fun j => ⟨below_of_pt (properLine_deck' L'.prop _) (properLine_deck' L.prop _) fun t => ?_,
    below_of_pt (properLine_deck' L.prop _) (properLine_deck' L'.prop _) fun t => ?_⟩⟩
  · obtain ⟨w, h2, h3⟩ := ((L.shift_at L' hW t).and hD).exists
    exact (h2.2 D h3 j).1
  · obtain ⟨w, h2, h3⟩ := ((L.shift_at L' hW t).and hD).exists
    exact (h2.2 D h3 j).2

/-- **The two paths have no common arc.** -/
theorem no_share (L : Lg 𝒱 e p A f) (L' : Lg 𝒱 e' p B g) (hN : ∀ᶠ w in (𝒱 : Filter ℂ), Nice (e w) ∧ Nice (e' w))
    (hW : ∀ᶠ w in (𝒱 : Filter ℂ), ∀ i j s t, s < t → ¬ line (e w) i '' Icc s t ⊆ range (line (e' w) j)) (i j : ℤ) {s t : ℝ} (hst : s < t) :
    ¬ (deck i ∘ f) '' Icc s t ⊆ range (deck j ∘ g) := by
  intro hsub
  have hre : Continuous fun t => (f t).re := Complex.continuous_re.comp L.prop.cont
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst.le) hre.continuousOn
  obtain ⟨r₀, h1, h2⟩ := L.both L' ((f m).re - 1 / 2) s
  obtain ⟨w, ⟨n, n', k, k'⟩, hw, hN⟩ := (h2.and (hW.and hN)).exists
  have K := k.shift i
  have K' := k'.shift j
  obtain ⟨-, s₀, φ, -, k3⟩ := K
  obtain ⟨k4, s₁, ψ, -, k5⟩ := K'
  have hs : s ∈ Ici r₀ := h1
  have ht : t ∈ Ici r₀ := h1.trans hst.le
  refine hw (i + n) (j + n') (φ ⟨s, hs⟩) (φ ⟨t, ht⟩) (φ.strictMono hst) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv0 : v ∈ Ici s₀ := (φ ⟨s, hs⟩).2.trans hv.1
  set u := φ.symm ⟨v, hv0⟩ with hu
  have eu : φ u = ⟨v, hv0⟩ := φ.apply_symm_apply _
  have hu1 : (u : ℝ) ∈ Icc s t := by
    constructor
    · have : (⟨s, hs⟩ : Ici r₀) ≤ u := by rw [← φ.le_iff_le, eu]; exact hv.1
      exact this
    · have : u ≤ (⟨t, ht⟩ : Ici r₀) := by rw [← φ.le_iff_le, eu]; exact hv.2
      exact this
  obtain ⟨q, hq⟩ := hsub (mem_image_of_mem _ hu1)
  have hq0 : r₀ ≤ q := by
    by_contra hn
    have h6 := k4 q (not_le.1 hn).le
    have h7 := isMinOn_iff.1 hm' u hu1
    rw [hq, Function.comp, deck_re] at h6
    linarith
  refine ⟨ψ ⟨q, hq0⟩, ?_⟩
  rw [(k5 ⟨q, hq0⟩).2, ← show ((φ u : Ici s₀) : ℝ) = v by rw [eu], (k3 u).2]
  exact congrArg _ hq

/-- **Both lines have `Cuts`.** -/
theorem cuts_pair (L : Lg 𝒱 e p A f) (L' : Lg 𝒱 e' p B g) (hW : ∀ᶠ w in (𝒱 : Filter ℂ), Two2 (e w) (e' w)) : Cuts f ∧ Cuts g := by
  obtain ⟨D, -, hD⟩ := exists_alt L L' hW
  have z : ∀ f : ℝ → ℂ, deck 0 ∘ f = f := N29_5Fin.deck_zero_comp
  have n1 : ∀ i j s t, s < t → ¬ (deck i ∘ f) '' Icc s t ⊆ range (deck j ∘ g) := fun i j s t h =>
    no_share L L' (hW.mono fun w h => ⟨h.nice, h.nice'⟩) (hW.mono fun w h => h.sep) i j h
  have n2 : ∀ i j s t, s < t → ¬ (deck i ∘ g) '' Icc s t ⊆ range (deck j ∘ f) := fun i j s t h =>
    no_share L' L (hW.mono fun w h => ⟨h.nice', h.nice⟩) (hW.mono fun w h => h.sep') i j h
  constructor
  · have a1 := (hD (-D)).1
    have a2 := (hD (-D)).2
    have a3 := (hD (-D + 1)).1
    have a4 := (hD (-D - 1)).2
    rw [show -D + D = 0 by ring, z] at a1 a2
    rw [show -D + 1 + D = 1 by ring] at a3
    rw [show -D - 1 + D = -1 by ring, show -D - 1 + 1 = -D by ring] at a4
    refine cuts_of L.prop (properLine_deck' L'.prop (-D + 1)) (properLine_deck' L'.prop (-D)) a2 a3 a4 a1 (fun s t h => ?_) fun s t h => ?_
    · have := n1 0 (-D + 1) s t h; rwa [z] at this
    · have := n1 0 (-D) s t h; rwa [z] at this
  · have a1 := (hD 0).1
    have a2 := (hD 0).2
    have a3 := (hD (-1)).1
    have a4 := (hD (-1)).2
    rw [zero_add, z] at a1
    rw [zero_add, zero_add] at a2
    rw [show (-1 : ℤ) + 1 = 0 by ring, z] at a4
    refine cuts_of L'.prop (properLine_deck' L.prop D) (properLine_deck' L.prop (-1 + D)) a1 a2 a3 a4 (fun s t h => ?_) fun s t h => ?_
    · have := n2 0 D s t h; rwa [z] at this
    · have := n2 0 (-1 + D) s t h; rwa [z] at this

end IGBlueprint.Lib.N50_2Fin.LastZ
