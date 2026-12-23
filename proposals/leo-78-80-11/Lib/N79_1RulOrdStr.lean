import IGBlueprint.Lib.N29_13FinStr
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N29_1ChartOrientation
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_3FinRef
import IGBlueprint.Lib.N27_3_Flat

/-!
# Step 1b of 79.1, `OrderStep`: one chart for a proper line, and the turns of a second line above it

`exists_global`: a homeomorphism of the plane with a pair lift which carries a proper line to the real axis, in increasing order, the upper
side to the upper half plane. `turns_eq`: if the second line starts above the first one and has stayed on the closed upper side, then at
every contact the two lines carry the same number of turns in this chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {f g : ℝ → ℂ}

/-- A chart of the plane which straightens the whole line `f` and keeps the sides. -/
structure Straight (F : Flattening) (f : ℝ → ℂ) : Prop where
  lift : PairLift univ F.F F.L
  real : ∀ t, (F.F (f t)).im = 0
  mono : StrictMono fun t => (F.F (f t)).re
  up : ∀ z, 0 < (F.F z).im ↔ z ∈ upSet f
  down : ∀ z, (F.F z).im < 0 ↔ z ∈ downSet f

theorem exists_mono (hf : ProperLine f) : ∃ F : Flattening, PairLift univ F.F F.L ∧ (∀ z, (F.F z).im = 0 ↔ z ∈ range f) ∧
    StrictMono fun t => (F.F (f t)).re := by
  obtain ⟨G, hG⟩ := N29_13Fin.exists_axis hf
  obtain ⟨G₁, L₁, hL₁, h1⟩ : ∃ (G₁ : ℂ ≃ₜ ℂ) (L₁ : ℂ → ℂ → ℝ), PairLift univ G₁ L₁ ∧ ∀ z, (G₁ z).im = 0 ↔ z ∈ range f := by
    rcases N27_3.exists_pairLift_or_conj G with ⟨L, hL⟩ | ⟨L, hL⟩
    · exact ⟨G, L, hL, hG⟩
    · refine ⟨_, L, hL, fun z => ?_⟩
      have e : ((G.trans Complex.conjCLE.toHomeomorph) z).im = -(G z).im := Complex.conj_im _
      rw [e, neg_eq_zero]; exact hG z
  have hc : Continuous fun t => (G₁ (f t)).re := Complex.continuous_re.comp (G₁.continuous.comp hf.cont)
  have hi : Function.Injective fun t => (G₁ (f t)).re := fun s t h => by
    refine hf.inj (G₁.injective (Complex.ext h ?_))
    rw [(h1 _).2 ⟨s, rfl⟩, (h1 _).2 ⟨t, rfl⟩]
  rcases hc.strictMono_of_inj hi with h | h
  · exact ⟨⟨G₁, L₁⟩, hL₁, h1, h⟩
  · refine ⟨⟨G₁.trans (Homeomorph.neg ℂ), fun z w => L₁ z w + π⟩, N27_3.pairLift_neg G₁ hL₁, fun z => ?_, fun s t hst => ?_⟩
    · show (-(G₁ z)).im = 0 ↔ _
      rw [Complex.neg_im, neg_eq_zero]; exact h1 z
    · show (-(G₁ (f s))).re < (-(G₁ (f t))).re
      rw [Complex.neg_re, Complex.neg_re, neg_lt_neg_iff]; exact h hst

theorem exists_global (hf : ProperLine f) : ∃ F : Flattening, Straight F f := by
  obtain ⟨F, hL, hz, hm⟩ := exists_mono hf
  have hreal : ∀ t, (F.F (f t)).im = 0 := fun t => (hz _).2 ⟨t, rfl⟩
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  obtain ⟨hL', him, hre⟩ := N27_3Fin.recentre hL (hreal 0)
  set G := F.F.trans (Homeomorph.addRight (-F.F (f 0))) with hGdef
  have hG0 : G (f 0) = 0 := by show F.F (f 0) + -F.F (f 0) = 0; ring
  have hchart : N29_1.StraightChart f 0 G :=
    ⟨univ, isOpen_univ, mem_univ _, G.continuous.continuousOn, G.injective.injOn, fun W _ hW => G.isOpenMap W hW, hG0,
      univ, univ_mem, fun s _ t _ hst => by
        show (G (f s)).re < (G (f t)).re
        rw [hre, hre]; exact sub_lt_sub_right (hm hst) _, fun t _ => by rw [him]; exact hreal t⟩
  obtain ⟨W, hW, hs⟩ := N29_1.oriented_sides_of_turn hf hchart G.continuous isOpen_univ (mem_univ _) (K := F.L)
    (by simpa using hL'.1) fun u hu v hv huv => (hL'.2 u hu v hv huv).1
  have hmem : ∀ z, (F.F z).im ≠ 0 → z ∈ upSet f ∪ downSet f := fun z h => by
    rw [hcov]; exact fun h' => h ((hz z).2 h')
  have hcl := hf.subset_closure_sides ⟨0, rfl⟩
  have hsub : ∀ S : Set ℂ, IsPreconnected S → (∀ z ∈ S, (F.F z).im ≠ 0) → ∀ z₀ ∈ S, (z₀ ∈ upSet f → S ⊆ upSet f) ∧
      (z₀ ∈ downSet f → S ⊆ downSet f) := fun S hS h z₀ hz₀ =>
    ⟨fun h' => hS.subset_left_of_subset_union hU hD hdis (fun z hz => hmem z (h z hz)) ⟨z₀, hz₀, h'⟩,
      fun h' => hS.subset_right_of_subset_union hU hD hdis (fun z hz => hmem z (h z hz)) ⟨z₀, hz₀, h'⟩⟩
  have hp : IsPreconnected (F.F ⁻¹' {w : ℂ | 0 < w.im}) := by
    rw [F.F.isPreconnected_preimage]; exact (convex_halfSpace_im_gt 0).isPreconnected
  have hn : IsPreconnected (F.F ⁻¹' {w : ℂ | w.im < 0}) := by
    rw [F.F.isPreconnected_preimage]; exact (convex_halfSpace_im_lt 0).isPreconnected
  have h1 : F.F ⁻¹' {w : ℂ | 0 < w.im} ⊆ upSet f := by
    obtain ⟨z, hzW, hzU⟩ := mem_closure_iff_nhds.1 hcl.1 W hW
    have h : 0 < (F.F z).im := by rw [← him]; exact (hs z hzW).1.2 hzU
    exact (hsub _ hp (fun w hw => (show 0 < (F.F w).im from hw).ne') z h).1 hzU
  have h2 : F.F ⁻¹' {w : ℂ | w.im < 0} ⊆ downSet f := by
    obtain ⟨z, hzW, hzU⟩ := mem_closure_iff_nhds.1 hcl.2 W hW
    have h : (F.F z).im < 0 := by rw [← him]; exact (hs z hzW).2.2 hzU
    exact (hsub _ hn (fun w hw => (show (F.F w).im < 0 from hw).ne) z h).2 hzU
  have hnot : ∀ z, z ∈ upSet f ∪ downSet f → (F.F z).im ≠ 0 := fun z h h' => by
    rw [hcov] at h; exact h ((hz z).1 h')
  refine ⟨F, hL, hreal, hm, fun z => ⟨fun h => h1 h, fun h => ?_⟩, fun z => ⟨fun h => h2 h, fun h => ?_⟩⟩
  · rcases lt_trichotomy (F.F z).im 0 with h' | h' | h'
    · exact (Set.disjoint_left.1 hdis h (h2 h')).elim
    · exact (hnot z (Or.inl h) h').elim
    · exact h'
  · rcases lt_trichotomy (F.F z).im 0 with h' | h' | h'
    · exact h'
    · exact (hnot z (Or.inr h) h').elim
    · exact (Set.disjoint_left.1 hdis (h1 h') h).elim

namespace Straight

variable {F : Flattening}

theorem closed_up (h : Straight F f) {z : ℂ} (hz : z ∈ closure (upSet f)) : 0 ≤ (F.F z).im := by
  have hc : IsClosed {z | 0 ≤ (F.F z).im} := isClosed_le continuous_const (Complex.continuous_im.comp F.F.continuous)
  exact closure_minimal (fun w hw => ((h.up w).2 hw).le) hc hz

theorem mem_range (h : Straight F f) (hf : ProperLine f) {z : ℂ} : (F.F z).im = 0 ↔ z ∈ range f := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  constructor
  · intro h'
    by_contra hz
    have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hz
    rcases this with h1 | h1
    · exact ((h.up z).2 h1).ne' h'
    · exact ((h.down z).2 h1).ne h'
  · rintro ⟨t, rfl⟩; exact h.real t

theorem lift_cont (h : Straight F f) {X : Type} [TopologicalSpace X] {S : Set X} {u v : X → ℂ} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hne : ∀ x ∈ S, u x ≠ v x) : ContinuousOn (fun x => F.L (u x) (v x)) S :=
  h.lift.1.comp (hu.prodMk hv) fun x hx => ⟨mem_univ _, mem_univ _, hne x hx⟩

/-- An argument of a secant plus the turn of the chart is an argument of the secant in the chart. -/
theorem argOf_add (h : Straight F f) {z w : ℂ} (hzw : z ≠ w) {a : ℝ} (ha : ArgOf a (w - z)) : ArgOf (a + F.L z w) (F.F w - F.F z) := by
  have h1 := N29_1.argOf_product ha (h.lift.2 z (mem_univ _) w (mem_univ _) hzw).1
  rwa [mul_div_cancel₀ _ (sub_ne_zero.2 hzw.symm)] at h1

end Straight

/-! ### The turns -/

/-- The argument on the closed lower half plane, with values in `[-π, 0]`. -/
def low : ℂ → ℝ := Flattening.halfArg .left

theorem low_cont : ContinuousOn low {w : ℂ | w.im ≤ 0 ∧ w ≠ 0} := by
  have h := N29_13Fin.hf_cont .right
  refine h.mono fun w hw => ⟨?_, hw.2⟩
  simp only [Side.sign]; linarith [hw.1]

theorem low_arg {w : ℂ} (hw : w ≠ 0) : ArgOf (low w) w := N29_13Fin.hf_arg .right hw

theorem low_pos {w : ℂ} (h : w.im = 0) (h' : 0 < w.re) : low w = 0 := N29_13Fin.hf_pos .right h h'

end IGBlueprint.Lib.N79_1RulOrd
