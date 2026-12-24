import IGBlueprint.Lib.N11_4LrwSet
import IGBlueprint.Lib.N11_4LrwCfg
import IGBlueprint.Lib.N11_4FarArc

/-!
# Node 11.4, the short curve at a label: the clause of one side

The pieces of the clause for one side (`clause_of`); the bar of a box, and the order of the chords for two sides which are not the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N11_4Lrs (door spread Skin hugs_skin to_box room_curve dil_open_half)
open IGBlueprint.Lib.N9_3Fin (Shield)

theorem level_near₂ {e : End} {D L o k : ℝ} (h1 : 0 ≤ o) (h2 : o ≤ L) (h3 : 0 ≤ k) (h4 : k ≤ L)
    (hL : 1 ≤ L) : |e.sign * (D + o) - e.sign * (D + k)| + 30 * L + 2 ≤ 40 * L := by
  have s1 : |e.sign| = 1 := by cases e <;> norm_num [End.sign]
  have : |e.sign * (D + o) - e.sign * (D + k)| ≤ L := by
    rw [← mul_sub, abs_mul, s1, one_mul, add_sub_add_left_eq_sub, abs_le]
    constructor <;> linarith
  linarith

theorem opp_of_ne {s s' : Side} (h : s' ≠ s) : s' = s.opp := by
  cases s <;> cases s' <;> first | rfl | exact absurd rfl h

theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

theorem off_shield' {u c : Curve} {s t : Side} (hu : Middle u) (hc : Shield s u c) (hst : t ≠ s) {f : ℝ} {S K : Set Sph} (H : Clings f c u S)
    (hK : WayTo t u K) : ∀ z ∈ S, dilation (Real.exp f) z ∉ K := by
  obtain rfl := opp_of_ne hst
  exact off_shield hu hc H hK

theorem off_other' {u c c₂ : Curve} {s t : Side} (hu : Middle u) (hc : Shield s u c) (hst : t ≠ s) (hc₂ : Shield t u c₂)
    (hm : ∀ q ∈ u.trace, q ∈ c₂.trace → q = pt 0 ∨ q = pole) {f : ℝ} {S K : Set Sph} (H : Clings f c₂ c S) (hK : WayTo s c K) :
    ∀ z ∈ S, dilation (Real.exp f) z ∉ K := by
  obtain rfl := opp_of_ne hst
  exact off_other hu hc hc₂ hm H hK

/-- The part `re = 1` of the box, between its two doors. -/
def bar (e : End) (o : ℝ) (B : EndBox) : Set Sph := (fun y : ℝ => dilation (Real.exp (e.sign * o)) (B.F ⟨1, y⟩)) '' Icc (-2) 2

theorem bar_facts {e : End} {o : ℝ} {B : EndBox} (hB : B.valid) :
    IsPreconnected (bar e o B) ∧ bar e o B ⊆ boxAt e o B ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → dilation (Real.exp (e.sign * o)) (B.F (door σ)) ∈ bar e o B := by
  have fr : ∀ y ∈ Icc (-2 : ℝ) 2, (⟨1, y⟩ : ℂ) ∈ EndBox.frame := fun y hy =>
    ⟨⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by change -4 ≤ y; linarith [hy.1], by change y ≤ 4; linarith [hy.2]⟩⟩
  have cz : Continuous fun y : ℝ => (⟨1, y⟩ : ℂ) := by
    have : (fun y : ℝ => (⟨1, y⟩ : ℂ)) = fun y : ℝ => (1 : ℂ) + (y : ℂ) * Complex.I := by funext y; apply Complex.ext <;> simp
    rw [this]; fun_prop
  refine ⟨isPreconnected_Icc.image _ ((dil_cont _).comp_continuousOn (hB.1.comp cz.continuousOn fr)), ?_, fun σ hσ => ⟨2 * σ, ?_, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨_, fr y hy, rfl⟩, rfl⟩
  · rcases hσ with rfl | rfl <;> constructor <;> norm_num

/-- The clause of one side from a path which starts at the face. -/
theorem clause_of {J : Junction} {κ : Shape} (hκ : J.box κ = J.midPiece) {s : Side} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hB : (J.A.mid J.i).B.valid)
    (hF : (J.mid J.i).box = (J.A.mid J.i).B) {S : Set Sph} (hv : dilation (Real.exp (J.e.sign * (J.a * J.L))) '' vMid (J.A.mid J.i).B ⊆ S)
    (hS : J.roomBlock κ s ⊆ closure (J.e.near (8 * J.L)) ∪ S) {g : ℝ → Sph} (cg : ContinuousOn g (Icc 0 1))
    (g0 : g 0 = dilation (Real.exp (J.e.sign * (J.a * J.L))) ((J.A.mid J.i).B.F (door (τ * s.sign)))) (gh : ∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half)
    (gw : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L))) (gS : ∀ u ∈ Icc (0 : ℝ) 1, g u ∉ S)
    (g1 : g 1 ∈ J.roomGoal κ s) : ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
    ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
    (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) '' ((J.box κ).X.B.F '' roomStart)) ∧
    γ t₀ ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) ''
      ((J.box κ).X.B.F '' {z | z ∈ roomStart ∧ z.im = τ * s.sign * 2}) ∧
    Disjoint (γ '' Icc t₀ 1) (J.roomBlock κ s) ∧ γ 1 ∈ J.roomGoal κ s ∧
    γ '' Icc t₀ 1 ⊆ J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L)) ∧
    Disjoint (γ '' Icc t₀ 1) (dilation (Real.exp (J.e.sign * (J.box κ).off)) '' vMid (J.box κ).F.box) := by
  have hσ : τ * s.sign = 1 ∨ τ * s.sign = -1 := by rcases hτ with rfl | rfl <;> cases s <;> simp [Side.sign]
  obtain ⟨γ, t₀, h1, h2, h3, h4, h5, h6, h7⟩ := room_curve (O := (J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L)))ᶜ ∪ S) hB _ hσ cg g0 gh
    (fun u hu h => h.elim (fun h => h (gw u hu)) (gS u hu)) g1
  have w : γ '' Icc t₀ 1 ⊆ J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L)) := fun q hq => by
    by_contra hn
    exact disjoint_left.1 h6 hq (Or.inl hn)
  refine ⟨γ, t₀, h1, h2, h3, ?_, ?_, ?_, h7, w, ?_⟩
  · rw [hκ]; exact h4
  · rw [hκ]; exact h5
  · rw [disjoint_left]
    intro q hq hq'
    rcases hS hq' with h | h
    exacts [(w hq).2 h, disjoint_left.1 h6 hq (Or.inr h)]
  · rw [hκ]
    change Disjoint _ (dilation (Real.exp (J.e.sign * (J.a * J.L))) '' vMid (J.mid J.i).box)
    rw [hF]
    exact h6.mono_right (hv.trans subset_union_right)

theorem vMid_skin {e : End} {o : ℝ} {X : ArcLabel} {F : BoxData} {K : Set Curve} (h : Snug X F K) :
    dilation (Real.exp (e.sign * o)) '' vMid X.B ⊆ closure (Skin e o X K) := by
  have h3 : dilation (Real.exp (e.sign * o)) '' vMid X.B ⊆ closure (patchAt e o X.broad 0) := by
    rw [closure_patchAt]; exact image_mono h.2.1
  exact h3.trans (closure_mono fun z hz => Or.inr (mem_iUnion₂.2 ⟨0, h.1, hz⟩))

end IGBlueprint.Lib.N11_4Lrw
