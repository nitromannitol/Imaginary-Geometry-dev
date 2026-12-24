import IGBlueprint.Lib.N11_4TgiLeg
import IGBlueprint.Lib.N11_4TgiCir
import IGBlueprint.Lib.N11_4TgiFlk
import IGBlueprint.Lib.N11_4Tgg

/-! # Node 11.4, `ExitStep`: from a point of the bank over `C` the line stays in `C`

`out_of`: read off from `OrderStep`. The point `w` is off the crossing, and on the arcs of the flanks it is at most the end. `top_facts`: the level `top J`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgf

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The clause of `OrderStep` at one chord. -/
def Ordered (J : Junction) (x : MidChord) (k : Key) (N C : Set Sph) : Prop :=
  ∀ s, ∃ ρ σ : ℝ → ℝ, ContinuousOn ρ I ∧ StrictAntiOn ρ I ∧ ρ 1 = 0 ∧
  (∀ r ∈ I, x.d.f (realPt (s.sign * ρ r)) = dilation (scl J x) ((arcA J .redraw k).run r)) ∧
  ContinuousOn σ I ∧ StrictMonoOn σ I ∧ ρ 0 ≤ σ 0 ∧
  (∀ r ∈ I, x.d.f (realPt (s.sign * σ r)) = dilation (scl J x) ((arcB J .redraw k (departSide J.e s)).run r)) ∧
  (∀ y ∈ Icc (ρ 0) (σ 0), x.d.f (realPt (s.sign * y)) ∈ dilation (scl J x) '' N) ∧
  ∀ y, σ 1 ≤ y → x.d.f (realPt (s.sign * y)) ∈ dilation (scl J x) '' C

/-- **The line beyond a point over `C`.** -/
theorem out_of {k : Key} {N C : Set Sph} (h : Ordered J x k N C) (hNC : Disjoint N C) {w : Sph} (hw : w ∈ C) (hA : w ∉ (crossA J .redraw k).trace)
    (hB : ∀ t, ∀ r ∈ I, (arcB J .redraw k t).run r = w → r = 1) : Out x.d (dilation (scl J x) '' C) (dilation (scl J x) w) := by
  intro s y hy e
  have inj : Function.Injective (dilation (scl J x)) := N6_5.dilation_inj (Real.exp_pos _).ne'
  obtain ⟨ρ, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h s
  suffices hs : σ 1 ≤ y from fun y' hy' => h10 y' (hs.trans hy')
  by_contra hlt
  have hlt := not_le.1 hlt
  rcases le_total y (ρ 0) with k1 | k1
  · obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc' zero_le_one h1 ⟨h3.trans_le hy, k1⟩
    have := inj ((h4 r hr).symm.trans e)
    exact hA (tail_sub _ _ ⟨r, hr, this⟩)
  · rcases le_total y (σ 0) with k2 | k2
    · obtain ⟨p, hp, e'⟩ := h9 y ⟨k1, k2⟩
      exact disjoint_left.1 hNC hp (inj (e'.trans e) ▸ hw)
    · obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one h5 ⟨k2, hlt.le⟩
      have := inj ((h8 r hr).symm.trans e)
      rw [hB _ r hr this] at hlt
      exact lt_irrefl _ hlt

/-! ## The level at which the arcs of the flanks end -/

theorem top_le (hJ : J.OK) : top J ≤ -(14 * J.L) := by
  have hL := hJ.pos
  have := mul_le_mul_of_nonneg_right (max_le_one hJ) hL.le
  unfold top; linarith

/-- The crossing lies before this level. -/
theorem cross_top (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {p : Sph} (hp : p ∈ (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace) :
    p ∈ J₀.e.near (top J₀) := by
  have hL := hJ.pos
  obtain ⟨q, hq, rfl⟩ : p ∈ dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) '' (x.cross J₀ .redraw).trace := by
    rw [← N30_2Trace.trace_map _ (N11_4Tgj.dil_ct _)]; exact hp
  obtain ⟨z, hz, rfl⟩ := (N11_4F.cross_crosses (κ := .redraw) hJ trivial ok).2.2.2 hq
  have h1 : (J₀.box .redraw).F.box.F z ∈ J₀.e.near (-(4 * J₀.L)) :=
    N11_4.band_near J₀.e (by linarith) (N11_4Tff.box_area hJ (κ := .redraw) trivial ⟨z, hz.1.1, rfl⟩)
  have h2 := (zm_near J₀.e (-(J₀.box .redraw).off) (top J₀) ((J₀.box .redraw).F.box.F z)).2 (near_mono ?_ h1)
  · unfold zm at h2; rwa [mul_neg, neg_neg] at h2
  · have := top_le hJ
    have h0 : (0 : ℝ) ≤ (J₀.box .redraw).off := mul_nonneg (Nat.cast_nonneg J₀.a) hL.le
    linarith

end IGBlueprint.Lib.N11_4Tgi
