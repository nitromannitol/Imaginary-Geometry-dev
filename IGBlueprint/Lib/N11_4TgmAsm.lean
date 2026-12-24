import IGBlueprint.Lib.N11_4TgmCls
import IGBlueprint.Lib.N11_4TgmSlt
import IGBlueprint.Lib.N11_4SqdChr

/-! # Node 11.4, `TrimLaneStep`: the alternative chord between its flanks

`base₀`: what is cut out near the first end besides the flanks: the slit, the closings and the wall up to `5L`. `base₁ t`: the closing at the other end, or the wall there.
`strip_of`: the alternative chord is a `Strip` with these sets. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x x₀ : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem dn_ray (J : Junction) (D : ℝ) (t : Side) {p : Sph} : dn J D p ∈ closure t.physicalRay ↔ p ∈ closure t.physicalRay := by
  have key : ∀ {b : ℝ}, 0 < b → ∀ {p : Sph}, p ∈ closure t.physicalRay → dilation b p ∈ closure t.physicalRay := fun {b} hb {p} hp => by
    rcases ray_cases hp with rfl | ⟨y, hy, rfl⟩
    · exact hp
    · have : dilation b (realPt (t.sign * y)) = realPt (t.sign * (b * y)) := by
        show pt ((b : ℂ) * ((t.sign * y : ℝ) : ℂ)) = pt ((t.sign * (b * y) : ℝ) : ℂ)
        congr 1; push_cast; ring
      rw [this]; exact ray_in t (mul_nonneg hb.le hy)
  refine ⟨fun h => ?_, key (Real.exp_pos _)⟩
  rw [← up_dn J D p]; exact key (Real.exp_pos _) h

theorem ray_off (t : Side) {p : Sph} (hp : p ∈ closure t.physicalRay) : p ∉ half := by
  rcases ray_cases hp with rfl | ⟨y, -, rfl⟩
  · exact N17_2Comp.pole_not_mem_half
  · exact N7_3Fin.realPt_not_half _

/-- What is cut out near the first end besides the flanks. -/
def base₀ (J₀ J₁ : Junction) (x₀ : MidChord) (R : Curve) (x : MidChord) : Set Sph :=
  N11_4Tgb.slitSet J₀ .redraw R x ∪ (⋃ t, closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t)) ∪ halfᶜ ∩ dn J₀ x.D₀ ⁻¹' cap J₀ 5

open Classical in
/-- What is cut out near the other end besides the flanks. -/
def base₁ (J₀ J₁ : Junction) (x₀ x : MidChord) (t : Side) : Set Sph :=
  if J₁.e.wallValue (J₁.p.wall t) = 0 then wal J₁ x.D₁ t else closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ .redraw x).2.1 t)

theorem closing_none {J : Junction} {t : Side} (h : J.e.wallValue (J.p.wall t) = 0) (c₀ : Curve) (D₀ D : ℝ) (c : Curve) : closing J .redraw c₀ D₀ D t c = ∅ := by
  unfold closing; rw [flank_none h]

namespace Times
variable {t : Side} {s α β r τ σ : ℝ} (T : Times J₀ J₁ x t s α β r τ σ)
include T

theorem clo₀ (E : MidChord.Ends J₀ J₁) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) (hx : HalfFlanks x) (h : J₀.e.wallValue (J₀.p.wall t) ≠ 0) :
    Clo J₀ x.D₀ (closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t)) (flk J₀ x t s) := by
  have h1 := (T.trimmed E hx).2.1
  rw [← h1]
  exact closing_clo E.ok₀ h (hx₀ t).1 (hx₀ t).2 (ok₀.flanks₀ t) (h1 ▸ T.low₀.cut)

theorem r_cut (E : MidChord.Ends J₀ J₁) : flk J₀ x t r ∈ cutOf J₁ .redraw t x.D₁ := by
  have := T.low₁.cut
  rw [dir_flip E.other] at this; exact this

theorem goal_one (E : MidChord.Ends J₀ J₁) (hx : HalfFlanks x) : flk J₀ x t 1 = J₁.e.turn (pt 0) := by
  have _ := T
  rw [← frm_zero (J := J₁) (hx t).1]
  unfold flk frm
  rw [← dir_flip E.other, sub_self]

theorem clo₁ (E : MidChord.Ends J₀ J₁) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) (hx : HalfFlanks x) :
    Clo J₁ x.D₁ (base₁ J₀ J₁ x₀ x t) (flk J₀ x t r) := by
  have hL := E.ok₁.pos
  unfold base₁
  by_cases h : J₁.e.wallValue (J₁.p.wall t) = 0
  · rw [ite_eq_left h]
    have h1 := T.flk₁ E r
    refine wal_clo hL ⟨(dn_ray J₁ x.D₁ t).1 (h1 ▸ T.low₁.wall h (1 - r) ⟨T.low₁.s0, T.low₁.sτ.le⟩), ?_⟩ fun k => ?_
    · show dn J₁ x.D₁ (flk J₀ x t r) ∈ cap J₁ 5
      rw [← h1]; exact lev_cap J₁ _ (T.low₁.near (1 - r) ⟨T.low₁.s0, le_rfl⟩)
    · have h2 := T.r_cut E
      unfold cutOf at h2
      rw [flank_none h] at h2
      have h3 := (level_zero (J := J₁) _).1 ((level_deep hL).1 h2)
      rw [k, dn_end] at h3
      have h4 := h3.2
      unfold rad at h4
      rw [N11_4Tfa.turn_turn] at h4
      have h5 : ‖(0 : ℂ)‖ = 1 := h4
      rw [norm_zero] at h5; exact zero_ne_one h5
  · rw [ite_eq_right h]
    have h1 := (T.trimmed E hx).2.2
    rw [← h1]
    exact closing_clo E.ok₁ h (hx₀ t).1 (hx₀ t).2 (ok₀.flanks₁ t) (h1 ▸ T.r_cut E)

end Times

theorem isComp_of {A U : Set Sph} {z : Sph} (h : U = connectedComponentIn A z) (hU : U.Nonempty) : IsComp A U :=
  ⟨z, connectedComponentIn_nonempty_iff.1 (h ▸ hU), h⟩

/-- The set cut out, off the wall. -/
theorem cut_set {s r : Side → ℝ} (R : Curve) (hT : ∀ t, ((trim J₀ J₁ .redraw x).2.1 t).trace = flk J₀ x t '' Icc (s t) (r t)) :
    half \ (halfᶜ ∪ (⋃ t, ((trim J₀ J₁ .redraw x).2.1 t).trace) ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' N11_4F.midBase (J₀.box .redraw).F.box R (x.cross J₀ .redraw) ∪
        closings J₀ J₁ .redraw x₀ (trim J₀ J₁ .redraw x)) =
      half \ (base₀ J₀ J₁ x₀ R x ∪ ⋃ t, (flk J₀ x t '' Icc (s t) (r t) ∪ base₁ J₀ J₁ x₀ x t)) := by
  ext p
  refine and_congr_right fun hp => not_congr ⟨?_, ?_⟩
  · rintro (((k | k) | k) | k)
    · exact absurd hp k
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      exact Or.inr (mem_iUnion.2 ⟨t, Or.inl (hT t ▸ k)⟩)
    · exact Or.inl (Or.inl (Or.inl k))
    · obtain ⟨t, k | k⟩ := mem_iUnion.1 k
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, k⟩)))
      · refine Or.inr (mem_iUnion.2 ⟨t, Or.inr ?_⟩)
        unfold base₁
        by_cases h : J₁.e.wallValue (J₁.p.wall t) = 0
        · rw [closing_none h] at k; exact k.elim
        · rw [ite_eq_right h]; exact k
  · rintro (((k | k) | k) | k)
    · exact Or.inl (Or.inr k)
    · obtain ⟨t, k⟩ := mem_iUnion.1 k
      exact Or.inr (mem_iUnion.2 ⟨t, Or.inl k⟩)
    · exact absurd hp k.1
    · obtain ⟨t, k | k⟩ := mem_iUnion.1 k
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, (hT t).symm ▸ k⟩)))
      · unfold base₁ at k
        by_cases h : J₁.e.wallValue (J₁.p.wall t) = 0
        · rw [ite_eq_left h] at k; exact absurd hp (ray_off t k.1)
        · rw [ite_eq_right h] at k; exact Or.inr (mem_iUnion.2 ⟨t, Or.inr k⟩)

end IGBlueprint.Lib.N11_4Tgm
