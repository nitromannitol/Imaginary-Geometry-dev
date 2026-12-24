import IGBlueprint.Lib.N11_4SqfPl2
import IGBlueprint.Lib.N11_4SqfCut
import IGBlueprint.Lib.N11_4SqfRdg
import IGBlueprint.Lib.N11_4SrhTop
import IGBlueprint.Lib.N11_4SsaPos

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the domain of a state in the plane

`fr e c`: the curve `c`, drawn from the end `e` on. `pl_of`: the domain of a state which is about to draw has the order of `Pl` on the two sides of its line. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => Icc (0 : ℝ) 1

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

/-- The curve drawn from the end `e` on. -/
def fr (e : End) (c : Curve) (r : ℝ) : Sph := if e = .bottom then c.run r else c.run (1 - r)

theorem flipI {r : ℝ} (h : r ∈ I) : 1 - r ∈ I := ⟨by linarith [h.2], by linarith [h.1]⟩

theorem fr_cont (e : End) (c : Curve) : ContinuousOn (fr e c) I := by
  cases e
  · exact N11_3Fin.run_cont c
  · exact (N11_3Fin.run_cont c).comp (by fun_prop) fun r hr => flipI hr

theorem fr_inj (e : End) {c : Curve} (h : c.Simple) : InjOn (fr e c) I := by
  cases e
  · exact h
  · intro r hr r' hr' k
    have := h (flipI hr) (flipI hr') k
    linarith

theorem fr_img (e : End) (c : Curve) : fr e c '' I = c.trace := by
  cases e
  · rfl
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩; exact ⟨_, flipI hr, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩; exact ⟨_, flipI hr, by show c.run (1 - (1 - r)) = _; rw [sub_sub_cancel]⟩

theorem fr_ends (e : End) {c : Curve} (h : halfChord c) : fr e c 0 = e.turn (pt 0) ∧ fr e c 1 = e.turn pole := by
  have h0 : c.run 0 = pt 0 := h.1
  have h1 : c.run 1 = pole := h.2.1
  have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  have e1 : exchange pole = pt 0 := by rw [← e0, N3_2.exchange_exchange]
  cases e
  · exact ⟨h0, h1⟩
  · constructor
    · show c.run (1 - 0) = exchange (pt 0); rw [sub_zero, h1, e0]
    · show c.run (1 - 1) = exchange pole; rw [sub_self, h0, e1]

theorem b_turn (Φ : Strand A) : Φ.b.turn (pt 0) = Φ.a.turn pole := by
  have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  have e1 : exchange pole = pt 0 := by rw [← e0, N3_2.exchange_exchange]
  show (endB Φ.i).turn _ = (endA Φ.i).turn _
  cases Φ.i
  · show pt 0 = exchange pole; rw [e1]
  · show exchange (pt 0) = pole; rw [e0]

/-- An inner point is in the open curve. -/
theorem fr_open (e : End) (c : Curve) {r : ℝ} (hr : r ∈ I) (h0 : r ≠ 0) (h1 : r ≠ 1) : fr e c r ∈ c.openTrace := by
  have a := hr.1.lt_of_ne' h0
  have b := hr.2.lt_of_ne h1
  cases e
  · exact ⟨r, ⟨a, b⟩, rfl⟩
  · exact ⟨1 - r, ⟨by linarith, by linarith⟩, rfl⟩

/-- The side of the line on which the middle lies. -/
theorem exists_side' (Φ : Strand A) : ∃ σ : Side, departSide Φ.a σ ≠ Φ.s ∧ departSide Φ.a σ.opp = Φ.s := by
  cases Φ.a <;> cases Φ.s
  · exact ⟨.right, by simp [departSide], by simp [departSide, Side.opp]⟩
  · exact ⟨.left, by simp [departSide], by simp [departSide, Side.opp]⟩
  · exact ⟨.left, by simp [departSide, Side.opp], by simp [departSide, Side.opp]⟩
  · exact ⟨.right, by simp [departSide, Side.opp], by simp [departSide, Side.opp]⟩

/-- The line of a state, with the middle on the side `r ≥ 0`. -/
def lne (z : Pt) (σ : Side) (r : ℝ) : Sph := z.d.f (lin (σ.sign * r))

theorem half_reg (h : Ready Φ N₀ B₀ z) (r : ℝ) : z.d.f (lin r) ∉ z.d.region := fun k => by
  have := N11_4Sqa.half_of_region h.good (lin_cl r) k
  by_cases h1 : |r| < 1
  · rw [lin_in h1] at this; exact Stp.real_not _ this
  · rw [lin_out h1] at this; exact N17_2Comp.pole_not_mem_half this

theorem lne_ray (z : Pt) (σ : Side) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : lne z σ r ∈ bank z.d.f σ := by
  have ha : |σ.sign * r| = r := by cases σ <;> simp [Side.sign, abs_of_pos h0]
  refine ⟨_, ⟨σ.sign * r / (1 - r), ?_, rfl⟩, ?_⟩
  · show 0 < σ.sign * (σ.sign * r / (1 - r))
    rw [mul_div_assoc, sgq]
    exact div_pos h0 (by linarith)
  · unfold lne; rw [lin_in (by rw [ha]; exact h1), ha]

theorem opp_sign (σ : Side) : σ.opp.sign = -σ.sign := by cases σ <;> simp [Side.sign, Side.opp]

/-- **The domain of a state in the plane.** -/
theorem pl_of (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hg : z.d.goal ∉ z.P.trace) :
    ∃ σ : Side, Pl z.d.region (lne z σ) z.P.run (fr Φ.a (flk Φ z.x z.y Φ.s)) (fr Φ.a z.x) := by
  obtain ⟨σ, s1, s2⟩ := exists_side' Φ
  obtain ⟨φ, V, L, -⟩ := h.lane
  have hoff := reg_off h
  have hP := P_eq h hi
  have hPs : z.P.Simple := hP.1 ▸ h.way.simple
  have x0 := fr_ends Φ.a L.mid.1
  have f0 := fr_ends Φ.a L.chord
  have p0 : z.P.run 0 = Φ.a.turn (pt 0) := (congrArg Curve.start hP.1).trans h.way.start
  have goal : z.d.goal = Φ.a.turn pole := h.goal.trans (b_turn Φ)
  have ht : ∀ t ∈ I, z.P.run t ∈ z.P.trace := fun t ht => ⟨t, ht, rfl⟩
  have fT : ∀ t ∈ I, fr Φ.a (flk Φ z.x z.y Φ.s) t ∈ (flk Φ z.x z.y Φ.s).trace := fun t ht => fr_img Φ.a _ ▸ mem_image_of_mem _ ht
  have xT : ∀ t ∈ I, fr Φ.a z.x t ∈ z.x.trace := fun t ht => fr_img Φ.a _ ▸ mem_image_of_mem _ ht
  have launch : z.d.launch = z.P.run 1 := by
    have h1 := linked_u h
    have h2 : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ h1).trans h.link.symm
    show _ = z.P.finish
    rw [hP.1, ← hP.2]; exact (N1_1.join_finish _ _ h2).symm
  have H0 : lne z σ 0 = z.P.run 1 := by
    unfold lne; rw [mul_zero, lin_zero]; exact launch
  have H1 : ∀ σ : Side, lne z σ 1 = z.d.goal := fun σ => by
    unfold lne; rw [mul_one, lin_out (by cases σ <;> simp [Side.sign])]; rfl
  have on : ∀ (σ : Side) (c : Curve), flk Φ z.x z.y (departSide Φ.a σ) = c → fr Φ.a c 1 = Φ.a.turn pole → ∀ r ∈ I, (∃ p ∈ I, lne z σ r = z.P.run p) ∨ ∃ q ∈ I, lne z σ r = fr Φ.a c q := by
    intro σ c hc h1 r hr
    rcases hr.1.eq_or_lt with k | k
    · refine .inl ⟨1, i1, ?_⟩
      rw [← k]; unfold lne; rw [mul_zero, lin_zero]; exact launch
    · rcases hr.2.eq_or_lt with k' | k'
      · refine .inr ⟨1, i1, ?_⟩
        rw [k', H1, goal, h1]
      · rcases h.banks σ (lne_ray z σ k k') with j | j
        · rw [hc, ← fr_img Φ.a] at j
          obtain ⟨q, hq, e⟩ := j
          exact .inr ⟨q, hq, e.symm⟩
        · obtain ⟨p, hp, e⟩ := j
          exact .inl ⟨p, hp, e.symm⟩
  refine ⟨σ, (ln_of h.good.2.1 h.good.2.2 (half_reg h)).sgn σ, N11_3Fin.run_cont _, fr_cont _ _, fr_cont _ _, hPs, fr_inj _ L.simple, fr_inj _ L.mid.2.1, p0.trans x0.1.symm,
    f0.1.trans x0.1.symm, f0.2.trans x0.2.symm, ?_, ?_, H0, (H1 σ).trans (goal.trans x0.2.symm), fun p hp => disjoint_left.1 hoff (.inr (ht p hp)),
    fun p hp => disjoint_left.1 hoff (.inl (mem_iUnion.2 ⟨Φ.s, fT p hp⟩)), fun p hp => disjoint_left.1 hoff (x_bdr (xT p hp)), on σ z.x (ite_eq_right s1) x0.2, ?_⟩
  · intro p hp q hq e
    rcases eq_or_ne q 0 with rfl | q0
    · exact ⟨hPs hp i0 (e.trans (x0.1.trans p0.symm)), rfl⟩
    · refine absurd ?_ hg
      rcases eq_or_ne q 1 with rfl | q1
      · rw [goal, ← x0.2, ← e]; exact ht p hp
      · exact absurd (fr_open Φ.a z.x hq q0 q1) (disjoint_left.1 h.way.off (hP.1 ▸ e ▸ ht p hp))
  · intro p hp q hq e
    by_cases h0 : q = 0
    · subst h0
      exact .inl ⟨fr_inj _ L.simple hp i0 (e.trans (x0.1.trans f0.1.symm)), rfl⟩
    · by_cases h1 : q = 1
      · subst h1
        exact .inr ⟨fr_inj _ L.simple hp i1 (e.trans (x0.2.trans f0.2.symm)), rfl⟩
      · exact absurd (fr_open Φ.a z.x hq h0 h1) (disjoint_left.1 L.apart (e ▸ fT p hp))
  · intro r hr
    have : lne z σ (-r) = lne z σ.opp r := by unfold lne; rw [opp_sign, mul_neg, neg_mul]
    rw [this]
    exact on σ.opp _ (congrArg _ s2) f0.2 r hr

end IGBlueprint.Lib.N11_4Sqf
