import IGBlueprint.Lib.N11_4SrcAsm
import IGBlueprint.Lib.N11_4SrcRec

/-! # Node 11.4, the middle of a walk: `SiteStepA`, the arcs of the first end at a state

`siteStepA`: **`N11_4Sqg.SiteStepA`**. At an idle state there is no stroke (`Stroke.busy`), so the clause `strokes` of `Site` holds there. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Sqg (HullA Sound arcX arcY arc₁ arc₂ fam₁ famX famY Arc Ini Order SiteStepA)
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff)
open IGBlueprint.Lib.N11_4Sqm (mem_up zm_half)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- What the first arc of a gate gives. -/
structure First (Φ : Strand A) (N C : Set Sph) (z : Pt) (j : Fin 3) (a : Curve) : Prop where
  arc : Arc N C a
  ini : Ini (fam₁ Φ.J₀ Φ.i Φ.s j) a
  meet : a.trace ∩ (arcY Φ (key Φ z)).trace ⊆ C
  half : ∀ p, zt Φ p ∈ a.trace → p ∈ closure half
  rail : ∀ p, zt Φ p ∈ a.trace → zt Φ p ∉ N → zt Φ p ∉ C → p ∈ bk₁ Φ j z
  cov : j ≠ 0 → ∀ p ∈ z.x.trace, zt Φ p ∈ N ∨ zt Φ p ∈ C ∨ zt Φ p ∈ a.trace

namespace Sit

variable (T : Sit Φ N₀ B₀ z N C)
include T

theorem first_zero (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : First Φ N C z 0 (N11_4Sqg.rayArc Φ.J₀ Φ.s) := by
  have F := T.flank_ray
  have ray : ∀ p, zt Φ p ∈ (N11_4Sqg.rayArc Φ.J₀ Φ.s).trace → p ∈ closure Φ.s.physicalRay := fun p k => N11_4Sdy.ray_tr Φ.s ▸ F.back k
  have hh : ∀ p, zt Φ p ∈ (N11_4Sqg.rayArc Φ.J₀ Φ.s).trace → p ∈ closure half := fun p k => (N9_4Fin.ray_chord Φ.s).2.2 (F.back k)
  refine ⟨F.arc, ?_, ?_, hh, fun p k hN hC => ?_, fun k => absurd rfl k⟩
  · unfold fam₁; rw [ite_eq_left rfl, ite_eq_left (T.boxJ hb)]
    exact ⟨_, rfl, N10_6.prefix_refl _⟩
  · rintro q ⟨h1, h2⟩
    obtain ⟨p, -, rfl⟩ := F.sub h1
    rw [arcY_box hb] at h2
    exact absurd ((T.box hb).half p (zoom_mem.1 h2)) (N11_4Rch.ray_off _ (ray p h1))
  · unfold bk₁; rw [ite_eq_left rfl]
    exact ⟨(T.box_ray hb (T.near_wnd (hh p k) hC)).2 (ray p k), fun m => (T.ray_path hb (ray p k) m).elim hN hC⟩

theorem first_one {j : Fin 3} (hj : j ≠ 0) : First Φ N C z j (arcX Φ (key Φ z)) := by
  obtain ⟨F, i⟩ := T.flank_x
  refine ⟨F.arc, ?_, T.x_off, fun p k => T.r.1.around.mid.1.1.2.2 (F.back k), fun p k _ _ => ?_, fun _ => F.cov⟩
  · unfold fam₁; rw [ite_eq_right hj]; exact i
  · unfold bk₁; rw [ite_eq_right hj]; exact T.mid_open k

theorem ini_y : Ini (famY Φ.J₀ Φ.i Φ.s) (arcY Φ (key Φ z)) := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · rw [arcY_box hb]; exact (T.box hb).ini
  · obtain ⟨Y, B⟩ := T.bed hb; exact B.ini

theorem arc_y : Arc N C (arcY Φ (key Φ z)) := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · rw [arcY_box hb]; exact (T.box hb).arc
  · obtain ⟨Y, B⟩ := T.bed hb; exact B.flank.arc

theorem y_half {p : Sph} (h : zt Φ p ∈ (arcY Φ (key Φ z)).trace) : p ∈ closure half := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · rw [arcY_box hb] at h; exact subset_closure ((T.box hb).half p (zoom_mem.1 h))
  · obtain ⟨Y, B⟩ := T.bed hb; exact B.chord.2.2 (B.flank.back h)

/-- **The clauses of `Site`**, for a first arc `a`. -/
theorem site (idle : z.μ = .idle → ∀ σ, ¬Stroke Φ z σ) {j : Fin 3} (hj : j ≠ 2) {a : Curve} (F : First Φ N C z j a)
    (o : Order Φ z j N C a (arcY Φ (key Φ z))) : N11_4Sqg.Site Φ (6 * Φ.L) z j N C a (arcY Φ (key Φ z)) := by
  have L0 := T.L0
  have eg : gEnd Φ j = Φ.a := ite_eq_right hj
  have half' : ∀ p, zt Φ p ∈ a.trace ∪ (arcY Φ (key Φ z)).trace → p ∈ closure half := fun p k => k.elim (F.half p) T.y_half
  have wide : ∀ p ∈ closure half, p ∉ Φ.a.near (Φ.h Φ.a - 6 * Φ.L) → zt Φ p ∈ C := fun p hp k => T.low (zm_half _ _ hp) fun m => k (by
    rw [sub_eq_add_neg]; exact (zt_near _ _ _).1 m)
  refine
    { pair := T.H.pair
      arc₁ := F.arc
      arc₂ := T.arc_y
      meet := F.meet
      rail₁ := ?_
      rail₂ := ?_
      cover := ?_
      launch := ?_
      goal := ?_
      marks := ?_
      strokes := ?_
      near := ?_
      wide := ?_
      recs := ?_
      order := o } <;> rw [eg]
  · intro p hp
    have hp := mem_up.1 hp
    exact F.rail p hp.1 (fun k => hp.2 (Or.inl k)) fun k => hp.2 (Or.inr k)
  · intro p hp
    have hp := mem_up.1 hp
    unfold bk₂; rw [ite_eq_right hj]
    exact T.rail_y hp.1 fun k => hp.2 (Or.inr k)
  · rintro p ⟨hh, hp⟩
    refine mem_up.2 ?_
    have y : zt Φ p ∈ N ∨ zt Φ p ∈ C ∨ zt Φ p ∈ (arcY Φ (key Φ z)).trace → zm Φ.a (Φ.h Φ.a) p ∈ N ∪ C ∪ a.trace ∪ (arcY Φ (key Φ z)).trace := by
      rintro (k | k | k)
      exacts [Or.inl (Or.inl (Or.inl k)), Or.inl (Or.inl (Or.inr k)), Or.inr k]
    rcases hp with (hp | hp) | hp
    · by_cases j0 : j = 0
      · rw [ite_eq_left j0] at hp; exact hp.elim
      rw [ite_eq_right j0] at hp
      rcases F.cov j0 p hp with k | k | k
      exacts [Or.inl (Or.inl (Or.inl k)), Or.inl (Or.inl (Or.inr k)), Or.inl (Or.inr k)]
    · exact y (T.cov_y hh (Or.inl hp))
    · exact y (T.cov_y hh (Or.inr hp))
  · exact mem_up.2 T.launch
  · rw [ite_eq_right hj, T.r.1.goal, turn_zero]
    refine mem_up.2 ?_
    show zt Φ (tip Φ.b) ∈ C
    rw [zt_tip]; exact T.tipC
  · intro v hv hq
    have hq := mem_up.1 hq
    exact hq.2 (Or.inr (T.marks_off hv (half' _ hq.1) fun k => hq.2 (Or.inl k)))
  · exact fun σ s p hp => mem_up.2 (T.strokes idle s p hp)
  · intro p hp hn
    rw [mem_up] at hn
    have h1 : p ∈ Φ.a.near (Φ.h Φ.a - 6 * Φ.L) := by by_contra k; exact hn (Or.inr (wide p hp k))
    have h2 : p ∉ Φ.a.near (Φ.h Φ.a + 11 / 2 * Φ.L) := fun k => hn (Or.inl (T.deep (zm_half _ _ hp) ((zt_near _ _ _).2 k)))
    refine ⟨?_, N10_9Fin.near_mono (by linarith) h1⟩
    rcases near_iff.1 h1 with h3 | ⟨h3, h4, h5⟩
    · exact absurd (h3 ▸ tip_near _ _) h2
    · have h6 : ¬Φ.h Φ.a + 11 / 2 * Φ.L < Φ.a.sign * level p := fun k => h2 (near_iff.2 (Or.inr ⟨h3, h4, k⟩))
      rw [abs_le]
      revert h5 h6
      cases Φ.a <;> simp only [End.sign] <;> intro h5 h6 <;> constructor <;> linarith
  · exact fun p hp k => mem_up.2 (wide p hp k)
  · intro hi p hp
    have hp := mem_up.1 hp
    exact T.known hi (fun k => hp.2 (Or.inl k)) fun k => hp.2 (Or.inr k)

/-- **The arcs at a state.** -/
theorem step (idle : z.μ = .idle → ∀ σ, ¬Stroke Φ z σ) {j : Fin 3} (hj : j ≠ 2) (ha : Act j z) :
    Ini (fam₁ Φ.J₀ Φ.i Φ.s j) (arc₁ Φ j (key Φ z)) ∧ Ini (famY Φ.J₀ Φ.i Φ.s) (arc₂ Φ j (key Φ z)) ∧
      (Order Φ z j N C (arc₁ Φ j (key Φ z)) (arc₂ Φ j (key Φ z)) → N11_4Sqg.Site Φ (6 * Φ.L) z j N C (arc₁ Φ j (key Φ z)) (arc₂ Φ j (key Φ z))) := by
  have F : First Φ N C z j (arc₁ Φ j (key Φ z)) := by
    unfold arc₁
    by_cases j0 : j = 0
    · subst j0; rw [ite_eq_left rfl]; exact T.first_zero (T.r.1.fresh (ha rfl)).1
    · rw [ite_eq_right j0]; exact T.first_one j0
  exact ⟨F.ini, T.ini_y, T.site idle hj F⟩

end Sit

/-- **A3 of `SetStepA`**: `N11_4Sqg.SiteStepA`. -/
theorem siteStepA : SiteStepA := fun _ _ _ _ _ _ _ S h r hj ha => Sit.step ⟨S, h, r⟩ (fun k _ s => s.busy k) hj ha

end IGBlueprint.Lib.N11_4Src
