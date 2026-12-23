import IGBlueprint.Lib.N57_2FinHol
import IGBlueprint.Lib.N57_2FinUnq
import IGBlueprint.Lib.N57_2FinKap

/-!
# Node 57.2: bands in the closed half-plane

`Is B Y`: `B` are banks of `Y` in the half-plane. `Is.uniq`: there is at most one such pair. `Is.tb`: cut at a separating time. `Is.map`: the image under
the lifted chart.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp radialCoverInv_bijOn)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

/-- `B` are banks of `Y` in the half-plane. -/
structure Is (B : BankPair) (Y : Curve) : Prop where
  ord : B.ordered Y
  sub : B.closed ⊆ closure half
  disk : ∀ C ∈ B.disks, C.U ⊆ half

variable {B B' Z : BankPair} {X Y : Curve} {a : ℝ}

/-- The closed band is the filled path. -/
theorem Is.fill (h : Is B Y) : B.closed = coverFill Y.trace := by
  have hP := pre_of_ordered h.ord
  refine fill_cover (band_closed B) h.ord.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected (fun h1 => south_out (h.sub h1)) (trace_closed hP) ?_
  rw [h.ord.2.2.2.2.2.2.2.2.2.2.2.2]; exact rim_trace hP

/-- **The banks are unique.** -/
theorem Is.uniq (h : Is B Y) (h' : Is B' Y) : B = B' :=
  banks_eq' h.ord h'.ord rfl rfl (fun C hC hp => N17_2Comp.pole_not_mem_half (h.disk C hC hp)) (h.fill.trans h'.fill.symm)

/-- **A cut of the curve lies on both banks.** -/
theorem bank_through {G : Set Chamber} (h : Pre Z G X) (hc : Cut X.run a) (s : Side) : X.run a ∈ (Z s).trace := by
  have hm : IsPreconnected (Z s).trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
  have hcl : ∀ {p q : ℝ}, IsClosed (X.run '' Icc p q) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have hcov : (Z s).trace ⊆ X.run '' Icc 0 a ∪ X.run '' Icc a 1 := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h.back s).1 hw
    rcases le_total u a with h3 | h3
    · exact Or.inl ⟨u, ⟨hu.1, h3⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨h3, hu.2⟩, rfl⟩
  obtain ⟨w, hw, ⟨u, hu, e1⟩, v, hv, e2⟩ := isPreconnected_closed_iff.1 hm _ _ hcl hcl hcov
    ⟨X.start, (h.walk s).2.2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, 0, ⟨le_rfl, hc.1.1.le⟩, rfl⟩
    ⟨X.finish, (h.walk s).2.1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, 1, ⟨hc.1.2.le, le_rfl⟩, rfl⟩
  have e3 := (hc.2 u hu v hv (e1.trans e2.symm)).1
  rw [← e1, e3] at hw; exact hw

theorem ends_of (h : Z.ordered X) : Ends Z X := by
  refine ⟨h.1, ?_⟩
  have hm : ∀ s, X.start ∈ (Z s).trace := fun s => by rw [← (h.1 s).2.2]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨u, hu⟩ := encard_eq_one.1 ((pre_of_ordered h).once X.start ⟨hm _, hm _⟩)
  have h0 : (0:ℝ) ∈ X.times X.start := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [hu] at h0 ⊢; rw [mem_singleton_iff.1 h0]

/-- **The banks after a cut.** -/
theorem Is.tb (h : Is Z X) (hc : Cut X.run a) : Is (Tb Z X a) (X.part a 1) ∧ (Tb Z X a).disks = late Z.disks X a ∧ (Tb Z X a).closed ⊆ Z.closed := by
  have t := trunc_tb (ends_of h.ord) hc (bank_through (pre_of_ordered h.ord) hc)
  obtain ⟨h1, h2, h3⟩ := trunc_ordered h.ord t
  exact ⟨⟨h1, h3.trans h.sub, fun C hC => h.disk C (h2 ▸ hC : C ∈ late Z.disks X a).1⟩, h2, h3⟩

section Chart

variable {W : Angle} {T : ℝ≥0} (hA : AllGen W)
include hA

/-- The image of an interior point is not on the past path. -/
theorem half_free {x : Sph} (hx : x ∈ half) : ph W T (wc x) ∉ Str W T := by
  rintro ⟨r, hr, j, e⟩
  have h1 := (Ph_image hA (T := T) (ph_pos hA (half_wc hx))).1 ⟨x, hx, by unfold Ph; rw [ite_eq_right (half_ne hx)]⟩
  refine traceSet_disjoint (hA.gen0 T) ?_ h1
  have h2 := coverTip_add_mem hA.cont (fun r _ => hA.gen0 r) hr j
  have h3 : ph W T (wc x) + W 0 = radialCoverTip W r + 2 * π * j := by rw [e]; ring
  rw [h3]; exact h2

theorem Ph_conf {z : ℂ} (hz : pt z ∈ half) : Ph W T (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (Ph W T)) z := by
  have h1 := Ph_half hA (T := T) hz
  refine ⟨fun e => N17_2Comp.pole_not_mem_half (e ▸ h1), ?_⟩
  have hzi : 0 < z.im := pt_half.1 hz
  have hz0 : z ≠ 0 := fun e => by rw [e] at hzi; exact lt_irrefl _ hzi
  have hO : ∀ᶠ y in 𝓝 z, 0 < y.im := (Complex.continuous_im.continuousAt).eventually_const_lt hzi
  have e : localCoord (Ph W T) =ᶠ[𝓝 z] fun y => -(ph W T (-y⁻¹))⁻¹ := by
    filter_upwards [hO] with y hy
    have hy0 : y ≠ 0 := fun e => by rw [e] at hy; exact lt_irrefl _ hy
    have hyh : pt y ∈ half := pt_half.2 hy
    show value (Ph W T (pt y)) = _
    unfold Ph
    rw [ite_eq_right (half_ne hyh), N59_2Fin.wc_pt hy0]
    have h2 : ph W T (-y⁻¹) ≠ 0 := fun e => by
      have h3 := ph_pos hA (T := T) (half_wc hyh)
      rw [N59_2Fin.wc_pt hy0, e] at h3; exact lt_irrefl _ h3
    show value (exchange (pt _)) = _
    rw [N59_2Fin.exchange_of_ne h2]; rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  have hw := half_wc hz
  rw [N59_2Fin.wc_pt hz0] at hw
  have hHo : IsOpen (H : Set ℂ) := isOpen_lt continuous_const Complex.continuous_im
  have h4 : DifferentiableAt ℂ (ph W T) (-z⁻¹) := (ph_diff hA).differentiableAt (hHo.mem_nhds hw)
  have h5 : DifferentiableAt ℂ (fun y => ph W T (-y⁻¹)) z := DifferentiableAt.comp z h4 (differentiableAt_inv hz0).neg
  exact (h5.inv fun e => by have := ph_pos hA (T := T) hw; rw [e] at this; exact lt_irrefl _ this).neg

/-- **The image of the banks** under the lifted chart. -/
theorem Is.map (h : Is B Y) (hf : Y.finish = pt 0) (hq : ∀ w ∈ Y.trace, w ≠ pt 0 → ph W T (wc w) ∉ Str W T) :
    Is (B.projected (Ph W T)) (Y.map (Ph W T)) ∧ (B.projected (Ph W T)).disks = (fun C => C.image (Ph W T)) '' B.disks ∧
      (B.projected (Ph W T)).closed = Ph W T '' B.closed ∧ Emb (Ph W T) B B.disks := by
  have hP := pre_of_ordered h.ord
  have hfree : ∀ x ∈ B.closed, x ≠ pt 0 → ph W T (wc x) ∉ Str W T := by
    rintro x (hx | hx) hx0
    · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
      exact half_free hA (h.disk C hC hxC)
    · exact hq x (rim_trace hP hx) hx0
  have hE : Emb (Ph W T) B B.disks := by
    refine ⟨(Ph_cont hA).mono h.sub, fun x hx y hy e => Ph_inj hA (h.sub hx) (h.sub hy) e (hfree x hx), fun C hC hp =>
      N17_2Comp.pole_not_mem_half (h.disk C hC hp), fun C hC z hz => Ph_conf hA (h.disk C hC hz)⟩
  have h1 := pre_map hP hE
  have h2 := closed_map hP hE
  have h3 := disks_eq h1
  refine ⟨⟨ordered_of h1 (band_closed _) ?_, ?_, ?_⟩, h3, h2, hE⟩
  · rw [h2]
    refine no_hole hA (band_closed B) h.sub ?_ h.ord.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected hfree
    rw [← hf, ← (h.ord.1 .left).2.1]; exact walk_closed _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rw [h2]; rintro _ ⟨x, hx, rfl⟩; exact Ph_mem hA (h.sub hx)
  · rw [h3]
    rintro _ ⟨C, hC, rfl⟩ _ ⟨x, hx, rfl⟩
    exact Ph_half hA (h.disk C hC hx)

end Chart

end IGBlueprint.Lib.N57_2Fin
