import IGBlueprint.Lib.N78_MpqFrm
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N11_2FinSta
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N5_2

/-!
# Node 78.1, pockets: `E3.pocket_before`

The chamber which reaches the right edge starts at the last common point of the two pieces of the held path, so the moving path has passed all the pockets away from this edge
when it comes there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mpq

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Piece.N77_4 (extPath extPath_mid uc)
open IGBlueprint.Piece.N78_LastChamber (Path Held)

section curve
variable {c : Curve} {s : ℝ} {y z : Sph}

theorem mem_part (hs : s ∈ unitInterval) : y ∈ (c.part 0 s).trace ↔ ∃ t ∈ Icc (0:ℝ) s, c.run t = y := by
  rw [N15_1.trace_part c le_rfl hs.1 hs.2]
  rfl

theorem first_part (hs : s ∈ unitInterval) (hy : y ∈ (c.part 0 s).trace) : c.firstTime {y} = s * (c.part 0 s).firstTime {y} := by
  set Y := c.part 0 s with hY
  set t' := Y.firstTime {y} with ht'
  have ht'm : t' ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have h1 : c.run (s * t') = y := by
    rw [← N11_2FinSta.run_part (a := c) hs ht'm, ← hY]
    exact (N17_2Step.firstTime_spec hy).2
  have hst : s * t' ∈ unitInterval := unitInterval.mul_mem hs ht'm
  have h2 : c.firstTime {y} ≤ s * t' := N15_3G1Cut.firstTime_le hst h1
  refine le_antisymm h2 ?_
  set t := c.firstTime {y} with ht
  have htm : t ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have h3 : c.run t = y := (N17_2Step.firstTime_spec (h1 ▸ ⟨_, hst, rfl⟩ : y ∈ c.trace)).2
  rcases hs.1.lt_or_eq with h0 | h0
  · have hts : t ≤ s := h2.trans (mul_le_of_le_one_right hs.1 ht'm.2)
    have hq : t / s ∈ unitInterval := ⟨div_nonneg htm.1 hs.1, (div_le_one h0).2 hts⟩
    have h4 : Y.run (t / s) = y := by
      rw [hY, N11_2FinSta.run_part (a := c) hs hq, mul_div_cancel₀ _ h0.ne']
      exact h3
    have h5 : t' ≤ t / s := N15_3G1Cut.firstTime_le hq h4
    calc s * t' ≤ s * (t / s) := mul_le_mul_of_nonneg_left h5 hs.1
      _ = t := mul_div_cancel₀ _ h0.ne'
  · rw [← h0, zero_mul]; exact htm.1

theorem part_scale (c : Curve) {s a b : ℝ} (hs : s ∈ unitInterval) (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part 0 s).part a b = c.part (s * a) (s * b) := by
  refine N5_2.ofFun_congr fun r hr => ?_
  have h : a + (b - a) * r ∈ unitInterval := by
    constructor
    · nlinarith [ha.1, hb.1, hr.1, hr.2]
    · nlinarith [ha.2, hb.2, hr.1, hr.2]
  rw [N11_2FinSta.run_part (a := c) hs h]
  congr 1
  ring

theorem between_part (hs : s ∈ unitInterval) (hy : y ∈ (c.part 0 s).trace) (hz : z ∈ (c.part 0 s).trace) :
    (c.part 0 s).between y z = c.between y z := by
  change (c.part 0 s).part ((c.part 0 s).firstTime {y}) ((c.part 0 s).firstTime {z}) = c.part (c.firstTime {y}) (c.firstTime {z})
  rw [part_scale c hs (N15_3G1Cut.firstTime_mem _ _) (N15_3G1Cut.firstTime_mem _ _), first_part hs hy, first_part hs hz]

/-- A point which is hit before the hitting point `z` lies on the path stopped at `z`. -/
theorem mem_through (hy : y ∈ c.trace) (h : c.firstTime {y} ≤ c.firstTime {z}) : y ∈ (c.through {z}).trace :=
  (mem_part (N15_3G1Cut.firstTime_mem _ _)).2 ⟨_, ⟨(N17_2Step.firstTime_spec hy).1.1, h⟩, (N17_2Step.firstTime_spec hy).2⟩

end curve

theorem leave_near {f : SphereMap} {U : Region} {x y : Sph} (h : StripChart f U x y) : y ∈ closure U := by
  obtain ⟨⟨⟨hu, fc⟩, -, fy⟩, -⟩ := h
  rw [← hu.2.2.1.image_eq, ← fy]
  exact fc.image_closure (mem_image_of_mem f IGBlueprint.Lib.N1_1.pole_mem_closure_half)

variable {I : AnnularCut} {A X : Curve} {s : Bool} {F h₀ h₁ : ℝ} {b c a₀ a₁ : ℝ → ℂ}

/-- A common point of the two pieces, with its times. -/
theorem Fr.times (R : Fr I A X s F h₀ h₁ b c a₀ a₁) {p : Sph} (hp : p ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc (0:ℝ) 1, p = pt (b t) ∧ b t = c r := by
  obtain ⟨h1, h2⟩ := hp
  rw [R.first] at h1
  rw [R.second] at h2
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h1
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h2
  exact ⟨t, ht, r, hr, rfl, (OnePoint.coe_injective e).symm⟩

/-- The moving path comes to a common point of the two pieces not later than to the entrance of the chamber at the right edge. -/
theorem Fr.before (R : Fr I A X s F h₀ h₁ b c a₀ a₁) (hm : 0 < I.modulus) {D0 : Chamber} (h0 : D0 ∈ I.disks A s) (e0 : (closure D0.U ∩ I.oneEdge).Nonempty)
    {p : Sph} (hp : p ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace) (pX : p ∈ X.trace) (qX : D0.enter ∈ X.trace) :
    X.firstTime {p} ≤ X.firstTime {D0.enter} := by
  obtain ⟨P, near⟩ := R.pocket D0 h0 e0
  obtain ⟨σ, hX⟩ := R.held
  have lx := (hX.cross hm).properLine hm
  have lb := R.pb.toCross.properLine hm
  have lc := R.pc.toCross.properLine hm
  have B1 : Below (extPath b) (extPath (uc X)) := IGBlueprint.Piece.below_of_down lb lx R.low
  have B2 : Below (extPath (uc X)) (extPath c) := IGBlueprint.Piece.below_of_up lx lc R.high
  obtain ⟨t, ht, r, hr, ep, tr⟩ := R.times hp
  obtain ⟨t0, ht0, r0, hr0, eq, tr0⟩ := R.times h0.2.2.2.1
  have le : t ≤ t0 := by
    by_contra hn
    refine P.no_later hm R.lt (R.pb.bank hm) (R.pc.bank hm) (B1.trans B2) (sq := t0) (tq := r0) (sp := t) (tp := r) ?_ ?_ (not_le.1 hn) ?_
    · rw [extPath_mid _ ht0, extPath_mid _ hr0, tr0]
    · rw [extPath_mid _ ht, extPath_mid _ hr, tr]
    · rw [extPath_mid _ ht0, ← eq]; exact near
  rcases le.eq_or_lt with rfl | lt
  · rw [ep, ← eq]
  by_contra hn
  have hn := not_le.1 hn
  rw [hX.trace] at pX qX
  obtain ⟨_, ⟨u, hu, rfl⟩, eu⟩ := pX
  obtain ⟨_, ⟨v, hv, rfl⟩, ev⟩ := qX
  rw [← eu, ← ev] at hn
  have o := IGBlueprint.Piece.order_of_times (B := X) (g := pt ∘ uc X) (OnePoint.continuous_coe.comp_continuousOn (hX.cross hm).cont)
    (OnePoint.coe_injective.comp_injOn (hX.cross hm).inj) (by rw [hX.trace, image_comp]) (hX.run (left_mem_Icc.2 zero_le_one)) hv hu hn
  have o' := IGBlueprint.Piece.N77_2Fin.contact_order lb lx B1 (x := t) (y := t0) (x' := u) (y' := v)
    (by rw [extPath_mid _ ht, extPath_mid _ hu]; exact OnePoint.coe_injective (ep.symm.trans eu.symm))
    (by rw [extPath_mid _ ht0, extPath_mid _ hv]; exact OnePoint.coe_injective (eq.symm.trans ev.symm)) lt
  linarith

end IGBlueprint.Lib.N78_Mpq

namespace IGBlueprint.E3
open AnnularCut IGBlueprint.Lib.N78_Mpq

theorem pocket_before (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s,
      (closure D0.U ∩ I.oneEdge).Nonempty →
      D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U := by
  intro D hD dis D0 h0 e0
  refine ⟨?_, IGBlueprint.Piece.pocket_inside I hI hs A B s hB D hD dis⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B s hB
  obtain ⟨f, ch⟩ := hD.2.1
  have ent := hD.2.2.2.1
  have lv := (hD.2.2.2.2.resolve_left fun h => Set.disjoint_left.1 dis (leave_near ch) h).1
  have on := fun p hp => (IGBlueprint.PassesProof.passes_at I hI hs A B s hB p hp).1
  have q := on _ h0.2.2.2.1
  exact between_part (Lib.N15_3G1Cut.firstTime_mem _ _) (mem_through (on _ ent) (R.before hm h0 e0 ent (on _ ent) q))
    (mem_through (on _ lv) (R.before hm h0 e0 lv (on _ lv) q))

end IGBlueprint.E3
