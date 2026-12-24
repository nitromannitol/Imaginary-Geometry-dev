import IGBlueprint.Lib.N78_MwcEnt
import IGBlueprint.Lib.N77_5FinFstSwp

/-!
# Node 78.1, `CoverStep`: the crossing pair of a cut has the readings

`roles`: from `crossProp` to the lifts, with the times of the whole paths in the region. `hit_first`, `hit_second`: `hit_of` for the first and for the second
path held.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Mok (full)

variable {I : AnnularCut} {A B X Xh Xm : Curve} {second s s' : Bool} {βA βB β : ℝ → ℂ} {θA θB θ : ℝ → ℝ} {t₁ t₂ r₁ r₂ : ℝ} {M : Passage}

/-- One path of the pair. -/
structure Role (I : AnnularCut) (s : Bool) (X B : Curve) (β : ℝ → ℂ) (θ : ℝ → ℝ) (t₁ t₂ : ℝ) : Prop where
  lift : Lifted I s X t₁ t₂ β
  curve : B = liftCurve β
  ride : Rides B β θ
  lt : t₁ < t₂
  inside : ∀ r ∈ Ioo (0:ℝ) 1, X.run r ∈ I.region → r ∈ Ioo t₁ t₂
  free : ∀ v w : ℝ, t₁ ≤ v → v < w → w ≤ t₂ → ∃ r ∈ Ioo v w, X.run r ∉ I.stub.trace

theorem roles (hI : I.marked) (hs : I.separated) (hsm : I.stubMark) {x B' : DirectedPair} (hx1 : x.1 ∈ properCurves) (hx2 : x.2 ∈ properCurves)
    {τ : ℝ} (hst : I.stub = orderedPrefix x.1 τ) (h1 : singleTip x.1 τ) {a b : Passage} (hab : orderedLifts a b x) (hc : crossProp I x B')
    (tail1 : x.1.part (x.1.firstTime (frontier I.outer.region)) 1 = I.outer.paths.1.between (x.1.run (x.1.firstTime (frontier I.outer.region))) pole)
    (tail2 : x.2.part (x.2.firstTime (frontier I.outer.region)) 1 = I.outer.paths.2.between (x.2.run (x.2.firstTime (frontier I.outer.region))) pole) :
    (∃ β θ t₂, Role I false x.1 B'.1 β θ ((coordinateRay x.1).capTime x.1 τ) t₂) ∧ ∃ β θ t₁ t₂, Role I true x.2 B'.2 β θ t₁ t₂ := by
  obtain ⟨ca, cb⟩ := cuts_of_ordered hab
  have hM := mid_of_ordered hab
  obtain ⟨hg, o, hη, clA⟩ := N78_OlfFin.clock_of ca hab.1
  obtain ⟨-, o', -, clB⟩ := N78_OlfFin.clock_of cb hab.2.1
  obtain ⟨g1, g2⟩ := N78_LshFin.good_of hc
  obtain ⟨⟨ho, f1, f2⟩, -, -, l1, l2, -⟩ := hc
  obtain ⟨β₁, θ₁, L1, e1, R1⟩ := lifted_of hI hs hsm hx1 (runs_of ca.line clA) g1 (ho.1 false).2.2.2.2.2 l1 f1 tail1
  obtain ⟨β₂, θ₂, L2, e2, R2⟩ := lifted_of hI hs hsm hx2 (runs_of cb.line clB) g2 (ho.1 true).2.2.2.2.2 l2 f2 tail2
  have T1 := N78_OlfFin.times_lt hI hsm L1
  have T2 := N78_OlfFin.times_lt hI hsm L2
  have htr := (N78_OlfFin.fill_ex (I := I) hg hη hst).2
  have q1 : Role I false x.1 B'.1 β₁ θ₁ _ _ := ⟨L1, e1, R1, T1, fun r hr h => by
      obtain ⟨z, rfl⟩ := clA.surj r hr
      exact N78_OlfFin.times_first hI hg hη clA hst h1 L1 (by rw [← clA.run]; exact h), N78_OlfFin.free_first hI hg hst h1 L1⟩
  rw [N78_OlfFin.first_time hI hg hst h1 L1] at q1
  exact ⟨⟨_, _, _, q1⟩, _, _, _, _, L2, e2, R2, T2, fun r hr h => by
      obtain ⟨z, rfl⟩ := clB.surj r hr
      exact N78_OlfFin.times_second hx1 hx2 hg hη clA clB hM hst hs hsm L2 (by rw [← clB.run]; exact h),
    N78_OlfFin.free_second hM clB htr ⟨L2.times.1, L2.times.2.2⟩⟩

/-- `hit_of` with the readings filled in. -/
theorem hit_core (hI : I.marked) (hs : I.separated) (hsm : I.stubMark) (o : I.ordered (if second then (A, B) else (B, A)))
    (hXh : Xh ∈ properCurves) (hXm : Xm ∈ properCurves) (RH : Role I s Xh A βA θA t₁ t₂) (RM : Role I s' Xm B βB θB r₁ r₂)
    (hO : orderedLifts (heldLift Xh) M (Xh, Xm))
    (hc : ∀ U, IsComp ((heldLift Xh).gapRegion ((heldLift Xh).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift Xh) ((heldLift Xh).translate 1) ∧ l.scaled) ∧ points l.dom = U)
    {σ : ℝ → ℝ} (T : Tm Xh (heldLift Xh).pos σ) (hr : second = false → 0 < r₁)
    (bank : ∀ (Λ : ℂ → ℂ) (n : ℤ), Lg I Λ → (∀ u ∈ dom t₁ t₂, βA u ∈ Fine I ∧ Λ (βA u) = deck n ((heldLift Xh).pos (σ (plc t₁ t₂ u)))) → second = true →
      (∀ y ∈ Icc I.driver I.force, (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck n ∘ (heldLift Xh).pos)) ∧
      ∀ y ∈ Icc I.force (I.driver + fullTurn), (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck (n + 1) ∘ (heldLift Xh).pos))
    {D₀ : Chamber} (hD : D₀ ∈ I.disks A second) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    full I A second = ∅ ∨ ∃ m ∈ lensIdx Xh, I.logPoint (value D₀.enter) = expPacked (lensAt Xh m).entry := by
  obtain ⟨cL, cM⟩ := cuts_of_ordered hO
  obtain ⟨hgM, -⟩ := N78_OlfFin.clock_of cM hO.2.1
  obtain ⟨⟨σB, k1, k2, k3, k4⟩, -⟩ := N78_FlfFin.exists_line cM hO.2.1 hgM 0
  have TB : Tm Xm M.pos σB := ⟨k1, k2, k4⟩
  obtain ⟨Λ, hΛ⟩ := exists_lg hI
  obtain ⟨n, hn⟩ := read_line hΛ cL.line.cont T RH.lift RH.lt
  obtain ⟨k, hk⟩ := read_line hΛ cM.line.cont TB RM.lift RM.lt
  have side := held_sides hI hsm hΛ cL hO.1 T RH.lift RH.lt RH.inside RH.free hn
  have rA : ∀ u ∈ Ico (0:ℝ) 1, βA u ∈ Fine I → Λ (βA u) ∈ range (deck n ∘ (heldLift Xh).pos) := fun u hu hF => by
    have h0 : 0 ≤ plc t₁ t₂ u := by
      unfold plc; nlinarith [RH.lift.times.1, mul_nonneg (sub_nonneg.2 RH.lt.le) hu.1]
    refine ⟨_, ((hn u ⟨hu, lt_of_le_of_ne h0 fun h => hF.2.1 ?_⟩).2).symm⟩
    rw [RH.lift.reads u (Ico_subset_Icc_self hu), show t₁ + (t₂ - t₁) * u = 0 from h.symm]
    exact hXh.1
  refine hit_of (y := fun u => σB (plc r₁ r₂ u)) hI hs o hΛ RH.lift RH.curve RH.ride RM.lift RM.ride hO hc rA side RM.lt hr (fun h => ?_) hk
    (TB.up RM.lt RM.lift.times.2.2) (fun h b => ?_) (fun h => (bank Λ n hΛ hn h).1) (fun h => (bank Λ n hΛ hn h).2) hD hl
  · rw [RM.lift.reads 0 ⟨le_rfl, zero_le_one⟩, h]
    simp only [mul_zero, add_zero]; exact hXm.1
  · obtain ⟨τ, hτ, e⟩ := k3 (b - 1)
    have hu : τ / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := dom_of RM.lift.times.1 RM.lt hu
    refine ⟨_, hd, ?_⟩
    have h1 : plc r₁ r₂ (τ / 2) < τ := by
      unfold plc
      rw [h]
      nlinarith [RM.lift.times.2.2, hu.1, hτ.1]
    have := k2 (plc_mem RM.lt RM.lift.times.2.2 hd) hτ h1
    linarith

variable {x B' : DirectedPair} {τ : ℝ}

/-- **The first path is held.** -/
theorem hit_first (hI : I.marked) (hs : I.separated) (hsm : I.stubMark) (hx1 : x.1 ∈ properCurves) (hx2 : x.2 ∈ properCurves)
    (hst : I.stub = orderedPrefix x.1 τ) (h1 : singleTip x.1 τ) (hab : orderedLifts (heldLift x.1) M x) (o : I.ordered B')
    (R1 : Role I false x.1 B'.1 βA θA ((coordinateRay x.1).capTime x.1 τ) t₂) (R2 : Role I true x.2 B'.2 βB θB r₁ r₂)
    (hc : ∀ U, IsComp ((heldLift x.1).gapRegion ((heldLift x.1).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift x.1) ((heldLift x.1).translate 1) ∧ l.scaled) ∧ points l.dom = U)
    {D₀ : Chamber} (hD : D₀ ∈ I.disks B'.1 true) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    full I B'.1 true = ∅ ∨ ∃ m ∈ lensIdx x.1, I.logPoint (value D₀.enter) = expPacked (lensAt x.1 m).entry := by
  obtain ⟨ca, -⟩ := cuts_of_ordered hab
  obtain ⟨hg, -⟩ := N78_OlfFin.clock_of ca hab.1
  obtain ⟨σ, H⟩ := N78_FlfFin.exists_setup hI hs ca hab.1 hg h1 hst
  obtain ⟨m₁, m₂, K⟩ := N78_FlfFin.exists_marks hsm
  refine hit_core (second := true) hI hs hsm (B := B'.2) o hx1 hx2 R1 R2 hab hc ⟨H.cont, H.mono, H.run⟩ (fun h => absurd h (by decide)) (fun Λ n hΛ hn _ => ?_) hD hl
  obtain ⟨n', e, b1, b2⟩ := H.banks K hΛ.cont hΛ.exp hΛ.turn
  have h0 := (hn 0 (dom_all H.mem.1 R1.lt ⟨le_rfl, zero_lt_one⟩)).2
  rw [R1.lift.start] at h0
  have h0 : Λ ((I.driver : ℂ) * Complex.I) = _ := h0
  rw [e, show plc ((coordinateRay x.1).capTime x.1 τ) t₂ 0 = (coordinateRay x.1).capTime x.1 τ by unfold plc; ring] at h0
  obtain rfl := N78_FlfFin.deck_inj_int h0
  exact ⟨fun y hy hF => ⟨_, (b1 y hy hF.2.1).2.2.symm⟩, fun y hy hF => ⟨_, (b2 y hy hF.2.1).2.2.symm⟩⟩

/-- **The second path is held.** -/
theorem hit_second (hI : I.marked) (hs : I.separated) (hsm : I.stubMark) (hx1 : x.1 ∈ properCurves) (hx2 : x.2 ∈ properCurves)
    {a b : Passage} (hab : orderedLifts a b x) (o : I.ordered B')
    (R1 : Role I false x.1 B'.1 βB θB ((coordinateRay x.1).capTime x.1 τ) r₂) (R2 : Role I true x.2 B'.2 βA θA t₁ t₂)
    (hc : ∀ U, IsComp ((heldLift x.2).gapRegion ((heldLift x.2).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift x.2) ((heldLift x.2).translate 1) ∧ l.scaled) ∧ points l.dom = U)
    {D₀ : Chamber} (hD : D₀ ∈ I.disks B'.2 false) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    full I B'.2 false = ∅ ∨ ∃ m ∈ lensIdx x.2, I.logPoint (value D₀.enter) = expPacked (lensAt x.2 m).entry := by
  have hO := N77_5FinFst.ord_lifts (X := x.1) (Y := x.2) ((N77_1Fin.ordered_iff _).2 ⟨a, b, hab⟩)
  obtain ⟨hg, -⟩ := N78_OlfFin.clock_of (cuts_of_ordered hab).1 hab.1
  obtain ⟨cL, -⟩ := cuts_of_ordered hO
  obtain ⟨hgL, -⟩ := N78_OlfFin.clock_of cL hO.1
  obtain ⟨⟨σ, k1, k2, -, k4⟩, -⟩ := N78_FlfFin.exists_line cL hO.1 hgL 0
  exact hit_core (second := false) hI hs hsm (B := B'.1) o hx2 hx1 R2 R1 hO hc ⟨k1, k2, k4⟩ (fun _ => (N77_5RayMeas.capTime_mem hg τ).1)
    (fun _ _ _ _ h => absurd h (by decide)) hD hl

end IGBlueprint.Lib.N78_Mwc
