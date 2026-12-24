import IGBlueprint.Lib.N78_MzcClk
import IGBlueprint.Lib.N78_MzcSid
import IGBlueprint.Lib.N78_MzlSht
import IGBlueprint.Lib.N78_MxiLns
import IGBlueprint.Lib.N77_1FinLin
import IGBlueprint.Lib.N78_MylGoA

/-!
# Node 78.1, `cx_mass`, `HeldPart`: the sheets of the held line

`Hld`: the held line of a trial with its lens. `Tms`: its clocks and its sheets. `exists_tms`: they exist: before the joint `θ` the lift of the line is the logarithm of the lens on the seed line `A`,
moved by `-n₀` turns; after `θ` it is the lift `a` of the held path, moved by `c` turns. `Tms.near`, `Tms.far`: `c + n₀` is 0 if the seed is between `a` and `b`, and 1 if it is between `b` and `a + 2πi`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N77_2Fin (core_of_ordered proper_deck)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid inner exists_clk)

attribute [-instance] IGBlueprint.curveTopology

/-- The held line of a trial: `P` is the held path, `Q` the moving path, `A` the held seed line in the half plane. -/
structure Hld (e : Exp) (m : Curve × Curve) (i : Bool) (l : Lens) (a b : Passage) (P Q A T : Curve) (z : ℂ) (r : ℝ) : Prop where
  ord : orderedLifts a b (P, Q)
  inc : l.incident a (a.translate 1)
  line : Hln (look l) A T (Datum.lineOf m i) P.trace
  tail : T = P.part r 1
  time : r ∈ Ico (0 : ℝ) 1
  move : P.start ≠ P.finish
  fit : Piece.Fit e m
  mem : z ∈ H
  start : A.run 0 = pt z
  off : ∀ v ∈ Icc (0 : ℝ) 1, look l (A.run v) ∉ Q.trace

variable {e : Exp} {m : Curve × Curve} {i : Bool} {l : Lens} {a b : Passage} {P Q A T : Curve} {z : ℂ} {r : ℝ}

theorem Hld.ok (h : Hld e m i l a b P Q A T z r) : LiftOK l := N77_1Fin.Lin.lift_ok (core_of_ordered h.ord) h.inc

/-- The clocks and the sheets of the held line. -/
structure Tms (e : Exp) (m : Curve × Curve) (i : Bool) (l : Lens) (a : Passage) (P A : Curve) (θ : ℝ) (ρ ζ : ℝ → ℝ) (n₀ c : ℤ) : Prop where
  mem : θ ∈ Ioo (0 : ℝ) 1
  mono : StrictMonoOn ρ (Icc 0 θ)
  cont : ContinuousOn ρ (Icc 0 θ)
  zero : ρ 0 = 0
  joint : look l (A.run 1) = (Datum.lineOf m i).run θ
  head : ∀ v ∈ Ico 0 θ, ρ v ∈ Ico (0 : ℝ) 1 ∧ look l (A.run (ρ v)) = (Datum.lineOf m i).run v ∧
    l.liftMap (value (A.run (ρ v))) = deck n₀ (Datum.lineLift e m i v)
  tmono : MonotoneOn ζ (Icc θ 1)
  tcont : ContinuousOn ζ (Icc θ 1)
  tail : ∀ v ∈ Ico θ 1, ζ v ∈ Ioo (0 : ℝ) 1 ∧ (Datum.lineOf m i).run v ∈ P.trace ∧ Datum.lineLift e m i v = deck c (a.pos (lt (ζ v)))

theorem deck_eq (n : ℤ) (w : ℂ) : w + (n : ℂ) * (fullTurn : ℂ) * Complex.I = deck n w := by unfold deck; ring

/-- **The clocks and the sheets.** -/
theorem exists_tms (h : Hld e m i l a b P Q A T z r) : ∃ θ ρ ζ n₀ c, Tms e m i l a P A θ ρ ζ n₀ c := by
  have hΛ := Piece.lineLift_spec e m h.fit i
  obtain ⟨θ, g, hθ, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.line.clock
  obtain ⟨ρ, r1, r2, r3, r4⟩ := inv_clock g1 g3 g4
  obtain ⟨φ, ψ, hc⟩ := exists_clk h.ord.1
  obtain ⟨ζ, z1, z2, z3⟩ := tail_time hc h.move h.line.ends (M := Datum.lineOf m i) ⟨hθ.1.le, hθ.2⟩ h.time (g7.trans h.tail)
  have hhalf : ∀ {p : Sph}, p ∈ half → p ≠ pole ∧ p ≠ pt 0 := fun {p} hp => by
    obtain ⟨w, hw, rfl⟩ := hp
    refine ⟨OnePoint.coe_ne_infty _, fun e => ?_⟩
    rw [OnePoint.coe_injective e] at hw; exact lt_irrefl (0 : ℝ) hw
  obtain ⟨n₀, hn₀⟩ := N78_Mzl.sheet h.ok hΛ h.line.shut (fun v hv => hhalf (h.line.inner v hv)) g1 g2 (fun u hu => ⟨(g3 hu).1, (g3 hu).2.trans hθ.2.le⟩) g5
  have hT : ∀ v ∈ Ico θ 1, ζ v ∈ Ioo (0 : ℝ) 1 ∧ Complex.exp (Datum.lineLift e m i v) = Complex.exp (a.pos (lt (ζ v))) := fun v hv => by
    have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨hθ.1.le.trans hv.1, hv.2⟩
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (h.fit.off_pole i v hv1)
    have hw : (Datum.lineOf m i).run v = pt w := hw.symm
    have h0 : w ≠ 0 := fun h0 => h.fit.off_zero i v (by rw [hw, h0])
    obtain ⟨k1, k2⟩ := z3 v ⟨hv.1, hv.2.le⟩
    obtain ⟨k3, k4⟩ := inner k1 h0 (k2.trans hw)
    refine ⟨k3, ?_⟩
    rw [k4, hΛ.2.1 v hv1, hw]; rfl
  have hlt : ContinuousOn lt (Ioo 0 1) := N29_5Fin.continuousOn_lt
  have ha := (core_of_ordered h.ord).lf
  obtain ⟨c, hc'⟩ := N78_Bds.const_turn (S := Ico θ 1) isPreconnected_Ico (f := fun v => Datum.lineLift e m i v - a.pos (lt (ζ v)))
    ((hΛ.1.mono fun v hv => ⟨hθ.1.le.trans hv.1, hv.2⟩).sub
      (ha.cont.comp_continuousOn (hlt.comp (z2.mono Ico_subset_Icc_self) fun v hv => (hT v hv).1))) fun v hv => by
      obtain ⟨k, hk⟩ := N78_FlfFin.deck_of_exp (hT v hv).2
      exact ⟨k, by simp only [hk, deck]; ring⟩
  refine ⟨θ, ρ, ζ, n₀, c, hθ, r1, r2, ?_, by rw [g5 1 ⟨zero_le_one, le_rfl⟩, g8], fun v hv => ?_, z1, z2, fun v hv => ⟨(hT v hv).1, g6 v ⟨hv.1, hv.2.le⟩, ?_⟩⟩
  · have h0 : g 0 = 0 := by
      obtain ⟨u, hu, e⟩ := g4 0 ⟨le_rfl, hθ.1.le⟩
      exact le_antisymm (e ▸ g1.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1) (g3 ⟨le_rfl, zero_le_one⟩).1
    have := r4 0 ⟨le_rfl, zero_le_one⟩
    rwa [h0] at this
  · obtain ⟨k1, k2⟩ := r3 v ⟨hv.1, hv.2.le⟩
    have k3 : ρ v < 1 := by
      refine lt_of_le_of_ne k1.2 fun he => ?_
      rw [he, g8] at k2; exact hv.2.ne k2.symm
    refine ⟨⟨k1.1, k3⟩, by rw [g5 _ k1, k2], ?_⟩
    rw [hn₀ _ ⟨k1.1, k3⟩, k2, deck_eq]
  · have := hc' v hv
    rw [← deck_eq, ← this]; ring

/-- The value at the last time is a limit of the values before it. -/
theorem map_mem_closure_of {L : ℝ → ℂ} {θ : ℝ} (h1 : ContinuousOn L (Icc 0 θ)) (h0 : 0 < θ) {S : Set ℂ} (h : ∀ v ∈ Ico 0 θ, L v ∈ S) : L θ ∈ closure S := by
  have h2 : θ ∈ closure (Ico 0 θ) := by rw [closure_Ico h0.ne]; exact ⟨h0.le, le_rfl⟩
  exact closure_mono (image_subset_iff.2 h) (((h1 θ ⟨h0.le, le_rfl⟩).mono Ico_subset_Icc_self).mem_closure_image h2)

/-- A logarithm of a point off the moving path is off the translates of its lift. -/
theorem off_lift (h : b.lifts Q) {w : ℂ} (hw : pt (Complex.exp w) ∉ Q.trace) (k : ℤ) : w ∉ range (deck k ∘ b.pos) := by
  rintro ⟨x, rfl⟩
  obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt x
  refine hw ?_
  rw [N78_Mxi.lifts_trace h]
  exact ⟨t, Ioo_subset_Icc_self ht, by rw [ex_mid ht, Function.comp_apply, N29_5Fin.exp_deck]⟩

section Side
variable {θ : ℝ} {ρ ζ : ℝ → ℝ} {n₀ c : ℤ} (h : Hld e m i l a b P Q A T z r) (t : Tms e m i l a P A θ ρ ζ n₀ c)
include h t

theorem side_pre : let L := fun v => deck n₀ (Datum.lineLift e m i v)
    ContinuousOn L (Icc 0 θ) ∧ (∀ v ∈ Icc 0 θ, ∀ k : ℤ, L v ∉ range (deck k ∘ b.pos)) ∧ (∀ v ∈ Ico 0 θ, L v ∈ upSet a.pos ∩ downSet (deck 1 ∘ a.pos)) ∧
      L 0 = l.liftMap z ∧ L θ = deck (n₀ + c) (a.pos (lt (ζ θ))) := by
  intro L
  have hΛ := Piece.lineLift_spec e m h.fit i
  have hs : ∀ v ∈ Icc 0 θ, v ∈ Ico (0 : ℝ) 1 := fun v hv => ⟨hv.1, hv.2.trans_lt t.mem.2⟩
  have hrun : ∀ v ∈ Icc 0 θ, (Datum.lineOf m i).run v ∉ Q.trace := fun v hv => by
    rcases hv.2.eq_or_lt with rfl | h1
    · rw [← t.joint]; exact h.off 1 ⟨zero_le_one, le_rfl⟩
    · obtain ⟨k1, k2, -⟩ := t.head v ⟨hv.1, h1⟩
      rw [← k2]; exact h.off _ (Ico_subset_Icc_self k1)
  refine ⟨?_, fun v hv k => off_lift h.ord.2.1 ?_ k, fun v hv => ?_, ?_, ?_⟩
  · exact ((hΛ.1.mono fun v hv => hs v hv).add continuousOn_const)
  · have h1 : (Datum.lineOf m i).run v = pt (Complex.exp (L v)) := by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (h.fit.off_pole i v (hs v hv))
      have hw : (Datum.lineOf m i).run v = pt w := hw.symm
      rw [show Complex.exp (L v) = _ from N29_5Fin.exp_deck _ _, hΛ.2.1 v (hs v hv), hw]; rfl
    rw [← h1]; exact hrun v hv
  · obtain ⟨k1, k2, k3⟩ := t.head v hv
    obtain ⟨w, hw, ew⟩ := h.line.inner _ k1
    show deck n₀ (Datum.lineLift e m i v) ∈ _
    rw [← k3, ← ew]
    exact N77_1Fin.Lin.dom_sub h.inc (h.ok.maps hw)
  · obtain ⟨k1, k2, k3⟩ := t.head 0 ⟨le_rfl, t.mem.1⟩
    show deck n₀ (Datum.lineLift e m i 0) = _
    rw [← k3, t.zero, h.start]; rfl
  · show deck n₀ (Datum.lineLift e m i θ) = _
    rw [(t.tail θ ⟨le_rfl, t.mem.2⟩).2.2]
    simp only [deck]; push_cast; ring

/-- **The seed is between `a` and `b`.** -/
theorem sheet_near (hz : l.liftMap z ∈ downSet b.pos) : n₀ + c = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := side_pre h t
  have hc := core_of_ordered h.ord
  have hb := hc.lg.sides
  have h6 : ∀ v ∈ Icc 0 θ, deck n₀ (Datum.lineLift e m i v) ∉ range b.pos := fun v hv => by
    have := h2 v hv 0; rwa [N29_5Fin.deck_zero_comp] at this
  have h7 : (fun v => deck n₀ (Datum.lineLift e m i v)) '' Icc 0 θ ⊆ downSet b.pos :=
    (isPreconnected_Icc.image _ h1).subset_left_of_subset_union hb.2.1 hb.1 hb.2.2.1.symm (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := hw
      have : (fun v => deck n₀ (Datum.lineLift e m i v)) v ∈ upSet b.pos ∪ downSet b.pos := by rw [hb.2.2.2.1]; exact h6 v hv
      exact this.symm) ⟨_, ⟨0, ⟨le_rfl, t.mem.1.le⟩, rfl⟩, by rw [← h4] at hz; exact hz⟩
  have hθ : θ ∈ Icc 0 θ := ⟨t.mem.1.le, le_rfl⟩
  refine near_zero hc (r := lt (ζ θ)) (fun k => h5 ▸ h2 θ hθ k) ?_
  rw [← h5]
  refine map_mem_closure_of h1 t.mem.1 fun v hv => ⟨(h3 v hv).1, h7 ⟨v, Ico_subset_Icc_self hv, rfl⟩⟩

/-- **The seed is between `b` and `a + 2πi`.** -/
theorem sheet_far (hz : l.liftMap z ∈ upSet b.pos) : n₀ + c = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := side_pre h t
  have hc := core_of_ordered h.ord
  have hb := hc.lg.sides
  have h6 : ∀ v ∈ Icc 0 θ, deck n₀ (Datum.lineLift e m i v) ∉ range b.pos := fun v hv => by
    have := h2 v hv 0; rwa [N29_5Fin.deck_zero_comp] at this
  have h7 : (fun v => deck n₀ (Datum.lineLift e m i v)) '' Icc 0 θ ⊆ upSet b.pos :=
    (isPreconnected_Icc.image _ h1).subset_left_of_subset_union hb.1 hb.2.1 hb.2.2.1 (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := hw
      have : (fun v => deck n₀ (Datum.lineLift e m i v)) v ∈ upSet b.pos ∪ downSet b.pos := by rw [hb.2.2.2.1]; exact h6 v hv
      exact this) ⟨_, ⟨0, ⟨le_rfl, t.mem.1.le⟩, rfl⟩, by rw [← h4] at hz; exact hz⟩
  have hθ : θ ∈ Icc 0 θ := ⟨t.mem.1.le, le_rfl⟩
  refine far_one hc (r := lt (ζ θ)) (fun k => h5 ▸ h2 θ hθ k) ?_
  rw [← h5]
  refine map_mem_closure_of h1 t.mem.1 fun v hv => ⟨h7 ⟨v, Ico_subset_Icc_self hv, rfl⟩, (h3 v hv).2⟩

end Side
end IGBlueprint.Lib.N78_Mzc
