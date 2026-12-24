import IGBlueprint.Lib.N78_MzlCrv
import IGBlueprint.Lib.N78_MzlDns
import IGBlueprint.Lib.N78_MyuLin
import IGBlueprint.Lib.N78_BdsAsm
import IGBlueprint.Lib.N78_MywLns
import IGBlueprint.Lib.N29_7FinWall

/-!
# Node 78.1, `cx_mass`, `MovingPart`: the sheet of the moving line

`Stay c`: after a visit of the pole the curve stays there. `off_ends`: the curve in the lens is off the pole and the origin before its end. `sheet`: along this curve the logarithm of the lens and the lift of the line
differ by one whole number of turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N78_Mxy (look)

attribute [-instance] IGBlueprint.curveTopology

/-- After a visit of the pole the curve stays there. -/
def Stay (c : Curve) (a b : ℝ) : Prop := ∀ v w : ℝ, a ≤ v → v ≤ w → w ≤ b → c.run v = pole → c.run w = pole

theorem stay_sub {Y : Curve} (hY : Y.start ≠ Y.finish) {a b : ℝ} (h0 : 0 ≤ a) (h1 : b ≤ 1) (h : Stay Y a b) (hab : a < b) : Stay (Y.part a b) 0 1 := by
  obtain ⟨g, g1, g2, g3, g4⟩ := part_time hY h0 hab h1
  intro v w hv hvw hw hp
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv, hvw.trans hw⟩
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hv.trans hvw, hw⟩
  rw [g4 v hvI] at hp
  rw [g4 w hwI]
  exact h _ _ (g2 hvI).1 (g1 hvI hwI hvw) (g2 hwI).2 hp

theorem stay_part {Y : Curve} (hY : Y.start ≠ Y.finish) {a b : ℝ} (h0 : 0 ≤ a) (h1 : b ≤ 1) (h : Stay (Y.part a b) 0 1) : Stay Y a b := by
  intro v w hv hvw hw hp
  rcases hvw.eq_or_lt with rfl | hlt
  · exact hp
  obtain ⟨g, g1, g2, g3, g4⟩ := part_time hY h0 (hv.trans_lt (hlt.trans_le hw)) h1
  obtain ⟨u, hu, rfl⟩ := g3 v ⟨hv, hvw.trans hw⟩
  obtain ⟨r, hr, rfl⟩ := g3 w ⟨hv.trans hvw, hw⟩
  have hur : u ≤ r := by
    by_contra hn
    exact absurd hlt (not_lt.2 (g1 hr hu (not_le.1 hn).le))
  rw [← g4 r hr]
  exact h u r hu.1 hur hr.2 (by rw [g4 u hu]; exact hp)

/-- **The curve is off the pole and the origin before its end.** -/
theorem off_ends {z : ℂ} {L X C : Curve} {t' : ℝ} (hL : N78_Myu.Ln z L) (hX : X.Simple) (h0 : X.run 0 = pt 0) (h1 : X.run 1 = pole) (ht : 0 < t') (ht1 : t' ≤ 1) (hC : C = X.part t' 1)
    (hl : L.finish = C.start) (hm : (L.join C).start ≠ (L.join C).finish) :
    ∀ v ∈ Ico (0 : ℝ) 1, (L.join C).run v ≠ pole ∧ (L.join C).run v ≠ pt 0 := by
  have hXm : X.start ≠ X.finish := fun h => zero_ne_one (hX ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  have hhalf : ∀ {p : Sph}, p ∈ half → p ≠ pole ∧ p ≠ pt 0 := fun {p} hp => by
    obtain ⟨w, hw, rfl⟩ := hp
    refine ⟨OnePoint.coe_ne_infty _, fun e => ?_⟩
    rw [OnePoint.coe_injective e] at hw; exact lt_irrefl (0 : ℝ) hw
  have s1 : Stay L 0 1 := fun v w hv hvw hw hp => by
    rcases (hvw.trans hw).eq_or_lt with rfl | hlt
    · rwa [le_antisymm hw hvw]
    · exact absurd hp (hhalf (hL.half hv hlt)).1
  have s2 : Stay C 0 1 := by
    rw [hC]
    have h2 : Stay X t' 1 := fun v w hv hvw hw hp => by
      have : v = 1 := hX ⟨ht.le.trans hv, hvw.trans hw⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans h1.symm)
      subst this
      rwa [le_antisymm hw hvw]
    rcases ht1.eq_or_lt with rfl | hlt
    · intro v w hv hvw hw hp
      have h3 : (X.part 1 1).run w ∈ (X.part 1 1).trace := ⟨w, ⟨hv.trans hvw, hw⟩, rfl⟩
      rw [N47_3Fin.trace_part X zero_le_one le_rfl le_rfl, Icc_self, image_singleton, h1] at h3
      exact h3
    · exact stay_sub hXm ht.le le_rfl h2 hlt
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split hl
  have a1 := stay_part hm le_rfl hθ.2 (by rw [e1]; exact s1)
  have a2 := stay_part hm hθ.1 le_rfl (by rw [e2]; exact s2)
  intro v hv
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hall : ∀ w ∈ Icc v 1, (L.join C).run w = pole := fun w hw => by
      rcases le_total v θ with h2 | h2
      · rcases le_total w θ with h3 | h3
        · exact a1 v w hv.1 hw.1 h3 hp
        · exact a2 θ w le_rfl h3 hw.2 (a1 v θ hv.1 h2 le_rfl hp)
      · exact a2 v w h2 hw.1 hw.2 hp
    obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hm hv.1 hv.2 le_rfl
    exact hr' ((hall r hr).trans hp.symm)
  · rcases N7_4.trace_join_subset hl (show (L.join C).run v ∈ (L.join C).trace from ⟨v, Ico_subset_Icc_self hv, rfl⟩) with h2 | h2
    · obtain ⟨u, hu, eu⟩ := h2
      rcases hu.2.eq_or_lt with rfl | h3
      · have h4 : L.run 1 = X.run t' := by
          refine (show L.run 1 = L.finish from rfl).trans (hl.trans ?_)
          rw [hC]; exact N47_3Fin.run_part_zero _ _ _
        rw [h4, hp, ← h0] at eu
        exact ht.ne' (hX ⟨ht.le, ht1⟩ ⟨le_rfl, zero_le_one⟩ eu)
      · exact (hhalf (hL.half hu.1 h3)).2 (eu.trans hp)
    · have h5 : C.trace = X.run '' Icc t' 1 := by rw [hC, N47_3Fin.trace_part X ht.le ht1 le_rfl]
      rw [h5] at h2
      obtain ⟨u, hu, eu⟩ := h2
      rw [hp, ← h0] at eu
      exact (ht.trans_le hu.1).ne' (hX ⟨ht.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ eu)

theorem look_lift {l : Lens} (hl : LiftOK l) {w : ℂ} (hw : pt w ∈ closure half) (h0 : w ≠ 0) : look l (pt w) = pt (Complex.exp (l.liftMap w)) := by
  have h1 : w ∈ closure H := by
    have := N79_1RulHld.closure_pt.1 hw
    exact this
  rw [N78_Myw.look_of hw, hl.chart w ⟨h1, h0⟩]
  exact N34_4.expPacked_packed _

/-- **One sheet along the curve.** -/
theorem sheet {l : Lens} (hl : LiftOK l) {e : Exp} {m : Curve × Curve} {i : Bool} (hΛ : Datum.IsLineLift e m i (Datum.lineLift e m i)) {A : Curve} (hA : A.trace ⊆ closure half)
    (ho : ∀ v ∈ Ico (0 : ℝ) 1, A.run v ≠ pole ∧ A.run v ≠ pt 0) {g : ℝ → ℝ} (g1 : StrictMonoOn g (Icc 0 1)) (g2 : ContinuousOn g (Icc 0 1)) (g3 : MapsTo g (Icc 0 1) (Icc 0 1))
    (g4 : ∀ u ∈ Icc (0 : ℝ) 1, look l (A.run u) = (Datum.lineOf m i).run (g u)) :
    ∃ n : ℤ, ∀ v ∈ Ico (0 : ℝ) 1, l.liftMap (value (A.run v)) = Datum.lineLift e m i (g v) + (n : ℂ) * (fullTurn : ℂ) * Complex.I := by
  have hsub : Ico (0 : ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  have hg : MapsTo g (Ico 0 1) (Ico 0 1) := fun v hv => ⟨(g3 (hsub hv)).1, (g1 (hsub hv) ⟨zero_le_one, le_rfl⟩ hv.2).trans_le (g3 ⟨zero_le_one, le_rfl⟩).2⟩
  have hw : ∀ v ∈ Ico (0 : ℝ) 1, A.run v = pt (value (A.run v)) ∧ value (A.run v) ≠ 0 ∧ value (A.run v) ∈ closure H := fun v hv => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (ho v hv).1
    have hw : A.run v = pt w := hw.symm
    have h2 : value (A.run v) = w := by rw [hw]; rfl
    rw [h2]
    refine ⟨hw, fun h => (ho v hv).2 (by rw [hw, h]), N79_1RulHld.closure_pt.1 ?_⟩
    have := hA ⟨v, hsub hv, rfl⟩
    rwa [hw] at this
  have hval : ContinuousOn (fun v => value (A.run v)) (Ico 0 1) := by
    intro v hv
    have h1 : ContinuousWithinAt A.run (Ico 0 1) v := (N17_2Window.continuous_run A).continuousWithinAt
    have h2 : ContinuousAt value (A.run v) := by
      rw [(hw v hv).1]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact h2.comp_continuousWithinAt h1
  have hc : ContinuousOn (fun v => l.liftMap (value (A.run v)) - Datum.lineLift e m i (g v)) (Ico 0 1) :=
    (hl.cont.comp hval fun v hv => ⟨(hw v hv).2.2, (hw v hv).2.1⟩).sub (hΛ.1.comp (g2.mono hsub) hg)
  obtain ⟨n, hn⟩ := N78_Bds.const_turn isPreconnected_Ico hc fun v hv => by
    have h1 : look l (A.run v) = pt (Complex.exp (l.liftMap (value (A.run v)))) := by
      conv_lhs => rw [(hw v hv).1]
      exact look_lift hl (by rw [← (hw v hv).1]; exact hA ⟨v, hsub hv, rfl⟩) (hw v hv).2.1
    have h2 : Complex.exp (Datum.lineLift e m i (g v)) = Complex.exp (l.liftMap (value (A.run v))) := by
      rw [hΛ.2.1 _ (hg hv), ← g4 v (hsub hv), h1]; rfl
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
    refine ⟨k, ?_⟩
    show l.liftMap (value (A.run v)) - _ = _
    rw [hk]
    unfold fullTurn
    push_cast
    ring
  exact ⟨n, fun v hv => by rw [← hn v hv]; ring⟩

end IGBlueprint.Lib.N78_Mzl
