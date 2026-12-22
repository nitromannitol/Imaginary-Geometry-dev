import IGBlueprint.Lib.N27_4_HeldClock
import IGBlueprint.Lib.N27_4_HeldFiber
import IGBlueprint.Lib.N27_4_ReturnBranch
import IGBlueprint.Lib.N27_4_SlotDefs

/-! No late contact on the fiber of a held curve (Node 27.4, card 106). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem no_late_in_fiber {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side)
    {c : Curve} {ν : Measure (Curve × HField)} [IsProbabilityMeasure ν]
    (hR : ReadsSecond k e (e.select (refWordL k d) (refWordR k d)) (d / lam k - 2) c ν)
    {G : Set HField} (hG : MeasurableSet G) {a b : HField → Curve}
    (ha : Measurable a) (hb : Measurable b) {B : HField → Stage} (hB : Measurable B)
    (hg : ∀ x ∈ G, (a x).Simple ∧ halfChord (a x) ∧ MapsTo (a x).run (Ioo 0 1) half ∧
      InnerStage (B x) ∧ (B x).path = b x)
    (s : ℝ≥0) {T : HField → ℝ} (ht : Measurable T)
    (hdet : ∀ x ∈ G, ∀ y ∈ G, a x = a y → (B x).track s = (B y).track s → T x = T y)
    (he : ∀ᵐ y ∂ν, a (unIncField d e y.2) = c ∧ b (unIncField d e y.2) = y.1) :
    ∀ᵐ y ∂ν, unIncField d e y.2 ∉ lateContact G a b B s T := by
  have hm : -2 < d / lam k - 2 := by
    have h1 := div_pos hd (N4_3.lam_pos hk.1)
    linarith
  have hback : Measurable fun y : Curve × HField => unIncField d e y.2 :=
    (measurable_unIncField d e).comp measurable_snd
  let D : Set (Curve × HField) := {y | unIncField d e y.2 ∈ G ∧ a (unIncField d e y.2) = c ∧
    b (unIncField d e y.2) = y.1}
  have hD : MeasurableSet D := (hback hG).inter
    ((measurableSet_eq_fun (ha.comp hback) measurable_const).inter
      (measurableSet_eq_fun (hb.comp hback) measurable_fst))
  rcases D.eq_empty_or_nonempty with h0 | ⟨y0, hy0⟩
  · filter_upwards [he] with y hy hL
    have h1 : y ∈ D := ⟨hL.1, hy.1, hy.2⟩
    rw [h0] at h1
    exact h1
  · obtain ⟨g1, g2, g3, -, -⟩ := hg _ hy0.1
    rw [hy0.2.1] at g1 g2 g3
    obtain ⟨p, hp, hps, hp0, hp1, hlaw, hpath, hpast⟩ :=
      exists_pocket_law hk hd (refWord_cum_opp k d e) g1 g2 g3 hR
    have hw : (Word.one e.opp 0 (d / lam k - 2)).ordered :=
      (word_one_ordered_iff e.opp 0 (d / lam k - 2)).2 (by simp)
    have hQ : HasLawOn ν (fun y => pocketStage k (d / lam k - 2) e p y.2)
        (stageLaw k (Word.one e.opp 0 (d / lam k - 2))) := by
      refine ⟨measurable_fst.comp_aemeasurable hlaw.1, ?_⟩
      rw [← N15_6.coupled_fst hk.1 hw, ← hlaw.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
      rfl
    have hgood := ae_pocketStage_good hk hd hlaw
    have hbr : ∀ᵐ y ∂ν, y ∈ D →
        ReturnBranch p (B (unIncField d e y.2)) (pocketStage k (d / lam k - 2) e p y.2) := by
      filter_upwards [hgood, hpath, ae_of_ae_map measurable_fst.aemeasurable hpast]
        with y h1 h2 h3 hy
      obtain ⟨-, -, -, k4, k5⟩ := hg _ hy.1
      have k6 : (B (unIncField d e y.2)).path = y.1 := k5.trans hy.2.2
      exact returnBranch_of_follows hp hp0 hp1 g2 k4 (by rw [k6]; exact h3.2.2.2.1 p hp hps)
        (by rw [k6]; exact h2) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    have h4 := ae_held_clock hk hm e.opp hp hp0 hp1 g2 g1 hQ
      (hgood.mono fun y h => N2_5.continuous_eta_of_generated h.1) (hB.comp hback) hD hbr s
      (ht.comp hback) (fun x hx y hy h => hdet _ hx.1 _ hy.1 (hx.2.1.trans hy.2.1.symm) h)
    filter_upwards [h4, he] with y h5 h6 hL
    have k5 := (hg _ hL.1).2.2.2.2
    have h8 : c.run (T (unIncField d e y.2)) ∈ (B (unIncField d e y.2)).path.trace := by
      rw [k5, ← h6.1]
      exact hL.2.2.1
    refine hL.2.2.2 ?_
    rw [h6.1]
    exact h5 ⟨hL.1, h6.1, h6.2⟩ hL.2.1 h8

end IGBlueprint.Lib.N27_4
