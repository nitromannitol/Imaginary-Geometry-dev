import IGBlueprint.Lib.N43_4FinOpp
import IGBlueprint.Lib.N43_3FinLaw
import IGBlueprint.Lib.N43_3FinWord
import IGBlueprint.Lib.N43_1FinHalf

/-!
# Node 43.4 from the steps

`of_steps`: the statement of 43.4 from the steps of `N43_4FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp steps_valid dual_flowing field_unsigned)

variable {K : ℝ} {w : Word}

theorem theta_right_add : Side.θ .right + π = Side.θ .left := by unfold Side.θ Side.sign; ring

/-- Rays of opposite colours from the seeds of a list have no common interior point. -/
theorem ae_opp (hO : OppStep) (hK : 8 ≤ K) {d : ℕ → ℂ} (hd : ∀ i, d i ∈ H) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, ∀ i j, d i ≠ d j → ∀ m ∈ half, m ∈ (ray K w s (d i) h).trace → m ∉ (ray K w s.opp (d j) h).trace := by
  have hk := dual_flowing hK
  have h1 : ∀ i j, d i ≠ d j → ∀ᵐ h ∂(w.unsigned K).law,
      Disjoint ((ray K w .right (d i) h).trace ∩ half) (ray K w .left (d j) h).trace := fun i j hij => by
    have := hO (dual K) (Side.θ .right) (w.unsigned K) (d i) (d j) hk.1.1 hk.2 (steps_valid K w) (hd i) (hd j) hij
    rwa [theta_right_add] at this
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : d i = d j
  · exact ae_of_all _ fun _ h => absurd hij h
  cases s
  · filter_upwards [h1 j i (Ne.symm hij)] with h h2 _ m hm h3 h4
    exact disjoint_left.1 h2 ⟨h4, hm⟩ h3
  · filter_upwards [h1 i j hij] with h h2 _ m hm h3 h4
    exact disjoint_left.1 h2 ⟨h3, hm⟩ h4

/-- **The scene of one colour.** -/
theorem ae_scene (hR : RayStep) (hS : SameStep) (hO : OppStep) (hL : RelayStep) (hP : PairStep) (hC : ChordStep) (hK : 8 ≤ K)
    (hw : w.twoEnded K) {d : ℕ → ℂ} (hd : denseList hWin d) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, Scene w s d (fun i => ray K w s (d i) h) (fun i => ray K w s.opp (d i) h)
      fun q => relay K w s q h := by
  have hk := dual_flowing hK
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hb := steps_valid K w
  have hfam : ∀ c : Side, ∀ᵐ h ∂(w.unsigned K).law, Fam d fun i => ray K w c (d i) h := fun c => by
    have h1 := ae_all_iff.2 fun i => hR (dual K) c.θ (w.unsigned K) (d i) hk.1.1 hk.2 hb (hdH i)
    have h2 : ∀ᵐ h ∂(w.unsigned K).law, ∀ i j, d i ≠ d j → ∀ p ∈ unitInterval, ∀ q ∈ unitInterval,
        (ray K w c (d i) h).run p = (ray K w c (d j) h).run q → (ray K w c (d i) h).run p ∈ half →
          Joins (ray K w c (d i) h) p (ray K w c (d j) h) q := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hij : d i = d j
      · exact ae_of_all _ fun _ h => absurd hij h
      · filter_upwards [hS (dual K) c.θ (w.unsigned K) (d i) (d j) hk.1.1 hk.2 hb (hdH i) (hdH j) hij] with h h3 _
        exact h3
    filter_upwards [h1, h2] with h h3 h4
    exact ⟨fun i => (h3 i).1, h4⟩
  have hrel : ∀ᵐ h ∂(w.unsigned K).law, ∀ q : ℚ, Good w s q → let c := relay K w s q h
      c.Simple ∧ c.start = realPt q ∧ c.openTrace ⊆ half ∪ s.opp.physicalRay ∧ c.finish ∉ half ∧
        Helped c d fun i => ray K w s (d i) h := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : Good w s q
    · filter_upwards [hL K w s q d hK hw hq.1 hq.2 hd] with h h1 _ using h1
    · exact ae_of_all _ fun _ h => absurd h hq
  have hpair : ∀ c : Side, ∀ᵐ h ∂(w.unsigned K).law, ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (ray K w s (d i) h).finish = realPt x →
      (ray K w c (d j) h).finish = realPt x → ((ray K w s (d i) h).trace ∩ (ray K w c (d j) h).trace ∩ half).Nonempty := fun c => by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : d i = d j
    · exact ae_of_all _ fun _ h => absurd hij h
    · filter_upwards [hP K w s c (d i) (d j) hK hw (hdH i) (hdH j) hij] with h h1 _ using h1
  have hch : ∀ c : Side, ∀ᵐ h ∂(w.unsigned K).law, ∀ q : ℚ, Good w s q → ∀ i, ∀ x ∈ s.opp.ray, (ray K w c (d i) h).finish = realPt x →
      realPt x ∈ (relay K w s q h).trace → ((ray K w c (d i) h).trace ∩ (relay K w s q h).trace ∩ half).Nonempty := fun c => by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : Good w s q
    · filter_upwards [ae_all_iff.2 fun i => hC K w s c (d i) q hK hw (hdH i) hq.1 hq.2] with h h1 _ using h1
    · exact ae_of_all _ fun _ h => absurd h hq
  filter_upwards [hfam s, hfam s.opp, hrel, hpair s, hpair s.opp, hch s, hch s.opp, ae_opp hO hK hdH s] with
    h h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, fun q hq => (h3 q hq).1, fun q hq => ⟨by
    rw [show (relay K w s q h).run 0 = realPt q from (h3 q hq).2.1]; exact real_not_half _, (h3 q hq).2.2.2.1⟩,
    fun q hq => (h3 q hq).2.2.2.2, h4, h5, h6, h7, h8⟩

/-- The arm of colour `s` from `z`, with its rays and relays. -/
theorem ae_armed (hZ : PolarStep) (hH : HelpStep) (hT : TurnStep) (hSh : ShapeStep) (hK : 8 ≤ K)
    (hw : w.twoEnded K) {d : ℕ → ℂ} (hd : denseList hWin d) {z : ℂ} (hz : z ∈ H) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, Armed w s d (fun i => ray K w s (d i) h) (fun q => relay K w s q h) (full K w s z h) ∧
      (full K w s z h).start = pt z ∧ ∀ i, d i ≠ z → pt z ∉ (ray K w s.opp (d i) h).trace := by
  have hk := dual_flowing hK
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hp : ∀ c : Side, ∀ᵐ h ∂(w.unsigned K).law, ∀ i, d i ≠ z → pt z ∉ (ray K w c (d i) h).trace := fun c => by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : d i = z
    · exact ae_of_all _ fun _ h => absurd hi h
    · filter_upwards [hZ (dual K) c.θ (w.unsigned K) (d i) z hk.1.1 hk.2 (steps_valid K w) (hdH i) hz hi] with h h1 _ using h1
  filter_upwards [hSh K w s z hK hw hz, hH K w s z d hK hw hz hd, hT K w s z hK hw hz, hp s, hp s.opp] with h h1 h2 h3 h4 h5
  obtain ⟨m1, m2, m3, m4⟩ := h1
  refine ⟨⟨⟨m1, by rw [m2]; exact ⟨z, hz, rfl⟩, m3, m4⟩, h2, h3, fun i hi => ?_⟩, m2, h5⟩
  rw [m2] at hi ⊢
  exact h4 i fun e => hi (by rw [e])

/-- **Node 43.4 from the steps.** -/
theorem of_steps (hR : RayStep) (hZ : PolarStep) (hS : SameStep) (hO : OppStep) (hH : HelpStep) (hL : RelayStep) (hT : TurnStep)
    (hP : PairStep) (hC : ChordStep) (hSh : ShapeStep) : Statement := by
  intro K w z u hK hw hz hu
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d :=
    N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have key : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side,
      let a := full K w s z h
      let b := full K w s u h
      let c := full K w s.opp u h
      a.trace ∩ c.trace = (if z = u then {pt z} else ∅) ∧ a.meetsLikeTree b s := by
    have hs : ∀ s : Side, _ := fun s => (ae_scene (w := w) hR hS hO hL hP hC hK hw hd s).and
      ((ae_armed (w := w) hZ hH hT hSh hK hw hd hz s).and (ae_armed (w := w) hZ hH hT hSh hK hw hd hu s))
    filter_upwards [hs .left, hs .right] with h hl hr s
    have hboth : ∀ s : Side, Scene w s d (fun i => ray K w s (d i) h) (fun i => ray K w s.opp (d i) h) (fun q => relay K w s q h) ∧
        (Armed w s d (fun i => ray K w s (d i) h) (fun q => relay K w s q h) (full K w s z h) ∧
          (full K w s z h).start = pt z ∧ ∀ i, d i ≠ z → pt z ∉ (ray K w s.opp (d i) h).trace) ∧
        (Armed w s d (fun i => ray K w s (d i) h) (fun q => relay K w s q h) (full K w s u h) ∧
          (full K w s u h).start = pt u ∧ ∀ i, d i ≠ u → pt u ∉ (ray K w s.opp (d i) h).trace) := fun s => by
      cases s
      exacts [hl, hr]
    obtain ⟨S, ⟨ha, a0, pa⟩, hb, b0, -⟩ := hboth s
    obtain ⟨S', -, hc, c0, pc⟩ := hboth s.opp
    rw [opp_opp] at S' pc
    refine ⟨?_, ?_⟩
    · -- the two colours
      have hmeet : ∀ p ∈ (full K w s z h).trace ∩ (full K w s.opp u h).trace, p = pt z ∧ p = pt u := by
        rintro p ⟨⟨t, ht, rfl⟩, t', ht', e⟩
        by_cases hh : (full K w s z h).run t ∈ half
        · obtain ⟨rfl, rfl⟩ := no_meeting S ha.toArm ha.help hc.toArm hc.help
            (fun i hi => by rw [a0] at hi ⊢; exact pa i fun e => hi (by rw [e]))
            (fun i hi => by rw [c0] at hi ⊢; exact pc i fun e => hi (by rw [e])) ht ht' e.symm hh
          exact ⟨a0, e.symm.trans c0⟩
        · exfalso
          have hh' : (full K w s.opp u h).run t' ∉ half := e ▸ hh
          rcases hc.mem ht' hh' with ⟨rfl, -⟩ | ⟨-, h2⟩
          · exact no_landing S ha hc.toArm hc.help ht e.symm
          · rw [opp_opp, e] at h2
            rcases ha.mem ht hh with ⟨rfl, -⟩ | ⟨-, h3⟩
            · refine no_landing S' hc (by rw [opp_opp]; exact ha.toArm) ?_ ht' e
              exact ha.help
            · exact shore_disj h2 h3
      split_ifs with hzu
      · subst hzu
        refine Subset.antisymm (fun p hp => (hmeet p hp).1) ?_
        rintro _ rfl
        exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, a0⟩, 0, ⟨le_rfl, zero_le_one⟩, c0⟩
      · refine eq_empty_of_forall_notMem fun p hp => hzu ?_
        obtain ⟨h1, h2⟩ := hmeet p hp
        exact OnePoint.coe_injective (h1.symm.trans h2)
    · -- one colour
      intro t ht t' ht' e
      by_cases hzu : z = u
      · subst hzu
        have e' : t = t' := ha.simple ht ht' e
        subst e'
        refine ⟨fun _ => rfl, fun h1 => ?_⟩
        have h0 : 0 < t := ha.pos ht (shore_not_half h1)
        exact ⟨0, ⟨le_rfl, h0⟩, 0, ⟨le_rfl, h0⟩, ha.start, rfl⟩
      · have hab : (full K w s z h).start ≠ (full K w s u h).start := by
          rw [a0, b0]; exact fun e => hzu (OnePoint.coe_injective e)
        refine ⟨fun hh => ?_, fun hx => ?_⟩
        · exact Joins.part (merge S.fam ha hb S.relS' hab ht ht' e hh) ha.simple hb.simple ht ht'
        · have hx' : (full K w s u h).run t' ∈ s.opp.physicalRay := e ▸ hx
          obtain ⟨x, hxs, hxe⟩ := hx
          have hn := shore_not_half (s := s.opp) ⟨x, hxs, hxe⟩
          have hn' := shore_not_half hx'
          have i1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.pos ht hn, ha.lt_one ht fun h2 => shore_disj h2 ⟨x, hxs, hxe⟩⟩
          have i2 : t' ∈ Ioo (0 : ℝ) 1 := ⟨hb.pos ht' hn', hb.lt_one ht' fun h2 => shore_disj h2 hx'⟩
          obtain ⟨r, hr, v, hv, h1, h2⟩ := merge_shore S ha hb hab i1 i2 hxs hxe.symm (e.symm.trans hxe.symm)
          exact ⟨r, hr, v, hv, h1, h2.part ha.simple hb.simple ⟨hr.1, hr.2.le.trans ht.2⟩ ⟨hv.1, hv.2.le.trans ht'.2⟩⟩
  rw [← field_unsigned] at key
  exact ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable key

end IGBlueprint.Lib.N43_4Fin
