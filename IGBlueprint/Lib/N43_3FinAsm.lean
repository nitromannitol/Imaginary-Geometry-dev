import IGBlueprint.Lib.N43_3FinShore
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N6_3FinFront
import IGBlueprint.Lib.N7_3FinTrav

/-!
# Node 43.3 from the steps

`of_steps`: the statement of 43.3 with the repaired mirrored field, from 43.2 and the steps of `N43_3FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {z : ℂ}

theorem real_or_pole {q : Sph} (h : q ∈ frontier half) : q = pole ∨ ∃ x : ℝ, q = realPt x := by
  induction q using OnePoint.rec with
  | infty => exact .inl rfl
  | coe u =>
    refine .inr ⟨u.re, ?_⟩
    have h1 : 0 ≤ u.im := N6_3Fin.closure_half_coe (frontier_subset_closure h)
    have h2 : (pt u : Sph) ∉ half := fun h' => by
      rw [frontier, (show IsOpen half from OnePoint.isOpen_image_coe.2 QuantumZipper.isOpen_H).interior_eq] at h
      exact h.2 h'
    have h3 : u.im = 0 := le_antisymm (not_lt.1 fun h' => h2 ⟨u, h', rfl⟩) h1
    show pt u = pt (u.re : ℂ)
    rw [← Complex.re_add_im u, h3]
    simp

theorem ae_pull {b b' : Steps} {T : HField → HField} (hT : Measurable T) (h : b.law.map T = b'.law) {p : HField → Prop}
    (hp : ∀ᵐ g ∂b'.law, p g) : ∀ᵐ g ∂b.law, p (T g) := by
  rw [← h] at hp
  exact ae_of_ae_map hT.aemeasurable hp

theorem theta_left : Side.θ .left = π / 2 := by unfold Side.θ Side.sign; ring
theorem theta_right : Side.θ .right = -(π / 2) := by unfold Side.θ Side.sign; ring

theorem theta_opp (s : Side) : s.opp.θ = s.θ + π ∨ s.opp.θ = s.θ - π := by
  cases s
  · right; show Side.θ .right = Side.θ .left - π; rw [theta_left, theta_right]; ring
  · left; show Side.θ .left = Side.θ .right + π; rw [theta_left, theta_right]; ring

/-- The exchanged and the mirrored rays, for almost every field. -/
theorem ae_rays (hM : MirrorStep) (hE : ExchangeStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Rays (inp K w z h) := by
  have hk := dual_flowing hK
  have hK0 := K_pos hK
  have hm : ∀ (v : Word) (u : ℂ), v.ordered → u ∈ H → ∀ᵐ h ∂(v.unsigned K).law,
      (mirrored flip (inp K v u h)).first = ((inp K v u h).initial .right).map mirror := fun v u hv hu => by
    have h1 := hM (dual K) (Side.θ .right) (v.unsigned K) (v.swap.unsigned K) u hk.1 (steps_valid K v) (steps_valid K _) hu
      (breaks_swap v) fun x hx => value_swap hv hx
    have e : -Side.θ .right = Side.θ .left := by rw [theta_left, theta_right, neg_neg]
    rw [e] at h1
    exact h1
  have h1 := hm w z hw.1.1 hz
  have h2 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (hm (w.complement K) (-z⁻¹) (ordered_compl hw.1.1)
    (N7_1F.J_mem hz))
  have h3 : ∀ s : Side, ∀ᵐ h ∂(w.unsigned K).law,
      (inp K w z h).reversed.initial s.opp = ((inp K w z h).initial s).map exchange := fun s =>
    hE (dual K) s.θ s.opp.θ (w.unsigned K) ((w.complement K).unsigned K) z hk.1 (steps_valid K w) (steps_valid K _) hz
      (theta_opp s) (zero_mem_breaks w) (zero_mem_breaks _) (fun x hx => breaks_compl K w hx)
      fun x hx => value_compl hK0 hw.1.1 hx
  filter_upwards [h1, h2, h3 .left, h3 .right] with h a1 a2 a3 a4
  exact ⟨a1, a2, fun s => by cases s; exacts [a3, a4]⟩

/-- The first landings, for almost every field. -/
theorem ae_reg (h43 : Frozen43_2) (hV : VertexStep) (hI : InnerStep) (hG : GapStep) (hK : 8 ≤ K) (hw : w.twoEnded K)
    (hz : z ∈ H) (E : Finset ℝ) {f : SphereMap} {U : Region} {p q : Sph} (hf : StripChart f U p q) :
    ∀ᵐ h ∂(w.unsigned K).law, Reg (inp K w z h) E := by
  have hk := dual_flowing hK
  have key : ∀ s : Side, ∀ᵐ h ∂(w.unsigned K).law, let a := inp K w z h
      Ray.closedAt hWin a.z (a.incoming s) (a.initial s) ∧ (a.initial s).finish = realPt (a.land s) ∧
        a.land s ∉ a.w.breaks ∪ E ∧ (a.initial s).Simple ∧ (a.initial s).openTrace ⊆ half ∧
        (Passage.ray hWin a.z (a.incoming s) a.k s.θ).wallGap a.k (a.land s) (a.b.value (a.land s)) s.opp
          (s.opp.sign * a.contactGap s) ∧
        (a.land s ∈ s.opp.ray → a.w.cum s.opp |a.land s| < 0 ∨ crit a.K < a.w.cum s.opp |a.land s|) := by
    intro s
    obtain ⟨-, h1, h2, -⟩ := h43 (dual K) s.θ (w.unsigned K) z hk.1 (steps_valid K w) hz
    have h3 := (h2 U p q f hf).2 ((E \ w.breaks : Finset ℝ) : Set ℝ)
      (by rw [Finset.coe_sdiff]; exact disjoint_sdiff_left) ((Finset.finite_toSet _).measure_zero _)
    filter_upwards [h1, h3, hV K w z hK hw hz s, hI (dual K) s.θ (w.unsigned K) z hk.1.1 hk.2 (steps_valid K w) hz,
      hG K w z hK hw hz s] with h g1 g3 g4 g5 g6
    intro a
    have g1' : Ray.closedAt hWin a.z (a.incoming s) (a.initial s) := g1
    have hr : (a.initial s).finish = realPt (a.land s) := by
      rcases real_or_pole (show (a.initial s).finish ∈ frontier half from g1'.2.2.2) with e | ⟨x, e⟩
      · exact absurd (Or.inl e) g4
      · have : a.land s = x := by show (value (a.initial s).finish).re = x; rw [e, value_realPt]
        rw [this, e]
    have hb : a.land s ∉ w.breaks := fun h' => g4 (Or.inr ⟨_, h', hr.symm⟩)
    have g7 := g6 _ hb hr
    refine ⟨g1', hr, fun h' => ?_, g5.1, g5.2, g7.1, g7.2⟩
    rcases Finset.mem_union.1 h' with h' | h'
    · exact hb h'
    · exact g3 ⟨realPt (a.land s), ⟨_, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨h', hb⟩), rfl⟩, congrArg f hr.symm⟩
  filter_upwards [key .left, key .right] with h h1 h2
  have hh : ∀ s : Side, _ := fun s => Side.casesOn (motive := fun s => let a := inp K w z h
      Ray.closedAt hWin a.z (a.incoming s) (a.initial s) ∧ (a.initial s).finish = realPt (a.land s) ∧
        a.land s ∉ a.w.breaks ∪ E ∧ (a.initial s).Simple ∧ (a.initial s).openTrace ⊆ half ∧
        (Passage.ray hWin a.z (a.incoming s) a.k s.θ).wallGap a.k (a.land s) (a.b.value (a.land s)) s.opp
          (s.opp.sign * a.contactGap s) ∧
        (a.land s ∈ s.opp.ray → a.w.cum s.opp |a.land s| < 0 ∨ crit a.K < a.w.cum s.opp |a.land s|)) s h1 h2
  exact ⟨hK, hw, hz, fun s => (hh s).1, fun s => (hh s).2.1, fun s => (hh s).2.2.1, fun s => (hh s).2.2.2.1,
    fun s => (hh s).2.2.2.2.1, fun s => (hh s).2.2.2.2.2.1, fun s => (hh s).2.2.2.2.2.2⟩

/-- The second stage, for almost every field. -/
theorem ae_second (hP : PositiveStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (E : Finset ℝ) :
    ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, Wrong (launch flip (inp K w z h) s) → Second (launch flip (inp K w z h) s) E := by
  have hK0 := K_pos hK
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hc := compl_twoEnded hw
  have h1 := hP K w z E hK hw hz
  have h2 := ae_pull meas_flip (law_swap hw.1.1) (hP K w.swap (-star z) E hK (swap_twoEnded hw) (sigma_H hz))
  have h3 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (hP K (w.complement K) (-z⁻¹) E hK hc hzJ)
  have h4 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_pull meas_flip (law_swap hc.1.1)
    (hP K (w.complement K).swap (-star (-z⁻¹)) E hK (swap_twoEnded hc) (sigma_H hzJ)))
  filter_upwards [h1, h2, h3, h4] with h a1 a2 a3 a4 s
  set a := inp K w z h
  by_cases hL : Lg a s
  · have e : launch flip a s = mirrored flip (asLeft flip a s).reversed := if_pos hL
    rw [e]
    cases s
    · exact a4
    · have e' : mirrored flip (asLeft flip a .right).reversed = a.reversed := by
        show mirrored flip (mirrored flip a).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]
      rw [e']
      exact a3
  · have e : launch flip a s = asLeft flip a s := if_neg hL
    rw [e]
    cases s
    · exact a1
    · exact a2

/-- **43.3 from the steps.** -/
theorem of_steps (h43 : Frozen43_2) (hV : VertexStep) (hI : InnerStep) (hG : GapStep) (hM : MirrorStep) (hE : ExchangeStep)
    (hP : PositiveStep) (hS : MeasStep) : Statement flip := by
  intro K w U p q f z extra hK hw hz _ hf P j
  have hk := dual_flowing hK
  have hK0 := K_pos hK
  refine ⟨compl_twoEnded hw, ⟨?_, exchanged_law hK0 hw.1.1⟩, ⟨aemeasurable_id, ?_⟩,
    fun s => (h43 (dual K) s.θ (w.unsigned K) z hk.1 (steps_valid K w) hz).1, ?_⟩
  · exact ((N7_1F.measurable_neg_fld.comp (meas_exch (dual K))).comp N7_1F.measurable_neg_fld).aemeasurable
  · obtain ⟨F, hF, h1⟩ := hS K w z hK hw hz
    exact ⟨F, hF, h1.mono fun _ h => h.symm⟩
  · have key : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, matchesShore flip (inp K w z h) s extra ∧
        exchangesCode flip (inp K w z h) s := by
      filter_upwards [ae_reg h43 hV hI hG hK hw hz extra hf, ae_rays hM hE hK hw hz,
        ae_second hP hK hw hz (sat extra)] with h hR hY h2 s
      obtain ⟨r, τ, hL⟩ := exists_launch hR.ends.1.1 hY s
      have hs : (inp K w z h).land s ∈ s.opp.ray → Second (launch flip (inp K w z h) s) (sat extra) := fun hs =>
        h2 s (hR.launch_wrong hL hY hs)
      exact ⟨hR.shore hY hs, hR.code hY hs⟩
    rw [← field_unsigned] at key
    filter_upwards [ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable key] with g hg s
    obtain ⟨h1, h2⟩ := hg s
    refine ⟨h1, h2, ?_⟩
    obtain ⟨-, m1, m2, m3, m4, -⟩ := h1
    let c := (arm flip (atLabel K w z g) s).path
    change c.Simple at m1
    change c.start = pt z at m2
    change c.finish ∈ s.physicalRay at m3
    change c.openTrace ⊆ half ∪ s.opp.physicalRay at m4
    have hcl : c.trace ⊆ closure half := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [← e, show c.run 0 = _ from m2]; exact subset_closure ⟨_, hz, rfl⟩
      rcases eq_or_lt_of_le ht.2 with e' | e'
      · obtain ⟨y, -, hy⟩ := m3
        rw [e', show c.run 1 = _ from hy.symm]; exact N7_3Fin.realPt_mem y
      · rcases m4 ⟨t, ⟨e, e'⟩, rfl⟩ with h | ⟨y, -, hy⟩
        · exact subset_closure h
        · rw [← hy]; exact N7_3Fin.realPt_mem y
    have hc : ContinuousOn f (closure half) := hf.1.1.2
    refine ⟨N6_4Fin.simple_map_on m1 hcl hc hf.2, ?_, ?_⟩
    · show (c.map f).start = _
      rw [N6_4Fin.start_map_on hcl hc, m2]
    · show (c.map f).finish ∈ _
      rw [N6_4Fin.finish_map_on hcl hc]
      exact ⟨_, m3, rfl⟩

end IGBlueprint.Lib.N43_3Fin
