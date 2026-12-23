import IGBlueprint.Lib.N65_3FinDefs
import IGBlueprint.Lib.N65_2FinEmb
import IGBlueprint.Lib.N64_5FinTrk
import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N57_2FinGen
import IGBlueprint.Lib.N59_2MapSimple

/-!
# Node 65.3: the curves fit (`FitStep`)

The new part of each bank is simple and ends at the point where the old bank starts; the old bank is injective below the cover near this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (join_split run_cont part_start part_finish part_tr part_all)
open IGBlueprint.Lib.N63_6Fin (cont_toRight toRight_cl)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

local notation "I" => unitInterval

/-! ### The boundary parameter -/

theorem lapAt_cont : Continuous lapAt :=
  N17_2Rev.continuous_exchange.comp ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop))

theorem lapAt_zero : lapAt 0 = pole := by
  show exchange (pt ((fullTurn * 0 : ℝ) : ℂ)) = pole
  rw [mul_zero, Complex.ofReal_zero]; exact N17_2Ends.exchange_pt_zero

theorem lapAt_ne {w : ℝ} (hw : w ≠ 0) : lapAt w = realPt (-(fullTurn * w)⁻¹) :=
  N47_2Fin.exch_real (mul_ne_zero (by unfold fullTurn; positivity) hw)

theorem lapAt_front (w : ℝ) : lapAt w ∈ frontier half := by
  by_cases hw : w = 0
  · rw [hw, lapAt_zero]; exact N17_2Far.pole_mem_frontier
  · rw [lapAt_ne hw]; exact N47_2Fin.realPt_front _

theorem lapAt_cl (w : ℝ) : lapAt w ∈ closure half := frontier_subset_closure (lapAt_front w)

theorem lapAt_nz (w : ℝ) : lapAt w ≠ pt 0 := by
  by_cases hw : w = 0
  · rw [hw, lapAt_zero]; exact OnePoint.infty_ne_coe _
  · rw [lapAt_ne hw]
    have h5 : -(fullTurn * w)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (by unfold fullTurn; positivity) hw))
    exact fun e => h5 (by have := OnePoint.coe_injective e; exact_mod_cast this)

theorem lapAt_lapOf {x : Sph} (hx : x ∈ frontier half) (h : lapOf x ≠ 0) : lapAt (lapOf x) = x := by
  have h4 : x ≠ pole := fun e => h (by rw [e]; show coverLap (0 : ℂ).re = 0; simp [coverLap])
  obtain ⟨r, rfl⟩ := N57_2Fin.front_half hx h4
  have hx0 : r ≠ 0 := fun e => h (by rw [e]; show coverLap ((0:ℝ):ℂ).re = 0; simp [coverLap])
  rw [lapAt_ne h]
  show realPt (-(fullTurn * coverLap ((r:ℝ):ℂ).re)⁻¹) = _
  rw [Complex.ofReal_re]
  have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
  congr 1; unfold coverLap; field_simp

theorem lapArc_ends (a b : ℝ) : (lapArc a b).trace ⊆ range lapAt ∧ (lapArc a b).start = lapAt a ∧ (lapArc a b).finish = lapAt b := by
  have hc : ContinuousOn (fun t : ℝ => lapAt (a+(b-a)*t)) (Icc 0 1) := (lapAt_cont.comp (by fun_prop)).continuousOn
  obtain ⟨κ, hκ⟩ := exists_clocked hc
  refine ⟨?_, hκ.start.trans (by simp), hκ.finish.trans (by simp)⟩
  have h : (lapArc a b).trace = (fun t : ℝ => lapAt (a+(b-a)*t)) '' Icc 0 1 := hκ.trace
  rw [h]; rintro _ ⟨t, -, rfl⟩; exact ⟨_, rfl⟩

theorem lapArc_cl (a b : ℝ) : (lapArc a b).trace ⊆ closure half := (lapArc_ends a b).1.trans (by rintro _ ⟨w, rfl⟩; exact lapAt_cl w)

theorem orient_orient (s e : Side) : s.orient (s.orient e) = e := by cases s <;> cases e <;> rfl

/-! ### The curves -/

section
variable {d : Fusion} (hu : d.u ∈ H) (h : glue d) (hR : Rooted d)
include h

theorem emb : embeds d (inclusion d) := h.2.1

theorem upp_cont : ContinuousOn (upp d) (closure half) :=
  (emb h).2.2.2.1.comp (cont_toRight _).continuousOn fun _ hx => toRight_cl _ hx

theorem upp_inj : InjOn (upp d) (closure half) := fun x hx y hy e => by
  have h1 := (emb h).2.2.2.2.1 (toRight_cl _ hx) (toRight_cl _ hy) e
  rw [← N1_1.toRight_invol (Fusion.side d) x, h1, N1_1.toRight_invol]

omit h in
theorem right_zero (s : Side) : s.toRight (pt 0) = pt 0 := by cases s; exacts [N43_3Fin.mirror_zero, rfl]

theorem upp_zero : upp d (pt 0) = pt 0 := by
  show inclusion d ((Fusion.side d).toRight (pt 0)) = _
  rw [right_zero]; exact (emb h).1

theorem upp_pole : upp d pole = rPlus d := by
  show inclusion d ((Fusion.side d).toRight pole) = _
  rw [N1_3.toRight_pole]; exact (emb h).2.1

theorem upp_nz {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) : upp d x ≠ pt 0 := fun e =>
  h0 (upp_inj h hx N6_6.pt_zero_mem_closure_half (e.trans (upp_zero h).symm))

theorem rPlus_nz : rPlus d ≠ pt 0 := by
  rw [← upp_pole h]
  exact upp_nz h (frontier_subset_closure N17_2Far.pole_mem_frontier) (OnePoint.infty_ne_coe _)

theorem foot_front : foot d ∈ frontier half := h.1.1.2

theorem foot_lap : lapAt (lapOf (foot d)) = foot d := lapAt_lapOf (foot_front h) (h.1.2.1.2.ne)

theorem joint_nz : joint d ≠ pt 0 := upp_nz h (frontier_subset_closure (foot_front h)) (by rw [← foot_lap h]; exact lapAt_nz _)

/-- **The image of the foot is in the open half-plane.** -/
theorem joint_in : coverIn d.u (joint d) ∈ half := by
  have h1 := (emb h).2.2.2.2.2.2.2.2 (toRight_cl (Fusion.side d) (frontier_subset_closure (foot_front h)))
  have h2 : intrinsicMap d (foot d) ∈ half := h.1.2.2.1
  exact (show coverIn d.u (joint d) = intrinsicMap d (foot d) from h1) ▸ h2

theorem spot_nz (e : Side) : spotOf d e ≠ pt 0 := by cases e; exacts [rPlus_nz h, joint_nz h]

/-- The old banks avoid the point of the seed. -/
theorem old_nz (s : Side) : pt 0 ∉ (oldBanks d s).trace := fun hm => by
  obtain ⟨h1, h2, -, -⟩ := h.2.2.1.1
  obtain ⟨t, ht, e⟩ := (h2.1.2.2.2.2.2.2.1 s).1 hm
  obtain ⟨-, l2, -, l4, -⟩ := h1.1
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0] at e; exact OnePoint.infty_ne_coe _ (l2.symm.trans e)
  rcases eq_or_lt_of_le ht.2 with h0' | h0'
  · rw [h0'] at e; exact rPlus_nz h e
  · exact l4 ⟨t, ⟨h0, h0'⟩, e⟩

theorem ahead_ends : (ahead d).start = joint d ∧ (ahead d).finish = rMinus d ∧ (ahead d).trace ⊆ upp d '' range lapAt := by
  have h1 := lapArc_ends (lapOf (foot d)) (-1)
  have h2 := N7_4Fin.map_facts' ((upp_cont h).mono (lapArc_cl (lapOf (foot d)) (-1)))
  refine ⟨h2.1.trans ?_, h2.2.1.trans ?_, h2.2.2.subset.trans (image_mono h1.1)⟩
  · rw [show (lapArc (lapOf (foot d)) (-1)).run 0 = _ from h1.2.1, foot_lap h]; rfl
  · rw [show (lapArc (lapOf (foot d)) (-1)).run 1 = _ from h1.2.2]; exact (emb h).2.2.1

theorem tl_start : (tl d).start = rMinus d := h.2.2.1.2.2.2.2.1

theorem tl_nz : pt 0 ∉ (tl d).trace := fun hm => by
  have e : oldBanks d (Fusion.side d) = (lap d).join (tl d) := h.2.2.1.2.2.2.2.2.2.2.1
  have e' : (lap d).finish = (tl d).start := h.2.2.1.2.2.2.1.trans (tl_start h).symm
  refine old_nz h (Fusion.side d) ?_
  rw [e, N7_3Fin.trace_join e']
  exact Or.inr hm

theorem retained_ends : (retained d).start = joint d ∧ pt 0 ∉ (retained d).trace := by
  have h1 := ahead_ends h
  have h2 : (ahead d).finish = (tl d).start := h1.2.1.trans (tl_start h).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ, e, -⟩ := join_split h2
    have := part_start ((ahead d).join (tl d)) 0 θ
    rw [e] at this
    exact this.symm.trans h1.1
  · show pt 0 ∉ ((ahead d).join (tl d)).trace
    rw [N7_3Fin.trace_join h2]
    rintro (hm | hm)
    · obtain ⟨_, ⟨w, rfl⟩, e⟩ := h1.2.2 hm
      exact upp_nz h (lapAt_cl w) (lapAt_nz w) e
    · exact tl_nz h hm

theorem rest_ends (e : Side) : (rest d e).start = spotOf d e ∧ pt 0 ∉ (rest d e).trace := by
  cases e with
  | left => exact ⟨(h.2.2.1.1.2.2.1 _).1, old_nz h _⟩
  | right => exact retained_ends h

include hR

omit h in
theorem root_arm (e : Side) : (rootedArm d e).Simple ∧ (rootedArm d e).start = pt 0 ∧ (rootedArm d e).finish = pole ∧
    (rootedArm d e).trace ⊆ closure half := by
  obtain ⟨r1, r2, r3, r4⟩ := hR ((Fusion.side d).orient e)
  have hi : Function.Injective (Fusion.side d).toRight := fun x y e' => by
    rw [← N1_1.toRight_invol (Fusion.side d) x, e', N1_1.toRight_invol]
  have h2 := N7_4Fin.map_facts' (c := intrinsic d ((Fusion.side d).orient e)) (cont_toRight (Fusion.side d)).continuousOn
  refine ⟨N59_2.map_simple r1 (cont_toRight _) hi, h2.1.trans ?_, h2.2.1.trans ?_, h2.2.2.subset.trans ?_⟩
  · rw [show (intrinsic d _).run 0 = pt 0 from r2]; exact right_zero _
  · rw [show (intrinsic d _).run 1 = pole from r3]; exact N1_3.toRight_pole _
  · rintro _ ⟨x, hx, rfl⟩; exact toRight_cl _ (r4 hx)

omit hR in
theorem before_mem (e : Side) : beforeFoot d e ∈ Ioc (0 : ℝ) 1 := by
  cases e with
  | left => exact ⟨zero_lt_one, le_rfl⟩
  | right => exact ⟨h.1.1.1.1, h.1.1.1.2.le⟩

/-- **The new part**, in the clock of the rooted bank. -/
theorem new_trk (e : Side) : ∃ χ, N64_5Fin.Trk (upp d) (rootedArm d e) 0 (beforeFoot d e) (newPart d e) 0 1 χ ∧ (newPart d e).Simple := by
  obtain ⟨r1, r2, r3, r4⟩ := root_arm hR e
  have hb := before_mem h e
  have hbI : beforeFoot d e ∈ I := ⟨hb.1.le, hb.2⟩
  obtain ⟨χ, h1⟩ := N64_5Fin.Trk.of_part r1 N47_2Fin.mem0 hbI hb.1
  have hs : ((rootedArm d e).part 0 (beforeFoot d e)).Simple := N4_5B.simple_part r1 le_rfl hb.1 hb.2
  have ht : ((rootedArm d e).part 0 (beforeFoot d e)).trace ⊆ closure half := by
    rw [part_tr _ le_rfl hb.1.le hb.2]
    exact Subset.trans (image_mono (Icc_subset_Icc_right hb.2)) r4
  obtain ⟨ψ, h2⟩ := N64_5Fin.Trk.of_map hs ((upp_cont h).mono ht) ((upp_inj h).mono ht)
  have h3 : N64_5Fin.Trk (upp d) (rootedArm d e) 0 (beforeFoot d e) (newPart d e) 0 1 (ψ ∘ χ) := h1.comp h2
  refine ⟨_, h3, ?_⟩
  intro x hx y hy exy
  obtain ⟨a, ha, rfl⟩ := h3.surj hx
  obtain ⟨b, hb', rfl⟩ := h3.surj hy
  rw [h3.run a ha, h3.run b hb'] at exy
  rw [r1 (h3.inI ha) (h3.inI hb') (upp_inj h (r4 ⟨a, h3.inI ha, rfl⟩) (r4 ⟨b, h3.inI hb', rfl⟩) exy)]

include hu in
/-- **The curves fit.** -/
theorem fits (e : Side) : Fits d e := by
  obtain ⟨χ, hχ, hs⟩ := new_trk h hR e
  obtain ⟨r1, r2, r3, r4⟩ := root_arm hR e
  have hfin : (newPart d e).finish = spotOf d e := by
    rw [show (newPart d e).finish = _ from hχ.runR]
    cases e with
    | left => exact (congrArg (upp d) (show (rootedArm d .left).run 1 = pole from r3)).trans (upp_pole h)
    | right => rfl
  obtain ⟨hst, hnz⟩ := rest_ends h e
  have hoff : ∀ t ∈ Ioc (0 : ℝ) 1, (newPart d e).run t ≠ pt 0 := fun t ht e' => by
    have h0 : (newPart d e).run 0 = pt 0 := by
      rw [show (newPart d e).run 0 = _ from hχ.runL, show (rootedArm d e).run 0 = pt 0 from r2, upp_zero h]
    exact ht.1.ne' (hs ⟨ht.1.le, ht.2⟩ N47_2Fin.mem0 (e'.trans h0.symm))
  have hJ : ((newPart d e).join (rest d e)).Simple := by
    have := (h.2.2.2.2.2.2.2.1.1 ((Fusion.side d).orient e)).1
    unfold joined at this
    rw [orient_orient] at this
    exact this
  have hfj : (newPart d e).finish = (rest d e).start := hfin.trans hst.symm
  have hrs : (rest d e).Simple := by
    cases e with
    | left => exact (h.2.2.1.1.2.1.1.1 _).1
    | right =>
      obtain ⟨θ, hθ, e1, e2⟩ := join_split hfj
      have hlt : θ < 1 := hθ.2.lt_of_ne fun e' => by
        subst e'
        have h1 := part_finish ((newPart d .right).join (rest d .right)) 1 1
        have h2 := part_start ((newPart d .right).join (rest d .right)) 1 1
        rw [e2] at h1 h2
        have h3 : (rest d .right).finish = pole := by
          have h4 : (ahead d).finish = (tl d).start := (ahead_ends h).2.1.trans (tl_start h).symm
          obtain ⟨θ, hθ, -, e4⟩ := join_split h4
          have := part_finish ((ahead d).join (tl d)) θ 1
          rw [e4, show (tl d).finish = pole from h.2.2.1.2.2.2.2.2.1] at this
          have h6 := part_finish ((ahead d).join (tl d)) 0 1
          rw [part_all] at h6
          exact h6.trans this.symm
        have h5 : spotOf d .right = pole := by rw [← hst, h2, ← h1, h3]
        have h6 := joint_in h
        rw [show joint d = pole from h5, N56_9Fin.coverIn_pole hu] at h6
        exact absurd (N57_2Fin.pt_half.1 h6) (lt_irrefl _)
      rw [← e2]; exact N4_5B.simple_part hJ hθ.1 hlt le_rfl
  refine ⟨hs, hfin, hst, hrs, hoff, hnz, ?_⟩
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (spot_nz h e)
  have hc : ContinuousAt (rest d e).run 0 := (run_cont _).continuousAt
  have hO' : (rest d e).run ⁻¹' O ∈ 𝓝 (0 : ℝ) := hc (by rw [show (rest d e).run 0 = spotOf d e from hst]; exact hO)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO'
  refine ⟨min (ε / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, fun x hx y hy exy => ?_⟩
  have hm : ∀ z ∈ Icc (0 : ℝ) (min (ε / 2) (1 / 2)), z ∈ I ∧ (rest d e).run z ∈ O := fun z hz =>
    ⟨⟨hz.1, hz.2.trans ((min_le_right _ _).trans (by norm_num))⟩, hb (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hz.1]
      exact (hz.2.trans (min_le_left _ _)).trans_lt (by linarith))⟩
  exact hrs (hm x hx).1 (hm y hy).1 (hi (hm x hx).2 (hm y hy).2 exy)

end

/-- **The two points are in the open half-plane.** -/
theorem interiorStep : InteriorStep := fun d hu h hp e => by
  have key : coverIn d.u (spotOf d e) ∈ half := by
    cases e with
    | right => exact joint_in h
    | left =>
      have h1 := (emb h).2.2.2.2.2.2.2.2 (frontier_subset_closure N17_2Far.pole_mem_frontier)
      have h2 : coverIn d.u (inclusion d pole) = Fusion.chart d (coverOut Complex.I pole) := h1
      rw [(emb h).2.1, show coverOut Complex.I pole = exchange (coverIn Complex.I pole) from rfl, N56_9Fin.coverIn_pole N65_2Fin.I_mem,
        N17_2Ends.exchange_pt_zero, h.2.2.1.2.1.1.2.2.1] at h2
      exact h2.symm ▸ hp
  exact N17_2Raw.mapsTo_exchange_half key

theorem fitStep : FitStep := fun _ hu h hR e => fits hu h hR e

end IGBlueprint.Lib.N65_3Fin
