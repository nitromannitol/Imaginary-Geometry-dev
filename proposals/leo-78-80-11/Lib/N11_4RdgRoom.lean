import IGBlueprint.Lib.N11_4RdgRev
import IGBlueprint.Lib.S2_N11_4FrWFront

/-!
# Node 11.4, the redrawn chord: room after a front, uniformly (`FrontRoomStepU`)

The proof of `N11_4FrW.frontRoom` with margins which are read in the box and so do not depend on the domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N14_1FinTrcInn (ins)

/-- **R8**: room after a front, with `δ` chosen before the domain. -/
theorem frontRoomStepU : FrontRoomStepU := by
  intro J hJ r₀ K₁ U₀ S D r
  have hbox := hJ.models.midBox J.i
  have hv : boxValid (J.box .free).F J.N J.H := hbox.valid
  have hin : Inner (J.box .free).F := hJ.models.midInner J.i
  have hE := hv.1
  obtain ⟨η, hη, y₀, h0, h1, hn, hp, htip⟩ := tips hv hin
  have hr0 := D.range
  have hr1 := hr0.1
  have hr2 := hr0.2
  have hη0 := hη.1
  have hη1 := hη.2
  set F := (J.box .free).F with hF
  set E := F.box with hEd
  have hEh : ∀ {A : Set ℂ}, A ⊆ EndBox.frame → E.F '' A ⊆ closure half := fun hA => by
    rintro _ ⟨z, hz, rfl⟩
    exact subset_closure (frame_half hE (hA hz))
  have hEc : ∀ {l r h : ℝ}, -4 ≤ l → r ≤ 5 → h ≤ 4 → IsCompact (E.F '' rc l r h) := fun hl hr hh =>
    (rc_compact _ _ _).image_of_continuousOn (hE.1.mono (rc_frame hl hr hh))
  -- the wall and the block
  -- the margins
  have fA0 : rc 2 r₀ y₀ ⊆ EndBox.frame := rc_frame (by norm_num) (by linarith) (by linarith)
  have fT : rc 2 2 y₀ ⊆ EndBox.frame := rc_frame (by norm_num) (by norm_num) (by linarith)
  obtain ⟨ε1, hε1, H1⟩ := sep (A := E.F '' rc 2 r₀ y₀) (O := F.small.patch 0) (hEc (by norm_num) (by linarith) (by linarith))
    (hEh fA0) (by
      rw [hp]
      exact im_open hE (ro_open 1 (9 / 2) (1 - η)) (ro_ins (by norm_num) (by norm_num) (by linarith)))
    (by
      rw [hp]
      exact image_mono fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2.trans_lt h1⟩)
  have hinsB : ro (-1) r₀ (8 / 5) ⊆ ins := ro_ins (by norm_num) (by linarith) (by norm_num)
  obtain ⟨ε2, hε2, H2⟩ := sep (A := E.F '' rc 2 2 y₀) (O := E.F '' ro (-1) r₀ (8 / 5))
    (hEc (by norm_num) (by norm_num) (by linarith)) (hEh fT) (im_open hE (ro_open _ _ _) hinsB)
    (image_mono fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩)
  -- the two marks are away from the goal
  have hfr0 : ∀ y : ℝ, |y| ≤ 4 → (⟨r₀, y⟩ : ℂ) ∈ EndBox.frame := fun y hy =>
    ⟨⟨show -4 ≤ r₀ by linarith, show r₀ ≤ 5 by linarith⟩, hy⟩
  have h3 : ∀ y : ℝ, |y| ≤ 4 → y ≠ 0 → 0 < ‖mob I (E.F ⟨r₀, 0⟩) - mob I (E.F ⟨r₀, y⟩)‖ := by
    intro y hy hy0
    refine norm_pos_iff.2 (sub_ne_zero.2 fun e => hy0 ?_)
    exact (congrArg Complex.im (cb_inj hE (hfr0 0 (by norm_num)) (hfr0 y hy) e)).symm
  have hp54 := h3 (5 / 4) (by norm_num) (by norm_num)
  have hn54 := h3 (-(5 / 4)) (by norm_num) (by norm_num)
  set ε3 := min ‖mob I (E.F ⟨r₀, 0⟩) - mob I (E.F ⟨r₀, 5 / 4⟩)‖
    ‖mob I (E.F ⟨r₀, 0⟩) - mob I (E.F ⟨r₀, -(5 / 4)⟩)‖ / 2 with hε3d
  have hε3 : 0 < ε3 := half_pos (lt_min hp54 hn54)
  obtain ⟨ε4, hε4, H4⟩ := sep (A := E.F '' rc 2 2 y₀) (O := {E.F ⟨r₀, 0⟩}ᶜ)
    (hEc (by norm_num) (by norm_num) (by linarith)) (hEh fT) isOpen_compl_singleton (by
      rintro _ ⟨z, hz, rfl⟩ e
      have e1 := hE.2.1 (fT hz) ⟨⟨by linarith, by linarith⟩, by norm_num⟩ (show E.F z = E.F ⟨r₀, 0⟩ from e)
      have : z.re = r₀ := by rw [e1]
      linarith [hz.1.2])
  obtain ⟨c₀, hc₀, H0⟩ := balls (A := E.F '' rc ((2 + r₀) / 2) ((2 + r₀) / 2) y₀) (O := E.F '' ro 2 r₀ (8 / 5))
    (hEc (by linarith) (by linarith) (by linarith))
    (im_open hE (ro_open _ _ _) (ro_ins (by norm_num) (by linarith) (by norm_num)))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact frame_half hE (ro_frame (by norm_num) (by linarith) (by norm_num) hz))
    (image_mono fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩)
  set ε := min (min ε1 ε2) (min ε3 ε4) with hεd
  have hε : 0 < ε := lt_min (lt_min hε1 hε2) (lt_min hε3 hε4)
  have l1 : ε ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ ε3 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε ≤ ε4 := (min_le_right _ _).trans (min_le_right _ _)
  set ε' := min (ε / 2) (min (1 / 2) (c₀ / 4)) with hε'd
  have hε' : 0 < ε' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have m1 : ε' ≤ ε / 2 := min_le_left _ _
  have m2 : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : ε' ≤ c₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- the moduli
  obtain ⟨ε5, hε5, H5⟩ := sep (A := E.F '' rc 2 r₀ y₀) (O := E.F '' ro (3 / 2) (9 / 2) (3 / 2))
    (hEc (by norm_num) (by linarith) (by linarith)) (hEh fA0)
    (im_open hE (ro_open _ _ _) (ro_ins (by norm_num) (by norm_num) (by norm_num)))
    (image_mono fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩)
  obtain ⟨ρ, hρ, hmod⟩ := N74_1Mod.arc_modulus' (K_compact hv.2.2.2.2.2.2.1)
    (fun k hk => (hv.2.2.2.2.2.2.2.1 k hk).1) (show 0 < ε' / 72 by positivity)
  obtain ⟨ℓ1, hℓ1, L1⟩ := ez_unif hρ
  obtain ⟨κ, hκ, hκ'⟩ := cb_unif' hE (show 0 < ε' / 2 by positivity)
  obtain ⟨ℓ2, hℓ2, L2⟩ := cb_unif hE hκ
  obtain ⟨ℓ3, hℓ3, L3⟩ := cb_unif hE (show 0 < r₀ - 2 by linarith)
  set ℓ := min (min (ε' / 2) ε5) (min (ℓ1 / 2) (min (ℓ2 / 2) (ℓ3 / 2))) with hℓd
  have hℓ : 0 < ℓ := lt_min (lt_min (by positivity) hε5) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have k1 : ℓ ≤ ε' / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ℓ ≤ ε5 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ℓ ≤ ℓ1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : ℓ ≤ ℓ2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : ℓ ≤ ℓ3 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ0, hδ0, HR⟩ := room_of_trail (c₀ := c₀) (ℓ := ℓ) (ε' := ε') (ε := ε) hℓ hε (by linarith) (by linarith) m2
    (by linarith) (by linarith)
  refine ⟨δ0, hδ0, fun U a b hUs hUi C c hc _ st t hsl hseg => ?_⟩
  have hd := C.good
  have hUK : Disjoint U K₁ := disjoint_left.2 fun p hp hk => region_sub D (hUs hp) (Or.inr hk)
  have hgoal : a.f pole = E.F ⟨r₀, 0⟩ := C.goal.trans D.launch
  have hinner : E.F '' ro (-1) r₀ (8 / 5) ⊆ a.region := C.region ▸ hUi
  have hblock : Disjoint (E.F '' rc r₀ (9 / 2) (8 / 5)) a.region := by
    rw [C.region]
    exact (hUK.mono_right D.block).symm
  have hpolecl : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  have hginj : ∀ v ∈ closure half, a.f v = a.f pole → v = pole := fun v hvc e =>
    C.wall_inj pole hpolecl v hvc (by rw [hgoal]; exact ⟨⟨r₀, 0⟩, ⟨rfl, by norm_num⟩, rfl⟩) e
  have hb0 : ∀ s, 0 < b s := C.pos
  have hsgn : ∀ s : Side, |s.sign| = 1 := fun s => by cases s <;> simp [Side.sign]
  have hray : ∀ (s : Side) (y : ℝ), 0 < y → s.sign * y ∈ s.ray := by
    intro s y hy
    show 0 < s.sign * (s.sign * y)
    rw [← mul_assoc]
    cases s <;> simp [Side.sign, hy]
  have hline : ∀ x : ℝ, realPt x ∈ closure half ∧ realPt x ∉ half := fun x =>
    ⟨N2_9.realPt_mem_closure_half x, fun ⟨w, hw, e⟩ => by
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((x : ℂ)).im > 0 from hw)⟩
  -- a point beyond each mark, still away from the goal
  have hMex : ∀ s : Side, ∃ M, b s < M ∧ ε3 < ‖mob I (a.f pole) - mob I (a.f (realPt (s.sign * M)))‖ := by
    intro s
    have h5 : ε3 < ‖mob I (a.f pole) - mob I (a.f (realPt (s.sign * b s)))‖ := by
      rw [hgoal]
      have h6 := half_lt_self (lt_min hp54 hn54)
      rcases C.mark s with e | e
      · rw [e]; exact h6.trans_le (min_le_left _ _)
      · rw [show a.f (realPt (s.sign * b s)) = _ from e]; exact h6.trans_le (min_le_right _ _)
    have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have h7 : Continuous fun x : ℝ => ‖mob I (a.f pole) - mob I (a.f (realPt (s.sign * x)))‖ := by
      refine (continuous_const.sub (dsc_cont.comp_continuous ?_ fun x => f_closure hd (hline _).1)).norm
      exact hd.2.1.2.comp_continuous (hrc.comp (continuous_const.mul continuous_id)) fun x => (hline _).1
    obtain ⟨M, h8, h9⟩ := (((h7.tendsto (b s)).eventually (lt_mem_nhds h5)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (b s)))).exists
    exact ⟨M, h9, h8⟩
  choose M hMb H3 using hMex
  have hwall : ∀ (s : Side) (y : ℝ), M s ≤ y →
      a.f (realPt (s.sign * y)) ∈ E.F '' {z : ℂ | z.re = r₀ ∧ |z.im| < 5 / 4} := by
    intro s y hy
    have hy0 : b s < y := (hMb s).trans_le hy
    refine (C.wall _ (hline _).1 (hline _).2).2 (Or.inr ⟨s, _, hray s y ((hb0 s).trans hy0), rfl, ?_⟩)
    rwa [abs_mul, hsgn, one_mul, abs_of_pos ((hb0 s).trans hy0)]
  -- the front
  set k := E.crossing c with hkd
  have hkK : k ∈ F.K := hc.2.2.1
  obtain ⟨hsplit, hkf⟩ := front_split hE hc
  obtain ⟨y, hy, hky⟩ := htip k hkK
  have hkc : k.trace ⊆ c.trace := by rw [hsplit]; exact subset_union_right
  have hkh : k.trace ⊆ closure half := by
    refine ((hv.2.2.2.2.2.2.2.1 k hkK).2.2.2).trans ?_
    exact hEh fun z hz => hz.1.1
  have hcs := seg_sub hsl
  have htipf : a.f (pt (st.η t)) = E.F ⟨2, y⟩ := by
    rw [← hky, hkf, ← hseg, N15_4Fin.finish_map_on hd.2.1.2 hcs, seg_finish hsl.1 hsl.2.1]
  have htipc : pt (st.η t) ∈ closure half := by
    have h := hcs (show (st.segment t).finish ∈ (st.segment t).trace from ⟨1, unitInterval.one_mem, rfl⟩)
    rwa [seg_finish hsl.1 hsl.2.1] at h
  have fy : (⟨2, y⟩ : ℂ) ∈ rc 2 2 y₀ := ⟨⟨le_rfl, le_rfl⟩, hy⟩
  have htipU : a.f (pt (st.η t)) ∈ U := by
    rw [htipf]
    have h5 : (⟨2, y⟩ : ℂ) ∈ {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} :=
      ⟨⟨by norm_num, show (2:ℝ) < r₀ by linarith⟩, show |y| < 8 / 5 by linarith⟩
    exact hUi (mem_image_of_mem _ h5)
  have htiph : pt (st.η t) ∈ half := by
    by_contra h
    exact bd_off hd htipc h (C.region ▸ htipU)
  have hnear : ∀ z ∈ EndBox.frame, 1 / 2 ≤ z.re → |z.im| ≤ 2 → E.F z ∈ c.trace → E.F z ∈ k.trace :=
    fun z hz h2 h3 h4 => front_near hE hc hz h2 h3 h4
  -- the inside of the trail is left
  have hR : E.F '' ro 2 r₀ (8 / 5) ⊆ left a st t := by
    have fR : ro 2 r₀ (8 / 5) ⊆ EndBox.frame := ro_frame (by norm_num) (by linarith) (by norm_num)
    refine left_absorb hd hsl ((ro_convex _ _ _).isPreconnected.image _ (hE.1.mono fR)) ?_ ?_ ?_
    · rw [C.region]
      have h5 : ro 2 r₀ (8 / 5) ⊆ {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} :=
        fun z hz => ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
      exact (image_mono h5).trans hUi
    · rw [hseg, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzc
      have h4 := crossing_box hv hkK (fR hz) (hnear z (fR hz) (by linarith [hz.1.1]) (by linarith [hz.2]) hzc)
      linarith [h4.1.2, hz.1.1]
    · obtain ⟨p, hpO, hpl⟩ := left_goal hd hsl (O := E.F '' ro 2 (9 / 2) (8 / 5)) (by
        rw [hgoal]
        exact (im_open hE (ro_open _ _ _) (ro_ins (by norm_num) (by norm_num) (by norm_num))).mem_nhds
          (mem_image_of_mem _ (show ((⟨r₀, 0⟩ : ℂ)) ∈ ro 2 (9 / 2) (8 / 5) from
            ⟨⟨show (2:ℝ) < r₀ by linarith, show r₀ < 9 / 2 by linarith⟩, show |(0:ℝ)| < 8 / 5 by norm_num⟩)))
      obtain ⟨z, hz, rfl⟩ := hpO
      refine ⟨_, ⟨z, ⟨⟨hz.1.1, not_le.1 fun hge => ?_⟩, hz.2⟩, rfl⟩, hpl⟩
      exact disjoint_left.1 hUK (C.region ▸ left_sub hsl hpl) (D.block ⟨z, ⟨⟨hge, hz.1.2.le⟩, hz.2.le⟩, rfl⟩)
  -- the trail
  set zz : ℝ → ℂ := fun u => ⟨2 + u * (r₀ - 2), (1 - u) * y⟩ with hzz
  have hzc : Continuous zz := by
    have e : zz = fun u : ℝ => ((2 + u * (r₀ - 2) : ℝ) : ℂ) + (((1 - u) * y : ℝ) : ℂ) * I := by
      funext u
      exact Complex.ext (by simp [hzz]) (by simp [hzz])
    rw [e]
    fun_prop
  have hzI : ∀ u ∈ Icc (0:ℝ) 1, zz u ∈ rc 2 r₀ y₀ := by
    intro u hu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 2 ≤ 2 + u * (r₀ - 2)
      nlinarith [hu.1]
    · show 2 + u * (r₀ - 2) ≤ r₀
      nlinarith [hu.2]
    · show |(1 - u) * y| ≤ y₀
      rw [abs_mul, abs_of_nonneg (by linarith [hu.2])]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans hy
  have hzO : ∀ u ∈ Ioo (0:ℝ) 1, zz u ∈ ro 2 r₀ (8 / 5) := by
    intro u hu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 2 < 2 + u * (r₀ - 2)
      nlinarith [hu.1]
    · show 2 + u * (r₀ - 2) < r₀
      nlinarith [hu.2]
    · linarith [(hzI u (Ioo_subset_Icc_self hu)).2]
  have hz0 : zz 0 = ⟨2, y⟩ := by simp [hzz]
  have hz1 : zz 1 = ⟨r₀, 0⟩ := by simp [hzz]
  have hlin : ∀ u ∈ Ioo (0:ℝ) 1, cb E (zz u) ∈ dom a st t := fun u hu => ⟨_, hR ⟨_, hzO u hu, rfl⟩, rfl⟩
  have hdivn : F.small.n = 1 := hn
  refine HR δ0 hδ0 le_rfl _ a _ st t b M (fun u => cb E (zz u)) (fun i => (i:ℝ)) ?_
  refine ⟨hd, hsl, Or.inr fun _ => rfl, ⟨r, fun s => -r s, fun s => ⟨C.word s, add_neg_cancel _⟩⟩,
    fun s => ⟨hb0 s, hMb s⟩, htiph, fun v hvc e => ?_, hginj, ?_, ?_, ?_, ?_, hlin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact one_over C htipc hvc htipU e
  · exact (cb_cont hE).comp hzc.continuousOn fun u hu => fA0 (hzI u hu)
  · intro u hu v hv e
    have e1 := congrArg Complex.re (cb_inj hE (fA0 (hzI u hu)) (fA0 (hzI v hv)) e)
    have e2 : u * (r₀ - 2) = v * (r₀ - 2) := add_left_cancel e1
    exact mul_right_cancel₀ (by linarith : r₀ - 2 ≠ 0) e2 |> fun h => h
  · show mob I (E.F (zz 0)) = _
    rw [hz0, htipf]
  · show mob I (E.F (zz 1)) = _
    rw [hz1, hgoal]
  · intro u hu
    exact front_joined hE hd hsl hr1 hr2 hinner hblock (hseg ▸ hkc) hkh (fun p hpk => by
        obtain ⟨z, ⟨hz1, hz2⟩, e⟩ := (hv.2.2.2.2.2.2.2.1 k hkK).2.2.2 hpk
        exact ⟨z, hz1.1, hz2.2, e⟩) (hseg ▸ hnear) hε' (hmod k hkK) L1 hκ' L2 L3 k1 k3 k4 k5
      (fun p hpc hpq => H5 _ ⟨_, hzI u (Ioo_subset_Icc_self hu), rfl⟩ p hpc (hpq.trans k2)) (hlin u hu)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h5 : zz (1 / 2) ∈ rc ((2 + r₀) / 2) ((2 + r₀) / 2) y₀ := by
      have h6 := hzI (1 / 2) ⟨by norm_num, by norm_num⟩
      refine ⟨?_, h6.2⟩
      have e : (zz (1 / 2)).re = (2 + r₀) / 2 := by
        show 2 + 1 / 2 * (r₀ - 2) = _
        ring
      rw [e]
      exact ⟨le_rfl, le_rfl⟩
    exact (H0 _ ⟨_, h5, rfl⟩).trans (image_mono hR)
  · -- the tip and the goal
    by_contra hcon
    have h5 := H4 (E.F ⟨2, y⟩) ⟨_, fy, rfl⟩ (a.f pole) (f_closure hd hpolecl) (by
      rw [norm_sub_rev, hgoal]
      have e : ‖mob I (E.F ⟨2, y⟩) - mob I (E.F ⟨r₀, 0⟩)‖ ≤ ε := by
        have := not_lt.1 hcon
        simp only [hz0, hz1] at this
        exact this
      exact e.trans l4)
    exact h5 hgoal
  · intro x
    by_contra hcon
    have h5 := H2 (E.F ⟨2, y⟩) ⟨_, fy, rfl⟩ (a.f (realPt x)) (f_closure hd (hline x).1) (by
      rw [norm_sub_rev]
      have := not_lt.1 hcon
      simp only [hz0] at this
      exact le_trans this l2)
    exact bd_off hd (hline x).1 (hline x).2 (hinner h5)
  · intro s
    have h5 := H3 s
    rw [hgoal] at h5
    simp only [hz1]
    exact l3.trans_lt h5
  · intro s w hw hmem
    obtain ⟨z, ⟨hz1', hz2⟩, e⟩ := hwall s w hw
    have hzf : z ∈ EndBox.frame := ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have h5 : E.F z ∈ c.trace := by
      rw [← hseg, cut_trace hd hsl, e]
      exact mem_image_of_mem _ hmem
    have h6 := crossing_box hv hkK hzf (hnear z hzf (by linarith) (by linarith) h5)
    linarith [h6.1.2]
  · refine ⟨by simp, by simp [hdivn], fun i _ => by simp⟩
  · intro i hi u hu z hz hzu
    rw [hdivn, Nat.lt_one_iff] at hi
    subst hi
    have hu' : u ∈ Icc (0:ℝ) 1 := by simpa using hu
    exact H1 _ ⟨_, hzI u hu', rfl⟩ z hz (hzu.trans l1)

#print axioms frontRoomStepU

end IGBlueprint.Lib.N11_4Rdg
