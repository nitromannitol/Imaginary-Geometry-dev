import IGBlueprint.Lib.N72_4FinCod
import IGBlueprint.Lib.N72_3FinRooFoo
import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N64_4FinOrd
import IGBlueprint.Lib.ExtWangWuLevelFollow

/-!
# Node 72.4: the geometry of the walls at the root

`root_u`: the band of a record is a band of the path `u.1`. `foot_null`: the foot is not in a given null set. `anti`: the contacts of a wall are read in decreasing
order. `near_end`: the left wall meets the real line on the right side of its end, at times near the end. `gap_pos`: the sign of the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec Root filled hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr cv rf_of_root root_cv ae_whole rf_null nearStep)

variable {p : ConeProfile} {u : DiskPair} {d : ConeCollision}

/-- The law of the path. -/
theorem one_fst (hp : Fit p) (w : ℝ) : (one p w).map Prod.fst = OneRadial p.K p.c (-p.b / Real.sqrt p.K) w 0 := by
  have ho : (CircleWord.one w w p.c).ordered := by
    have := (N35_2Fin.one_legal (w := w) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ (N72_3Fin.low hp)).1
    rwa [add_zero] at this
  have h := ((N35_2Fin.diskK_spec p.K (-p.b) p.C (hK0 hp)).2 _ ho).1.1
  unfold one OneRadial
  rw [add_zero]; exact h

/-- A sure property of the path holds for the pair. -/
theorem one_ae_path (hp : Fit p) {w : ℝ} {A : Radial → Prop} (h : ∀ᵐ r ∂OneRadial p.K p.c (-p.b / Real.sqrt p.K) w 0, A r) : ∀ᵐ u ∂one p w, A u.1 := by
  rw [← one_fst hp] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The band of a record is a band of the path. -/
theorem root_u (h : Fut p u d) : Root p.K (p.r = p.a₀) u.1 d.future d.walls d.foot d.lastDisk :=
  { h.root with path := by rw [← h.W]; exact h.root.path.trans (by unfold Radial.path Radial.tip; rw [h.W]) }

/-- **The foot.** -/
theorem foot_null (hp : Fit p) (w : ℝ) {N : Set ℝ} (hN : volume N = 0) : ∀ᵐ u ∂one p w, ∀ d, Fut p u d → d.foot ∉ N := by
  have hc := N72_3Fin.crit_le hp
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have h1 := one_ae_path hp ((rf_null (μ := -p.b / Real.sqrt p.K) (w := w) hp.1.1 hc hp.2.2 hN).and (ae_whole (hK0 hp) (N72_3Fin.low hp) h00))
  filter_upwards [h1] with u ⟨h2, h3, h4⟩ d hd
  exact h2 _ (rf_of_root h3 h4 (root_u hd))

/-! ### The order of the contacts -/

theorem wall_end (h : Fut p u d) (s : Side) : ∃ q : ℝ, q ≤ 0 ∧ (d.walls s).finish = realPt q := by
  cases s
  · exact ⟨0, le_rfl, h.root.endL⟩
  · exact ⟨d.foot, h.root.foot.2.le, h.root.endR⟩

theorem wall_sub (h : Fut p u d) (s : Side) : (d.walls s).trace ⊆ closure half :=
  (h.root.walls s).2.2.1.trans h.sub

theorem visit_real {s : Side} {j : ℕ} {t : ℝ} (ht : t ∈ d.trueVisits s j) : (d.walls s).run t = realPt (d.reading s t) := by
  obtain ⟨x, -, hx⟩ := ht.2
  have : d.reading s t = x := by
    show (value ((d.walls s).run t)).re = x
    rw [← hx]; show (value (pt (x : ℂ))).re = x; rw [N59_2Fin.value_pt]; simp
  rw [this, hx]

theorem visit_pos {s : Side} {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ d.trueVisits s j) : 0 < d.reading s t := by
  obtain ⟨x, hx, he⟩ := ht.2
  have : d.reading s t = x := by
    show (value ((d.walls s).run t)).re = x
    rw [← he]; show (value (pt (x : ℂ))).re = x; rw [N59_2Fin.value_pt]; simp
  rw [this]
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith [hx.1]

/-- **A wall reads its contacts in decreasing order.** -/
theorem anti (h : Fut p u d) (s : Side) {j : ℕ} (hj : 1 ≤ j) : StrictAntiOn (d.reading s) (d.trueVisits s j) := by
  intro t₁ h1 t₂ h2 h12
  obtain ⟨q, hq, hqe⟩ := wall_end h s
  obtain ⟨hs, hsi, -⟩ := h.root.walls s
  set A := d.walls s with hA
  set F : SphereMap := translate ((-q : ℝ) : ℂ) with hF
  have hFc : Continuous F := N5_2.continuous_translate _
  have hFi : Function.Injective F := N5_2L.translate_injective _
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hG : ContinuousOn (fun t : ℝ => F (A.run (1 - t))) (Icc 0 1) :=
    hFc.comp_continuousOn ((N1_2.continuousOn_run A).comp (by fun_prop) fun t ht => hI ht)
  have hGi : InjOn (fun t : ℝ => F (A.run (1 - t))) (Icc 0 1) := fun a ha b hb e => by
    have := hsi (hI ha) (hI hb) (hFi e); linarith
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hG
  have hφs := hφ.strict fun a b h0 hab h1 => ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' (hGi ⟨h0.trans hab.le, h1⟩ ⟨h0, hab.le.trans h1⟩ e)⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : φ 0 = 0 := by
    obtain ⟨v, hv, he⟩ := hφ.surj m0
    exact le_antisymm (he ▸ hφ.mono m0 hv hv.1) (hφ.maps m0).1
  have e1 : φ 1 = 1 := by
    obtain ⟨v, hv, he⟩ := hφ.surj m1
    have := hφ.mono hv m1 hv.2
    rw [he] at this
    exact le_antisymm (hφ.maps m1).2 this
  set Z := Curve.ofFun fun t : ℝ => F (A.run (1 - t)) with hZd
  have hZ : N64_4Fin.Arm Z := by
    refine ⟨fun a ha b hb e => ?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hφ.surj ha
      obtain ⟨v', hv', rfl⟩ := hφ.surj hb
      rw [hφ.run v hv, hφ.run v' hv'] at e
      rw [hGi hv hv' e]
    · show Z.run 0 = _
      rw [← e0, hφ.run 0 m0]
      show F (A.run (1 - 0)) = _
      rw [sub_zero, show A.run 1 = realPt q from hqe, hF, N5_2Fin.translate_realPt]
      unfold realPt; simp
    · show Z.run 1 = _
      rw [← e1, hφ.run 1 m1]
      show F (A.run (1 - 1)) = _
      rw [sub_self, show A.run 0 = pole from hs]; rfl
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hφ.surj ha
      rw [hφ.run v hv]
      exact (N5_2L.translate_closure (a := ((-q : ℝ) : ℂ)) (Complex.ofReal_im _)) (wall_sub h s ⟨_, hI hv, rfl⟩)
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, A.run t = realPt x → Z.run (φ (1 - t)) = realPt (x - q) := fun t ht x hx => by
    rw [hφ.run _ (hI ht)]
    show F (A.run (1 - (1 - t))) = _
    rw [sub_sub_cancel, hx, hF, N5_2Fin.translate_realPt, sub_eq_add_neg]
  have m1' := hI ⟨h1.1.1.le, h1.1.2.le⟩
  have m2' := hI ⟨h2.1.1.le, h2.1.2.le⟩
  have k := hZ.order (Or.inl rfl) (hφ.maps m2') (hφ.maps m1') (hφs m2' m1' (by linarith))
    (hrun t₂ ⟨h2.1.1.le, h2.1.2.le⟩ _ (visit_real h2)) (hrun t₁ ⟨h1.1.1.le, h1.1.2.le⟩ _ (visit_real h1))
    (by linarith [visit_pos hj h2]) (by linarith [visit_pos hj h1])
  linarith

/-! ### The gaps -/

theorem a0_pos (hp : Fit p) : 0 < p.a₀ := by
  unfold ConeProfile.a₀
  rw [N72_3Fin.period_eq (hK0 hp)]
  have : 0 < lam p.K := N17_1Fin.lam_pos (hK0 hp)
  have : 0 < p.K - 4 := by linarith [hp.1.1]
  positivity

theorem gap_pos (hp : Fit p) {s : Side} {j : ℕ} (hj : 1 ≤ j) (h : p.r = p.a₀ → s = .left → j ≠ 1) : 0 < gap p s j := by
  have h0 := a0_pos hp
  have hr := hp.2.1
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold gap
  cases s
  · show 0 < (j : ℝ) * p.r - p.a₀
    rcases hr.eq_or_lt with e | e
    · have : 1 < j := lt_of_le_of_ne hj (Ne.symm (h e.symm rfl))
      have : (2 : ℝ) ≤ j := by exact_mod_cast this
      nlinarith
    · nlinarith
  · show 0 < (j : ℝ) * p.r - 0
    nlinarith

/-! ### The contacts near the end -/

/-- **The left wall meets the real line near its end.** -/
theorem near_end (h : Fut p u d) (hn : Nr u.1) (hw : N47_2Fin.Whole u.1) :
    (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 | (d.walls .left).run t ∈ realPt '' Ioo 0 (1+d.foot)} := by
  have hR := root_u h
  have hq := hR.foot
  obtain ⟨-, hY⟩ := root_cv hw hn.gen hR
  obtain ⟨hs, hsi, -⟩ := hR.walls .left
  set A := d.walls .left with hA
  have hre : ∀ {z : ℂ} {x : ℝ}, realPt x = pt z → z = x := fun he => (OnePoint.coe_injective he).symm
  have hval : ∀ x : ℝ, (value (realPt x)).re = x := fun x => by show (value (pt (x : ℂ))).re = x; rw [N59_2Fin.value_pt]; simp
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the right wall stays away from the end of the left wall
  have hR0 : realPt 0 ∉ (d.walls .right).trace := by
    rintro ⟨t, ht, he⟩
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3, show (d.walls .right).run 0 = pole from (hR.walls .right).1] at he
      exact OnePoint.infty_ne_coe _ he
    rcases ht.2.eq_or_lt with h4 | h4
    · rw [h4, show (d.walls .right).run 1 = realPt d.foot from hR.endR] at he
      exact hq.2.ne (N43_3Fin.realPt_injective he)
    rcases hR.real .right t ⟨h3, h4⟩ ⟨0, he.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨-, h5, -⟩
    · have h5 : z = 0 := N43_3Fin.realPt_injective (hze.trans he)
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [hz.1]
    · cases h5
  -- small positive points on the path
  have hsm : ∀ δ > 0, ∃ x : ℝ, 0 < x ∧ x < δ ∧ realPt x ∈ d.future.trace := fun δ hδ => by
    have hc : Continuous (cv u.1) := ((N23_1Fin.continuous_coverTip hn.gen).sub continuous_const).div_const _
    have h0 : cv u.1 0 = 0 := by
      unfold cv; rw [N23_1.radialCoverTip_zero hn.gen.cont (hn.gen.gen0 0)]; simp
    have h1 := hc.tendsto 0
    rw [h0] at h1
    obtain ⟨ε, hε, h2⟩ := Metric.tendsto_nhds_nhds.1 h1 δ hδ
    have h3 := hn.pos ⟨ε, hε.le⟩ hε
    have h3' : {x : ℝ | 0 < x ∧ ∃ t : ℝ≥0, 0 < t ∧ t < ⟨ε, hε.le⟩ ∧ cv u.1 t = x}.Nonempty :=
      nonempty_iff_ne_empty.2 fun e => h3 (by rw [e]; exact countable_empty)
    obtain ⟨x, hx, t, ht, htε, he⟩ := h3'
    refine ⟨x, hx, ?_, ?_⟩
    · have h4 := h2 (x := t) (by rw [NNReal.dist_eq]; simp only [NNReal.coe_zero, sub_zero, NNReal.abs_eq]; exact htε)
      rw [he, dist_zero_right] at h4
      simpa [abs_of_pos hx] using h4
    · obtain ⟨v, hv, h5⟩ := hY t
      exact ⟨v, ⟨hv.1, hv.2.le⟩, by rw [h5, he]; rfl⟩
  -- they lie on the left wall
  have hcl : IsClosed (d.walls .right).trace := (N62_6Fin.trace_compact _).isClosed
  have hcr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨δ₀, hδ₀, hfar⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage hcr) 0 hR0
  have hon : ∀ δ > 0, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, 0 < x ∧ x < δ ∧ x < 1 + d.foot ∧ A.run t = realPt x := fun δ hδ => by
    obtain ⟨x, hx0, hx, hxt⟩ := hsm (min δ (min δ₀ (1 + d.foot))) (lt_min hδ (lt_min hδ₀ (by linarith [hq.1])))
    obtain ⟨b1, b2⟩ := lt_min_iff.1 hx
    obtain ⟨b2, b3⟩ := lt_min_iff.1 b2
    have hAx : realPt x ∈ A.trace := by
      rcases hR.cover hxt with hc | hc | hc
      · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 hc
        exact absurd (hR.disks C hC h3) (N7_3Fin.realPt_not_half x)
      · exact hc
      · have hl := N43_3Fin.line_facts hq.2
        rw [N72_3Fin.filled_right, N7_3Fin.trace_join (hR.endR.trans hl.2.1.symm), hl.2.2.2] at hc
        rcases hc with hc | ⟨z, hz, hze⟩
        · exact absurd hc (hfar (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; exact b2))
        · have := N43_3Fin.realPt_injective hze
          rw [this] at hz; linarith [hz.2]
    obtain ⟨t, ht, he⟩ := hAx
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩, x, hx0, b1, b3, he⟩
    · rw [← e, show A.run 0 = pole from hs] at he; exact OnePoint.infty_ne_coe _ he
    · rw [e, show A.run 1 = realPt 0 from hR.endL] at he; exact hx0.ne (N43_3Fin.realPt_injective he)
  -- the times tend to the end
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  by_contra hno
  push Not at hno
  have hK : IsCompact (A.run '' Icc 0 (1 - ε)) := by
    refine isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run A).mono (Icc_subset_Icc le_rfl (by linarith)))
  have h0 : realPt 0 ∉ A.run '' Icc 0 (1 - ε) := by
    rintro ⟨t, ht, he⟩
    have := hsi ⟨ht.1, by linarith [ht.2]⟩ m1 (he.trans (show A.run 1 = realPt 0 from hR.endL).symm)
    linarith [ht.2]
  obtain ⟨δ, hδ, hfar'⟩ := Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl.preimage hcr) 0 h0
  obtain ⟨t, ht, x, hx0, hx, hxq, he⟩ := hon δ hδ
  have h5 := hno t ⟨ht, x, ⟨hx0, hxq⟩, he.symm⟩
  rw [Real.dist_eq, abs_of_pos (by linarith [ht.2])] at h5
  exact hfar' (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hx) ⟨t, ⟨ht.1.le, by linarith⟩, he⟩

end IGBlueprint.Lib.N72_4Fin
