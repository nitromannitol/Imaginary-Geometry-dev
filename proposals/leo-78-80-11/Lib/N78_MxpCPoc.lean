import IGBlueprint.Lib.N78_MxpCGap
import IGBlueprint.Lib.N78_MxpCSta
import IGBlueprint.Lib.N78_MxpCTim

/-!
# Node 78.1, `chambers_exist`: the pockets between the two arcs

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`pocket_facts`, `chamber_geometry`.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 AnnularCut

attribute [-instance] IGBlueprint.curveTopology

/-! The pockets between the two arcs. `pocket_last` is `last_chamber` of node 78.2. -/

-- `pocket_reach`: proved by group L, imported above.

theorem pocket_stays (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, (chamberPiece I D B).trace ⊆ closure D.U := by
  intro D hD
  have hm : 0 < I.modulus := hI.2.2.2.1
  have G := gap_facts I hI hs A s ⟨B, hB⟩
  obtain ⟨hcomp, hmk, hsub, hen, hlv⟩ := hD
  have off := pieces_off I hs A s G ⟨B, hB⟩
  obtain ⟨β, γ, Lβ, Lγ, gapeq, onB, p, q, edge⟩ := G.lines
  obtain ⟨Bs, Bfin, Bfirst, τ, C⟩ := G.path B hB
  set tr : Set Sph := (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace with htr
  set U0 : Set ℂ := pt ⁻¹' D.U with hU0
  have DU : D.U = pt '' U0 := by
    refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    obtain ⟨y, -, rfl⟩ := hsub hx
    exact ⟨y, rfl⟩
  obtain ⟨z₀, -, hz₀⟩ := hcomp
  have hz : D.U = connectedComponentIn (I.strip \ tr) z₀ := hz₀
  have inD : D.U ⊆ I.strip \ tr := hz ▸ connectedComponentIn_subset _ _
  have stripre : ∀ w : ℂ, pt w ∈ I.strip → w.re ∈ Ioo 0 I.modulus := by
    rintro w ⟨v, hv, e⟩
    exact OnePoint.coe_injective e ▸ hv
  set O : Set ℂ := {w | w.re ∈ Ioo 0 I.modulus} ∩ (pt ⁻¹' tr)ᶜ with hO
  have Oo : IsOpen O := by
    have trc : IsClosed tr := by
      have c : ∀ X : Curve, IsClosed X.trace := fun X =>
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run X)).isClosed
      exact (c _).union (c _)
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (trc.preimage OnePoint.continuous_coe).isOpen_compl
  have U0O : U0 ⊆ O := fun w hw => ⟨stripre w (inD hw).1, (inD hw).2⟩
  have whole : ∀ (y : ℂ) (r : ℝ), Metric.ball y r ⊆ O → (Metric.ball y r ∩ U0).Nonempty →
      Metric.ball y r ⊆ U0 := by
    intro y r hr ⟨w, w1, w2⟩ x hx
    have pc : IsPreconnected (pt '' Metric.ball y r) :=
      (convex_ball y r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have sub : pt '' Metric.ball y r ⊆ I.strip \ tr := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨v, (hr hv).1, rfl⟩, (hr hv).2⟩
    have w2' : pt w ∈ connectedComponentIn (I.strip \ tr) z₀ := hz ▸ w2
    have := pc.subset_connectedComponentIn (mem_image_of_mem pt w1) sub
    rw [← connectedComponentIn_eq w2', ← hz] at this
    exact this (mem_image_of_mem pt hx)
  have U0o : IsOpen U0 := by
    refine Metric.isOpen_iff.2 fun y hy => ?_
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Oo y (U0O hy)
    exact ⟨r, r0, whole y r hr ⟨y, Metric.mem_ball_self r0, hy⟩⟩
  have U0gap : U0 ⊆ I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus} := by
    intro w hw
    obtain ⟨v, hv, e⟩ := hsub hw
    exact ⟨OnePoint.coe_injective e ▸ hv, (U0O hw).1⟩
  have U0b : Bornology.IsBounded U0 := G.bounded.subset U0gap
  have hf : StripChart D.chart (pt '' U0) D.enter D.leave := DU ▸ Classical.epsilon_spec hmk
  obtain ⟨xK, yK, stays⟩ := IGBlueprint.Lib.N78_MxpB.Stays.region_stays hf U0o U0b
  have ne : D.enter ≠ D.leave := by
    intro h
    have p0 : pt 0 ∈ closure half := IGBlueprint.Lib.ExtYu.mem_Hbar_iff.2 (by simp [QuantumZipper.Hbar])
    have := hf.2 p0 IGBlueprint.Lib.N1_1.pole_mem_closure_half (by rw [hf.1.2.1, hf.1.2.2, h])
    exact OnePoint.coe_ne_infty 0 this
  have Kc : IsClosed (pt '' closure U0) := (U0b.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have clD : closure D.U ⊆ pt '' closure U0 := by
    conv_lhs => rw [DU]
    exact closure_minimal (image_mono subset_closure) Kc
  have Dcl : pt '' closure U0 ⊆ closure D.U := by
    conv_rhs => rw [DU]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  -- the walls
  have Sβ := Lβ.sides
  have Sγ := Lγ.sides
  set V : Fin 4 → Set ℂ := ![IGBlueprint.Lib.N29_1.downSet β, IGBlueprint.Lib.N29_1.upSet γ,
    {w | w.re < 0}, {w | I.modulus < w.re}] with hV
  have ubd : ∀ (S : Set ℂ) (g : ℝ → ℂ), (∀ r, ∃ t, r ≤ ‖g t‖ ∧ g t ∈ S) → ¬ Bornology.IsBounded S := by
    intro S g h b
    obtain ⟨r, hr⟩ := b.exists_norm_le
    obtain ⟨t, t1, t2⟩ := h (r + 1)
    linarith [hr _ t2]
  have nI : ∀ t : ℝ, |t| ≤ ‖(t : ℂ) * Complex.I‖ := fun t => by simp
  have Vc : ∀ i, IsPreconnected (V i) := by
    intro i
    fin_cases i
    · exact Sβ.2.2.2.2.2.1
    · exact Sγ.2.2.2.2.1
    · exact (convex_halfSpace_re_lt 0).isPreconnected
    · exact (convex_halfSpace_re_gt I.modulus).isPreconnected
  have Vu : ∀ i, ¬ Bornology.IsBounded (V i) := by
    intro i
    fin_cases i
    · obtain ⟨Y, hY⟩ := Sβ.2.2.2.2.2.2.2
      refine ubd _ (fun r => ((min Y (-r) : ℝ) : ℂ) * Complex.I) fun r => ⟨r, ?_, hY _ (min_le_left _ _)⟩
      refine le_trans ?_ (nI _)
      exact le_trans (le_neg.2 (min_le_right _ _)) (neg_le_abs _)
    · obtain ⟨Y, hY⟩ := Sγ.2.2.2.2.2.2.1
      refine ubd _ (fun r => ((max Y r : ℝ) : ℂ) * Complex.I) fun r => ⟨r, ?_, hY _ (le_max_left _ _)⟩
      exact (le_trans (le_max_right _ _) (le_abs_self _)).trans (nI _)
    · refine ubd _ (fun r => ((-(|r| + 1) : ℝ) : ℂ)) fun r => ⟨r, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        linarith [le_abs_self r]
      · show (((-(|r| + 1) : ℝ) : ℂ)).re < 0
        rw [Complex.ofReal_re]; linarith [abs_nonneg r]
    · refine ubd _ (fun r => ((I.modulus + |r| + 1 : ℝ) : ℂ)) fun r => ⟨r, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith [le_abs_self r]
      · show I.modulus < (((I.modulus + |r| + 1 : ℝ) : ℂ)).re
        rw [Complex.ofReal_re]; linarith [abs_nonneg r]
  have safe : ∀ y : ℂ, y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) →
      y ∈ closure (IGBlueprint.Lib.N29_1.downSet γ) → y.re ∈ Icc 0 I.modulus → ∀ i, y ∉ V i := by
    intro y y1 y2 y3 i h
    fin_cases i
    · obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y1 _ Sβ.2.1 h
      exact Set.disjoint_left.1 Sβ.2.2.1 w2 w1
    · obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y2 _ Sγ.1 h
      exact Set.disjoint_left.1 Sγ.2.2.1 w1 w2
    · exact absurd y3.1 (not_le.2 h)
    · exact absurd y3.2 (not_le.2 h)
  have stripcl : closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Icc 0 I.modulus := by
    have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
  have clfacts : ∀ y ∈ closure U0, y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ∧
      y ∈ closure (IGBlueprint.Lib.N29_1.downSet γ) ∧ y.re ∈ Icc 0 I.modulus := by
    intro y hy
    refine ⟨closure_mono (fun w hw => ?_) hy, closure_mono (fun w hw => ?_) hy, ?_⟩
    · have h := (U0gap hw).1
      rw [gapeq] at h
      exact h.1
    · have h := (U0gap hw).1
      rw [gapeq] at h
      exact h.2
    · have := closure_mono (fun w hw => (U0gap hw).2) hy
      rwa [stripcl] at this
  have Vd : ∀ i, Disjoint (V i) (closure U0) := fun i =>
    Set.disjoint_left.2 fun y hv hy => safe y (clfacts y hy).1 (clfacts y hy).2.1 (clfacts y hy).2.2 i hv
  have cover : closure U0 \ U0 ⊆ ⋃ i, closure (V i) := by
    rintro y ⟨y1, y2⟩
    obtain ⟨u1, d1, re⟩ := clfacts y y1
    rcases re.1.eq_or_lt with h0 | h0
    · refine mem_iUnion.2 ⟨2, ?_⟩
      show y ∈ closure {w : ℂ | w.re < 0}
      rw [Complex.closure_setOfPred_re_lt]
      exact h0.symm.le
    rcases re.2.eq_or_lt with h1 | h1
    · refine mem_iUnion.2 ⟨3, ?_⟩
      show y ∈ closure {w : ℂ | I.modulus < w.re}
      rw [Complex.closure_setOfPred_lt_re]
      exact h1.symm.le
    have notgap : y ∉ I.gap A s := by
      intro hg
      have yO : y ∈ O := by
        refine ⟨⟨h0, h1⟩, fun h => ?_⟩
        have := off y hg ⟨h0, h1⟩
        exact h.elim this.1 this.2
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Oo y yO
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y1 _ Metric.isOpen_ball (Metric.mem_ball_self r0)
      exact y2 (whole y r hr ⟨w, w1, w2⟩ (Metric.mem_ball_self r0))
    rw [gapeq] at notgap
    by_cases h : y ∈ IGBlueprint.Lib.N29_1.upSet β
    · have nd : y ∉ IGBlueprint.Lib.N29_1.downSet γ := fun d => notgap ⟨h, d⟩
      have nu : y ∉ IGBlueprint.Lib.N29_1.upSet γ := fun u => by
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 d1 _ Sγ.1 u
        exact Set.disjoint_left.1 Sγ.2.2.1 w1 w2
      have : y ∈ range γ := by
        by_contra c
        have : y ∈ IGBlueprint.Lib.N29_1.upSet γ ∪ IGBlueprint.Lib.N29_1.downSet γ := by
          rw [Sγ.2.2.2.1]; exact c
        exact this.elim nu nd
      exact mem_iUnion.2 ⟨1, (Lγ.subset_closure_sides this).1⟩
    · have nd : y ∉ IGBlueprint.Lib.N29_1.downSet β := fun d => by
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 u1 _ Sβ.2.1 d
        exact Set.disjoint_left.1 Sβ.2.2.1 w2 w1
      have : y ∈ range β := by
        by_contra c
        have : y ∈ IGBlueprint.Lib.N29_1.upSet β ∪ IGBlueprint.Lib.N29_1.downSet β := by
          rw [Sβ.2.2.2.1]; exact c
        exact this.elim h nd
      exact mem_iUnion.2 ⟨0, (Lβ.subset_closure_sides this).2⟩
  -- the moving path
  set W := IGBlueprint.Lib.N77_4.uc B with hW
  have runW : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (W t) := fun t ht => IGBlueprint.Lib.N77_4.run_eq_pt Bfin ht
  have Wsafe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, W t ∉ V i := fun t ht =>
    safe _ (onB B hB t ht).1 (onB B hB t ht).2 (C.re t ht)
  have enterB := IGBlueprint.PassesProof.passes_at I hI hs A B s hB D.enter hen
  have te := IGBlueprint.Lib.N17_2Step.firstTime_spec enterB.1
  set t0 := B.firstTime {D.enter} with ht0
  have eK : W t0 ∈ closure U0 := by
    obtain ⟨e, he, q⟩ := xK
    rw [← te.2, runW _ te.1] at q
    exact OnePoint.coe_injective q ▸ he
  have partrun : ∀ a b : ℝ, (B.part a b).trace = (fun r => B.run (a + (b - a) * r)) '' unitInterval := by
    intro a b
    unfold Curve.part
    have pc : Continuous fun t : ℝ => B.run (a + (b - a) * t) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)
    exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn
  refine Subset.trans ?_ Dcl
  unfold chamberPiece
  split_ifs with dj
  · have lK : D.leave ∈ closure D.U := Dcl yK
    have lB : D.leave ∈ B.trace := by
      rcases hlv with h | h
      · exact absurd h (Set.disjoint_left.1 dj lK)
      · exact (IGBlueprint.PassesProof.passes_at I hI hs A B s hB D.leave h.1).1
    have tl := IGBlueprint.Lib.N17_2Step.firstTime_spec lB
    set t1 := B.firstTime {D.leave} with ht1
    have t01 : t1 - t0 ≠ 0 := by
      intro h
      exact ne (by rw [← te.2, ← tl.2, sub_eq_zero.1 h])
    have maps : ∀ r ∈ Icc (0 : ℝ) 1, t0 + (t1 - t0) * r ∈ Icc (0 : ℝ) 1 := by
      intro r hr
      have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem te.1 tl.1 hr
      rwa [smul_eq_mul, mul_comm] at this
    set w : ℝ → ℂ := fun r => W (t0 + (t1 - t0) * r) with hw
    have wc : ContinuousOn w (Icc 0 1) := C.cont.comp (by fun_prop) maps
    have wi : InjOn w (Icc 0 1) := by
      intro a ha b hb h
      exact mul_left_cancel₀ t01 (add_left_cancel (C.inj (maps a ha) (maps b hb) h))
    have w1K : w 1 ∈ closure U0 := by
      obtain ⟨l, hl, q⟩ := yK
      rw [← tl.2, runW _ tl.1] at q
      have : l = w 1 := by
        rw [hw]
        show l = W (t0 + (t1 - t0) * 1)
        rw [mul_one, add_sub_cancel]
        exact OnePoint.coe_injective q
      exact this ▸ hl
    have w0K : w 0 ∈ closure U0 := by
      show W (t0 + (t1 - t0) * 0) ∈ closure U0
      rw [mul_zero, add_zero]; exact eK
    have res := stays V Vc Vu Vd cover w wc wi (fun i =>
      Set.disjoint_left.2 fun y hv ⟨r, hr, e⟩ => Wsafe _ (maps r hr) i (by rw [← e] at hv; exact hv)) w0K w1K
    show (B.part t0 t1).trace ⊆ _
    rw [partrun]
    rintro _ ⟨r, hr, rfl⟩
    show B.run (t0 + (t1 - t0) * r) ∈ _
    rw [runW _ (maps r hr)]
    exact mem_image_of_mem pt (res (mem_image_of_mem w hr))
  · have after : B.after (B.through {D.enter}) = B.part t0 1 := by
      have ex : ∃ c, ∃ t ∈ unitInterval, B.part 0 t = B.through {D.enter} ∧ B.part t 1 = c :=
        ⟨_, t0, te.1, rfl, rfl⟩
      obtain ⟨t, ht, e1, e2⟩ := Classical.epsilon_spec ex
      have f := congrArg Curve.finish e1
      rw [show B.through {D.enter} = B.part 0 t0 from rfl, IGBlueprint.Lib.N1_1J.part_finish,
        IGBlueprint.Lib.N1_1J.part_finish] at f
      rw [Bs ht te.1 f] at e2
      exact e2.symm
    rw [after, partrun]
    obtain ⟨z, z1, zv, zm, ze⟩ := Set.not_disjoint_iff.1 dj
    obtain ⟨z', z'K, z'e⟩ := clD z1
    have z'z : z' = zv := OnePoint.coe_injective (z'e.trans ze.symm)
    subst z'z
    have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have t0lt : t0 < 1 := by
      refine lt_of_le_of_ne te.1.2 fun h => enterB.2 ?_
      rw [← te.2, h, runW _ one]
      exact ⟨_, C.one, rfl⟩
    have lt1 : 0 < 1 - t0 := sub_pos.2 t0lt
    have reW : ∀ t ∈ Icc (0 : ℝ) 1, (W t).re = I.modulus → t = 1 := by
      intro t ht h
      refine le_antisymm ht.2 ?_
      have : B.firstTime (pt '' {z : ℂ | z.re = I.modulus}) ≤ t :=
        csInf_le ⟨0, by
          rintro x (rfl | hx)
          · exact zero_le_one
          · exact hx.1.1⟩ (Or.inr ⟨ht, by rw [runW _ ht]; exact ⟨_, h, rfl⟩⟩)
      rwa [Bfirst] at this
    -- it is enough to follow the path to its end, and then the edge to the point of the chamber
    suffices main : ∀ t ∈ Icc t0 1, W t ∈ closure U0 by
      rintro _ ⟨r, hr, rfl⟩
      have m : t0 + (1 - t0) * r ∈ Icc t0 1 :=
        ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      show B.run (t0 + (1 - t0) * r) ∈ _
      rw [runW _ ⟨te.1.1.trans m.1, m.2⟩]
      exact mem_image_of_mem pt (main _ m)
    intro t ht
    have maps : ∀ r : ℝ, 0 ≤ r → min 1 (t0 + (1 - t0) * r) ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨le_min zero_le_one (add_nonneg te.1.1 (mul_nonneg lt1.le hr)), min_le_left _ _⟩
    by_cases hz : z' = W 1
    · set w : ℝ → ℂ := fun r => W (t0 + (1 - t0) * r) with hw
      have mp : ∀ r ∈ Icc (0 : ℝ) 1, t0 + (1 - t0) * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
        ⟨add_nonneg te.1.1 (mul_nonneg lt1.le hr.1), by nlinarith [hr.2]⟩
      have wc : ContinuousOn w (Icc 0 1) := C.cont.comp (by fun_prop) mp
      have wi : InjOn w (Icc 0 1) := by
        intro a ha b hb h
        exact mul_left_cancel₀ lt1.ne' (add_left_cancel (C.inj (mp a ha) (mp b hb) h))
      have w0K : w 0 ∈ closure U0 := by
        show W (t0 + (1 - t0) * 0) ∈ closure U0
        rw [mul_zero, add_zero]; exact eK
      have w1K : w 1 ∈ closure U0 := by
        show W (t0 + (1 - t0) * 1) ∈ closure U0
        rw [mul_one, add_sub_cancel, ← hz]; exact z'K
      have res := stays V Vc Vu Vd cover w wc wi (fun i =>
        Set.disjoint_left.2 fun y hv ⟨r, hr, e⟩ => Wsafe _ (mp r hr) i (by rw [← e] at hv; exact hv)) w0K w1K
      have r01 : (t - t0) / (1 - t0) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 ht.1) lt1.le, (div_le_one lt1).2 (by linarith [ht.2])⟩
      have := res (mem_image_of_mem w r01)
      change W (t0 + (1 - t0) * ((t - t0) / (1 - t0))) ∈ closure U0 at this
      rwa [mul_div_cancel₀ _ lt1.ne', add_sub_cancel] at this
    · set w : ℝ → ℂ := fun r => W (min 1 (t0 + (1 - t0) * (2 * r))) + (max 0 (2 * r - 1)) • (z' - W 1) with hw
      have w_left : ∀ r ∈ Icc (0 : ℝ) (1 / 2), w r = W (t0 + (1 - t0) * (2 * r)) := by
        intro r hr
        have a : t0 + (1 - t0) * (2 * r) ≤ 1 := by nlinarith [hr.2]
        have b : 2 * r - 1 ≤ 0 := by linarith [hr.2]
        simp only [hw, min_eq_right a, max_eq_left b, zero_smul, add_zero]
      have w_right : ∀ r : ℝ, 1 / 2 ≤ r → w r = W 1 + (2 * r - 1) • (z' - W 1) := by
        intro r hr
        have a : 1 ≤ t0 + (1 - t0) * (2 * r) := by nlinarith
        have b : 0 ≤ 2 * r - 1 := by linarith
        simp only [hw, min_eq_left a, max_eq_right b]
      have wc : ContinuousOn w (Icc 0 1) := by
        refine ContinuousOn.add (C.cont.comp (by fun_prop) fun r hr => ?_) (by fun_prop)
        exact maps _ (by linarith [hr.1])
      have W1 := C.one
      have zre : z'.re = I.modulus := zm
      have segre : ∀ c : ℝ, (W 1 + c • (z' - W 1)).re = I.modulus := by
        intro c
        rw [Complex.add_re, Complex.smul_re, Complex.sub_re, W1, zre, sub_self, smul_zero, add_zero]
      have nz : z' - W 1 ≠ 0 := sub_ne_zero.2 hz
      have mixed : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ 1 / 2 → 1 / 2 < b → w a ≠ w b := by
        intro a ha b hb a2 b2 h
        rw [w_left a ⟨ha.1, a2⟩, w_right b b2.le] at h
        have m : t0 + (1 - t0) * (2 * a) ∈ Icc (0 : ℝ) 1 :=
          ⟨add_nonneg te.1.1 (mul_nonneg lt1.le (by linarith [ha.1])), by nlinarith⟩
        have := reW _ m (by rw [h]; exact segre _)
        rw [this] at h
        have : (2 * b - 1) • (z' - W 1) = 0 := by
          have := congrArg (fun x => x - W 1) h
          simpa using this.symm
        rcases smul_eq_zero.1 this with h | h
        · linarith
        · exact nz h
      have wi : InjOn w (Icc 0 1) := by
        intro a ha b hb h
        rcases le_or_gt a (1 / 2) with a2 | a2 <;> rcases le_or_gt b (1 / 2) with b2 | b2
        · rw [w_left a ⟨ha.1, a2⟩, w_left b ⟨hb.1, b2⟩] at h
          have mp : ∀ r ∈ Icc (0 : ℝ) (1 / 2), t0 + (1 - t0) * (2 * r) ∈ Icc (0 : ℝ) 1 := fun r hr =>
            ⟨add_nonneg te.1.1 (mul_nonneg lt1.le (by linarith [hr.1])), by nlinarith [hr.2]⟩
          have := mul_left_cancel₀ lt1.ne' (add_left_cancel (C.inj (mp a ⟨ha.1, a2⟩) (mp b ⟨hb.1, b2⟩) h))
          linarith
        · exact absurd h (mixed a ha b hb a2 b2)
        · exact absurd h.symm (mixed b hb a ha b2 a2)
        · rw [w_right a a2.le, w_right b b2.le] at h
          have := smul_left_injective ℝ nz (add_left_cancel h)
          linarith
      have w0K : w 0 ∈ closure U0 := by
        rw [w_left 0 ⟨le_rfl, by norm_num⟩, mul_zero, mul_zero, add_zero]; exact eK
      have w1K : w 1 ∈ closure U0 := by
        rw [w_right 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_smul, add_sub_cancel]
        exact z'K
      have wd : ∀ i, Disjoint (V i) (w '' Icc 0 1) := by
        intro i
        refine Set.disjoint_left.2 fun y hv ⟨r, hr, e⟩ => ?_
        subst e
        rcases le_or_gt r (1 / 2) with r2 | r2
        · rw [w_left r ⟨hr.1, r2⟩] at hv
          exact Wsafe _ ⟨add_nonneg te.1.1 (mul_nonneg lt1.le (by linarith [hr.1])), by nlinarith⟩ i hv
        · rw [w_right r r2.le] at hv
          set c : ℝ := 2 * r - 1 with hc
          have c0 : 0 ≤ c := by rw [hc]; linarith
          have c1 : c ≤ 1 := by rw [hc]; linarith [hr.2]
          have im : (W 1 + c • (z' - W 1)).im = (1 - c) * (W 1).im + c * z'.im := by
            rw [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]; ring
          have e1 := edge (W 1) W1
          have e2 := edge z' zre
          have a := onB B hB 1 one
          have b := clfacts z' z'K
          have p1 := e1.1.1 a.1
          have p2 := e2.1.1 b.1
          have q1 := e1.2.1 a.2
          have q2 := e2.2.1 b.2.1
          have e3 := edge _ (segre c)
          refine safe _ (e3.1.2 ?_) (e3.2.2 ?_) (by rw [segre]; exact ⟨hm.le, le_rfl⟩) i hv
          · rw [im]; nlinarith [mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 c1), mul_le_mul_of_nonneg_left p2 c0]
          · rw [im]; nlinarith [mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 c1), mul_le_mul_of_nonneg_left q2 c0]
      have res := stays V Vc Vu Vd cover w wc wi wd w0K w1K
      have r01 : (t - t0) / (1 - t0) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 ht.1) lt1.le, (div_le_one lt1).2 (by linarith [ht.2])⟩
      have half : (t - t0) / (1 - t0) / 2 ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨by linarith [r01.1], by linarith [r01.2]⟩
      have := res (mem_image_of_mem w (⟨half.1, half.2.trans (by norm_num)⟩ : _ ∈ Icc (0 : ℝ) 1))
      rw [w_left _ half, show 2 * ((t - t0) / (1 - t0) / 2) = (t - t0) / (1 - t0) by ring,
        mul_div_cancel₀ _ lt1.ne', add_sub_cancel] at this
      exact this

/-- The times at which the moving path is in a chamber lie between its two pinches. -/
theorem pocket_time (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) (D : Chamber) (hD : D ∈ I.disks A s) :
    D.enter ∈ B.trace ∧ (Disjoint (closure D.U) I.oneEdge → D.leave ∈ B.trace) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, B.run t ∈ D.U → B.firstTime {D.enter} ≤ t ∧
        (Disjoint (closure D.U) I.oneEdge → t ≤ B.firstTime {D.leave}) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have o : I.ordered (if s then (A, B) else (B, A)) := hB
  obtain ⟨-, ⟨f, ch⟩, -, ent, lv⟩ : IsComp (I.strip \ ((I.pieces A s).1.trace ∪
      (I.pieces A s).2.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A s ∧
      D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
      (D.leave ∈ I.oneEdge ∨ D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave}) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2⟩
  have pa := fun q hq => IGBlueprint.PassesProof.passes_at I hI hs A B s o q hq
  have leave_near : D.leave ∈ closure D.U := by
    obtain ⟨⟨⟨⟨hu, fc⟩, -, fy⟩, -⟩⟩ := And.intro ch trivial
    have pm : (pole : Sph) ∈ closure half := IGBlueprint.Lib.N1_1.pole_mem_closure_half
    rw [← hu.2.2.1.image_eq, ← fy]
    exact fc.image_closure (mem_image_of_mem f pm)
  have pinch : Disjoint (closure D.U) I.oneEdge →
      D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave} := fun dis =>
    lv.resolve_left (fun h => Set.disjoint_left.1 dis leave_near h)
  refine ⟨(pa _ ent).1, fun dis => (pa _ (pinch dis).1).1, fun t ht tU => ?_⟩
  by_cases triv : ¬ Disjoint (closure D.U) I.oneEdge ∧ D.enter = I.start s
  · refine ⟨?_, fun dis => absurd dis triv.1⟩
    have p : B.Simple ∧ B.start = I.start s := by
      cases s
      · exact ⟨(o.1 false).1, (o.1 false).2.1⟩
      · exact ⟨(o.1 true).1, (o.1 true).2.1⟩
    have st := p.2
    have zB : D.enter ∈ B.trace := (pa _ ent).1
    obtain ⟨tI, te⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec zB
    have : B.firstTime {D.enter} = 0 :=
      p.1 tI (left_mem_Icc.2 zero_le_one) (te.trans (triv.2.trans st.symm))
    rw [this]
    exact ht.1
  have ne : Disjoint (closure D.U) I.oneEdge ∨ D.enter ≠ I.start s := by
    by_cases d : Disjoint (closure D.U) I.oneEdge
    · exact Or.inl d
    · exact Or.inr fun e => triv ⟨d, e⟩
  obtain ⟨F, b, c, h0, h1, Pb, Pc, ⟨σ, hX⟩, hb, hc, eB, eC, st, Vb, Vc', Vc⟩ :=
    IGBlueprint.Lib.N78_MxpB.ChamberTime.chamber_lines I hI hs A B s o D hD ne
  have Lb := Pb.toCross.properLine hm
  have Lc := Pc.toCross.properLine hm
  have Lx := (hX.cross hm).properLine hm
  have l1 := IGBlueprint.Lib.N29_5Fin.below_of_down Lb Lx hb
  have l2 := IGBlueprint.Lib.N29_5Fin.below_of_up Lx Lc hc
  have l3 : IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Piece.N77_4.extPath b)
      (IGBlueprint.Piece.N77_4.extPath c) := ⟨l1.1.trans l2.1, l2.2.trans l1.2⟩
  have ptinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  have Vcl : ∀ w : ℂ, pt w ∈ closure D.U → w ∈ closure (pt ⁻¹' D.U) := fun w hw => by
    rw [← popen.preimage_closure_eq_closure_preimage pcont]
    exact hw
  have run : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (IGBlueprint.Piece.N77_4.extPath
      (IGBlueprint.Piece.N77_4.uc B) t) := fun t ht => by
    rw [hX.run ht, IGBlueprint.Piece.N77_4.extPath_mid _ ht]
  have onarc : ∀ (d : ℝ → ℂ) (z : Sph), z ∈ pt '' (d '' Icc 0 1) →
      ∃ s ∈ Icc (0 : ℝ) 1, z = pt (IGBlueprint.Piece.N77_4.extPath d s) := by
    rintro d z ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [IGBlueprint.Piece.N77_4.extPath_mid _ hs]⟩
  have onX : ∀ z ∈ B.trace, ∃ s ∈ Icc (0 : ℝ) 1,
      z = pt (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) s) := by
    intro z hz
    rw [hX.trace] at hz
    exact onarc _ z hz
  have time : ∀ (z : Sph) (a : ℝ), z ∈ B.trace → a ∈ Icc (0 : ℝ) 1 →
      z = pt (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) a) →
      B.firstTime {z} = a := by
    intro z a hz ha e
    obtain ⟨tI, te⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec hz
    exact hX.simple tI ha (te.trans (e.trans (run a ha).symm))
  set z := IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) t with hz
  have zV : z ∈ pt ⁻¹' D.U := by
    show pt z ∈ D.U
    rw [hz, ← run t ht]
    exact tU
  -- the opening pinch
  obtain ⟨sq, sqI, eq1⟩ := onarc b D.enter (eB ▸ ent.1)
  obtain ⟨tq, tqI, eq2⟩ := onarc c D.enter (eC ▸ ent.2)
  obtain ⟨aq, aqI, eq3⟩ := onX _ (pa _ ent).1
  have hq : IGBlueprint.Piece.N77_4.extPath b sq = IGBlueprint.Piece.N77_4.extPath c tq :=
    ptinj (eq1.symm.trans eq2)
  have cq : IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) aq =
      IGBlueprint.Piece.N77_4.extPath b sq := ptinj (eq3.symm.trans eq1)
  have qV : IGBlueprint.Piece.N77_4.extPath b sq ∈ closure (pt ⁻¹' D.U) :=
    Vcl _ (eq1 ▸ (IGBlueprint.Piece.N78_LastChamber.disk_model ch).2)
  rw [time _ aq (pa _ ent).1 aqI eq3]
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · obtain ⟨lp, lt0⟩ := pinch dis
    obtain ⟨sl, slI, el1⟩ := onarc b D.leave (eB ▸ lp.1)
    obtain ⟨tl, tlI, el2⟩ := onarc c D.leave (eC ▸ lp.2)
    obtain ⟨al, alI, el3⟩ := onX _ (pa _ lp).1
    have lt : sq < sl := by
      refine IGBlueprint.Piece.order_of_times (B := (I.pieces A s).1) (g := fun t => pt (b t))
        (pcont.comp_continuousOn Pb.cont) (fun x hx y hy e => Pb.inj hx hy (ptinj e))
        (by rw [eB, image_image]) (by rw [st, Pb.zero]) sqI slI ?_
      rw [← IGBlueprint.Piece.N77_4.extPath_mid b sqI, ← IGBlueprint.Piece.N77_4.extPath_mid b slI,
        ← eq1, ← el1]
      exact lt0
    have := IGBlueprint.Lib.N78_MxpB.ChamberTime.between_two Lb Lc Lx l1 l2 l3 Vc Vb Vc' zV (hz.symm)
      qV (Vcl _ (el1 ▸ leave_near)) rfl hq.symm cq rfl (ptinj (el2.symm.trans el1))
      (ptinj (el3.symm.trans el1)) lt
    exact ⟨this.1, fun _ => by rw [time _ al (pa _ lp).1 alI el3]; exact this.2⟩
  · refine ⟨?_, fun d => absurd d dis⟩
    obtain ⟨_, hwU, w, wm, rfl⟩ := Set.not_disjoint_iff.1 dis
    have off : (IGBlueprint.Piece.N77_4.extPath b sq).re ≠ I.modulus := fun h =>
      (pa _ ent).2 (eq1 ▸ ⟨_, h, rfl⟩)
    have before : ∀ (d : ℝ → ℂ) (F' h' s : ℝ),
        IGBlueprint.Piece.N78_LastChamber.Path I.modulus F' h' d → s ∈ Icc (0 : ℝ) 1 →
        (IGBlueprint.Piece.N77_4.extPath d s).re ≠ I.modulus →
        ∃ r < I.modulus, ∀ t ≤ s, (IGBlueprint.Piece.N77_4.extPath d t).re ≤ r := by
      intro d F' h' s Pd sI off
      have cont : Continuous (IGBlueprint.Piece.N77_4.extPath d) :=
        ((Pd.toCross.properLine hm).1)
      have low : ∀ t ≤ (0 : ℝ), (IGBlueprint.Piece.N77_4.extPath d t).re ≤ 0 := by
        intro t t0
        rcases t0.eq_or_lt with rfl | t0
        · rw [IGBlueprint.Piece.N77_4.extPath_mid d (left_mem_Icc.2 zero_le_one), Pd.zero]
          simp
        rw [IGBlueprint.Piece.N77_4.extPath_left d t0.le, Pd.zero]
        simp [t0.le]
      obtain ⟨u, hu, mx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_isMaxOn
        (nonempty_Icc.2 sI.1) (Complex.continuous_re.comp cont).continuousOn
      have uI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans sI.2⟩
      have um : (IGBlueprint.Piece.N77_4.extPath d u).re < I.modulus := by
        rw [IGBlueprint.Piece.N77_4.extPath_mid d uI]
        refine lt_of_le_of_ne (Pd.re u uI).2 fun e => off ?_
        have u1 := Pd.far u uI e
        have s1 : s = 1 := le_antisymm sI.2 (u1 ▸ hu.2)
        rw [s1, IGBlueprint.Piece.N77_4.extPath_mid d (right_mem_Icc.2 zero_le_one), ← u1]
        exact e
      refine ⟨max 0 (IGBlueprint.Piece.N77_4.extPath d u).re, max_lt hm um, fun t ts => ?_⟩
      rcases le_total t 0 with t0 | t0
      · exact (low t t0).trans (le_max_left _ _)
      exact (mx ⟨t0, ts⟩).trans (le_max_right _ _)
    obtain ⟨r1, r1m, br⟩ := before b F h0 sq Pb sqI off
    obtain ⟨r2, r2m, cr⟩ := before c F h1 tq Pc tqI (hq ▸ off)
    exact IGBlueprint.Lib.N78_MxpB.ChamberTime.after_one Lb Lc Lx l1 l2 l3 Vc Vb Vc' zV (hz.symm)
      qV (Vcl w hwU) (r := max r1 r2) rfl hq.symm cq (fun t ht => (br t ht).trans (le_max_left _ _))
      (fun t ht => (cr t ht).trans (le_max_right _ _)) (by rw [wm]; exact max_lt r1m r2m)

theorem chamberPiece_mem (I : AnnularCut) (B : Curve) (Bs : B.Simple) (D : Chamber)
    (te : D.enter ∈ B.trace) (tl : Disjoint (closure D.U) I.oneEdge → D.leave ∈ B.trace)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (lo : B.firstTime {D.enter} ≤ t)
    (hi : Disjoint (closure D.U) I.oneEdge → t ≤ B.firstTime {D.leave}) :
    B.run t ∈ (chamberPiece I D B).trace := by
  have inPart : ∀ a b : ℝ, a ≤ t → t ≤ b → B.run t ∈ (B.part a b).trace := by
    intro a b la lb
    have pc : Continuous fun u : ℝ => B.run (a + (b - a) * u) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)
    have tr : (B.part a b).trace = (fun u => B.run (a + (b - a) * u)) '' Icc 0 1 := by
      unfold Curve.part
      exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn
    rw [tr]
    rcases (la.trans lb).eq_or_lt with h | h
    · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      show B.run (a + (b - a) * 0) = B.run t
      rw [mul_zero, add_zero]
      exact congrArg _ (le_antisymm la (h ▸ lb))
    · have d : 0 < b - a := sub_pos.2 h
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 la) d.le,
        (div_le_one d).2 (by linarith)⟩, ?_⟩
      show B.run (a + (b - a) * ((t - a) / (b - a))) = B.run t
      rw [mul_div_cancel₀ _ d.ne', add_sub_cancel]
  unfold chamberPiece
  split_ifs with dj
  · exact inPart _ _ lo (hi dj)
  · rw [IGBlueprint.Lib.N14_1.after_through_simple Bs]
    exact inPart _ _ lo ht.2

theorem chamberPiece_sub (I : AnnularCut) (B : Curve) (Bs : B.Simple) (D : Chamber) :
    (chamberPiece I D B).trace ⊆ B.trace := by
  have sub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, (B.part a b).trace ⊆ B.trace := by
    intro a ha b hb
    have pc : Continuous fun u : ℝ => B.run (a + (b - a) * u) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)
    have tr : (B.part a b).trace = (fun u => B.run (a + (b - a) * u)) '' Icc 0 1 := by
      unfold Curve.part
      exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn
    rw [tr]
    rintro _ ⟨u, hu, rfl⟩
    have m : a + (b - a) * u ∈ Icc (0 : ℝ) 1 := by
      have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb hu
      rwa [smul_eq_mul, mul_comm] at this
    exact mem_image_of_mem _ m
  have ft : ∀ Z : Set Sph, B.firstTime Z ∈ Icc (0 : ℝ) 1 := fun Z =>
    ⟨IGBlueprint.Lib.N2_9.firstTime_nonneg B Z, IGBlueprint.Lib.N2_9.firstTime_le_one B Z⟩
  unfold chamberPiece
  split_ifs with dj
  · exact sub _ (ft _) _ (ft _)
  · rw [IGBlueprint.Lib.N14_1.after_through_simple Bs]
    exact sub _ (ft _) 1 (right_mem_Icc.2 zero_le_one)

theorem pocket_meets (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U →
      ((∃ b ∈ B.trace, ∃ k : ℤ, w = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) ↔
        pt w ∈ (chamberPiece I D B).trace) := by
  intro D hD w hw
  have G := gap_facts I hI hs A s ⟨B, hB⟩
  obtain ⟨Bs, Bfin, -⟩ := G.path B hB
  constructor
  · rintro ⟨b, hb, k, e⟩
    obtain ⟨t, ht, rfl⟩ := hb
    have wg : w ∈ I.gap A s := by
      obtain ⟨v, hv, e'⟩ := hD.2.2.1 hw
      exact OnePoint.coe_injective e' ▸ hv
    have k0 : k = 0 := G.apart B hB t ht k (by
      rw [show IGBlueprint.Lib.N77_4.uc B t = value (B.run t) from rfl, ← e]; exact wg)
    have bw : B.run t = pt w := by
      rw [e, k0]
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact IGBlueprint.Lib.N77_4.run_eq_pt Bfin ht
    obtain ⟨te, tl, time⟩ := pocket_time I hI hs A s hA B hB D hD
    have q := time t ht (bw ▸ hw)
    exact bw ▸ chamberPiece_mem I B Bs D te tl t ht q.1 q.2
  · intro h
    have hb := chamberPiece_sub I B Bs D h
    exact ⟨pt w, hb, 0, by simp <;> rfl⟩

theorem pocket_last (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D D' : Chamber) (hD : D ∈ I.disks A s) (hD' : D' ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) :
    D.U = D'.U ∧ D.enter = D'.enter :=
  IGBlueprint.Root782.last_chamber I hI hs A X s h D D' hD hD' e e'

-- `pocket_before`: proved by group L, imported above.

theorem pocket_facts (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) : PocketFacts I A s := by
  obtain ⟨X, hX⟩ := hA
  exact
    { reach := fun B hB => pocket_reach I hI hs A s ⟨X, hX⟩ B hB
      stays := fun B hB => pocket_stays I hI hs A s ⟨X, hX⟩ B hB
      meets := fun B hB => pocket_meets I hI hs A s ⟨X, hX⟩ B hB
      last := fun D hD D' hD' e e' => pocket_last I hI hs A X s hX D D' hD hD' e e'
      before := fun B hB => pocket_before I hI hs A s ⟨X, hX⟩ B hB }

theorem chamber_geometry (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) : ChamberGeometry I A s := by
  have hA' : ∃ B, I.ordered (if s then (A, B) else (B, A)) := hA.imp fun _ h => h.1
  have G := gap_facts I hI hs A s hA'
  exact chamber_geometry_of I hI A s G (pocket_facts I hI hs A s hA) (pieces_off I hs A s G hA')


end IGBlueprint.Lib.N78_MxpB
