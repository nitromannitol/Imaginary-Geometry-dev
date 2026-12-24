import IGBlueprint.Lib.N79_1RulAptGeo

/-!
# Step 1b of 79.1, `ApartStep`: the corners of the last disk in its chart

`corner_at`: on each side of the start there is a first real point on the outer edge, it is the end of the piece of the held line on this side, and
all points beyond it are on the edge. `catch_corner`: a point of the closed disk at a translate of the end of the held line is one of the two corners.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulApt

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul N79_1RulWtr
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A : Curve} {second : Bool} {f g : ℝ → ℂ} {e₀ e₀' s₀ s₀' H Y Y' ρ σ y₀ : ℝ} {D : Chamber}

theorem rail_eq (s : Side) (t : ℝ) : rail I A second s t = deck (cornerTurn second s) (ext A t) := by
  have h0 : ∀ z : ℂ, deck 0 z = z := fun z => by simp [deck]
  cases s <;> cases second <;> simp only [rail, cornerTurn, Side.select, reduceCtorEq, Bool.false_eq_true, ite_true, ite_false, h0] <;> rfl

/-- The held piece on one side, closed. -/
theorem closed_rail {a M : ℝ} (P : Arm A a M y₀) (s : Side) : IsClosed ((fun t => pt (rail I A second s t)) '' Icc 0 1) := by
  refine (isCompact_Icc.image ?_).isClosed
  have h1 : Continuous (rail I A second s) := by
    have : rail I A second s = fun t => deck (cornerTurn second s) (ext A t) := funext fun t => rail_eq s t
    rw [this]
    have := P.proper.cont
    unfold deck
    fun_prop
  exact OnePoint.continuous_coe.comp h1

/-- **The corner on one side.** -/
theorem corner_at {a : ℝ} (P : Arm A a I.modulus y₀) (S : N79_1RulPas.Stage I A second f g e₀ e₀' s₀ s₀' H Y Y' ρ σ)
    (hD : IsLast I A second D) (hm : D.marked) {y : ℝ} (hy : y ∈ Ioo Y Y') (hl : D.leave = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I))
    {α : ℂ → ℝ} (hW : N79_1Rul.Walls I A second D α) (s : Side) :
    ∃ r > 0, place D (s.sign * r) = y₀ + fullTurn * (cornerTurn second s : ℤ) ∧ ∀ x, r ≤ x → D.chart (realPt (s.sign * x)) ∈ I.oneEdge := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := edge_set S hD hm
  obtain ⟨V, -, hVo, hV, hU, -⟩ := last_region S hD
  have hsg : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hsq : s.sign * s.sign = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  set T : Set ℝ := {x | 0 ≤ x ∧ D.chart (realPt (s.sign * x)) ∈ I.oneEdge} with hT
  have hTc : IsClosed T := isClosed_Ici.inter (c1.preimage (continuous_const.mul continuous_id))
  have hTn : T.Nonempty := by
    -- near infinity the wall is on the edge
    have h1 : Tendsto (fun x : ℝ => realPt (s.sign * x)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => N9_8.realPt_mem_closure_half _⟩
      have h2 : Tendsto (fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) atTop (cocompact ℂ) := by
        refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right (by rw [Metric.cobounded_eq_cocompact])
        refine (tendsto_id (α := ℝ)).congr' ?_ |>.mono_right le_rfl
        filter_upwards [eventually_ge_atTop 0] with x hx
        rw [Complex.norm_real, norm_mul, show ‖s.sign‖ = 1 by rcases hsg with h | h <;> rw [h] <;> simp, one_mul, Real.norm_of_nonneg hx]; rfl
      have h3 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h3
      exact h3.comp h2
    have h2 := ((chart_cont hm) pole N1_1.pole_mem_closure_half).tendsto.comp h1
    rw [(chart_strip hm).1.2.2, hl] at h2
    have h3 : pt '' V ∈ 𝓝 (pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I)) :=
      (pt_emb.isOpenMap _ hVo).mem_nhds ⟨_, hV ⟨by simp, by simpa using hy⟩, rfl⟩
    obtain ⟨x, ⟨z, hz, hz'⟩, hx⟩ := ((h2.eventually h3).and (eventually_ge_atTop 0)).exists
    refine ⟨x, hx, z, ?_, hz'⟩
    have hz' : pt z = D.chart (realPt (s.sign * x)) := hz'
    have h4 := wall_out hm (s.sign * x)
    have h5 := wall_mem hm (s.sign * x)
    rw [← hz', hU] at h4 h5
    have h6 : z.re ≤ I.modulus := closure_minimal (fun w hw => le_of_lt hw.2) (isClosed_le Complex.continuous_re continuous_const) (closure_pt.1 h5)
    exact le_antisymm h6 (not_lt.1 fun h => h4 ⟨z, ⟨hz, h⟩, rfl⟩)
  have hTb : BddBelow T := ⟨0, fun x hx => hx.1⟩
  set r := sInf T with hr
  have hrT : r ∈ T := hTc.csInf_mem hTn hTb
  have hr0 : 0 < r := lt_of_le_of_ne hrT.1 fun h => c2 (by
    have h1 := hrT.2
    rw [← h, mul_zero] at h1; exact h1)
  have hbey : ∀ x, r ≤ x → D.chart (realPt (s.sign * x)) ∈ I.oneEdge := fun x hx => by
    rcases hsg with h | h
    · rw [h, one_mul]; exact c3 r (by have := hrT.2; rwa [h, one_mul] at this) hr0 x hx
    · rw [h, neg_one_mul]; exact c4 (-r) (by have := hrT.2; rwa [h, neg_one_mul] at this) (by linarith) (-x) (by linarith)
  refine ⟨r, hr0, ?_, hbey⟩
  obtain ⟨-, -, -, -, -, E, hE⟩ := hW
  -- the corner is a limit of points of the held piece or of the inner edge
  set C : Set Sph := (fun t => pt (rail I A second s t)) '' Icc 0 1 ∪ insert pole I.base with hC
  have hCc : IsClosed C := (closed_rail P s).union (N5_2Fin.isClosed_insert_pole (isClosed_eq Complex.continuous_re continuous_const))
  have hmem : D.chart (realPt (s.sign * r)) ∈ C := by
    have hw : Continuous fun x : ℝ => D.chart (realPt (s.sign * x)) := (wall_cont hm).comp (continuous_const.mul continuous_id)
    have hfin : ((fun x : ℝ => s.sign * x) ⁻¹' (E : Set ℝ)).Finite :=
      E.finite_toSet.preimage fun a _ b _ h => by
        have h : s.sign * a = s.sign * b := h
        rcases hsg with h' | h' <;> rw [h'] at h <;> linarith
    have h1 : ∀ᶠ x in 𝓝[<] r, D.chart (realPt (s.sign * x)) ∈ C := by
      have h2 : ∀ᶠ x in 𝓝[<] r, x ∉ (fun x : ℝ => s.sign * x) ⁻¹' (E : Set ℝ) := by
        have h3 := (hfin.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds (x := r) (by simp)
        filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x hx hx' h4
        exact hx ⟨h4, ne_of_lt hx'⟩
      filter_upwards [h2, Ioo_mem_nhdsLT hr0] with x hx hx0
      have hoff : D.chart (realPt (s.sign * x)) ∉ I.oneEdge := fun h => absurd (csInf_le hTb ⟨hx0.1.le, h⟩) (not_le.2 hx0.2)
      have hray : s.sign * x ∈ s.ray := by show 0 < s.sign * (s.sign * x); rw [← mul_assoc, hsq, one_mul]; exact hx0.1
      rcases hE s _ hray hx with ⟨h3, -⟩ | ⟨b, -, h3, -⟩ | ⟨b, h3, -⟩
      · obtain ⟨-, t, ht, h4⟩ := h3.self_of_nhds
        exact Or.inl ⟨t, Ioo_subset_Icc_self ht, h4.symm⟩
      · exact Or.inr (Or.inr h3.2.self_of_nhds)
      · exact absurd h3.2.self_of_nhds hoff
    exact hCc.mem_of_tendsto (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1
  obtain ⟨z, hz, hz'⟩ := hrT.2
  have hz : z.re = I.modulus := hz
  rcases hmem with ⟨t, ht, h1⟩ | h1 | ⟨w, hw, h1⟩
  · have h1 : pt (rail I A second s t) = D.chart (realPt (s.sign * r)) := h1
    have h2 : rail I A second s t = z := pt_emb.injective (h1.trans hz'.symm)
    have h3 : (ext A t).re = I.modulus := by rw [← hz, ← h2, rail_eq]; simp [deck]
    have h4 : t = 1 := le_antisymm ht.2 (not_lt.1 fun h => (P.re_lt h).ne h3)
    show (value (D.chart (realPt (s.sign * r)))).im = _
    rw [← h1, rail_eq, h4, P.ext_right le_rfl]
    show (deck _ _).im = _
    simp [deck]
  · exact absurd (hz'.trans h1) (OnePoint.coe_ne_infty _)
  · have h2 : w = z := pt_emb.injective (h1.trans hz'.symm)
    have hw : w.re = 0 := hw
    rw [h2, hz] at hw
    exact absurd hw S.frame.X.wide.ne'

/-- **A translate of the end of the held line in the closed disk is a corner.** -/
theorem catch_corner (S : N79_1RulPas.Stage I A second f g e₀ e₀' s₀ s₀' H Y Y' ρ σ)
    (hY : Y = y₀ + fullTurn * (cornerTurn second .right : ℤ)) (hY' : Y' = y₀ + fullTurn * (cornerTurn second .left : ℤ))
    (hD : IsLast I A second D) (hm : D.marked)
    {r : Side → ℝ} (hr : ∀ s, place D (s.sign * r s) = y₀ + fullTurn * (cornerTurn second s : ℤ) ∧ D.chart (realPt (s.sign * r s)) ∈ I.oneEdge)
    {u : Sph} (hu : u ∈ closure half) {j : ℤ}
    (hj : D.chart u = pt ((I.modulus : ℂ) + ((y₀ + fullTurn * j : ℝ) : ℂ) * Complex.I)) :
    ∃ s : Side, u = realPt (s.sign * r s) := by
  have h2π : 0 < fullTurn := N79_1Pos.turn_pos
  obtain ⟨V, -, -, -, hU, hG⟩ := last_region S hD
  have X := S.frame.X
  have hF := side_dev X.D X.wide X.s1 X.re X.right
  have hK := side_dev X.D' X.wide X.s1' X.re' X.right'
  have hcl : (I.modulus : ℂ) + ((y₀ + fullTurn * j : ℝ) : ℂ) * Complex.I ∈ closure (Gap (dev f s₀ H) (dev g s₀' H)) := by
    have h1 : D.chart u ∈ closure D.U := chart_image hm ⟨u, hu, rfl⟩
    rw [hj, hU] at h1
    exact closure_mono (fun z hz => hG hz.1) (closure_pt.1 h1)
  have hh := (edge_gap hF hK (by simp)).2 hcl
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
    zero_add] at hh
  have hd : cornerTurn second .left = cornerTurn second .right + 1 := by cases second <;> simp [cornerTurn, Side.select]
  rw [hY, hY', hd] at hh
  push_cast at hh
  have h1 : (cornerTurn second .right : ℝ) ≤ j := le_of_mul_le_mul_left (by linarith [hh.1]) h2π
  have h2 : (j : ℝ) ≤ cornerTurn second .right + 1 := le_of_mul_le_mul_left (by linarith [hh.2]) h2π
  have h3 : cornerTurn second .right ≤ j := by exact_mod_cast h1
  have h4 : j ≤ cornerTurn second .right + 1 := by exact_mod_cast h2
  obtain ⟨s, hs⟩ : ∃ s : Side, j = cornerTurn second s := by
    rcases h3.eq_or_lt with h | h
    · exact ⟨.right, h.symm⟩
    · exact ⟨.left, by rw [hd]; omega⟩
  obtain ⟨hp, hb⟩ := hr s
  refine ⟨s, ?_⟩
  refine chart_inj hm hu (N9_8.realPt_mem_closure_half _) ?_
  rw [hj, edge_place hb, hp, hs]

end IGBlueprint.Lib.N79_1RulApt
