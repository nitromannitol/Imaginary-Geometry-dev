import IGBlueprint.Lib.N11_4TglReg
import IGBlueprint.Lib.N11_4TglCro

/-! # Node 11.4: the regions of two chords in a common lane agree in the windows

`common`: the two regions have a common point in the window of the goal. Otherwise a small crosscut of the first region about the goal joins the strands of the
second one off its middle line. `laneAgree`: `N11_4Tgb.LaneAgree`. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgb IGBlueprint.Lib.N11_4Rdm2

variable {a b : ChordData} {e₀ e₁ : End} {h₀ h₁ : ℝ} {K₀ : Set Sph} {K₁ : Side → Set Sph} {m n : Side → ℝ → Sph}

theorem end_off (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  · exact fun h => absurd (pt_half.1 h) (by simp)
  · show exchange (pt 0) ∉ half
    rw [N17_2Ends.exchange_pt_zero]; exact N17_2Comp.pole_not_mem_half

theorem end_near (e : End) (d : ℝ) : e.turn (pt 0) ∈ e.near d := by
  show low (-d) (e.turn (e.turn (pt 0)))
  rw [N11_4Rch.turn_turn]; exact Or.inl rfl

/-- **A common point near the goal.** -/
theorem common (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) : ∃ w ∈ e₁.near h₁, w ∈ a.region ∧ w ∈ b.region := by
  by_contra! hno
  have A := one_a L
  have B := one_b L
  obtain ⟨R, R0, hR⟩ := A.far (inter_mem ((near_op e₁ h₁).mem_nhds (end_near e₁ h₁)) (A.k0.isClosed.isOpen_compl.mem_nhds A.goal_off))
  have hs : ∀ σ : Side, 0 ≤ ((σ.sign * R : ℝ) : ℂ).im ∧ R ≤ ‖((σ.sign * R : ℝ) : ℂ)‖ := fun σ => ⟨by simp, by
    rw [Complex.norm_real]; cases σ <;> simp [Side.sign, abs_of_pos R0]⟩
  have hbk : ∀ σ, bk a σ R ∈ e₁.near h₁ ∩ K₀ᶜ := fun σ => hR _ (hs σ).1 (hs σ).2
  have F := fun σ => reach L σ R0.le (Or.inr (hbk σ).1) (hbk σ).2
  choose T t1 t2 t3 t4 t5 t6 u u0 t7 using F
  -- the crosscut
  set q : ℝ → ℂ := fun θ => R * Complex.exp (θ * Complex.I) with hq
  have qi : ∀ θ ∈ Icc 0 Real.pi, 0 ≤ (q θ).im := fun θ hθ => by
    show 0 ≤ ((R : ℂ) * Complex.exp (θ * Complex.I)).im
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg R0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have qn : ∀ θ, ‖q θ‖ = R := fun θ => by
    show ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg R0.le]
  have qc : Continuous q := by fun_prop
  have q0 : q 0 = ((Side.right.sign * R : ℝ) : ℂ) := by simp [hq, Side.sign]
  have q1 : q Real.pi = ((Side.left.sign * R : ℝ) : ℂ) := by simp [hq, Side.sign, Complex.exp_pi_mul_I]
  have mq : MapsTo (fun θ => pt (q θ)) (Icc 0 Real.pi) (closure half) := fun θ hθ => N6_1.pt_mem_closure_half' (qi θ hθ)
  set Ar : Set Sph := (fun θ => a.f (pt (q θ))) '' Icc 0 Real.pi with hAr
  have Ac : IsPreconnected Ar := isPreconnected_Icc.image _
    (A.C.good.2.1.2.comp ((OnePoint.continuous_coe : Continuous pt).comp qc).continuousOn mq)
  have Aw : ∀ w ∈ Ar, w ∈ e₁.near h₁ ∩ K₀ᶜ := by rintro _ ⟨θ, hθ, rfl⟩; exact hR _ (qi θ hθ) (qn θ).ge
  have Ab : Disjoint Ar b.region := disjoint_left.2 (by
    rintro _ ⟨θ, hθ, rfl⟩ h
    have h1 := (hR _ (qi θ hθ) (qn θ).ge).1
    rcases (qi θ hθ).eq_or_lt with k | k
    · have e : pt (q θ) = realPt (q θ).re := congrArg pt (Complex.ext rfl k.symm)
      have h2 : a.f (pt (q θ)) ∈ cut K₀ K₁ m := by rw [e]; exact A.line _
      exact disjoint_left.1 B.off h (cut_same L.symm (Or.inr h1) h2)
    · exact hno _ h1 ⟨_, pt_half.2 k, rfl⟩ h)
  set J : Set Sph := (T .left ∪ Ar) ∪ T .right with hJ
  have Jc : IsPreconnected J := by
    refine IsPreconnected.union (bk a .right R) (Or.inr ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩) (t6 .right) ?_ (t1 .right)
    · show a.f (pt (q 0)) = a.f (realPt (Side.right.sign * R)); rw [q0]; rfl
    · refine (t1 .left).union (bk a .left R) (t6 .left) ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩ Ac
      show a.f (pt (q Real.pi)) = a.f (realPt (Side.left.sign * R)); rw [q1]; rfl
  have Tj : ∀ σ, T σ ⊆ J := fun σ => by cases σ; exacts [fun _ h => Or.inl (Or.inl h), fun _ h => Or.inr h]
  have Jh : J ⊆ closure half := union_subset (union_subset (t3 _) (by rintro _ ⟨θ, hθ, rfl⟩; exact A.in_half (mq hθ))) (t3 _)
  have JK : Disjoint J K₀ := disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨t4 _, disjoint_left.2 fun w hw => (Aw w hw).2⟩, t4 _⟩
  have Tb : ∀ σ, Disjoint (T σ) b.region := fun σ => disjoint_left.2 fun w hw h => disjoint_left.1 B.off h (B.side_cut _ (t2 σ hw))
  have Jb : Disjoint J b.region := disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨Tb _, Ab⟩, Tb _⟩
  have Jg : e₁.turn (pt 0) ∉ J := by
    rintro ((h | ⟨θ, hθ, e⟩) | h)
    · exact t5 _ h
    · exact A.not_goal (mq hθ) (OnePoint.coe_ne_infty _) e
    · exact t5 _ h
  have bg : b.f pole = e₁.turn (pt 0) := B.C.goal
  have bl : b.f (pt 0) ∈ K₀ := B.C.launch
  have cM : IsClosed (b.f '' mid) := (mid_cl.isCompact.image_of_continuousOn (B.C.good.2.1.2.mono (mid_sub.trans quad_sub))).isClosed
  have JM : Disjoint J (b.f '' mid) := disjoint_left.2 (by
    rintro _ hj ⟨_, (rfl | ⟨z, hz, rfl⟩), rfl⟩
    · exact Jg (bg ▸ hj)
    · rcases hz.2.eq_or_lt with k | k
      · have : z = 0 := Complex.ext hz.1 k.symm
        subst this; exact disjoint_left.1 JK hj bl
      · exact disjoint_left.1 Jb hj ⟨_, pt_half.2 k, rfl⟩)
  obtain ⟨O, oO, cO, sO, hO⟩ := one_comp Jc ⟨_, Tj .left (t6 .left)⟩ Jh (B.k0.isClosed.union cM) (disjoint_union_right.2 ⟨JK, JM⟩)
  -- a point of the middle component on each side
  have pick : ∀ σ : Side, ∃ z : ℂ, 0 < z.im ∧ 0 < σ.sign * z.re ∧ b.f (pt z) ∈ O := fun σ => by
    obtain ⟨x, hx, h1⟩ := B.near_base σ (u0 σ)
    obtain ⟨V, v1, v2, v3⟩ := hO _ (Tj σ (t7 σ h1))
    set y : ℂ := ((σ.sign * x : ℝ) : ℂ) with hy
    have yc : pt y ∈ closure half := N14_1FinTrcFwd.real_closed _
    have h2 : b.f ⁻¹' V ∈ 𝓝[half] (pt y) := (B.C.good.2.1.2 _ yc).mono subset_closure (v1.mem_nhds v2)
    have h3 : pt '' {z : ℂ | 0 < σ.sign * z.re} ∈ 𝓝 (pt y) := by
      refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))).mem_nhds ⟨y, ?_, rfl⟩
      show 0 < σ.sign * (σ.sign * x : ℝ)
      cases σ <;> simp [Side.sign, hx]
    have : (𝓝[half] (pt y)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 yc
    obtain ⟨w, ⟨h4, h5⟩, h6⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem h2 (nhdsWithin_le_nhds h3)) self_mem_nhdsWithin)
    obtain ⟨z, h7, rfl⟩ := h5
    exact ⟨z, pt_half.1 h6, h7, v3 ⟨h4, B.C.good.2.2 ⟨_, h6, rfl⟩⟩⟩
  obtain ⟨z₁, i1, r1, o1⟩ := pick .left
  obtain ⟨z₂, i2, r2, o2⟩ := pick .right
  have Nd : Disjoint (K₀ ∪ halfᶜ) b.region :=
    disjoint_union_left.2 ⟨disjoint_left.2 fun w hw h => disjoint_left.1 B.off h (Or.inl hw), disjoint_left.2 fun w hw h => hw (B.C.good.2.2 h)⟩
  refine chord_split B.C.good.2.1 B.C.good.2.2 (fun x h => disjoint_left.1 B.off h (B.line x)) (B.k0.isClosed.union N17_2Far.isOpen_half.isClosed_compl) L.hang₀ Nd
    (Or.inl bl) (Or.inr (bg ▸ end_off e₁)) i1 i2 (by simpa [Side.sign] using r1) (by simpa [Side.sign] using r2) oO cO ?_ ?_ o1 o2
  · exact disjoint_left.2 fun w hw h => h.elim (fun k => (sO hw).2 (Or.inl k)) fun k => k (sO hw).1
  · exact fun z h1 h2 h => (sO h).2 (Or.inr ⟨_, Or.inr ⟨z, ⟨h1, h2.le⟩, rfl⟩, rfl⟩)

/-- **The regions agree in the windows.** -/
theorem laneAgree : LaneAgree := by
  refine laneAgree_of_sub fun a b e₀ e₁ h₀ h₁ K₀ K₁ m n L p hp => ?_
  obtain ⟨w, w1, w2, w3⟩ := common L
  have A := one_a L
  obtain ⟨P, -, rfl⟩ := A.C.good.2.2 hp.1
  obtain ⟨W, -, rfl⟩ := A.C.good.2.2 w2
  obtain ⟨C, c1, c2, c3, c4⟩ := transfer L hp.2 (Or.inr w1) A.op A.conn A.off hp.1 w2
  exact (one_b L).reg_max c1 c4 ⟨_, c3, w3⟩ c2

end IGBlueprint.Lib.N11_4Tgl
