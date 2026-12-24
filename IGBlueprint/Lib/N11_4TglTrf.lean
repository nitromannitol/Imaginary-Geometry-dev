import IGBlueprint.Lib.N11_4TglOrd
import IGBlueprint.Lib.N11_4TgbSym
import IGBlueprint.Lib.N11_4RchCrs
import IGBlueprint.Lib.N27_5BankRev
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N11_4TrimWord

/-! # Node 11.4, `LaneAgree`: the transfer

`window_log`: for two points `P, Q` of the two windows, `rat P Q` has a logarithm off the windows in the closed half plane, since the windows meet the lower half plane.
`strand_log`: so it increases by the same amount along two strands which agree in the windows.
`transfer`: two window points of the first lane are not separated by the cut of the second one. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgk IGBlueprint.Lib.N11_4Tgb IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Rch (turn_turn)

local notation "I" => Icc (0 : ℝ) 1

/-- The lower half plane. -/
def lw : Set Sph := pt '' {z | z.im < 0}

theorem lw_open : IsOpen lw := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)

theorem lw_conn : IsPreconnected lw :=
  (convex_halfSpace_im_lt 0).isPreconnected.image _ (OnePoint.continuous_coe : Continuous pt).continuousOn

theorem lw_off {w : Sph} (h : w ∈ lw) : w ∉ closure half := by
  rintro k; obtain ⟨z, hz, rfl⟩ := h
  exact absurd (N27_4Fin.closure_half_im' k) (not_le.2 hz)

theorem low_iff {h : ℝ} {w : Sph} : low h w ↔ w ∈ pt '' ball (0 : ℂ) (Real.exp h) := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨0, mem_ball_self (Real.exp_pos h), rfl⟩
    · induction w using OnePoint.rec with
      | infty => exact absurd rfl h1
      | coe z =>
        refine ⟨z, mem_ball_zero_iff.2 ?_, rfl⟩
        by_cases hz : z = 0
        · subst hz; rw [norm_zero]; exact Real.exp_pos h
        · exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).1 h2
  · rintro ⟨z, hz, rfl⟩
    by_cases h0 : z = 0
    · subst h0; exact Or.inl rfl
    · exact Or.inr ⟨OnePoint.coe_ne_infty z, (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 hz)⟩

theorem turn_cont (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem near_eq (e : End) (d : ℝ) : e.near d = e.turn '' (pt '' ball (0 : ℂ) (Real.exp (-d))) := by
  ext w
  constructor
  · intro h; exact ⟨e.turn w, low_iff.1 h, turn_turn e w⟩
  · rintro ⟨v, hv, rfl⟩
    show low (-d) (e.turn (e.turn v))
    rw [turn_turn]; exact low_iff.2 hv

theorem near_conn (e : End) (d : ℝ) : IsPreconnected (e.near d) := by
  rw [near_eq]
  exact ((convex_ball _ _).isPreconnected.image _ (OnePoint.continuous_coe : Continuous pt).continuousOn).image _ (turn_cont e).continuousOn

theorem near_op (e : End) (d : ℝ) : IsOpen (e.near d) := N11_4F.isOpen_endNear e d

theorem near_lw (e : End) (d : ℝ) : (e.near d ∩ lw).Nonempty := by
  set r := Real.exp (-d) / 2 with hr
  have r0 : 0 < r := by positivity
  have rb : (⟨0, -r⟩ : ℂ) ∈ ball (0 : ℂ) (Real.exp (-d)) := by
    rw [mem_ball_zero_iff, show (⟨0, -r⟩ : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      norm_neg, Real.norm_of_nonneg r0.le, hr]
    linarith [Real.exp_pos (-d)]
  refine ⟨e.turn (pt ⟨0, -r⟩), by rw [near_eq]; exact ⟨_, ⟨_, rb, rfl⟩, rfl⟩, ?_⟩
  cases e
  · exact ⟨⟨0, -r⟩, by show -r < 0; linarith, rfl⟩
  · have h0 : (⟨0, -r⟩ : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
    show exchange (pt ⟨0, -r⟩) ∈ lw
    rw [N33_1Fin.exchange_pt h0]
    refine ⟨_, ?_, rfl⟩
    show (-(⟨0, -r⟩ : ℂ)⁻¹).im < 0
    rw [Complex.neg_im, Complex.inv_im]
    have : 0 < Complex.normSq ⟨0, -r⟩ := Complex.normSq_pos.2 h0
    have h2 : 0 < r / Complex.normSq ⟨0, -r⟩ := div_pos r0 this
    show -(- -r / _) < 0
    rw [neg_neg]; linarith

/-- **A logarithm off the windows.** -/
theorem window_log (e₀ e₁ : End) (h₀ h₁ : ℝ) {P Q : ℂ} (hP : pt P ∈ e₀.near h₀ ∪ e₁.near h₁) (hQ : pt Q ∈ e₀.near h₀ ∪ e₁.near h₁) :
    ∃ Λ : Sph → ℂ, Continuous Λ ∧ ∀ w ∈ closure half, w ∉ e₀.near h₀ ∪ e₁.near h₁ → Complex.exp (Λ w) = rat P Q w := by
  set O : Set Sph := (e₀.near h₀ ∪ lw) ∪ (e₁.near h₁ ∪ lw) with hO
  have oO : IsOpen O := ((near_op _ _).union lw_open).union ((near_op _ _).union lw_open)
  obtain ⟨x₀, h1, h2⟩ := near_lw e₀ h₀
  obtain ⟨x₁, h3, h4⟩ := near_lw e₁ h₁
  have cO : IsPreconnected O := ((near_conn e₀ h₀).union x₀ h1 h2 lw_conn).union x₀ (Or.inr h2) (Or.inr h2) ((near_conn e₁ h₁).union x₁ h3 h4 lw_conn)
  have sO : e₀.near h₀ ∪ e₁.near h₁ ⊆ O := union_subset_union subset_union_left subset_union_left
  obtain ⟨l, h5, h6⟩ := sep_log (X := Oᶜ) oO.isClosed_compl oO cO disjoint_compl_right (sO hP) (sO hQ)
  obtain ⟨Λ, h7⟩ := ContinuousMap.exists_restrict_eq oO.isClosed_compl ⟨_, continuousOn_iff_continuous_restrict.1 h5⟩
  refine ⟨Λ, Λ.continuous, fun w hw hn => ?_⟩
  have hw' : w ∈ Oᶜ := by
    rintro ((h | h) | (h | h))
    exacts [hn (Or.inl h), lw_off h hw, hn (Or.inr h), lw_off h hw]
  have : Λ w = l w := congrFun (congrArg DFunLike.coe h7) ⟨w, hw'⟩
  rw [this, h6 w hw']

/-- A function along an arc, as a function on its image. -/
theorem on_arc {n : ℝ → Sph} (hn : ContinuousOn n I) (hi : InjOn n I) {L : ℝ → ℂ} (hL : ContinuousOn L I) :
    ∃ f : Sph → ℂ, ContinuousOn f (n '' I) ∧ ∀ u ∈ I, f (n u) = L u := by
  have inv : ∀ u ∈ I, Function.invFunOn n I (n u) = u := fun u hu => hi (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  refine ⟨fun w => L (Function.invFunOn n I w), ?_, fun u hu => congrArg L (inv u hu)⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨s, hs, e⟩ := continuousOn_iff_isClosed.1 hL t ht
  refine ⟨n '' (I ∩ s), ((isCompact_Icc.inter_right hs).image_of_continuousOn (hn.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, ⟨u, hu, rfl⟩⟩
    have h2 : L (Function.invFunOn n I (n u)) ∈ t := h1
    rw [inv u hu] at h2
    exact ⟨⟨u, ⟨hu, ((e ▸ ⟨h2, hu⟩ : u ∈ s ∩ I)).1⟩, rfl⟩, ⟨u, hu, rfl⟩⟩
  · rintro ⟨⟨u, ⟨hu, hs⟩, rfl⟩, h⟩
    refine ⟨?_, h⟩
    show L (Function.invFunOn n I (n u)) ∈ t
    rw [inv u hu]
    exact ((e.symm ▸ ⟨hs, hu⟩ : u ∈ L ⁻¹' t ∩ I)).1

variable {a b : ChordData} {e₀ e₁ : End} {h₀ h₁ : ℝ} {K₀ : Set Sph} {K₁ : Side → Set Sph} {m n : Side → ℝ → Sph}

/-- **The logarithm along the other strand.** -/
theorem strand_log (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) {P Q : ℂ} (hP : pt P ∈ e₀.near h₀ ∪ e₁.near h₁) (hQ : pt Q ∈ e₀.near h₀ ∪ e₁.near h₁) (t : Side)
    (mP : pt P ∉ m t '' I) (mQ : pt Q ∉ m t '' I) {l : Sph → ℂ} (hl : ContinuousOn l (m t '' I)) (he : ∀ w ∈ m t '' I, Complex.exp (l w) = rat P Q w) :
    ∃ f : Sph → ℂ, ContinuousOn f (n t '' I) ∧ (∀ w ∈ n t '' I, Complex.exp (f w) = rat P Q w) ∧ f (n t 0) = l (n t 0) ∧ f (n t 1) = l (n t 1) := by
  obtain ⟨Λ, c1, c2⟩ := window_log e₀ e₁ h₀ h₁ hP hQ
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have nP : pt P ∉ n t '' I := fun h => mP ((L.same t).symm.subset ⟨h, hP⟩).1
  have nQ : pt Q ∉ n t '' I := fun h => mQ ((L.same t).symm.subset ⟨h, hQ⟩).1
  set h : Sph → ℂ := fun w => rat P Q w * Complex.exp (-Λ w) with hh
  have hof : ∀ w ∈ closure half, w ∉ e₀.near h₀ ∪ e₁.near h₁ → h w = 1 := fun w hw hn => by
    rw [hh]; show rat P Q w * _ = 1
    rw [← c2 w hw hn, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : ContinuousOn (fun u => h (n t u)) I := by
    refine ContinuousOn.mul (fun u hu => ?_) (Complex.continuous_exp.comp_continuousOn (c1.neg.comp_continuousOn (L.strands'.cont t)))
    exact (rat_cont P (fun e => nQ ⟨u, hu, e⟩)).comp_continuousWithinAt (L.strands'.cont t u hu)
  have hne : ∀ u ∈ I, h (n t u) ≠ 0 := fun u hu => mul_ne_zero (rat_ne (fun e => nP ⟨u, hu, e⟩) fun e => nQ ⟨u, hu, e⟩) (Complex.exp_ne_zero _)
  obtain ⟨V, hV, eV⟩ := N27_5.exists_log_Icc zero_lt_one hc (w := 0) hne
  simp only [sub_zero] at eV
  set U : ℝ → ℂ := fun u => l (m t u) - Λ (m t u) with hU
  have cU : ContinuousOn U I := (hl.comp (L.strands.cont t) (mapsTo_image _ _)).sub (c1.comp_continuousOn (L.strands.cont t))
  have eU : ∀ u ∈ I, Complex.exp (U u) = h (m t u) := fun u hu => by
    rw [hU]; show Complex.exp (l (m t u) - Λ (m t u)) = _
    rw [sub_eq_add_neg, Complex.exp_add, he _ ⟨u, hu, rfl⟩]
  have key := match_log (L.strands.cont t) (L.strands'.cont t) (L.strands.inj t) (L.strands'.inj t) ((near_op e₀ h₀).union (near_op e₁ h₁)) (L.same t) (L.order t)
    (h := h) (fun s hs => hof _ (L.strands.half t hs)) (fun s hs => hof _ (L.strands'.half t hs)) cU hV eU eV
  have e0 : Complex.exp (U 0 - V 0) = 1 := by
    rw [Complex.exp_sub, eU 0 i0, eV 0 i0, L.base t, div_self (hne 0 i0)]
  obtain ⟨f, f1, f2⟩ := on_arc (L.strands'.cont t) (L.strands'.inj t) (L := fun u => V u + (U 0 - V 0) + Λ (n t u))
    ((hV.add continuousOn_const).add (c1.comp_continuousOn (L.strands'.cont t)))
  refine ⟨f, f1, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [f2 u hu, Complex.exp_add, Complex.exp_add, e0, mul_one, eV u hu]
    show rat P Q (n t u) * Complex.exp (-Λ (n t u)) * _ = _
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · rw [f2 0 i0]
    show V 0 + (l (m t 0) - Λ (m t 0) - V 0) + Λ (n t 0) = _
    rw [L.base t]; ring
  · rw [f2 1 i1, key]
    show V 1 + (l (m t 1) - Λ (m t 1) - V 1) + Λ (n t 1) = _
    rw [L.top t]; ring

/-- What the regions avoid. -/
def cut (K₀ : Set Sph) (K₁ : Side → Set Sph) (m : Side → ℝ → Sph) : Set Sph := K₀ ∪ ⋃ t, laneSide K₁ m t

theorem arc_closed (S : Strands K₀ K₁ (e₁.turn (pt 0)) m) (t : Side) : IsClosed (m t '' I) :=
  (isCompact_Icc.image_of_continuousOn (S.cont t)).isClosed

theorem cut_closed (h0 : IsCompact K₀) (h1 : ∀ t, IsCompact (K₁ t)) (S : Strands K₀ K₁ (e₁.turn (pt 0)) m) : IsClosed (cut K₀ K₁ m) :=
  h0.isClosed.union (isClosed_iUnion_of_finite fun t => (arc_closed S t).union (h1 t).isClosed)

/-- In the windows the two cuts are the same. -/
theorem cut_same (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) {w : Sph} (hw : w ∈ e₀.near h₀ ∪ e₁.near h₁) (h : w ∈ cut K₀ K₁ n) : w ∈ cut K₀ K₁ m := by
  rcases h with h | h
  · exact Or.inl h
  · obtain ⟨t, h | h⟩ := mem_iUnion.1 h
    · exact Or.inr (mem_iUnion.2 ⟨t, Or.inl ((L.same t).symm.subset ⟨h, hw⟩).1⟩)
    · exact Or.inr (mem_iUnion.2 ⟨t, Or.inr h⟩)

/-- **The transfer.** -/
theorem transfer (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) {P Q : ℂ} (hP : pt P ∈ e₀.near h₀ ∪ e₁.near h₁) (hQ : pt Q ∈ e₀.near h₀ ∪ e₁.near h₁)
    {O : Set Sph} (oO : IsOpen O) (cO : IsPreconnected O) (dO : Disjoint O (cut K₀ K₁ m)) (aP : pt P ∈ O) (aQ : pt Q ∈ O) :
    ∃ C : Set Sph, IsPreconnected C ∧ pt P ∈ C ∧ pt Q ∈ C ∧ Disjoint C (cut K₀ K₁ n) := by
  have mP := disjoint_left.1 dO aP
  have mQ := disjoint_left.1 dO aQ
  obtain ⟨l, l1, l2⟩ := sep_log (cut_closed L.compact₀ L.compact₁ L.strands) oO cO dO aP aQ
  have sm : ∀ t, m t '' I ⊆ cut K₀ K₁ m := fun t w hw => Or.inr (mem_iUnion.2 ⟨t, Or.inl hw⟩)
  have sK : ∀ t, K₁ t ⊆ cut K₀ K₁ m := fun t w hw => Or.inr (mem_iUnion.2 ⟨t, Or.inr hw⟩)
  have F := fun t => strand_log L hP hQ t (fun h => mP (sm t h)) (fun h => mQ (sm t h)) (l1.mono (sm t)) fun w hw => l2 w (sm t hw)
  choose f f1 f2 f3 f4 using F
  set Y : Set Sph := K₀ ∪ (K₁ .left ∪ K₁ .right) with hY
  have Ys : Y ⊆ cut K₀ K₁ m := union_subset subset_union_left (union_subset (sK _) (sK _))
  have YK : ∀ t, K₁ t ⊆ Y := fun t => by cases t; exacts [subset_union_left.trans subset_union_right, subset_union_right.trans subset_union_right]
  have Yc : IsClosed Y := L.compact₀.isClosed.union ((L.compact₁ _).isClosed.union (L.compact₁ _).isClosed)
  have S := L.strands'
  have dbl : ∀ w, w ∈ laneSide K₁ n .left → w ∈ laneSide K₁ n .right → ∀ t, w ∈ K₁ t := fun w h1 h2 t => (S.apart ⟨h1, h2⟩ : w = _) ▸ L.goal₁ t
  have tp : ∀ t, ∀ w ∈ n t '' I, w ∈ K₁ t → w = n t 1 := by
    rintro t _ ⟨u, hu, rfl⟩ h
    rcases hu.2.eq_or_lt with k | k
    · rw [k]
    · exact absurd h (S.inner t u ⟨hu.1, k⟩)
  have Yn : ∀ t, ∀ w ∈ n t '' I, w ∈ Y → f t w = l w := by
    rintro t w hw (h | h)
    · rw [(S.root t ⟨Or.inl hw, h⟩ : w = n t 0)]; exact f3 t
    · have : w ∈ K₁ t := by
        cases t
        · rcases h with h | h
          · exact h
          · exact dbl w (Or.inl hw) (Or.inr h) _
        · rcases h with h | h
          · exact dbl w (Or.inr h) (Or.inl hw) _
          · exact h
      rw [tp t w hw this]; exact f4 t
  classical
  set g : Sph → ℂ := fun w => if w ∈ Y then l w else if w ∈ n .left '' I then f .left w else f .right w with hg
  have gY : EqOn g l Y := fun w hw => ite_eq_left hw
  have gl : EqOn g (f .left) (n .left '' I) := fun w hw => by
    by_cases h : w ∈ Y
    · exact (gY h).trans (Yn _ w hw h).symm
    · exact (ite_eq_right h).trans (ite_eq_left hw)
  have gr : EqOn g (f .right) (n .right '' I) := fun w hw => by
    by_cases h : w ∈ Y
    · exact (gY h).trans (Yn _ w hw h).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun k => h (YK _ (dbl w (Or.inl k) (Or.inl hw) .left)))
  have e : cut K₀ K₁ n = (Y ∪ n .left '' I) ∪ n .right '' I := by
    ext w
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · obtain ⟨t, h | h⟩ := mem_iUnion.1 h
        · cases t
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · exact Or.inl (Or.inl (YK t h))
    · rintro (((h | h | h) | h) | h)
      exacts [Or.inl h, Or.inr (mem_iUnion.2 ⟨_, Or.inr h⟩), Or.inr (mem_iUnion.2 ⟨_, Or.inr h⟩), Or.inr (mem_iUnion.2 ⟨_, Or.inl h⟩),
        Or.inr (mem_iUnion.2 ⟨_, Or.inl h⟩)]
  refine log_sep (cut_closed L.compact₀ L.compact₁ S) (fun h => mP (cut_same L hP h)) (fun h => mQ (cut_same L hQ h)) (l := g) ?_ ?_
  · rw [e]
    exact ((((l1.mono Ys).congr gY).union_of_isClosed ((f1 _).congr gl) Yc (arc_closed S _)).union_of_isClosed ((f1 _).congr gr)
      (Yc.union (arc_closed S _)) (arc_closed S _))
  · rw [e]
    rintro w ((h | h) | h)
    · rw [gY h]; exact l2 w (Ys h)
    · rw [gl h]; exact f2 _ w h
    · rw [gr h]; exact f2 _ w h

end IGBlueprint.Lib.N11_4Tgl
