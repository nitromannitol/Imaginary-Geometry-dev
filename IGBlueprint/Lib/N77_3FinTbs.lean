import IGBlueprint.Lib.N77_3FinGwd

/-!
# Node 77.3: one more missing interval

`TK t J K c d`: the embedding `t.1`, real off the set `t.2`, misses the real points of `J` and contains `K`; the points of
the line above `c` and below `d` are in its image. `tk_step`: a lens before the embedding opens one more interval on the
right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj realPt_not_half)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem)
open IGBlueprint.Lib.N6_4Fin (rl rl_spec rl_lt rl_gt rl_mono lens lensQ lens_incl lens_gap lens_cover Incl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {h : SphereMap} {x₁ : ℝ}

/-- The points which go to the open half-plane. -/
def dp (h : SphereMap) : Set ℝ := {z | h (realPt z) ∈ half}

/-- An embedding with several missing intervals, and what it contains. -/
structure TK (t : SphereMap × Set ℝ) (J : Set ℝ) (K : Set Sph) (c d : ℝ) : Prop where
  emb : Emb t.1
  zero : t.1 (pt 0) = pt 0
  real : ∀ x ∉ t.2, ∃ y, t.1 (realPt x) = realPt y
  rg : ∃ n, Rgn n (dp t.1) t.2
  lf : ∃ m, Rgn m (ng (dp t.1)) (ng t.2)
  miss : ∀ x ∈ J, realPt x ∉ t.1 '' closure half
  cov : K ⊆ t.1 '' OffS t.2
  up : ∃ x, 0 ≤ x ∧ t.1 (realPt x) = realPt c ∧ ∀ y ∈ t.2, y < x
  dn : ∃ x, x ≤ 0 ∧ t.1 (realPt x) = realPt d ∧ ∀ y ∈ t.2, x < y
  wrd : ∀ v : Word, v.ready → ∃ u : Word, u.ready ∧ Fits t.1 t.2 u v

/-- One more lens, with rational data. -/
def lst (t : SphereMap × Set ℝ) (δ : ℚ × ℚ × ℚ) : SphereMap × Set ℝ :=
  (t.1 ∘ lens δ.1 δ.2.1 δ.2.2, Icc (δ.1 : ℝ) (lensQ δ.1 δ.2.1 δ.2.2) ∪ {x | x < δ.1 ∧ rl (lens δ.1 δ.2.1 δ.2.2) x ∈ t.2})

theorem incl_emb {F : SphereMap} {a b : ℝ} (I : Incl F a b) : Emb F := ⟨I.cont, I.inj, I.top, I.maps, I.diff⟩

/-- An embedding which is real on a half-line maps it onto a half-line. -/
theorem Emb.onto_up (hh : Emb h) (h0 : h (pt 0) = pt 0) (hx₁ : 0 ≤ x₁)
    (hr : ∀ y, x₁ ≤ y → ∃ t, h (realPt y) = realPt t) {y : ℝ} (hy : rl h x₁ ≤ y) : ∃ x, x₁ ≤ x ∧ rl h x = y := by
  have h1 : Tendsto (fun x : ℝ => h (realPt (Side.right.sign * x))) atTop (𝓝 pole) := by
    have h2 := (hh.cont _ pole_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_real .right, .of_forall fun x => realPt_mem _⟩)
    rwa [hh.inf] at h2
  obtain ⟨x, hx1, hx2⟩ := ((h1.eventually ((far_open |y|).mem_nhds (pole_far |y|))).and
    (eventually_gt_atTop x₁)).exists
  simp only [Side.sign, one_mul] at hx1
  have h3 := real_rl (hr x hx2.le)
  rw [h3] at hx1
  have h4 : |y| < ‖((rl h x : ℝ) : ℂ)‖ := pt_far.1 hx1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Emb.pos hh h0 (hx₁.trans_lt hx2) h3)] at h4
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc hx2.le (Emb.rl_cont hh).continuousOn ⟨hy, (le_abs_self y).trans h4.le⟩
  exact ⟨z, hz.1, e⟩

/-- An inclusion with a missing point has a point of its gap which goes to the open half-plane. -/
theorem incl_deep {F : SphereMap} {a b : ℝ} (I : Incl F a b) : ∃ z ∈ Icc a b, F (realPt z) ∈ half := by
  by_contra hn
  push Not at hn
  have hF := incl_emb I
  have h1 : ∀ x : ℝ, ∃ y, F (realPt x) = realPt y := fun x => by
    by_cases hx : x ∈ Icc a b
    · rcases N7_3Fin.closed_cases (hF.maps (realPt_mem x)) with h | h | h
      · exact absurd h (hn x hx)
      · exact absurd (hF.inj (realPt_mem x) pole_mem (h.trans hF.inf.symm)) (OnePoint.coe_ne_infty _)
      · exact h
    · exact I.real x hx
  have h2 := onto_of_real hF I.zero h1
  obtain ⟨j, hj⟩ := I.gap
  have h3 : IsClosed (F '' closure half) := (half_compact.image_of_continuousOn hF.cont).isClosed
  exact hj (closure_minimal (h2.symm.subset.trans (image_mono subset_closure)) h3 (realPt_mem j))

/-- **One more missing interval on the right.** -/
theorem tk_step {t : SphereMap × Set ℝ} {J' J₂ : Set ℝ} {K : Set Sph} {ℓ a a' b' b c d : ℝ} (hK : IsCompact K)
    (H : TK t J' K ℓ d) (hℓ : 0 ≤ ℓ) (h1 : ℓ < a) (h2 : a < a') (h3 : a' ≤ b') (h4 : b' < b) (h5 : b < c)
    (hKa : ∀ x ∈ Icc a b, realPt x ∉ K) (hJ₂ : J₂ ⊆ Icc a' b') : ∃ δ, TK (lst t δ) (J' ∪ J₂) K c d := by
  obtain ⟨x₁, hx0, hxℓ, hxG⟩ := H.up
  obtain ⟨d₁, hd0, hdd, hdG⟩ := H.dn
  have hh := H.emb
  have hz0 := H.zero
  set h' := t.1 with hh'
  set G' := t.2 with hG'
  have hr : ∀ y, x₁ ≤ y → ∃ s, h' (realPt y) = realPt s := fun y hy => H.real y fun h => absurd (hxG y h) (not_lt.2 hy)
  have hs := Emb.strict hh hr
  have eℓ : rl h' x₁ = ℓ := rl_of hxℓ
  have onto : ∀ y, ℓ ≤ y → ∃ x, x₁ ≤ x ∧ rl h' x = y := fun y hy => Emb.onto_up hh H.zero hx0 hr (by rw [eℓ]; exact hy)
  have lt : ∀ {x y : ℝ}, x₁ ≤ x → x₁ ≤ y → rl h' x < rl h' y → x < y := fun hx hy h => (hs.lt_iff_lt hx hy).1 h
  obtain ⟨a₁, a1, a2⟩ := onto a h1.le
  obtain ⟨a₂, a3, a4⟩ := onto a' (h1.trans h2).le
  obtain ⟨b₂, b1, b2⟩ := onto b' ((h1.trans h2).trans_le h3).le
  obtain ⟨b₁, b3, b4⟩ := onto b (((h1.trans h2).trans_le h3).trans h4).le
  obtain ⟨c₁, c1, c2⟩ := onto c ((((h1.trans h2).trans_le h3).trans h4).trans h5).le
  have o0 : x₁ < a₁ := lt le_rfl a1 (by rw [eℓ, a2]; exact h1)
  have o1 : a₁ < a₂ := lt a1 a3 (by rw [a2, a4]; exact h2)
  have o2 : a₂ ≤ b₂ := (hs.le_iff_le a3 b1).1 (by rw [a4, b2]; exact h3)
  have o3 : b₂ < b₁ := lt b1 b3 (by rw [b2, b4]; exact h4)
  have o4 : b₁ < c₁ := lt b3 c1 (by rw [b4, c2]; exact h5)
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn o1
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn o3
  have hp0 : (0 : ℝ) < p := by linarith
  have hpq : (p : ℝ) < q := by linarith
  -- the compact set before the lens
  set K₁ : Set Sph := (closure half ∩ h' ⁻¹' K) ∪ {realPt x₁, realPt c₁, realPt d₁} with hK₁
  have hKc : IsCompact K₁ := (hh.cont.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed).isCompact.union
    (by exact (Set.toFinite _).isCompact)
  have hKh : K₁ ⊆ closure half := by
    rintro z (hz | rfl | rfl | rfl)
    exacts [hz.1, realPt_mem _, realPt_mem _, realPt_mem _]
  have hKd : Disjoint K₁ (realPt '' Icc (p : ℝ) q) := by
    refine disjoint_right.2 ?_
    rintro _ ⟨x, hx, rfl⟩ (hz | hz | hz | hz)
    · have hx1 : x₁ ≤ x := by linarith [hx.1]
      have e := real_rl (hr x hx1)
      refine hKa (rl h' x) ⟨?_, ?_⟩ (by rw [← e]; exact hz.2)
      · rw [← a2]; exact hs.monotoneOn a1 hx1 (by linarith [hx.1])
      · rw [← b4]; exact hs.monotoneOn hx1 b3 (by linarith [hx.2])
    · have := realPt_inj hz; linarith [hx.1]
    · have := realPt_inj (show realPt x = realPt c₁ from hz); linarith [hx.2]
    · have := realPt_inj (show realPt x = realPt d₁ from hz); linarith [hx.1]
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover hp0 hpq hKc hKh hKd
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have s3 : (0 : ℝ) < s := (le_max_right _ _).trans_lt s1
  have cv : ∀ y ∈ K₁, ∃ z ∈ Off p (lensQ p q s), lens p q s z = y := fun y hy => by
    obtain ⟨z, z1, z2, z3⟩ := hcov s ⟨(le_max_left _ _).trans_lt s1, s2⟩ s3 y hy
    exact ⟨z, ⟨z1, z2⟩, z3⟩
  have IL : Incl (lens p q s) p (lensQ p q s) := lens_incl hp0 hpq s3 s2
  have hgap : ∀ j ∈ Ioo (p : ℝ) q, realPt j ∉ lens p q s '' closure half := fun j hj => lens_gap hpq s3 s2 hp0 hj
  refine ⟨(p, q, s), ?_⟩
  set L := lens p q s with hL
  set Q := lensQ (p : ℝ) q s with hQ
  have eL := incl_emb IL
  have hj₀ : ((p : ℝ) + q) / 2 ∈ Ioo (p : ℝ) q := ⟨by linarith, by linarith⟩
  have cvr : ∀ {τ : ℝ}, realPt τ ∈ K₁ → ∃ x, x ∉ Icc (p : ℝ) Q ∧ rl L x = τ := fun {τ} hτ => by
    obtain ⟨z, hz, e⟩ := cv _ hτ
    obtain ⟨x, rfl⟩ := Emb.real_back eL hz.1 e
    exact ⟨x, fun hx => hz.2 ⟨x, hx, rfl⟩, rl_of e⟩
  have low : ∀ {x : ℝ}, x < p → rl L x ≤ p := fun {x} hx => by
    refine le_of_forall_gt_imp_ge_of_dense fun j hj => ?_
    rcases lt_or_ge j q with h | h
    · exact (rl_lt IL (hgap j ⟨hj, h⟩) hx).le
    · exact (rl_lt IL (hgap _ hj₀) hx).le.trans (by linarith)
  have high : ∀ {x : ℝ}, Q < x → (q : ℝ) ≤ rl L x := fun {x} hx => by
    refine le_of_forall_lt_imp_le_of_dense fun j hj => ?_
    rcases lt_or_ge (p : ℝ) j with h | h
    · exact (rl_gt IL (hgap j ⟨h, hj⟩) hx).le
    · exact (show j ≤ ((p : ℝ) + q) / 2 by linarith).trans (rl_gt IL (hgap _ hj₀) hx).le
  have sides : ∀ {x : ℝ}, x ∉ Icc (p : ℝ) Q → x < p ∨ Q < x := fun {x} hx => by
    by_contra h; push Not at h; exact hx h
  have hpQ : (p : ℝ) < Q := IL.ab
  -- the point which goes to `x₁`
  obtain ⟨X, X1, X2⟩ := cvr (τ := x₁) (.inr (.inl rfl))
  have X3 : X < p := (sides X1).resolve_right fun h => by have := high h; rw [X2] at this; linarith
  have X4 : 0 ≤ X := by
    by_contra h
    have := Emb.neg eL IL.zero (not_le.1 h) (rl_spec IL X1)
    rw [X2] at this; linarith
  obtain ⟨C, C1, C2⟩ := cvr (τ := c₁) (.inr (.inr (.inl rfl)))
  have C3 : Q < C := (sides C1).resolve_left fun h => by have := low h; rw [C2] at this; linarith
  obtain ⟨E, E1, E2⟩ := cvr (τ := d₁) (.inr (.inr (.inr rfl)))
  have E3 : E ≤ 0 := by
    by_contra h
    have := Emb.pos eL IL.zero (not_le.1 h) (rl_spec IL E1)
    rw [E2] at this; linarith
  have mono := rl_mono IL
  -- the extension of the real map
  set T : ℝ → ℝ := fun x => if x ≤ X then rl L x else x - X + x₁ with hT
  have T1 : ∀ {x}, x ≤ X → T x = rl L x := fun hx => ite_eq_left hx
  have T2 : ∀ {x}, X < x → T x = x - X + x₁ := fun hx => ite_eq_right (not_le.2 hx)
  have hTm : StrictMono T := fun x y hxy => by
    by_cases hy : y ≤ X
    · rw [T1 hy, T1 (hxy.le.trans hy)]
      exact mono (hxy.trans_le hy |>.trans X3) (hy.trans_lt X3) hxy
    · by_cases hx : x ≤ X
      · rw [T1 hx, T2 (not_le.1 hy)]
        have : rl L x ≤ x₁ := by rw [← X2]; exact mono.monotoneOn (hx.trans_lt X3) X3 hx
        linarith [not_le.1 hy]
      · rw [T2 (not_le.1 hx), T2 (not_le.1 hy)]; linarith
  have hTs : Function.Surjective T := fun y => by
    rcases lt_or_ge x₁ y with hy | hy
    · exact ⟨y - x₁ + X, by rw [T2 (by linarith)]; ring⟩
    · rcases lt_or_ge y 0 with hy0 | hy0
      · obtain ⟨z, hz, e⟩ := N6_4Fin.Moved.rl_onto IL le_rfl (y' := y) (by rw [N6_4Fin.rl_zero IL]; exact hy0)
        exact ⟨z, by rw [T1 (hz.le.trans X4)]; exact e⟩
      · obtain ⟨z, hz, e⟩ := intermediate_value_Icc X4 (Emb.rl_cont eL).continuousOn
          (show y ∈ Icc (rl L 0) (rl L X) by rw [N6_4Fin.rl_zero IL, X2]; exact ⟨hy0, hy⟩)
        exact ⟨z, by rw [T1 hz.2]; exact e⟩
  have T0 : T 0 = 0 := by rw [T1 X4, N6_4Fin.rl_zero IL]
  -- the new set of missing intervals
  set G : Set ℝ := Icc (p : ℝ) Q ∪ {x | x < p ∧ rl L x ∈ G'} with hG
  have off : ∀ x ∉ G, x ∉ Icc (p : ℝ) Q ∧ rl L x ∉ G' := fun x hx => by
    have h6 : x ∉ Icc (p : ℝ) Q := fun h => hx (.inl h)
    refine ⟨h6, fun h7 => ?_⟩
    rcases sides h6 with h8 | h8
    · exact hx (.inr ⟨h8, h7⟩)
    · have h9 := high h8
      have h10 := hxG _ h7
      linarith
  have inG : ∀ x, x < X → (x ∈ G ↔ rl L x ∈ G') := fun x hx => by
    constructor
    · rintro (h | h)
      · exact absurd (h.1.trans_lt (hx.trans X3)) (lt_irrefl _)
      · exact h.2
    · exact fun h => .inr ⟨hx.trans X3, h⟩
  have ltX : ∀ x : ℝ, x < p → rl L x ∈ G' → x < X := fun x hx h => by
    have h6 := hxG _ h
    rw [← X2] at h6
    exact (mono.lt_iff_lt hx X3).1 h6
  have comp : ∀ x ∉ Icc (p : ℝ) Q, (h' ∘ L) (realPt x) = h' (realPt (rl L x)) := fun x hx => by
    show h' (L _) = _
    rw [rl_spec IL hx]
  have XG : X ∉ G := fun h => by
    rcases h with h | h
    · exact X1 h
    · have := hxG _ h.2; rw [X2] at this; exact lt_irrefl _ this
  -- the inverse of the real map
  set R := hTm.orderIsoOfSurjective T hTs with hR
  have RT : ∀ x, R.symm (T x) = x := fun x => R.symm_apply_apply x
  have TR : ∀ x, T (R.symm x) = x := fun x => R.apply_symm_apply x
  have R0 : R.symm 0 = 0 := by have := RT 0; rwa [T0] at this
  have mem : ∀ (S : Set ℝ) (x : ℝ), x ∈ R.symm '' S ↔ T x ∈ S := fun S x => by
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [TR]
    · exact fun h => ⟨_, h, RT x⟩
  have TG : ∀ x, T x ∈ G' ↔ x < X ∧ rl L x ∈ G' := fun x => by
    constructor
    · intro h
      have h6 : x < X := by
        by_contra h7
        have := hTm.monotone (not_lt.1 h7)
        rw [T1 le_rfl, X2] at this
        exact absurd (hxG _ h) (not_lt.2 this)
      exact ⟨h6, by rwa [T1 h6.le] at h⟩
    · rintro ⟨h, h6⟩; rwa [T1 h.le]
  have Tdp : ∀ z, T z ∈ dp h' → z < X ∧ z ∈ dp (h' ∘ L) := fun z hz => by
    have h6 : z < X := by
      by_contra h7
      have := hTm.monotone (not_lt.1 h7)
      rw [T1 le_rfl, X2] at this
      obtain ⟨y, hy⟩ := hr _ this
      exact realPt_not_half y (hy ▸ hz)
    refine ⟨h6, ?_⟩
    show (h' ∘ L) (realPt z) ∈ half
    rw [comp z fun h => absurd (h.1.trans_lt (h6.trans X3)) (lt_irrefl _), ← T1 h6.le]
    exact hz
  obtain ⟨n, hn⟩ := H.rg
  obtain ⟨m, hm⟩ := H.lf
  refine ⟨hh.comp eL, by show h' (L (pt 0)) = _; rw [IL.zero, hz0], fun x hx => ?_, ⟨n + 1, X, p, Q, X4, XG, X3, hpQ,
    fun x hx => ⟨fun h => ?_, .inl⟩, ?_, ?_⟩, ⟨m, ?_⟩, ?_, ?_, ⟨C, ?_, ?_, ?_⟩, ⟨E, E3, ?_, ?_⟩, fun v hv => ?_⟩
  · obtain ⟨h6, h7⟩ := off x hx
    obtain ⟨y, hy⟩ := H.real _ h7
    exact ⟨y, (comp x h6).trans hy⟩
  · rcases h with h | h
    · exact h
    · exact absurd (ltX x h.1 h.2) (not_lt.2 hx.le)
  · obtain ⟨z, hz, h6⟩ := incl_deep IL
    exact ⟨z, hh.up h6, X3.trans_le hz.1⟩
  · refine (hn.image R.symm.strictMono R.symm.surjective R0).congr (fun x _ => ?_) fun z _ hz => ?_
    · rw [mem, TG]
      exact ⟨fun h => ⟨h.2, (inG x h.2).1 h.1⟩, fun h => ⟨(inG x h.1).2 h.2, h.1⟩⟩
    · rw [mem] at hz
      exact ⟨(Tdp z hz).2, (Tdp z hz).1⟩
  · have hT' : StrictMono fun x => -R.symm (-x) := fun x y hxy => neg_lt_neg (R.symm.strictMono (neg_lt_neg hxy))
    have hs' : Function.Surjective fun x => -R.symm (-x) := fun y => by
      obtain ⟨x, hx⟩ := R.symm.surjective (-y)
      exact ⟨-x, by simp [hx]⟩
    have mem' : ∀ (S : Set ℝ) (x : ℝ), x ∈ (fun x => -R.symm (-x)) '' ng S ↔ T (-x) ∈ S := fun S x => by
      constructor
      · rintro ⟨y, hy, rfl⟩; simp only [neg_neg]; rw [TR]; exact hy
      · exact fun h => ⟨-T (-x), by simpa [ng] using h, by simp [RT]⟩
    refine (Rgn.image hT' hs' (by simp [R0]) hm).congr (fun x hx => ?_) fun z _ hz => ?_
    · rw [mem', TG]
      have hx' : -x ≤ X := by linarith
      constructor
      · intro h
        have h6 : -x < X := lt_of_le_of_ne hx' fun e => XG (e ▸ h)
        exact ⟨h6, (inG _ h6).1 h⟩
      · exact fun h => (inG _ h.1).2 h.2
    · rw [mem'] at hz
      exact (Tdp _ hz).2
  · rintro x hx ⟨z, hz, e⟩
    rcases hx with hx | hx
    · exact H.miss x hx ⟨L z, eL.maps hz, e⟩
    · obtain ⟨y, hy1, hy2⟩ := onto x ((h1.trans h2).trans_le (hJ₂ hx).1).le
      have h6 : L z = realPt y := hh.inj (eL.maps hz) (realPt_mem y) (by rw [real_rl (hr y hy1), hy2]; exact e)
      refine hgap y ⟨?_, ?_⟩ ⟨z, hz, h6⟩
      · refine p2.trans_le ((hs.le_iff_le a3 hy1).1 ?_); rw [a4, hy2]; exact (hJ₂ hx).1
      · refine lt_of_le_of_lt ((hs.le_iff_le hy1 b1).1 ?_) q1; rw [b2, hy2]; exact (hJ₂ hx).2
  · intro y hy
    obtain ⟨z, hz, e⟩ := H.cov hy
    replace e : h' z = y := e
    obtain ⟨x, hx, e'⟩ := cv z (.inl ⟨hz.1, by rw [mem_preimage, e]; exact hy⟩)
    refine ⟨x, ⟨hx.1, ?_⟩, by show h' (L x) = y; rw [e', e]⟩
    rintro ⟨r, hr', rfl⟩
    have h6 : r ∉ Icc (p : ℝ) Q := fun h => hx.2 ⟨r, h, rfl⟩
    rcases hr' with hr' | hr'
    · exact h6 hr'
    · exact hz.2 ⟨_, hr'.2, by rw [← e', rl_spec IL h6]⟩
  · linarith
  · refine (comp C C1).trans ?_
    rw [C2, real_rl (hr c₁ c1), c2]
  · rintro y (hy | hy)
    · exact hy.2.trans_lt C3
    · exact hy.1.trans (hpQ.trans C3)
  · refine (comp E E1).trans ?_
    rw [E2, hdd]
  · rintro y (hy | hy)
    · exact lt_of_le_of_lt E3 (hp0.trans_le hy.1)
    · refine (mono.lt_iff_lt (lt_of_le_of_lt E3 hp0) hy.1).1 ?_
      rw [E2]; exact hdG _ hy.2
  · obtain ⟨u', u1, u2⟩ := H.wrd v hv
    obtain ⟨u, u3, u4⟩ := pull_word IL u1
    refine ⟨u, u3, fun e r hr' he => ?_⟩
    obtain ⟨h6, h7⟩ := off _ he
    have h8 := u4 e r hr' h6
    rcases hr'.eq_or_lt with h9 | h9
    · rw [← h9] at h8 ⊢
      rw [mul_zero, N6_4Fin.rl_zero IL, abs_zero] at h8
      rw [mul_zero, rl_of (y := 0) (by show h' (L (realPt 0)) = _; rw [N7_3Fin.realPt_zero, IL.zero, hz0]), abs_zero, ← h8]
      have := u2 e 0 le_rfl (by rw [mul_zero]; rw [← h9, mul_zero, N6_4Fin.rl_zero IL] at h7; exact h7)
      rwa [mul_zero, rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact H.zero), abs_zero] at this
    · have h10 : rl L (e.sign * r) = e.sign * |rl L (e.sign * r)| := Emb.side eL IL.zero hr' (rl_spec IL h6)
      have h11 := u2 e |rl L (e.sign * r)| (abs_nonneg _) (by rw [← h10]; exact h7)
      rw [← h10] at h11
      rw [← h8, ← h11]
      congr 2
      have h12 : (lst t (p, q, s)).1 (realPt (e.sign * r)) = t.1 (realPt (rl L (e.sign * r))) := comp _ h6
      unfold rl at h12 ⊢
      rw [h12]

end IGBlueprint.Lib.N77_3Fin.Sup
