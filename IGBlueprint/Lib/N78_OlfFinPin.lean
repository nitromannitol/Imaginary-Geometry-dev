import IGBlueprint.Lib.N78_OlfFinCmp
import IGBlueprint.Lib.N77_2FinTai

/-!
# Order of lifts (78.1): the second line before a contact

`f` a line below its next translate, `k` the line between them. If `k x₀ = f t₁ = deck 1 (f t₂)`, then `k` before `x₀` stays in the fill of `exp f` up to
the larger of the two times (`before_contact`). The next translate up to the contact, continued by `f`, is a line `L`. Off the common later part it has the sides of
`deck 1 ∘ f`, off the common earlier part those of `f`; a point of `k` in the open gap and in the exterior would be on both sides of `L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin

variable {f g k : ℝ → ℂ}

/-- `g` up to time `t₂`, then `f` from time `t₁`. -/
def splice (g f : ℝ → ℂ) (t₂ t₁ : ℝ) (t : ℝ) : ℂ := if t ≤ t₁ then g (t - t₁ + t₂) else f t

theorem splice_line (hf : ProperLine f) (hg : ProperLine g) {t₁ t₂ : ℝ} (e : f t₁ = g t₂) (hd : ∀ t > t₁, ∀ s ≤ t₂, f t ≠ g s) :
    ProperLine (splice g f t₂ t₁) := by
  have hi : ∀ {a b : ℝ}, a ≤ t₁ → ¬ b ≤ t₁ → g (a - t₁ + t₂) ≠ f b := fun ha hb h => hd _ (not_le.1 hb) _ (by linarith) h.symm
  refine ⟨?_, fun a b h => ?_, ?_, ?_⟩
  · refine Continuous.if_le (hg.cont.comp (by fun_prop)) hf.cont continuous_id continuous_const fun t ht => ?_
    rw [show t = t₁ from ht, sub_self, zero_add, e]
  · unfold splice at h
    split_ifs at h with h1 h2 h2
    · linarith [hg.inj h]
    · exact absurd h (hi h1 h2)
    · exact absurd h.symm (hi h2 h1)
    · exact hf.inj h
  · have h1 : Tendsto (fun t : ℝ => t - t₁ + t₂) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ (-t₁) tendsto_id)
    refine (hg.lo.comp h1).congr' ?_
    filter_upwards [eventually_le_atBot t₁] with t ht
    simp only [Function.comp, splice, ite_eq_left ht]
  · refine hf.hi.congr' ?_
    filter_upwards [eventually_gt_atTop t₁] with t ht
    simp only [Function.comp, splice, ite_eq_right (not_le.2 ht)]

theorem tails_closed (hf : ProperLine f) (t : ℝ) : IsClosed (f '' Iic t) ∧ IsClosed (f '' Ici t) :=
  ⟨proper_map hf _ isClosed_Iic, proper_map hf _ isClosed_Ici⟩

/-- A connected set in an open set off the two parts is in one component. -/
theorem compare_id (hf : ProperLine f) (hg : ProperLine g) {S T : Set ℂ} (hT : IsOpen T) (hS : IsPreconnected S) (hST : S ⊆ T)
    (off : ∀ w ∈ T, w ∉ range f → w ∉ range g) (loc : ∀ t, f t ∈ T → Same id f g t) {w₀ w : ℂ} (h0 : w₀ ∈ S) (h0f : w₀ ∉ range f)
    (h : w₀ ∈ upSet f ↔ w₀ ∈ upSet g) (hw : w ∈ S) (hwf : w ∉ range f) : w ∈ upSet f ↔ w ∈ upSet g := by
  have hsub := hS.subset_connectedComponentIn h0 hST
  exact compare (Λ := id) hT.connectedComponentIn isPreconnected_connectedComponentIn differentiableOn_id (injOn_id _) hf hg
    (fun w hw => off w (connectedComponentIn_subset _ _ hw)) (fun t ht => loc t (connectedComponentIn_subset _ _ ht)) (hsub h0) h0f h (hsub hw) hwf

/-- A point high above two lines. -/
theorem exists_high (hf : ProperLine f) (hg : ProperLine g) (x : ℝ) : ∃ y : ℝ, (x : ℂ) + y * Complex.I ∈ upSet f ∧ (x : ℂ) + y * Complex.I ∈ upSet g := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound x x
  obtain ⟨K, hK⟩ := hg.exists_im_bound x x
  have aux : ∀ {l : ℝ → ℂ} {B : ℝ}, ProperLine l → (∀ t, (l t).re ∈ Icc x x → |(l t).im| < B) → B ≤ max H K → (x : ℂ) + (max H K : ℝ) * Complex.I ∈ upSet l := by
    intro l B hl hB hle
    refine hl.mem_upSet_of_ray fun t ht ⟨s, hs⟩ => ?_
    have h1 := hB s (by rw [hs]; simp)
    rw [hs] at h1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h1
    linarith [le_abs_self (max H K + t)]
  exact ⟨max H K, aux hf hH (le_max_left _ _), aux hg hK (le_max_right _ _)⟩

theorem exists_low (hf : ProperLine f) (hg : ProperLine g) (x : ℝ) : ∃ y : ℝ, (x : ℂ) + y * Complex.I ∈ downSet f ∧ (x : ℂ) + y * Complex.I ∈ downSet g := by
  obtain ⟨y, h1, h2⟩ := exists_high (proper_ngl hf) (proper_ngl hg) (-x)
  rw [up_ngl] at h1 h2
  exact ⟨-y, by convert h1 using 1; push_cast; ring, by convert h2 using 1; push_cast; ring⟩

theorem mem_up_of (hf : ProperLine f) {z : ℂ} (h1 : z ∉ range f) (h2 : z ∉ downSet f) : z ∈ upSet f := by
  have : z ∈ upSet f ∪ downSet f := by rw [hf.sides.2.2.2.1]; exact h1
  exact this.resolve_right h2

/-- **The two lines and the splice.** Early points of `k` below the next translate cannot be joined far to the right off the past. -/
theorem no_escape (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k) (hb : Below f g) (lo : Below f k) (up : Below k g) {x₀ t₁ t₂ : ℝ} (e1 : k x₀ = f t₁) (e2 : k x₀ = g t₂)
    {y : ℝ} (hy : y < x₀) (h1 : k y ∈ upSet f) (h2 : k y ∈ downSet g) {C : Set ℂ} (hC : IsPreconnected C) (hyC : k y ∈ C) {R : ℝ}
    (hR : ∀ w ∈ C, w ∉ f '' Iic t₁ ∧ w ∉ g '' Iic t₂) (hfar : {w : ℂ | R < w.re} ⊆ C) : False := by
  have hd : ∀ t > t₁, ∀ s ≤ t₂, f t ≠ g s := fun t ht s hs h =>
    absurd (contact_order hf hg hb (e1.symm.trans e2) h ht) (not_lt.2 hs)
  set L := splice g f t₂ t₁ with hL
  have pL : ProperLine L := splice_line hf hg (e1.symm.trans e2) hd
  have rL : ∀ w ∈ range L, w ∈ g '' Iic t₂ ∨ w ∈ f '' Ici t₁ := by
    rintro _ ⟨t, rfl⟩
    by_cases h : t ≤ t₁
    · exact Or.inl ⟨t - t₁ + t₂, by simp only [mem_Iic]; linarith, by simp only [hL, splice, ite_eq_left h]⟩
    · exact Or.inr ⟨t, (not_le.1 h).le, by simp only [hL, splice, ite_eq_right h]⟩
  -- the later part
  have a1 : k y ∈ upSet L := by
    set T : Set ℂ := (f '' Iic t₁)ᶜ ∩ (g '' Iic t₂)ᶜ with hT
    have oT : IsOpen T := (tails_closed hf t₁).1.isOpen_compl.inter (tails_closed hg t₂).1.isOpen_compl
    obtain ⟨v, hv1, hv2⟩ := exists_high hf pL (R + 1)
    have hv : ((R + 1 : ℝ) : ℂ) + v * Complex.I ∈ C := hfar (by simp)
    refine (compare_id hf pL oT hC (fun w hw => hR w hw) (fun w hw hwf hc => ?_) (fun t ht => ⟨OrderIso.refl ℝ, ?_⟩) hv (not_range_up hf hv1)
      (iff_of_true hv1 hv2) hyC (not_range_up hf h1)).1 h1
    · rcases rL w hc with h | ⟨s, -, h⟩
      · exact hw.2 h
      · exact hwf ⟨s, h⟩
    · have ht1 : t₁ < t := by
        by_contra hn; exact ht.1 ⟨t, not_lt.1 hn, rfl⟩
      filter_upwards [lt_mem_nhds ht1] with s hs
      show L s = f s
      simp only [hL, splice, ite_eq_right (not_le.2 hs)]
  -- the earlier part
  have a2 : k y ∉ upSet L := by
    set T : Set ℂ := (f '' Ici t₁)ᶜ ∩ (g '' Ici t₂)ᶜ with hT
    have oT : IsOpen T := (tails_closed hf t₁).2.isOpen_compl.inter (tails_closed hg t₂).2.isOpen_compl
    -- far to the left there is nothing of the later parts
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, ∀ w : ℂ, w.re ≤ Q → w ∈ T := by
      have aux : ∀ {l : ℝ → ℂ} (t : ℝ), ProperLine l → ∃ Q : ℝ, ∀ s ≥ t, Q < (l s).re := fun {l} t hl => by
        obtain ⟨M, hM⟩ := (hl.hi.eventually_gt_atTop 0).exists_forall_of_atTop
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := t) (b := max t M)).exists_bound_of_continuousOn (Complex.continuous_re.comp hl.cont).continuousOn
        refine ⟨min (-B - 1) 0 - 1, fun s hs => ?_⟩
        rcases le_total s (max t M) with h | h
        · have := (abs_le.1 (hB s ⟨hs, h⟩)).1
          simp only [Function.comp] at this
          linarith [min_le_left (-B - 1) 0]
        · have := hM s ((le_max_right _ _).trans h)
          simp only [Function.comp] at this
          linarith [min_le_right (-B - 1) 0]
      obtain ⟨Q1, h1⟩ := aux t₁ hf
      obtain ⟨Q2, h2⟩ := aux t₂ hg
      refine ⟨min Q1 Q2, fun w hw => ⟨?_, ?_⟩⟩
      · rintro ⟨s, hs, rfl⟩; exact absurd (h1 s hs) (not_lt.2 (hw.trans (min_le_left _ _)))
      · rintro ⟨s, hs, rfl⟩; exact absurd (h2 s hs) (not_lt.2 (hw.trans (min_le_right _ _)))
    obtain ⟨M, hM⟩ := (hk.lo.eventually_le_atBot Q).exists_forall_of_atBot
    have hJ : IsPreconnected (k '' Iio x₀ ∪ {w : ℂ | w.re ≤ Q}) := by
      refine IsPreconnected.union (k (min M (x₀ - 1))) ⟨_, ?_, rfl⟩ (hM _ (min_le_left _ _)) (isPreconnected_Iio.image _ hk.cont.continuousOn) ?_
      · exact (min_le_right _ _).trans_lt (sub_one_lt x₀)
      · exact (convex_halfSpace_re_le Q).isPreconnected
    have hJT : k '' Iio x₀ ∪ {w : ℂ | w.re ≤ Q} ⊆ T := by
      rintro w (⟨s, hs, rfl⟩ | hw)
      · refine ⟨?_, ?_⟩
        · rintro ⟨u, hu, h⟩
          have := contact_order hf hk lo (x := u) (y := t₁) (x' := s) (y' := x₀) h e1.symm
          rcases (show t₁ ≤ u from hu).eq_or_lt with h3 | h3
          · subst h3; exact hs.ne (hk.inj (h.symm.trans e1.symm))
          · exact absurd (contact_order hf hk lo e1.symm h h3) (not_lt.2 (le_of_lt hs))
        · rintro ⟨u, hu, h⟩
          exact absurd (contact_order hk hg up h.symm e2 hs) (not_lt.2 hu)
      · exact hQ w hw
    obtain ⟨v, hv1, hv2⟩ := exists_high hg pL Q
    refine fun hc => disjoint_left.1 hg.sides.2.2.1 ((compare_id hg pL oT hJ hJT (fun w hw hwg hc => ?_) (fun t ht => ?_) (Or.inr (by simp))
      (not_range_up hg hv1) (iff_of_true hv1 hv2) (Or.inl ⟨y, hy, rfl⟩) (not_range_down hg h2)).2 hc) h2
    · rcases rL w hc with ⟨s, -, h⟩ | h
      · exact hwg ⟨s, h⟩
      · exact hw.1 h
    · have ht1 : t < t₂ := by
        by_contra hn; exact ht.2 ⟨t, not_lt.1 hn, rfl⟩
      refine ⟨OrderIso.addRight (t₁ - t₂), ?_⟩
      filter_upwards [gt_mem_nhds ht1] with s hs
      show L (s + (t₁ - t₂)) = g s
      simp only [hL, splice]
      rw [ite_eq_left (by linarith)]
      congr 1; ring
  exact a2 a1

/-- From a lift of a point of the exterior one gets far to the right off the past. -/
theorem exterior_lift (hc : Cuts f) {T : ℝ} {z : ℂ} (hz : pt (Complex.exp z) ∈ Ex (Complex.exp ∘ f) T) :
    ∃ C : Set ℂ, ∃ R : ℝ, IsPreconnected C ∧ z ∈ C ∧ {w : ℂ | R < w.re} ⊆ C ∧ ∀ w ∈ C, Complex.exp w ∉ seg (Complex.exp ∘ f) T := by
  set γ := Complex.exp ∘ f with hγ
  have oE := isOpen_ex hc.gcont hc.gzero T
  obtain ⟨B, -, hB⟩ := (hasBasis_cobounded_norm.eventually_iff).1 (far_ex hc.gcont hc.gzero T)
  have hfar : ∀ w : ℂ, max B 1 ≤ ‖w‖ → pt w ∈ Ex γ T := fun w hw => @hB w ((le_max_left _ _).trans hw)
  set R : ℝ := Real.log (max B 1) with hR
  have hfar' : ∀ w : ℂ, R < w.re → pt (Complex.exp w) ∈ Ex γ T := fun w hw => hfar _ (by
    rw [Complex.norm_exp, ← Real.exp_log (show (0:ℝ) < max B 1 from lt_max_of_lt_right one_pos)]
    exact Real.exp_le_exp.2 hw.le)
  set V : Set ℂ := {w | pt (Complex.exp w) ∈ Ex γ T} with hV
  have ce : Continuous fun w : ℂ => pt (Complex.exp w) := OnePoint.continuous_coe.comp Complex.continuous_exp
  have oV : IsOpen V := oE.preimage ce
  have hsh : ∀ (n : ℤ) (w : ℂ), w ∈ V → deck n w ∈ V := fun n w hw => by
    show pt (Complex.exp (deck n w)) ∈ Ex γ T
    rw [N29_5Fin.exp_deck]; exact hw
  set C₀ := connectedComponentIn V z with hC₀
  have oC : IsOpen C₀ := oV.connectedComponentIn
  have hsub : C₀ ⊆ V := connectedComponentIn_subset _ _
  have zC : z ∈ C₀ := mem_connectedComponentIn hz
  -- the component goes far to the right
  obtain ⟨c, hc1, hc2⟩ : ∃ c ∈ C₀, R < c.re := by
    by_contra! hno
    have oW : IsOpen ((fun w : ℂ => pt (Complex.exp w)) '' C₀) := by
      have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ oC)
      rwa [image_image] at h1
    have hEW : Ex γ T ⊆ (fun w : ℂ => pt (Complex.exp w)) '' C₀ := by
      refine (isPreconnected_connectedComponentIn : IsPreconnected (Ex γ T)).subset_of_closure_inter_subset oW ⟨_, hz, z, zC, rfl⟩ ?_
      rintro q ⟨hq, hqE⟩
      have hcl : closure ((fun w : ℂ => pt (Complex.exp w)) '' C₀) ⊆ pt '' closedBall 0 (Real.exp R) := by
        refine closure_minimal ?_ ((isCompact_closedBall _ _).image pt_cont).isClosed
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨_, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, Complex.norm_exp]
        exact Real.exp_le_exp.2 (hno w hw)
      obtain ⟨q', -, rfl⟩ := hcl hq
      have hq0 : q' ≠ 0 := fun h => not_mem_of_ex hqE (h ▸ mem_insert _ _)
      obtain ⟨v, rfl⟩ : ∃ v, Complex.exp v = q' := ⟨_, Complex.exp_log hq0⟩
      have hvV : v ∈ V := hqE
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oV v hvV
      have oN : IsOpen ((fun w : ℂ => pt (Complex.exp w)) '' ball v ε) := by
        have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ (isOpen_ball (x := v) (ε := ε)))
        rwa [image_image] at h1
      obtain ⟨_, ⟨n, hn, rfl⟩, c, hc, e⟩ := mem_closure_iff.1 hq _ oN ⟨v, mem_ball_self hε, rfl⟩
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e)
      have hj' : c = deck j n := by rw [hj]; unfold deck fullTurn; push_cast; ring
      have h2 : deck j '' ball v ε ⊆ C₀ := by
        refine (((convex_ball v ε).isPreconnected.image (deck j) (by unfold deck; fun_prop)).subset_connectedComponentIn ⟨n, hn, hj'.symm⟩ ?_).trans
          (connectedComponentIn_eq hc).symm.subset
        rintro _ ⟨w, hw, rfl⟩; exact hsh j w (hb hw)
      exact ⟨deck j v, h2 ⟨v, mem_ball_self hε, rfl⟩, by simp only [N29_5Fin.exp_deck]⟩
    obtain ⟨w, -, h⟩ := hEW (N21_3.pole_mem_unboundedComp _)
    exact OnePoint.coe_ne_infty _ h
  refine ⟨C₀ ∪ {w | R < w.re}, R, IsPreconnected.union c hc1 hc2 isPreconnected_connectedComponentIn (convex_halfSpace_re_gt R).isPreconnected,
    Or.inl zC, subset_union_right, ?_⟩
  rintro w (hw | hw)
  · exact not_mem_of_ex (hsub hw)
  · exact not_mem_of_ex (hfar' w hw)

/-- **Before the contact the second line is in the fill of the past.** -/
theorem before_contact (h : Mid f k) {x₀ t₁ t₂ T : ℝ} (e1 : k x₀ = f t₁) (e2 : k x₀ = deck 1 (f t₂)) (h1 : t₁ ≤ T) (h2 : t₂ ≤ T) {y : ℝ} (hy : y ≤ x₀) :
    pt (Complex.exp (k y)) ∉ Ex (Complex.exp ∘ f) T := by
  intro hE
  have hf := h.cf.line
  have hk := h.ck.line
  have hcont : Continuous fun y => pt (Complex.exp (k y)) := pt_cont.comp (Complex.continuous_exp.comp hk.cont)
  have hy' : y < x₀ := lt_of_le_of_ne hy fun e => by
    subst e
    exact not_mem_of_ex hE (exp_mem_seg.2 ⟨0, t₁, h1, by rw [e1]; simp [deck]⟩)
  have hN := (isOpen_ex h.cf.gcont h.cf.gzero T).preimage hcont
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hN.inter isOpen_Iio) y ⟨hE, hy'⟩
  obtain ⟨u, hu, hug⟩ := h.dense (show y < y + ε by linarith)
  obtain ⟨hu1, hu2⟩ := hb (show u ∈ ball y ε by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], hu.2⟩)
  obtain ⟨C, R, c1, c2, c3, c4⟩ := exterior_lift h.cf hu1
  refine no_escape hf (proper_deck hf 1) hk h.cf.below h.lo h.up e1 e2 hu2 hug.1 hug.2 c1 c2 (fun w hw => ⟨?_, ?_⟩) c3
  · rintro ⟨s, hs, rfl⟩
    exact c4 _ hw (exp_mem_seg.2 ⟨0, s, le_trans hs h1, by simp [deck]⟩)
  · rintro ⟨s, hs, rfl⟩
    exact c4 _ hw (exp_mem_seg.2 ⟨1, s, le_trans hs h2, rfl⟩)

/-- Two visits of one point in the cylinder give a contact with the next translate, not later than they. -/
theorem exists_contact (h : Cuts f) {s t : ℝ} (hst : s ≠ t) (e : Complex.exp (f s) = Complex.exp (f t)) :
    ∃ t₁ t₂ : ℝ, t₁ ≤ max s t ∧ t₂ ≤ max s t ∧ f t₁ = deck 1 (f t₂) ∧ Complex.exp (f t₁) = Complex.exp (f t) := by
  have main : ∀ {s t : ℝ} {k : ℕ}, f t = deck (k + 1 : ℕ) (f s) → ∃ u ≤ max s t, f t = deck 1 (f u) := by
    intro s t k e
    rcases lt_trichotomy s t with hl | hl | hl
    · obtain ⟨u, hu, e'⟩ := h.next_lt k e hl
      exact ⟨u, hu.le.trans (le_max_right _ _), e'⟩
    · subst hl
      exact absurd (by rw [deck_zero_comp]; exact e : (deck 0 ∘ f) s = deck (k + 1 : ℕ) (f s)) (deck_ne (by push_cast; omega) _)
    · obtain ⟨u, eu⟩ := h.next (n := ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) e
      by_cases hus : u ≤ s
      · exact ⟨u, hus.trans (le_max_left _ _), eu⟩
      · exfalso
        push Not at hus
        obtain - | k := k
        · have := congrArg (deck (-1)) (eu.symm.trans (by simpa using e))
          rw [deck_cancel, deck_cancel] at this
          exact hus.ne' (h.line.inj this)
        · have ew : f u = deck (k + 1 : ℕ) (f s) := by
            have h2 := congrArg (deck (-1)) (eu.symm.trans e)
            rw [deck_cancel, deck_add] at h2
            rw [h2]; congr 1; push_cast; ring
          obtain ⟨v, hv, ev⟩ := h.next_lt k ew hus
          exact absurd (contact_order h.line (proper_deck h.line 1) h.below (x := t) (y := u) (x' := u) (y' := v) eu ev (hl.trans hus)) (not_lt.2 hv.le)
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hj' : f s = deck j (f t) := by rw [hj]; unfold deck fullTurn; push_cast; ring
  rcases lt_trichotomy j 0 with h0 | h0 | h0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -j = (k + 1 : ℕ) := ⟨(-j - 1).toNat, by push_cast; omega⟩
    have e2 : f t = deck (k + 1 : ℕ) (f s) := by rw [← hk, hj', deck_cancel]
    obtain ⟨u, hu, eu⟩ := main e2
    exact ⟨t, u, le_max_right _ _, hu, eu, rfl⟩
  · subst h0
    exact absurd (h.line.inj (by rw [hj']; simp [deck])) hst
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k + 1 : ℕ) := ⟨(j - 1).toNat, by push_cast; omega⟩
    obtain ⟨u, hu, eu⟩ := main hj'
    exact ⟨s, u, le_max_left _ _, by rwa [max_comm] at hu, eu, e⟩

end IGBlueprint.Lib.N78_OlfFin
