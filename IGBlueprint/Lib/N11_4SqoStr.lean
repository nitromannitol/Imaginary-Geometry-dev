import IGBlueprint.Lib.N11_4SqoOri
import IGBlueprint.Lib.N11_4SqoLan
import IGBlueprint.Lib.N11_4SqnRed

/-! # Node 11.4, `FitStep`: the rail of the gate `0` is the visible strand

At a boxed end the wall is a piece of the real ray. `strand_ex`: after a point of `N` a curve which ends in `C` has a strand. `same_strand`: two strands on one ray which run in the same
direction are the same: else `N` and `C` alternate on the line, and `C` holds an end of it. `vis`: so the strand under the rail of a gate is seen in the chart of the state. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqn
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

variable {N C : Set Sph} {a : Curve}

theorem strand_ex (hP : Pair N C) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hN : a.run s ∈ N) (hC : a.run 1 ∈ C) : ∃ t₀ t₁, s ≤ t₀ ∧ Str N C a t₀ t₁ := by
  have ac : ContinuousOn a.run (Icc 0 1) := N11_3Fin.run_cont a
  have c1 : IsCompact (Icc s 1 ∩ a.run ⁻¹' C) := isCompact_Icc.of_isClosed_subset ((ac.mono (Icc_subset_Icc hs le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc hP.cClosed) inter_subset_left
  obtain ⟨t₁, h1, m1⟩ := c1.exists_isLeast ⟨1, ⟨hs1, le_rfl⟩, hC⟩
  have c2 : IsCompact (Icc s t₁ ∩ a.run ⁻¹' N) :=
    isCompact_Icc.of_isClosed_subset ((ac.mono (Icc_subset_Icc hs h1.1.2)).preimage_isClosed_of_isClosed isClosed_Icc hP.nClosed) inter_subset_left
  obtain ⟨t₀, h0, m0⟩ := c2.exists_isGreatest ⟨s, ⟨le_rfl, h1.1.1⟩, hN⟩
  refine ⟨t₀, t₁, h0.1.1, hs.trans h0.1.1, lt_of_le_of_ne h0.1.2 fun e => disjoint_left.1 hP.disj h0.2 (e ▸ h1.2), h1.1.2, h0.2, h1.2, fun r hr k => ?_⟩
  rcases k with k | k
  · exact absurd (m0 ⟨⟨h0.1.1.trans hr.1.le, hr.2.le⟩, k⟩) (not_le.2 hr.1)
  · exact absurd (m1 ⟨⟨h0.1.1.trans hr.1.le, hr.2.le.trans h1.1.2⟩, k⟩) (not_le.2 hr.2)

theorem run_closed (a : Curve) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) : IsClosed (a.run '' Icc u v) :=
  (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont a).mono (Icc_subset_Icc hu hv))).isClosed

theorem run_conn (a : Curve) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) : IsPreconnected (a.run '' Icc u v) :=
  isPreconnected_Icc.image _ ((N11_3Fin.run_cont a).mono (Icc_subset_Icc hu hv))

/-- Two strands on one ray which run in the same direction have a common time. -/
theorem same_strand (hP : Pair N C) (ha : a.Simple) (hsub : a.trace ⊆ closure half) (hC : pt 0 ∈ C ∨ pole ∈ C) (s : Side) {s₀ s₁ t₀ t₁ : ℝ} (A : Str N C a s₀ s₁)
    (B : Str N C a t₀ t₁) {y : ℝ → ℝ} (hy : ∀ r ∈ Ioo s₀ s₁ ∪ Ioo t₀ t₁, 0 ≤ s.sign * y r ∧ a.run r = realPt (y r)) {r r' q q' : ℝ} (hr : r ∈ Ioo s₀ s₁) (hr' : r' ∈ Ioo s₀ s₁)
    (hrr : r < r') (hq : q ∈ Ioo t₀ t₁) (hq' : q' ∈ Ioo t₀ t₁) (hqq : q < q') (hdir : (y r < y r' ∧ y q < y q') ∨ (y r' < y r ∧ y q' < y q)) :
    s₀ = t₀ ∧ s₁ = t₁ := by
  have sI : Icc s₀ s₁ ⊆ Icc 0 1 := Icc_subset_Icc A.lo A.hi
  have tI : Icc t₀ t₁ ⊆ Icc 0 1 := Icc_subset_Icc B.lo B.hi
  by_cases hm : (Ioo s₀ s₁ ∩ Ioo t₀ t₁).Nonempty
  · obtain ⟨u, hu, hu'⟩ := hm
    have k1 : ¬ (t₀ < s₀) := fun h => B.off s₀ ⟨h, hu.1.trans hu'.2⟩ (Or.inl A.inN)
    have k2 : ¬ (s₀ < t₀) := fun h => A.off t₀ ⟨h, hu'.1.trans hu.2⟩ (Or.inl B.inN)
    have k3 : ¬ (s₁ < t₁) := fun h => B.off s₁ ⟨hu'.1.trans hu.2, h⟩ (Or.inr A.inC)
    have k4 : ¬ (t₁ < s₁) := fun h => A.off t₁ ⟨hu.1.trans hu'.2, h⟩ (Or.inr B.inC)
    exact ⟨le_antisymm (not_lt.1 k1) (not_lt.1 k2), le_antisymm (not_lt.1 k4) (not_lt.1 k3)⟩
  exfalso
  have dis : ∀ u ∈ Ioo s₀ s₁, ∀ v ∈ Ioo t₀ t₁, u ≠ v := fun u hu v hv e => hm ⟨u, hu, e ▸ hv⟩
  have inj : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → a.run u = a.run v → u = v := fun hu hv e => ha hu hv e
  -- positions of the two pieces are apart
  have yc : ContinuousOn y (Ioo s₀ s₁ ∪ Ioo t₀ t₁) := by
    have h : ContinuousOn (fun r => (value (a.run r)).re) (Ioo s₀ s₁ ∪ Ioo t₀ t₁) := Complex.continuous_re.comp_continuousOn
      (value_cont.comp ((N11_3Fin.run_cont a).mono (union_subset (Ioo_subset_Icc_self.trans sI) (Ioo_subset_Icc_self.trans tI))) fun r hr => by
        show a.run r ≠ pole; rw [(hy r hr).2]; exact real_fin _)
    refine h.congr fun r hr => ?_
    show y r = (value (a.run r)).re
    rw [(hy r hr).2]; rfl
  have i1 : Icc r r' ⊆ Ioo s₀ s₁ := fun u hu => ⟨hr.1.trans_le hu.1, hu.2.trans_lt hr'.2⟩
  have i2 : Icc q q' ⊆ Ioo t₀ t₁ := fun u hu => ⟨hq.1.trans_le hu.1, hu.2.trans_lt hq'.2⟩
  have apart : ∀ v, v ∈ uIcc (y r) (y r') → v ∉ uIcc (y q) (y q') := fun v h1 h2 => by
    rw [← uIcc_of_le hrr.le] at i1; rw [← uIcc_of_le hqq.le] at i2
    obtain ⟨u, hu, eu⟩ := intermediate_value_uIcc (yc.mono (i1.trans subset_union_left)) h1
    obtain ⟨u', hu', eu'⟩ := intermediate_value_uIcc (yc.mono (i2.trans subset_union_right)) h2
    refine dis u (i1 hu) u' (i2 hu') (inj (sI (Ioo_subset_Icc_self (i1 hu))) (tI (Ioo_subset_Icc_self (i2 hu'))) ?_)
    rw [(hy u (Or.inl (i1 hu))).2, (hy u' (Or.inr (i2 hu'))).2, eu, eu']
  -- the enlarged sets
  set M : Set Sph := (N ∪ a.run '' Icc s₀ r) ∪ a.run '' Icc t₀ q with hM
  set D : Set Sph := (C ∪ a.run '' Icc r' s₁) ∪ a.run '' Icc q' t₁ with hD
  have r0 : 0 ≤ r' := (A.lo.trans hr'.1.le)
  have q0 : 0 ≤ q' := (B.lo.trans hq'.1.le)
  have r1 : r ≤ 1 := hr.2.le.trans A.hi
  have q1 : q ≤ 1 := hq.2.le.trans B.hi
  have Mc : IsClosed M := (hP.nClosed.union (run_closed a A.lo r1)).union (run_closed a B.lo q1)
  have Mp : IsPreconnected M := (hP.nConn.union _ A.inN (mem_image_of_mem a.run (left_mem_Icc.2 hr.1.le)) (run_conn a A.lo r1)).union _ (Or.inl B.inN) (mem_image_of_mem a.run (left_mem_Icc.2 hq.1.le)) (run_conn a B.lo q1)
  have Dp : IsPreconnected D := (hP.cConn.union _ A.inC (mem_image_of_mem a.run (right_mem_Icc.2 hr'.2.le)) (run_conn a r0 A.hi)).union _ (Or.inl B.inC) (mem_image_of_mem a.run (right_mem_Icc.2 hq'.2.le)) (run_conn a q0 B.hi)
  have tr : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 1 → a.run '' Icc u v ⊆ closure half := fun hu hv => (image_mono (Icc_subset_Icc hu hv)).trans hsub
  have Ms : M ⊆ closure half := union_subset (union_subset hP.nSub (tr A.lo r1)) (tr B.lo q1)
  have Ds : D ⊆ closure half := union_subset (union_subset hP.cSub (tr r0 A.hi)) (tr q0 B.hi)
  -- the pieces before are off `C`, those after are off `N`
  have offC : ∀ {u₀ u₁ v w : ℝ}, Str N C a u₀ u₁ → v ∈ Ioo u₀ u₁ → w ∈ Icc u₀ v → a.run w ∉ C := fun {u₀ u₁ v w} S hv hw k => by
    rcases hw.1.eq_or_lt with h | h
    · exact disjoint_left.1 hP.disj S.inN (h ▸ k)
    · exact S.off w ⟨h, hw.2.trans_lt hv.2⟩ (Or.inr k)
  have offN : ∀ {u₀ u₁ v w : ℝ}, Str N C a u₀ u₁ → v ∈ Ioo u₀ u₁ → w ∈ Icc v u₁ → a.run w ∉ N := fun {u₀ u₁ v w} S hv hw k => by
    rcases hw.2.eq_or_lt with h | h
    · exact disjoint_left.1 hP.disj k (h ▸ S.inC)
    · exact S.off w ⟨hv.1.trans_le hw.1, h⟩ (Or.inl k)
  have sep : ∀ {u v : ℝ}, u ∈ Icc s₀ r ∪ Icc t₀ q → v ∈ Icc r' s₁ ∪ Icc q' t₁ → a.run u ≠ a.run v := by
    intro u v hu hv e
    have hu1 : u ∈ Icc (0 : ℝ) 1 := hu.elim (fun h => ⟨A.lo.trans h.1, h.2.trans r1⟩) fun h => ⟨B.lo.trans h.1, h.2.trans q1⟩
    have hv1 : v ∈ Icc (0 : ℝ) 1 := hv.elim (fun h => ⟨r0.trans h.1, h.2.trans A.hi⟩) fun h => ⟨q0.trans h.1, h.2.trans B.hi⟩
    have e' := inj hu1 hv1 e
    subst e'
    have offu : a.run u ∉ C := hu.elim (offC A hr) (offC B hq)
    have offu' : a.run u ∉ N := hv.elim (offN A hr') (offN B hq')
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · linarith [hu.2, hv.1]
    · exact dis u ⟨lt_of_le_of_ne hu.1 fun h => offu' (h ▸ A.inN), hu.2.trans_lt hr.2⟩ u ⟨hq'.1.trans_le hv.1, lt_of_le_of_ne hv.2 fun h => offu (h ▸ B.inC)⟩ rfl
    · exact dis u ⟨hr'.1.trans_le hv.1, lt_of_le_of_ne hv.2 fun h => offu (h ▸ A.inC)⟩ u ⟨lt_of_le_of_ne hu.1 fun h => offu' (h ▸ B.inN), hu.2.trans_lt hq.2⟩ rfl
    · linarith [hu.2, hv.1]
  have dMD : Disjoint D M := disjoint_left.2 (by
    rintro p hp hp'
    rcases hp with (hp | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · rcases hp' with (hp' | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
      exacts [disjoint_left.1 hP.disj hp' hp, offC A hr hu hp, offC B hq hu hp]
    · rcases hp' with (hp' | ⟨u, hu, e⟩) | ⟨u, hu, e⟩
      exacts [offN A hr' hv hp', sep (Or.inl hu) (Or.inl hv) e, sep (Or.inr hu) (Or.inl hv) e]
    · rcases hp' with (hp' | ⟨u, hu, e⟩) | ⟨u, hu, e⟩
      exacts [offN B hq' hv hp', sep (Or.inl hu) (Or.inr hv) e, sep (Or.inr hu) (Or.inr hv) e])
  -- a point of `D` between two of `M`
  have link : ∀ {u v w : ℝ}, u ∈ Ioo s₀ s₁ ∪ Ioo t₀ t₁ → w ∈ Ioo s₀ s₁ ∪ Ioo t₀ t₁ → a.run u ∈ M → a.run w ∈ M → realPt v ∈ D → y u < v → v < y w → False := by
    intro u v w hu hw mu mw mv h1 h2
    rw [(hy u hu).2] at mu
    rw [(hy w hw).2] at mw
    rcases hC with h0 | hp
    · have n0 : ∀ {x : ℝ}, realPt x ∈ M → x ≠ 0 := fun h e => disjoint_left.1 dMD (Or.inl (Or.inl h0)) (by rw [e, realPt_zero] at h; exact h)
      refine gap Mc Mp Ms Dp Ds dMD h1 h2 ?_ mu mw mv (Or.inl (Or.inl (Or.inl h0)))
      rcases side_cases s 1 with e | e <;> rw [mul_one] at e
      · have := (hy u hu).1; rw [e, one_mul] at this
        exact Or.inl (lt_of_le_of_ne this (n0 mu).symm)
      · have := (hy w hw).1; rw [e] at this
        exact Or.inr (lt_of_le_of_ne (by linarith) (n0 mw))
    · exact unlink Mc Mp Ms Dp Ds dMD h1 h2 mu mw mv (Or.inl (Or.inl hp))
  have Mr : a.run r ∈ M := Or.inl (Or.inr ⟨r, ⟨hr.1.le, le_rfl⟩, rfl⟩)
  have Mq : a.run q ∈ M := Or.inr ⟨q, ⟨hq.1.le, le_rfl⟩, rfl⟩
  have Dr : realPt (y r') ∈ D := (hy r' (Or.inl hr')).2 ▸ Or.inl (Or.inr ⟨r', ⟨le_rfl, hr'.2.le⟩, rfl⟩)
  have Dq : realPt (y q') ∈ D := (hy q' (Or.inr hq')).2 ▸ Or.inr ⟨q', ⟨le_rfl, hq'.2.le⟩, rfl⟩
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [uIcc_of_le h1.le, uIcc_of_le h2.le] at apart
    rcases lt_or_ge (y r') (y q) with k | k
    · exact link (Or.inl hr) (Or.inr hq) Mr Mq Dr h1 k
    · rcases lt_or_ge (y q') (y r) with k' | k'
      · exact link (Or.inr hq) (Or.inl hr) Mq Mr Dq h2 k'
      · exact apart (max (y r) (y q)) ⟨le_max_left _ _, max_le h1.le k⟩ ⟨le_max_right _ _, max_le k' h2.le⟩
  · rw [uIcc_of_ge h1.le, uIcc_of_ge h2.le] at apart
    rcases lt_or_ge (y r) (y q') with k | k
    · exact link (Or.inl hr) (Or.inr hq) Mr Mq Dq k h2
    · rcases lt_or_ge (y q) (y r') with k' | k'
      · exact link (Or.inr hq) (Or.inl hr) Mq Mr Dr k' h1
      · exact apart (max (y r') (y q')) ⟨le_max_left _ _, max_le h1.le k⟩ ⟨le_max_right _ _, max_le k' h2.le⟩

/-- **The strand under the rail is seen.** `b = true` stands for the upper rail; then the visible bank runs along the line of the chart. -/
theorem vis (hP : Pair N C) (ha : a.Simple) (hsub : a.trace ⊆ closure half) (hC : pt 0 ∈ C ∨ pole ∈ C) (s : Side)
    (ray : ∀ r ∈ Icc (0 : ℝ) 1, a.run r ∉ N ∪ C → ∃ y : ℝ, 0 ≤ s.sign * y ∧ a.run r = realPt y) {φ : SphereMap} {U : Region} (hφ : Extended φ half U) (hU : U ⊆ half)
    {b : Bool} {s₁ : ℝ} {ρ : ℝ → ℝ} (P : See φ a b s₁ ρ) (aN : a.run s₁ ∈ N) (aC : a.run 1 ∈ C) {g : ℂ → Sph} (gc : ContinuousOn g long) (gi : InjOn g long)
    (gh : ∀ p ∈ N11_4Scw.inner, g p ∈ half) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) (hd : DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) (strp e)) {u₀ u₁ : ℝ}
    (A : Str N C a u₀ u₁) {α : ℝ → ℝ} (αm : StrictAntiOn α (Icc (-4) 4)) (αu : MapsTo α (Icc (-4) 4) (Ioo u₀ u₁)) (αg : ∀ x ∈ Icc (-4 : ℝ) 4, g (rl b x) = a.run (α x)) :
    ∀ x ∈ Icc (-4 : ℝ) 4, α x ∈ Icc s₁ 1 := by
  obtain ⟨t₀, t₁, ht, B⟩ := strand_ex hP P.mem.1 P.mem.2.le aN aC
  choose! y hy using ray
  have hyA : ∀ r ∈ Ioo u₀ u₁, 0 ≤ s.sign * y r ∧ a.run r = realPt (y r) := fun r hr => hy r ⟨A.lo.trans hr.1.le, hr.2.le.trans A.hi⟩ (A.off r hr)
  have hyB : ∀ r ∈ Ioo t₀ t₁, 0 ≤ s.sign * y r ∧ a.run r = realPt (y r) := fun r hr => hy r ⟨B.lo.trans hr.1.le, hr.2.le.trans B.hi⟩ (B.off r hr)
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m1 : (1 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  -- the direction of the rail
  have d1 : if b then y (α 1) < y (α 0) else y (α 0) < y (α 1) := by
    cases b
    · exact low_mono (p := fun x => y (α x)) gc gi gh (fun x hx => (αg x hx).trans (hyA _ (αu hx)).2) he hd m0 m1 one_pos
    · exact up_anti (q := fun x => y (α x)) gc gi gh (fun x hx => (αg x hx).trans (hyA _ (αu hx)).2) he hd m0 m1 one_pos
  -- the direction of the visible strand
  have tI : Icc t₀ t₁ ⊆ Icc s₁ 1 := Icc_subset_Icc ht B.hi
  have d2 : if b then StrictMonoOn y (Ioo t₀ t₁) else StrictAntiOn y (Ioo t₀ t₁) := by
    have ρc := P.cont.mono tI
    have pm := P.mono
    have yi : InjOn y (Ioo t₀ t₁) := fun u hu v hv k =>
      ha (P.sub (tI (Ioo_subset_Icc_self hu))) (P.sub (tI (Ioo_subset_Icc_self hv))) (by rw [(hyB u hu).2, (hyB v hv).2, k])
    have ends : t₀ ∈ Icc t₀ t₁ ∧ t₁ ∈ Icc t₀ t₁ := ⟨⟨le_rfl, B.lt.le⟩, ⟨B.lt.le, le_rfl⟩⟩
    cases b
    · have pm : StrictAntiOn ρ (Icc t₀ t₁) := pm.mono tI
      have ex : ∀ v ∈ Ioo (ρ t₁) (ρ t₀), ∃ r ∈ Ioo t₀ t₁, ρ r = v := fun v hv => intermediate_value_Ioo' B.lt.le ρc hv
      choose! ζ z1 z2 using ex
      have rm : ∀ r ∈ Ioo t₀ t₁, ρ r ∈ Ioo (ρ t₁) (ρ t₀) := fun r hr => ⟨pm (Ioo_subset_Icc_self hr) ends.2 hr.2, pm ends.1 (Ioo_subset_Icc_self hr) hr.1⟩
      have zr : ∀ r ∈ Ioo t₀ t₁, ζ (ρ r) = r := fun r hr => pm.injOn (Ioo_subset_Icc_self (z1 _ (rm r hr))) (Ioo_subset_Icc_self hr) (z2 _ (rm r hr))
      have key := line_mono hφ hU (pm ends.1 ends.2 B.lt) (ξ := fun v => y (ζ v))
        (fun v hv w hw k => by rw [← z2 v hv, ← z2 w hw, yi (z1 v hv) (z1 w hw) k])
        (fun v hv => by rw [← (hyB _ (z1 v hv)).2, ← P.eq _ (tI (Ioo_subset_Icc_self (z1 v hv))), z2 v hv])
      intro r hr r' hr' h
      have := key (rm r' hr') (rm r hr) (pm (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hr') h)
      simpa only [zr r hr, zr r' hr'] using this
    · have pm : StrictMonoOn ρ (Icc t₀ t₁) := pm.mono tI
      have ex : ∀ v ∈ Ioo (ρ t₀) (ρ t₁), ∃ r ∈ Ioo t₀ t₁, ρ r = v := fun v hv => intermediate_value_Ioo B.lt.le ρc hv
      choose! ζ z1 z2 using ex
      have rm : ∀ r ∈ Ioo t₀ t₁, ρ r ∈ Ioo (ρ t₀) (ρ t₁) := fun r hr => ⟨pm ends.1 (Ioo_subset_Icc_self hr) hr.1, pm (Ioo_subset_Icc_self hr) ends.2 hr.2⟩
      have zr : ∀ r ∈ Ioo t₀ t₁, ζ (ρ r) = r := fun r hr => pm.injOn (Ioo_subset_Icc_self (z1 _ (rm r hr))) (Ioo_subset_Icc_self hr) (z2 _ (rm r hr))
      have key := line_mono hφ hU (pm ends.1 ends.2 B.lt) (ξ := fun v => y (ζ v))
        (fun v hv w hw k => by rw [← z2 v hv, ← z2 w hw, yi (z1 v hv) (z1 w hw) k])
        (fun v hv => by rw [← (hyB _ (z1 v hv)).2, ← P.eq _ (tI (Ioo_subset_Icc_self (z1 v hv))), z2 v hv])
      intro r hr r' hr' h
      have := key (rm r hr) (rm r' hr') (pm (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hr') h)
      simpa only [zr r hr, zr r' hr'] using this
  obtain ⟨q, hq⟩ := exists_between B.lt
  obtain ⟨q', hq'⟩ := exists_between hq.2
  have hq'' : q' ∈ Ioo t₀ t₁ := ⟨hq.1.trans hq'.1, hq'.2⟩
  obtain ⟨e0, e1⟩ := same_strand hP ha hsub hC s A B (fun r hr => hr.elim (hyA r) (hyB r)) (αu m1) (αu m0) (αm m0 m1 one_pos) hq hq'' hq'.1 (by
    cases b
    · exact Or.inr ⟨d1, d2 hq hq'' hq'.1⟩
    · exact Or.inl ⟨d1, d2 hq hq'' hq'.1⟩)
  intro x hx
  have := αu hx
  rw [e0, e1] at this
  exact tI (Ioo_subset_Icc_self this)

end IGBlueprint.Lib.N11_4Sqo
