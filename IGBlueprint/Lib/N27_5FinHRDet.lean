import IGBlueprint.Lib.N27_5FinHRDef

/-!
# Node 27.5, the heights read from the field: two passages through one arc

`heights_of_reads`: two passages which have the relation `Rd` with the same field and which run through one fresh arc
have the same heights on this arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb exists_rb)
open IGBlueprint.Lib.N27_5Fin (Foll)

variable {a b : Passage} {s v T : ℝ} {σ : ℝ → ℝ}

/-- A fresh point is not visited before. -/
theorem fresh_ne (h : a.fresh T) {u : ℝ} (hu : u ∈ a.I) (hT : u < T) : a.pos u ≠ a.pos T := fun he =>
  h.2.2 (Ioi u) (Ioi_mem_nhds hT) (he ▸ subset_closure ⟨u, ⟨⟨hu, hT.le⟩, fun h => lt_irrefl u h⟩, rfl⟩)

/-- A fresh point is off the closure of an earlier past. -/
theorem fresh_off (h : a.fresh T) {u : ℝ} (hT : u < T) : a.pos T ∉ a.earlier u := fun he => by
  refine h.2.2 (Ioi u) (Ioi_mem_nhds hT) (closure_mono (image_mono ?_) he)
  rintro t ⟨h1, h2⟩
  exact ⟨⟨h1, (show t ≤ u from h2).trans hT.le⟩, fun h3 => absurd (show t ≤ u from h2) (not_le.2 h3)⟩

/-- The past splits. -/
theorem earlier_split (h : IsPath a) (hs : s ∈ a.I) (hT : T ∈ a.I) (hsT : s ≤ T) :
    a.earlier T = a.earlier s ∪ a.pos '' Icc s T := by
  have h1 : a.I ∩ Iic T = a.I ∩ Iic s ∪ Icc s T := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total t s with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨h1, (show t ≤ s from h2).trans hsT⟩
      · exact ⟨h.ord.out hs hT h1, h1.2⟩
  unfold Passage.earlier
  rw [h1, image_union, closure_union, (isCompact_Icc.image_of_continuousOn (h.contIcc hs hT)).isClosed.closure_eq]

theorem Foll.image (h : Foll a b s v σ) {T : ℝ} (hT : T ∈ Icc s v) : b.pos '' Icc (σ s) (σ T) = a.pos '' Icc s T := by
  have hs : Icc s T ⊆ Icc s v := Icc_subset_Icc_right hT.2
  have h1 : σ '' Icc s T = Icc (σ s) (σ T) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hT.1 (h.cont.mono hs))
    rintro _ ⟨t, ht, rfl⟩
    have h2 := h.mono.monotoneOn.mono hs
    exact ⟨h2 ⟨le_rfl, hT.1⟩ ht ht.1, h2 ht ⟨hT.1, le_rfl⟩ ht.2⟩
  rw [← h1, ← image_comp]
  exact image_congr fun t ht => h.pos t (hs ht)

/-- Every time of the second passage in the range is a value of the clock. -/
theorem Foll.surj (h : Foll a b s v σ) {x y u : ℝ} (hx : x ∈ Icc s v) (hy : y ∈ Icc s v) (h1 : σ x < u) (h2 : u < σ y) :
    ∃ t, x < t ∧ t < y ∧ σ t = u := by
  have hxy : x < y := (h.mono.lt_iff_lt hx hy).1 (h1.trans h2)
  have hs : Icc x y ⊆ Icc s v := Icc_subset_Icc hx.1 hy.2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hxy.le (h.cont.mono hs) ⟨h1.le, h2.le⟩
  refine ⟨t, lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_, he⟩
  · rw [h, he] at h1; exact lt_irrefl _ h1
  · rw [← h, he] at h2; exact lt_irrefl _ h2

/-- The first time after `s` at which an arc leaves a neighbourhood of its start. -/
theorem first_leave {f : ℝ → ℂ} (hsv : s < v) (hf : ContinuousOn f (Icc s v)) {B : Set ℂ} (hB : IsOpen B)
    (h1 : f s ∈ B) (h2 : f v ∉ closure B) : ∃ T, s < T ∧ T < v ∧ (∀ t ∈ Ico s T, f t ∈ B) ∧ f T ∉ B := by
  set E := Icc s v ∩ f ⁻¹' Bᶜ with hE
  have hEc : IsClosed E := hf.preimage_isClosed_of_isClosed isClosed_Icc hB.isClosed_compl
  have hEne : E.Nonempty := ⟨v, ⟨hsv.le, le_rfl⟩, fun h => h2 (subset_closure h)⟩
  have hEb : BddBelow E := ⟨s, fun t ht => ht.1.1⟩
  have hT := hEc.csInf_mem hEne hEb
  set T := sInf E with hTd
  have hsT : s < T := lt_of_le_of_ne hT.1.1 fun h => hT.2 (h ▸ h1)
  have hst : ∀ t ∈ Ico s T, f t ∈ B := fun t ht => by
    by_contra h
    exact absurd (csInf_le hEb ⟨⟨ht.1, ht.2.le.trans hT.1.2⟩, h⟩) (not_le.2 ht.2)
  refine ⟨T, hsT, lt_of_le_of_ne hT.1.2 fun h => h2 ?_, hst, hT.2⟩
  rw [← h]
  have h3 : ContinuousWithinAt f (Ico s T) T := (hf T hT.1).mono fun t ht => ⟨ht.1, ht.2.le.trans hT.1.2⟩
  refine h3.mem_closure ?_ hst
  rw [closure_Ico hsT.ne]; exact ⟨hsT.le, le_rfl⟩

/-- An open set has a rational point. -/
theorem exists_rp {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) : ∃ w : ℚ × ℚ, rp w ∈ O := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨c, h1, h2⟩ := exists_rb hO hz
  refine ⟨(c.1, c.2.1), h2 (subset_closure ?_)⟩
  exact mem_ball_self (pos_of_mem_ball h1)

/-- Pairs near a corner. -/
theorem freq_pair {x : ℝ} (hsv : s < v) (hx : x ∈ Icc s v) :
    ∃ᶠ y in 𝓝 (x, x), y.1 ∈ Icc s v ∧ y.2 ∈ Icc s v ∧ y.1 < y.2 := by
  refine Filter.frequently_iff.2 fun {N} hN => ?_
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have key : ∀ y : ℝ × ℝ, |y.1 - x| < ε → |y.2 - x| < ε → y ∈ N := fun y h1 h2 => hεN (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
  rcases hx.2.eq_or_lt with h | h
  · set y := max s (x - ε / 2) with hy
    have h1 : y < x := max_lt (h ▸ hsv) (by linarith)
    refine ⟨(y, x), key _ ?_ (by simp [hε]), ⟨le_max_left _ _, h1.le.trans hx.2⟩, hx, h1⟩
    rw [abs_of_neg (by simpa using h1)]
    have := le_max_right s (x - ε / 2); simp only; linarith
  · set y := min v (x + ε / 2) with hy
    have h1 : x < y := lt_min h (by linarith)
    refine ⟨(x, y), key _ (by simp [hε]) ?_, hx, ⟨hx.1.trans h1.le, min_le_left _ _⟩, h1⟩
    rw [abs_of_pos (by simpa using h1)]
    have := min_le_right v (x + ε / 2); simp only; linarith

/-- The chart of one passage is the chart of the other one. -/
theorem NChart.foll {R : Set ℂ} {w : ℂ} {Φ : ℂ → ℂ} (h : NChart R w a.pos T Φ) (hF : Foll a b s v σ)
    (hT : T ∈ Ico s v) : NChart R w b.pos (σ T) Φ := by
  refine ⟨h.diff, h.bij, h.base, fun N hN => ?_⟩
  obtain ⟨T₃, h3, h4⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h.tip hN)
  set T₄ := min T₃ v with hT₄
  have h5 : T < T₄ := lt_min h3 hT.2
  have m1 : T ∈ Icc s v := Ico_subset_Icc_self hT
  have m2 : T₄ ∈ Icc s v := ⟨hT.1.trans h5.le, min_le_right _ _⟩
  refine mem_map.2 (mem_of_superset (Ioo_mem_nhdsGT (hF.mono m1 m2 h5)) fun u hu => ?_)
  obtain ⟨t, t1, t2, rfl⟩ := Foll.surj hF m1 m2 hu.1 hu.2
  have t3 : t ∈ Icc s v := ⟨m1.1.trans t1.le, t2.le.trans m2.2⟩
  have := h4 (show t ∈ Ioc T T₃ from ⟨t1, t2.le.trans (min_le_left _ _)⟩)
  show Function.invFunOn Φ IGBlueprint.H (b.pos (σ t)) ∈ N
  rw [hF.pos t t3]; exact this

/-- **Two passages which have the relation with one field, on one fresh arc, have the same heights.** -/
theorem heights_of_reads {k : ℝ} {O : Window} {h : Fld O} {α β α' β' : ℝ} (ha : IsPath a) (hb : IsPath b)
    (Ra : Rd k O h a α β) (Rb : Rd k O h b α' β') (h1 : α < s) (hsv : s < v) (h2 : v < β) (h3 : α' < σ s)
    (h4 : σ v < β') (hF : Foll a b s v σ) (fa : ∀ t ∈ Icc s v, a.fresh t) (fb : ∀ t ∈ Icc s v, b.fresh (σ t)) :
    ∃ᶠ z in 𝓝 (s, s), z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧ hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2) := by
  obtain ⟨aO, za, a1, a2⟩ := Ra
  obtain ⟨-, zb, b1, b2⟩ := Rb
  have sm : s ∈ Icc s v := ⟨le_rfl, hsv.le⟩
  have vm : v ∈ Icc s v := ⟨hsv.le, le_rfl⟩
  have aI : ∀ t ∈ Icc s v, t ∈ a.I := fun t ht => localArc_mem (fa t ht).1
  have bI : ∀ t ∈ Icc s v, σ t ∈ b.I := fun t ht => localArc_mem (fb t ht).1
  have hinj : ∀ x ∈ Icc s v, ∀ y ∈ Icc s v, x < y → a.pos x ≠ a.pos y := fun x hx y hy hxy =>
    fresh_ne (fa y hy) (aI x hx) hxy
  -- the exit from a small disc
  obtain ⟨d, d1, d2⟩ := exists_rb (isOpen_compl_singleton (x := a.pos v)) (hinj s sm v vm hsv)
  obtain ⟨T, hsT, hTv, hst, hlv⟩ := first_leave hsv (ha.contIcc (aI s sm) (aI v vm))
    (isOpen_ball : IsOpen (rb d)) d1 fun h => d2 h rfl
  have Tm : T ∈ Icc s v := ⟨hsT.le, hTv.le⟩
  have hσ : σ s < σ T := hF.mono sm Tm hsT
  obtain ⟨qa, qa1, qa2⟩ := exists_rat_btwn hsT
  obtain ⟨qb, qb1, qb2⟩ := exists_rat_btwn hσ
  -- a small disc at the tip
  have hWo : IsOpen (points O \ (a.earlier s ∪ b.earlier (σ s) ∪ {za, zb})) :=
    O.isOpen.sdiff ((isClosed_closure.union isClosed_closure).union (Set.toFinite {za, zb}).isClosed)
  have hW : a.pos T ∈ points O \ (a.earlier s ∪ b.earlier (σ s) ∪ {za, zb}) := by
    refine ⟨aO ⟨T, ⟨h1.le.trans hsT.le, hTv.le.trans h2.le⟩, rfl⟩, ?_⟩
    rintro ((h5 | h5) | (h5 | h5))
    · exact fresh_off (fa T Tm) hsT h5
    · rw [← hF.pos T Tm] at h5; exact fresh_off (fb T Tm) hσ h5
    · exact a1 T (aI T Tm) h5
    · exact b1 (σ T) (bI T Tm) (by rw [hF.pos T Tm]; exact h5)
  obtain ⟨c, c1, c2⟩ := exists_rb hWo hW
  have c3 : ∀ z ∈ rb c, z ∉ a.earlier s ∧ z ∉ b.earlier (σ s) ∧ z ≠ za ∧ z ≠ zb := fun z hz => by
    have h5 := (c2 (subset_closure hz)).2
    refine ⟨fun h => h5 (Or.inl (Or.inl h)), fun h => h5 (Or.inl (Or.inr h)), fun h => h5 (Or.inr (Or.inl h)),
      fun h => h5 (Or.inr (Or.inr h))⟩
  set X := rb c \ a.pos '' Icc s T with hX
  have e1 : rb c \ a.earlier T = X := by
    rw [earlier_split ha (aI s sm) (aI T Tm) hsT.le]
    ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩, fun h => ⟨h.1, fun h' => h'.elim (c3 z h.1).1 h.2⟩⟩
  have e2 : rb c \ b.earlier (σ T) = X := by
    rw [earlier_split hb (bI s sm) (bI T Tm) hσ.le, Foll.image hF Tm]
    ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩, fun h => ⟨h.1, fun h' => h'.elim (c3 z h.1).2.1 h.2⟩⟩
  have hXo : IsOpen X := isOpen_ball.sdiff
    (isCompact_Icc.image_of_continuousOn (ha.contIcc (aI s sm) (aI T Tm))).isClosed
  -- the arc goes on in one component
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1
    ((localArc_cont (fa T Tm).1).eventually_mem (isOpen_ball.mem_nhds c1 : rb c ∈ _))
  set T₂ := min ((T + v) / 2) (T + ε / 2) with hT₂
  have t1 : T < T₂ := lt_min (by linarith) (by linarith)
  have t2 : T₂ < v := (min_le_left _ _).trans_lt (by linarith)
  have t3 : ∀ t ∈ Ioc T T₂, t ∈ Icc s v := fun t ht => ⟨hsT.le.trans ht.1.le, ht.2.trans t2.le⟩
  have T2m : T₂ ∈ Icc s v := t3 _ ⟨t1, le_rfl⟩
  have hin : ∀ t ∈ Ioc T T₂, a.pos t ∈ X := fun t ht => by
    refine ⟨h5 ?_, ?_⟩
    · rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      have := ht.2.trans (min_le_right _ _); linarith
    · rintro ⟨u, hu, he⟩
      exact hinj u ⟨hu.1, hu.2.trans hTv.le⟩ t (t3 t ht) (hu.2.trans_lt ht.1) he
  set R := connectedComponentIn X (a.pos T₂) with hR
  have hacR : ∀ t ∈ Ioc T T₂, a.pos t ∈ R := by
    have h6 : IsPreconnected (a.pos '' Ioc T T₂) := isPreconnected_Ioc.image _
      ((ha.contIcc (aI s sm) (aI v vm)).mono t3)
    exact image_subset_iff.1 (h6.subset_connectedComponentIn ⟨T₂, ⟨t1, le_rfl⟩, rfl⟩ (image_subset_iff.2 hin))
  obtain ⟨w, hw⟩ := exists_rp hXo.connectedComponentIn ⟨_, mem_connectedComponentIn (hin T₂ ⟨t1, le_rfl⟩)⟩
  have g1 : Rg a T c (rp w) = R := by unfold Rg; rw [e1]; exact (connectedComponentIn_eq hw).symm
  have g2 : Rg b (σ T) c (rp w) = R := by unfold Rg; rw [e2]; exact (connectedComponentIn_eq hw).symm
  have hT2 : σ T < σ T₂ := hF.mono Tm T2m t1
  have hbcR : ∀ u ∈ Ioc (σ T) (σ T₂), b.pos u ∈ R := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h6
    · rw [hF.pos _ T2m]; exact hacR _ ⟨t1, le_rfl⟩
    · obtain ⟨t, x1, x2, rfl⟩ := Foll.surj hF Tm T2m hu.1 h6
      rw [hF.pos t (t3 t ⟨x1, x2.le⟩)]; exact hacR t ⟨x1, x2.le⟩
  have hcO : closure (rb c) ⊆ points O := c2.trans Set.sdiff_subset
  have Ea : Exit a O za T qa d c w := ⟨qa2, fun t ht => hst t ⟨qa1.le.trans ht.1, ht.2⟩, hlv, hcO,
    fun h => (c3 _ h).2.2.1 rfl, c1, fa T Tm, by
      rw [g1]
      exact Eventually.frequently (mem_of_superset (Ioc_mem_nhdsGT t1) hacR)⟩
  have Eb : Exit b O zb (σ T) qb d c w := ⟨qb2, fun u hu => by
      obtain ⟨t, x1, x2, rfl⟩ := Foll.surj hF sm Tm (qb1.trans_le hu.1) hu.2
      rw [hF.pos t ⟨x1.le, x2.le.trans hTv.le⟩]; exact hst t ⟨x1.le, x2⟩, by rw [hF.pos T Tm]; exact hlv, hcO,
    fun h => (c3 _ h).2.2.2 rfl, by rw [hF.pos T Tm]; exact c1, fb T Tm, by
      rw [g2]
      exact Eventually.frequently (mem_of_superset (Ioc_mem_nhdsGT hT2) hbcR)⟩
  obtain ⟨⟨Φ, hΦ⟩, Ka⟩ := a2 T qa d c w (h1.trans hsT) (hTv.trans h2) Ea
  obtain ⟨-, Kb⟩ := b2 (σ T) qb d c w (h3.trans hσ) ((hF.mono Tm vm hTv).trans h4) Eb
  have hΦb : NChart (Rg b (σ T) c (rp w)) (rp w) b.pos (σ T) Φ := by
    rw [g2, ← g1]; exact hΦ.foll hF ⟨hsT.le, hTv⟩
  obtain ⟨A, hA⟩ := N4_6LaunchLift.exists_physical_lift hΦ.diff hΦ.bij.injOn
  obtain ⟨t, ht, htd⟩ := N27_3Fin.exists_turn hΦ.diff hΦ.bij.injOn hA
  obtain ⟨V, V1, Va⟩ := Ka Φ hΦ A hA
  obtain ⟨V', V1', Vb⟩ := Kb Φ hΦb A hA
  obtain rfl := V1.unique V1'
  -- the runs
  have hσs : Icc (σ T) (σ T₂) ⊆ b.I := hb.ord.out (bI T Tm) (bI T₂ T2m)
  obtain ⟨q, Rq⟩ := hΦb.exists_run hT2 (hb.cont.mono (Ioc_subset_Icc_self.trans hσs)) (fun x hx y hy he => by
    have key : ∀ x ∈ Ioc (σ T) (σ T₂), ∀ y ∈ Ioc (σ T) (σ T₂), x < y → b.pos x ≠ b.pos y := by
      intro x hx y hy hxy
      rcases hy.2.eq_or_lt with rfl | h6
      · exact fresh_ne (fb T₂ T2m) (hσs (Ioc_subset_Icc_self hx)) hxy
      · obtain ⟨t, x1, x2, rfl⟩ := Foll.surj hF Tm T2m hy.1 h6
        exact fresh_ne (fb t (t3 t ⟨x1, x2.le⟩)) (hσs (Ioc_subset_Icc_self hx)) hxy
    rcases lt_trichotomy x y with h6 | h6 | h6
    · exact absurd he (key x hx y hy h6)
    · exact h6
    · exact absurd he.symm (key y hy x hx h6)) (by rw [g2]; exact hbcR)
  set T₁ := (T + T₂) / 2 with hT₁
  have u1 : T < T₁ := by linarith
  have u2 : T₁ < T₂ := by linarith
  have T1m : T₁ ∈ Icc s v := t3 _ ⟨u1, u2.le⟩
  have hT1 : σ T < σ T₁ := hF.mono Tm T1m u1
  obtain ⟨S, S1, S2⟩ := Rq.exists_secants (hF.mono T1m T2m u2)
  have Rb' := Rq.sub hT1 (hF.mono T1m T2m u2).le
  have hI : Icc T T₁ ⊆ Icc s v := Icc_subset_Icc hsT.le T1m.2
  have hm1 : MapsTo σ (Icc T T₁) (Icc (σ T) (σ T₁)) := fun x hx =>
    ⟨hF.mono.monotoneOn Tm (hI hx) hx.1, hF.mono.monotoneOn (hI hx) T1m hx.2⟩
  have hm2 : MapsTo σ (Ioc T T₁) (Ioc (σ T) (σ T₁)) := fun x hx =>
    ⟨hF.mono Tm (hI (Ioc_subset_Icc_self hx)) hx.1, (hm1 (Ioc_subset_Icc_self hx)).2⟩
  have Ra' : Run Φ a.pos T T₁ (q ∘ σ) := ⟨u1, Rb'.cont.comp (hF.cont.mono hI) hm1, fun x hx y hy he =>
    hF.mono.injOn (hI hx) (hI hy) (Rb'.inj (hm1 hx) (hm1 hy) he), Rb'.zero, fun x hx => Rb'.up _ (hm2 hx),
    fun x hx => (Rb'.read _ (hm2 hx)).trans (hF.pos x (hI (Ioc_subset_Icc_self hx)))⟩
  have hm3 : ∀ p ∈ secantDomain (Icc T T₁), (σ p.1, σ p.2) ∈ secantDomain (Icc (σ T) (σ T₁)) := fun p hp =>
    ⟨hm1 hp.1, hm1 hp.2.1, hF.mono (hI hp.1) (hI hp.2.1) hp.2.2⟩
  have Sa : liftedSecants (Icc T T₁) (q ∘ σ) fun x y => S (σ x) (σ y) :=
    ⟨S1.1.comp (f := fun p : ℝ × ℝ => (σ p.1, σ p.2)) (((hF.cont.mono hI).comp continuousOn_fst fun p hp => hp.1).prodMk
      ((hF.cont.mono hI).comp continuousOn_snd fun p hp => hp.2.1)) hm3, fun p hp => S1.2 _ (hm3 p hp)⟩
  set r := (T + T₁) / 2 with hr
  have r1 : r ∈ Ioo T T₁ := ⟨by linarith, by linarith⟩
  have rm : r ∈ Icc s v := hI (Ioo_subset_Icc_self r1)
  have Ha := Va t ht htd T₁ (q ∘ σ) _ (T1m.2.trans_lt h2) Ra' Sa (fun x hx => S2 _ (hm2 hx)) r (Ioo_subset_Ioc_self r1)
  have Hb := Vb t ht htd (σ T₁) q S ((hF.mono.monotoneOn T1m vm T1m.2).trans_lt h4) Rb' S1 S2 (σ r)
    (hm2 (Ioo_subset_Ioc_self r1))
  have hσr : ContinuousAt σ r := hF.cont.continuousAt (Icc_mem_nhds (hsT.trans r1.1) (r1.2.trans_le T1m.2))
  have hσ2 : Tendsto (fun y : ℝ × ℝ => (σ y.1, σ y.2)) (𝓝 (r, r)) (𝓝 (σ r, σ r)) :=
    (hσr.comp_of_eq continuousAt_fst rfl).prodMk_nhds (hσr.comp_of_eq continuousAt_snd rfl)
  have hN : Ioo T T₁ ×ˢ Ioo T T₁ ∈ 𝓝 (r, r) := prod_mem_nhds (isOpen_Ioo.mem_nhds r1) (isOpen_Ioo.mem_nhds r1)
  have hev : ∀ᶠ y in 𝓝 (r, r), y.1 < y.2 → hgt a k y.1 y.2 = hgt b k (σ y.1) (σ y.2) := by
    filter_upwards [Ha, hσ2.eventually Hb, hN] with y y1 y2 y3 y4
    have m1 := Ioo_subset_Ioc_self y3.1
    have m2 := Ioo_subset_Ioc_self y3.2
    rw [y1 m1 m2 y4, y2 (hm2 m1) (hm2 m2) (hF.mono (hI (Ioc_subset_Icc_self m1)) (hI (Ioc_subset_Icc_self m2)) y4)]
    rfl
  have tr := hF.track hsv (fun t ht => (fa t ht).1) (fun t ht => (fb t ht).1) rm
    (((freq_pair hsv rm).and_eventually hev).mono fun y hy => ⟨hy.1.1, hy.1.2.1, hy.1.2.2, hy.2 hy.1.2.2⟩)
  exact ((freq_pair hsv sm).and_eventually (tr.hgt s sm)).mono fun y hy =>
    ⟨hy.1.1, hy.1.2.1, hy.1.2.2, hy.2 hy.1.1 hy.1.2.1 hy.1.2.2⟩

end IGBlueprint.Lib.N27_5FinHR
