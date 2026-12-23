import IGBlueprint.Lib.N53_1FinGenFin

/-!
# Node 53.1: there is no cap at a merge

`Vis.stopL`: if from the contact on the ray `C` runs along the wall, no cap of the path begins at the contact. Such a cap would be a half disk on one side of `C`, so its
field would have one boundary value near the root; but a good stage has a weight larger than `-2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Rcn seat_rcn)

/-- Two clocks from one point, one for each direction. -/
theorem glue_clk {α c : ℝ → ℂ} {a t b r : ℝ} (hr : 0 < r) (hα : ContinuousOn α (Icc (-r) r)) (hαi : InjOn α (Icc (-r) r)) (hc : ContinuousOn c (Icc a b))
    (hci : InjOn c (Icc a b)) (ht : t ∈ Icc a b) (h0 : α 0 = c t) (h1 : ∀ x ∈ Icc 0 r, ∃ q ∈ Icc t b, c q = α x) (h2 : ∀ x ∈ Icc (-r) 0, ∃ q ∈ Icc a t, c q = α x) :
    ∃ ω : ℝ → ℝ, ω 0 = t ∧ ContinuousOn ω (Icc (-r) r) ∧ StrictMonoOn ω (Icc (-r) r) ∧ ∀ x ∈ Icc (-r) r, ω x ∈ Icc a b ∧ c (ω x) = α x := by
  have e1 : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (by linarith)
  have e2 : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc_right hr.le
  have e3 : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have e4 : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  obtain ⟨σ, σc, σm, σ0, σ1, σe⟩ := N28_2Fin.follow_of_subset hr ht.2 (hα.mono e1) (hc.mono e3) (hαi.mono e1) (hci.mono e3) h0 h1
  have n1 : MapsTo (fun x : ℝ => -x) (Icc 0 r) (Icc (-r) 0) := fun x hx => ⟨neg_le_neg hx.2, neg_nonpos.2 hx.1⟩
  have n2 : MapsTo (fun x : ℝ => -x) (Icc (-t) (-a)) (Icc a t) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have n3 : MapsTo (fun x : ℝ => -x) (Icc (-r) 0) (Icc 0 r) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨τ, τc, τm, τ0, τ1, τe⟩ := N28_2Fin.follow_of_subset (α := fun x => α (-x)) (β := fun q => c (-q)) hr (neg_le_neg ht.1)
    ((hα.mono e2).comp continuousOn_neg n1) ((hc.mono e4).comp continuousOn_neg n2) (fun x hx y hy h => neg_injective (hαi (e2 (n1 hx)) (e2 (n1 hy)) h))
    (fun x hx y hy h => neg_injective (hci (e4 (n2 hx)) (e4 (n2 hy)) h)) (by simpa using h0) fun x hx => by
      obtain ⟨q, hq, h⟩ := h2 _ (n1 hx)
      exact ⟨-q, ⟨neg_le_neg hq.2, neg_le_neg hq.1⟩, by rw [neg_neg, h]⟩
  have m0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  set ω : ℝ → ℝ := fun x => if x ≤ 0 then -τ (-x) else σ x with hω
  have w1 : EqOn ω (fun x => -τ (-x)) (Icc (-r) 0) := fun x hx => ite_eq_left hx.2
  have w2 : EqOn ω σ (Icc 0 r) := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]; simp only [hω, le_refl, ite_true, neg_zero, τ0, neg_neg, σ0]
    · exact ite_eq_right (not_le.2 h)
  have hu : Icc (-r) r = Icc (-r) 0 ∪ Icc 0 r := (Icc_union_Icc_eq_Icc (by linarith) hr.le).symm
  refine ⟨ω, (w2 m0).trans σ0, ?_, ?_, fun x hx => ?_⟩
  · rw [hu]
    exact ((τc.comp continuousOn_neg n3).neg.congr w1).union_of_isClosed (σc.congr w2) isClosed_Icc isClosed_Icc
  · rw [hu]
    refine StrictMonoOn.union ?_ (σm.congr w2.symm) (isGreatest_Icc (by linarith)) (isLeast_Icc hr.le)
    exact StrictMonoOn.congr (fun x hx y hy hxy => neg_lt_neg (τm (n3 hy) (n3 hx) (neg_lt_neg hxy))) w1.symm
  · rcases le_total x 0 with h | h
    · have hx' : x ∈ Icc (-r) 0 := ⟨hx.1, h⟩
      have b1 := τm.monotoneOn m0 (n3 hx') (n3 hx').1
      have b2 := (τm.monotoneOn (n3 hx') ⟨hr.le, le_rfl⟩ (n3 hx').2).trans τ1
      rw [τ0] at b1
      rw [w1 hx']
      exact ⟨e4 ⟨by linarith, by linarith⟩, by have := τe _ (n3 hx'); dsimp only at this ⊢; rwa [neg_neg] at this⟩
    · have hx' : x ∈ Icc 0 r := ⟨h, hx.2⟩
      have b1 := σm.monotoneOn m0 hx' h
      have b2 := (σm.monotoneOn hx' ⟨hr.le, le_rfl⟩ hx.2).trans σ1
      rw [σ0] at b1
      rw [w2 hx']
      exact ⟨e3 ⟨b1, b2⟩, σe x hx'⟩

variable {K : ℝ} {e : Side} {S : Set Sample} {h : HField} {β : ℝ → ℂ} {t s₀ s₁ x₀ s' t' : ℝ} {U O : Window} {T₀ : Fld U} {d : Receiver} {A C : Passage} {σ : ℝ → ℝ}
  {N : Set ℂ} {s : Side} {ρ : ℝ} {X : Stage} {g : HField} {f : ℂ → ℂ} {α : ℂ → ℝ}

/-- A good stage has two different boundary values at its root. -/
theorem Cap.two (hk : flowing (dual K)) (C₀ : Cap K S h e β t N s ρ X g f α) {r B : ℝ} (hr : 0 < r)
    (hB : boundaryValue (restrictField (hCap r) g) (Ioo (-r) r) B) : False := by
  have hl : 0 < lam (dual K) := N14_1.lam_pos' hk.1
  obtain ⟨c1, c2⟩ := one_cum s ρ
  have hV : hCap r ≤ hWin := N24_1Fin.hCap_le_hWin _
  have key : ∀ c : Side, ∀ q, (Word.one s 0 ρ).cum c 0 = q → B = c.sign * lam (dual K) * (1 + q) := fun c q hq => by
    obtain ⟨ε, hε, h1⟩ := N63_3Fin.root_read C₀.good.reads hq
    have hsq : c.sign * c.sign = 1 := by cases c <;> simp [Side.sign]
    set m := min ε r with hm
    have hm0 : 0 < m := lt_min hε hr
    have hI : {y : ℝ | c.sign * y ∈ Ioo 0 m} ⊆ Ioo (-r) r := fun y hy => by
      have h2 := hy.2.trans_le (min_le_right ε r); have h3 := hy.1
      revert h2 h3; cases c <;> simp only [Side.sign] <;> intro h2 h3 <;> constructor <;> linarith
    have h2 := bv_restrict hV (q := 0) (ε := r) (I := {y : ℝ | c.sign * y ∈ Ioo 0 m}) (by rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]) h1
      (fun y hy => ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩) fun y hy => by simpa using hI hy
    refine N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ⟨c.sign * (m / 2), ?_⟩ (bv_mono hB hI) h2
    show c.sign * (c.sign * (m / 2)) ∈ Ioo 0 m
    rw [← mul_assoc, hsq, one_mul]; exact ⟨half_pos hm0, half_lt_self hm0⟩
  have h1 := key s ρ c1
  have h2 := key s.opp 0 c2
  have h3 := one_gt C₀.good.ready
  rw [h1] at h2
  have h4 : lam (dual K) * (2 + ρ) = 0 := by
    revert h2; cases s <;> simp only [Side.sign, Side.opp] <;> intro h2 <;> linarith
  rcases mul_eq_zero.1 h4 with h | h <;> linarith

/-- **There is no cap at a merge.** -/
theorem Vis.stopL (hk : flowing (dual K)) (V : Vis (dual K) (ang e) S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (hβ : ContinuousOn β (Icc 0 t)) (hM : Mrg A C s' t') :
    ∃ N ∈ 𝓝 (β t), ∀ s ρ X g f α, ¬ Cap K S h e β t N s ρ X g f α := by
  have hR := V.rcn
  obtain ⟨r₁, hr₁, L₁, ρ₁, hS⟩ := seat_rcn hR one_pos
  refine ⟨ball (x₀ : ℂ) r₁, V.at_ ▸ ball_mem_nhds _ hr₁.1, fun s ρ X g f α C₀ => ?_⟩
  obtain ⟨v, hv, hvi, harc, hoff⟩ := C₀.old
  have hopp : s.opp.opp = s := by cases s <;> rfl
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hzt : (β t).im = 0 := by rw [V.at_]; simp
  have hs : d.s = s := by
    have h1 := C₀.side hzt
    have h2 := V.side
    rw [V.at_, Complex.ofReal_re] at h1
    revert h1 h2
    cases d.s <;> cases s <;> simp only [Side.sign] <;> intro h1 h2 <;> first | rfl | trivial | (exfalso; linarith)
  obtain ⟨u, hu, y, y0, yc, ym, hy⟩ := V.mrg hM
  have mt : t ∈ Icc s₀ s₁ := ⟨V.lt.le, V.le⟩
  have h0c : (0 : ℂ) ∈ closure (halfDisk 2) := N36_1Fin.zero_mem_cap
  have hrm : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx => N36_1Fin.real_mem_cap (abs_le.1 hx)
  have hclo : ∀ z ∈ closure (halfDisk 2), 0 ≤ (f z).im := fun z hz => by
    have h1 := (C₀.up.closure_of_continuousOn C₀.cont) hz
    rwa [N27_4Fin.Kit.closure_H] at h1
  have hf0 : f 0 = x₀ := C₀.root.trans V.at_
  have hrim : ∀ z ∈ closure (halfDisk 2), pt (f z) ∈ d.rim := fun z hz => by
    have h1 := hS.rim (f z - x₀) ⟨by simpa using hclo z hz, by have := C₀.near hz; rwa [mem_ball, dist_eq_norm] at this⟩
    rwa [add_sub_cancel] at h1
  -- the ray is simple near the contact
  obtain ⟨δ, hδ, hδI, hδc, hδi, -⟩ := V.pathC.arc t' (N28_2Fin.localArc_mem V.fresh.2.1.1)
  -- a late time of the path
  obtain ⟨v₀, hv₀, hv₀v, hv₀s, hv₀δ⟩ : ∃ v₀ < t, v ≤ v₀ ∧ s₀ ≤ v₀ ∧ ∀ r ∈ Icc v₀ t, t' - δ ≤ σ r := by
    obtain ⟨η, hη, h1⟩ := Metric.continuousWithinAt_iff.1 (V.cont t mt) δ hδ
    refine ⟨max (max v s₀) (t - η / 2), max_lt (max_lt hv.2 V.lt) (by linarith), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), fun r hr => ?_⟩
    have h2 := (le_max_right (max v s₀) (t - η / 2)).trans hr.1
    have h3 := ((le_max_right v s₀).trans (le_max_left _ (t - η / 2))).trans hr.1
    have h4 := h1 (show r ∈ Icc s₀ s₁ from ⟨h3, hr.2.trans V.le⟩) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2])
    rw [Real.dist_eq, V.time, abs_lt] at h4; linarith [h4.1]
  obtain ⟨ε₁, hε₁, hfar⟩ : ∃ ε > 0, ∀ r ∈ Icc v v₀, ε ≤ dist (β r) (β t) := by
    have h1 : IsCompact (β '' Icc v v₀) := isCompact_Icc.image_of_continuousOn (hβ.mono (Icc_subset_Icc hv.1 hv₀.le))
    have h2 : β t ∉ β '' Icc v v₀ := fun ⟨r, hr, he⟩ => (hr.2.trans_lt hv₀).ne (hvi ⟨hr.1, hr.2.trans hv₀.le⟩ ⟨hv.2.le, le_rfl⟩ he)
    obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl _ h2
    exact ⟨ε, hε, fun r hr => not_lt.1 fun h4 => h3 (mem_ball.2 h4) ⟨r, hr, rfl⟩⟩
  -- a late point of the wall
  set u' := min u (t' + δ) with hu'
  have hu'0 : t' < u' := lt_min hu (by linarith)
  have hsubu : Icc t' u' ⊆ Icc t' u := Icc_subset_Icc_right (min_le_left _ _)
  have hyu : s.sign * x₀ < s.sign * y u' := by
    have := ym ⟨le_rfl, hu.le⟩ (hsubu ⟨hu'0.le, le_rfl⟩) hu'0
    dsimp only at this; rwa [y0, hs] at this
  -- the radius
  obtain ⟨η, hη, hηf⟩ := Metric.continuousWithinAt_iff.1 (C₀.cont 0 h0c) (min ε₁ (s.sign * y u' - s.sign * x₀)) (lt_min hε₁ (by linarith))
  set r := min 1 (η / 2) with hr
  have hr0 : 0 < r := lt_min one_pos (half_pos hη)
  have hr2 : r < 2 := (min_le_left _ _).trans_lt one_lt_two
  have hrη : r < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hclose : ∀ x : ℝ, |x| ≤ r → dist (f x) (β t) < ε₁ ∧ dist (f x) (β t) < s.sign * y u' - s.sign * x₀ := fun x hx => by
    have h1 := hηf (hrm x (hx.trans hr2.le)) (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_lt hrη)
    rw [C₀.root] at h1
    exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
  have hsubD : halfDisk r ⊆ halfDisk 2 := fun z hz => ⟨hz.1, ball_subset_ball hr2.le hz.2⟩
  have hsubC : closure (halfDisk r) ⊆ closure (halfDisk 2) := closure_mono hsubD
  set Φ : ℂ → ℂ := fun z => localCoord d.F (f z) with hΦ
  have hΦe : ∀ z ∈ closure (halfDisk 2), d.F (pt (f z)) = pt (Φ z) := fun z hz => F_eq hR.maps (hrim z hz)
  have hΦi : InjOn Φ (closure (halfDisk 2)) := fun z hz w hw he =>
    C₀.inj hz hw (pt_inj (hR.inj (hrim z hz) (hrim w hw) (by rw [hΦe z hz, hΦe w hw, he])))
  have hΦc : ContinuousOn Φ (closure (halfDisk 2)) := (coord_cont hR.maps hR.cont).comp C₀.cont hrim
  have hfm : MapsTo f (halfDisk 2) (points d.cap) := fun z hz => by
    have h1 := hS.cap (show f z - x₀ ∈ halfDisk r₁ from ⟨by have := C₀.up hz; show 0 < (f z - x₀).im; simpa using (show 0 < (f z).im from this), by
      have := C₀.near (subset_closure hz); rw [mem_ball, dist_eq_norm] at this; rwa [mem_ball_zero_iff]⟩)
    dsimp only at h1; rwa [add_sub_cancel] at h1
  have hΦd : DifferentiableOn ℂ Φ (halfDisk 2) := hR.diff.comp C₀.diff hfm
  have hho : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hΦl : Lift (halfDisk 2) Φ fun z => d.arg (f z) + α z := N14_1.lift_comp_on hho d.cap.isOpen hR.diff C₀.diff hfm hR.lift C₀.lift
  obtain ⟨L, hL, hLd⟩ := exists_lift hr0 (hΦc.mono hsubC) (hΦi.mono hsubC) (hΦd.mono hsubD) ⟨hΦl.1.mono hsubD, fun z hz => hΦl.2 z (hsubD hz)⟩
  -- the clock
  have hpr : ∀ x : ℝ, |s.sign * x| = |x| := fun x => by cases s <;> simp [Side.sign]
  have hin : ∀ x ∈ Icc (-r) r, ((s.sign * x : ℝ) : ℂ) ∈ closure (halfDisk 2) := fun x hx => hrm _ (by rw [hpr]; exact (abs_le.2 hx).trans hr2.le)
  have hgr := grows (s := s) C₀.cont C₀.diff C₀.up (C₀.inj.mono subset_closure) fun x hx hx2 => (C₀.free x hx hx2).1
  have hv1 : ∀ x ∈ Icc 0 r, ∃ q ∈ Icc t' (t' + δ), C.pos q = Φ (s.sign * x : ℝ) := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · refine ⟨t', ⟨le_rfl, by linarith⟩, pt_inj ?_⟩
      rw [← h, mul_zero, Complex.ofReal_zero, ← hΦe 0 h0c, hf0, ← V.time, ← (V.mem t mt).2.2, V.at_]
    · have hab : |s.sign * x| ≤ r := by rw [hpr, abs_of_pos h]; exact hx.2
      have hray : s.sign * x ∈ s.ray := by show 0 < s.sign * (s.sign * x); rw [← mul_assoc, hsq, one_mul]; exact h
      have h1 := (C₀.free _ hray (hab.trans hr2.le)).1
      have h2 := hgr _ hray (hab.trans hr2.le)
      rw [hf0, Complex.ofReal_re] at h2
      have h3 := (hclose _ hab).2
      rw [V.at_] at h3
      have h4 : s.sign * (f (s.sign * x : ℝ)).re - s.sign * x₀ ≤ dist (f (s.sign * x : ℝ)) x₀ := by
        have h5 := Complex.abs_re_le_norm (f (s.sign * x : ℝ) - x₀)
        rw [← dist_eq_norm, Complex.sub_re, Complex.ofReal_re, abs_le] at h5
        cases s <;> simp only [Side.sign] at h5 ⊢ <;> linarith [h5.1, h5.2]
      have hc' : ContinuousOn (fun q => s.sign * y q) (Icc t' u') := (yc.mono hsubu).const_mul _
      obtain ⟨q, hq, he⟩ := intermediate_value_Icc hu'0.le hc' (show s.sign * (f (s.sign * x : ℝ)).re ∈ Icc (s.sign * y t') (s.sign * y u') from
        ⟨by rw [y0]; exact h2.le, by linarith⟩)
      have h6 : y q = (f (s.sign * x : ℝ)).re := by
        have := congrArg (s.sign * ·) he
        simpa only [← mul_assoc, hsq, one_mul] using this
      refine ⟨q, ⟨hq.1, hq.2.trans (min_le_right _ _)⟩, pt_inj ?_⟩
      rw [← hΦe _ (hrm _ (hab.trans hr2.le)), ← (hy q (hsubu hq)).2, h6]
      show d.F (pt _) = _
      congr 2
      exact Complex.ext rfl (by rw [h1]; rfl)
  have hv2 : ∀ x ∈ Icc (-r) 0, ∃ q ∈ Icc (t' - δ) t', C.pos q = Φ (s.sign * x : ℝ) := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · obtain ⟨q, hq, he⟩ := hv1 0 ⟨le_rfl, hr0.le⟩
      refine ⟨t', ⟨by linarith, le_rfl⟩, pt_inj ?_⟩
      rw [h, mul_zero, Complex.ofReal_zero, ← hΦe 0 h0c, hf0, ← V.time, ← (V.mem t mt).2.2, V.at_]
    · have hab : |s.sign * x| ≤ r := by rw [hpr, abs_of_neg h]; linarith [hx.1]
      have hray : s.sign * x ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.sign * x)
        revert h; cases s <;> simp only [Side.sign, Side.opp] <;> intro h <;> linarith
      obtain ⟨q, hq, he⟩ := harc _ hray (hab.trans hr2.le)
      have h1 : v₀ < q := by
        by_contra h2
        have h3 := hfar q ⟨hq.1, not_lt.1 h2⟩
        rw [he] at h3
        exact absurd (hclose _ hab).1 (not_lt.2 h3)
      have hq' : q ∈ Icc s₀ s₁ := ⟨hv₀s.trans h1.le, hq.2.le.trans V.le⟩
      refine ⟨σ q, ⟨hv₀δ q ⟨h1.le, hq.2.le⟩, V.time ▸ V.mono.monotoneOn hq' mt hq.2.le⟩, pt_inj ?_⟩
      rw [← hΦe _ (hrm _ (hab.trans hr2.le)), ← he, (V.mem q hq').2.2]
  have hcont : ContinuousOn (fun x : ℝ => Φ (s.sign * x : ℝ)) (Icc (-r) r) := hΦc.comp (by fun_prop) hin
  have hinj : InjOn (fun x : ℝ => Φ (s.sign * x : ℝ)) (Icc (-r) r) := fun x hx x' hx' he => by
    have h1 := Complex.ofReal_injective (hΦi (hin x hx) (hin x' hx') he)
    have := congrArg (s.sign * ·) h1
    simpa only [← mul_assoc, hsq, one_mul] using this
  obtain ⟨ω, w0, wc, wm, we⟩ := glue_clk (α := fun x : ℝ => Φ (s.sign * x : ℝ)) (c := C.pos) (t := t') hr0 hcont hinj hδc hδi ⟨by linarith, by linarith⟩
    (by obtain ⟨q, hq, he⟩ := hv1 0 ⟨le_rfl, hr0.le⟩
        refine pt_inj ?_
        rw [mul_zero, Complex.ofReal_zero, ← hΦe 0 h0c, hf0, ← V.time, ← (V.mem t mt).2.2, V.at_]) hv1 hv2
  -- the side chart
  have hmr : ∀ x ∈ Ioo (-r) r, s.sign * x ∈ Icc (-r) r := fun x hx => abs_le.1 (by rw [hpr]; exact (abs_lt.2 hx).le)
  have hSC : SideChart C s.opp t' r Φ L (fun z => d.arg (f z) + α z) fun x => ω (s.sign * x) :=
    { pos := hr0
      cont := hΦc.mono (base_sub_closure.trans hsubC)
      inj := hΦi.mono (base_sub_closure.trans hsubC)
      diff := hΦd.mono hsubD
      pair := ⟨hL.1.mono fun z hz => ⟨base_sub_closure hz.1, base_sub_closure hz.2.1, hz.2.2⟩, fun z hz w hw => hL.2 z (base_sub_closure hz) w (base_sub_closure hw)⟩
      diag := hLd
      at_ := by rw [mul_zero, w0]
      time := wc.comp (by fun_prop) hmr
      mono := fun x hx x' hx' hxx => by
        have h1 := hmr x hx; have h2 := hmr x' hx'
        rw [hopp]
        dsimp only
        cases s <;> simp only [Side.sign] at h1 h2 ⊢
        · have := wm h2 h1 (by linarith); linarith
        · have := wm h1 h2 (by linarith); linarith
      mem := fun x hx => by
        obtain ⟨h1, h2⟩ := we _ (hmr x hx)
        refine ⟨hδI h1, ?_⟩
        rw [h2]; rw [← mul_assoc, hsq, one_mul] }
  have hcM : MapsTo Φ (halfDisk 2) (points U) := fun z hz => value_mem hR.maps (hrim z (subset_closure hz))
  obtain ⟨r', hr', hbk⟩ := V.bankC.self_of_nhds _ _ _ _ _ _ hSC (hcM.mono_left hsubD)
  have hr'2 : r' ≤ 2 := hr'.2.trans hr2.le
  have hb := bv_shift (c := ang e * chi (dual K)) (hbk (-(r' / 2)) ⟨by linarith [hr'.1], by linarith [hr'.1]⟩ (r' / 2) ⟨by linarith [hr'.1], by linarith [hr'.1]⟩ (by linarith [hr'.1]))
  -- the field of the stage
  have hcF : InjOn (localCoord d.F) (points d.cap) := fun z hz w hw he => by
    have h1 : ∀ v ∈ points d.cap, pt v ∈ d.rim := fun v hv => by
      rw [cap_points] at hv
      exact mem_rim hR.pos (le_of_lt hv.1) (by have := hv.2; rw [mem_ball, dist_eq_norm] at this; exact this.le)
    refine pt_inj (hR.inj (h1 z hz) (h1 w hw) ?_)
    rw [F_eq hR.maps (h1 z hz), F_eq hR.maps (h1 w hw)]; exact congrArg pt he
  have hcM' : MapsTo (localCoord d.F) (points d.cap) (points U) := fun v hv => by
    rw [cap_points] at hv
    exact value_mem hR.maps (mem_rim hR.pos (le_of_lt hv.1) (by have := hv.2; rw [mem_ball, dist_eq_norm] at this; exact this.le))
  obtain ⟨-, hfe⟩ := cap_field (χ := chi (dual K)) (c := ang e * chi (dual K)) cap_le' hR.diff hcF hcM' hR.lift C₀.diff (C₀.inj.mono subset_closure) hfm
    (f := Φ) (fun z _ => rfl) hΦl V.field
  simp only [add_sub_cancel_left] at hfe
  have hp : ∀ r, points (hCap r) = halfDisk r := cap_pts
  have hVU : hCap r' ≤ hCap 2 := fun z hz => by
    have h1 : z ∈ points (hCap r') := hz
    rw [hp] at h1
    show z ∈ points (hCap 2)
    rw [hp]; exact ⟨h1.1, ball_subset_ball hr'2 h1.2⟩
  have hsub' : halfDisk r' ⊆ halfDisk 2 := fun z hz => ⟨hz.1, ball_subset_ball hr'2 hz.2⟩
  refine C₀.two hk hr'.1 (B := bankHeight (dual K) C s.opp L (fun x => ω (s.sign * x)) (-(r' / 2)) (r' / 2) + ang e * chi (dual K)) ?_
  rw [← N21_2.restrictField_trans hVU (N24_1Fin.hCap_le_hWin _), C₀.field, hfe]
  rw [show restrictField (hCap r') (coordField (hCap 2) Φ (fun z => d.arg (f z) + α z) (chi (dual K)) (shift T₀ (ang e * chi (dual K)))) =
      coordField (hCap r') Φ (fun z => d.arg (f z) + α z) (chi (dual K)) (shift T₀ (ang e * chi (dual K))) from
    N21_2.restrictField_pullAdd hVU (by rw [hp]; exact hΦd) (by rw [hp]; exact hΦi.mono subset_closure) (by rw [hp]; exact hcM) (by rw [hp]; exact continuousOn_const.mul hΦl.1) _]
  rw [coord_sh (by rw [hp]; exact hΦd.mono hsub') (by rw [hp]; exact hΦi.mono (hsub'.trans subset_closure)) (by rw [hp]; exact hcM.mono_left hsub') (by rw [hp]; exact hΦl.1.mono hsub')]
  exact hb

end IGBlueprint.Lib.N53_1Fin
