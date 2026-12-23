import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N36_3Flow
import IGBlueprint.Lib.N36_3Probe

/-!
When the probe `q` is cut off from the probe `p`, the force point is left behind for one of the two
(the piece `split_ends`). Just before the split both branches see the same prime end as force point
(`pairData_of_good`); if both gaps were open at the split, a neighbourhood of that point would
survive in both domains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadGen IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.ChartPath (GapOn kg)

theorem cis_ne_one {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) : cis θ ≠ 1 := by
  intro hc
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hc
  have hn' : θ = n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have h6 : (0 : ℝ) < n := by
    by_contra hc'
    exact absurd h.1 (not_lt.2 (by
      rw [hn']; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc') (by positivity)))
  have h7 : (n : ℝ) < 1 := by
    by_contra hc'
    exact absurd h.2 (not_lt.2 (by
      rw [hn']; exact le_mul_of_one_le_left (by positivity) (not_lt.1 hc')))
  have h8 : 0 < n := by exact_mod_cast h6
  have h9 : n < 1 := by exact_mod_cast h7
  omega

/-- While the gap of a good branch is open on `[s, s + L]`, the whole neighbourhood of the force
point at time `s` survives for the time `L`. -/
theorem force_nbhd {a : CircleWord} {j : a.Idx} {r : Radial} (hj : a.turns j = 0)
    (hg : GoodBranch a j r) (s L : ℝ≥0)
    (hX : ∀ x : ℝ≥0, s ≤ x → x ≤ s + L → r.gap a j x ∈ Ioo 0 (2 * π)) :
    ∃ ρ > 0, ∀ z ∈ IGBlueprint.D, dist z (cis (r.W s + r.gap a j s)) < ρ →
      z ∈ radialDomain (shiftW r.W s) L := by
  set X := r.gap a j with hXd
  have eX : ∀ x, X x = r.V j.val x - r.W x := fun x => by
    simp [hXd, Radial.gap, CircleWord.offset, hj]
  have hXc : Continuous X := by rw [funext eX]; exact hg.V.sub hg.W
  set T := s + L with hT
  have hGap := hg.gap T
  set f : ℝ → ℝ := fun x => Real.cot (X x.toNNReal / 2) with hf
  have hsol : ∀ x ∈ Icc (0 : ℝ) T, r.W x.toNNReal + X x.toNNReal =
      (r.W 0 + X 0) + ∫ v in (0 : ℝ)..x, f v := by
    intro x hx
    have h1 := hGap.eq x hx
    simp only [kg, Real.toNNReal_zero, ← hXd] at h1
    simp only [hf]
    rw [h1]; ring
  have hsT : (s : ℝ) ≤ (s : ℝ) + L := le_add_of_nonneg_right L.coe_nonneg
  have hfc : ContinuousOn f (Icc (s : ℝ) ((s : ℝ) + L)) := by
    intro x hx
    have hx0 : 0 ≤ x := s.coe_nonneg.trans hx.1
    have h1 : X x.toNNReal ∈ Ioo 0 (2 * π) := by
      refine hX _ ?_ ?_
      · exact (Real.le_toNNReal_iff_coe_le hx0).2 hx.1
      · exact Real.toNNReal_le_iff_le_coe.2 (by push_cast; exact hx.2)
    have h2 : Real.sin (X x.toNNReal / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1]) (by linarith [h1.2])).ne'
    have h3 : ContinuousAt (fun y : ℝ => X y.toNNReal / 2) x :=
      ((hXc.comp continuous_real_toNNReal).div_const 2).continuousAt
    have h4 : ContinuousAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (X x.toNNReal / 2) :=
      Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt h2
    have h5 : ContinuousAt (fun y : ℝ => Real.cos (X y.toNNReal / 2) /
        Real.sin (X y.toNNReal / 2)) x := h4.comp_of_eq h3 rfl
    refine h5.continuousWithinAt.congr (fun y _ => ?_) ?_ <;> exact Real.cot_eq_cos_div_sin _
  set ft : ℝ → ℝ := IccExtend hsT (restrict (Icc (s : ℝ) ((s : ℝ) + L)) f) with hft
  have hftc : Continuous ft := hfc.restrict.Icc_extend'
  have hftv : ∀ x ∈ Icc (s : ℝ) ((s : ℝ) + L), ft x = f x := fun x hx => by
    rw [hft, IccExtend_of_mem hsT _ hx]; rfl
  set c0 : ℝ := (r.W 0 + X 0) + ∫ v in (0 : ℝ)..s, f v with hc0
  set V : ℝ → ℝ := fun u => c0 + ∫ v in (s : ℝ)..(s + u), ft v with hV
  have hVd : ∀ u, HasDerivAt V (ft (s + u)) u := fun u => by
    have h1 := (hftc.integral_hasStrictDerivAt (s : ℝ) (s + u)).hasDerivAt
    exact (h1.comp_const_add (s : ℝ) u).const_add c0
  have hmem : ∀ u ∈ Icc (0 : ℝ) L, (s : ℝ) + u ∈ Icc (s : ℝ) ((s : ℝ) + L) := fun u hu =>
    ⟨le_add_of_nonneg_right hu.1, add_le_add le_rfl hu.2⟩
  have hnn : ∀ u : ℝ, 0 ≤ u → ((s : ℝ) + u).toNNReal = s + u.toNNReal := fun u hu => by
    rw [Real.toNNReal_add s.coe_nonneg hu, Real.toNNReal_coe]
  have hsT' : (s : ℝ) + L ≤ T := by rw [hT]; push_cast; exact le_rfl
  have hint : IntervalIntegrable f volume 0 s := by
    refine hGap.kint.mono_set ?_
    rw [uIcc_of_le s.coe_nonneg, uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc le_rfl (hsT.trans hsT')
  have hVX : ∀ u ∈ Icc (0 : ℝ) L, V u = r.W (s + u.toNNReal) + X (s + u.toNNReal) := by
    intro u hu
    have hsu : (s : ℝ) ≤ s + u := (hmem u hu).1
    have h1 := hsol (s + u) ⟨add_nonneg s.coe_nonneg hu.1, (hmem u hu).2.trans hsT'⟩
    rw [hnn u hu.1] at h1
    have hi2 : IntervalIntegrable f volume s (s + u) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hsu]
      exact hfc.mono (Icc_subset_Icc le_rfl (hmem u hu).2)
    have h2 : ∫ v in (s : ℝ)..(s + u), ft v = ∫ v in (s : ℝ)..(s + u), f v := by
      refine intervalIntegral.integral_congr fun v hv => hftv v ?_
      rw [uIcc_of_le hsu] at hv
      exact ⟨hv.1, hv.2.trans (hmem u hu).2⟩
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hint hi2, ← h2]
    simp only [hV, hc0]; ring
  set y : ℝ → ℂ := fun u => cis (V u) with hy
  have hyd : ∀ u, HasDerivAt y (y u * I * (ft (s + u) : ℂ)) u := fun u => by
    have h := ((hVd u).ofReal_comp.mul_const I).cexp
    refine h.congr_deriv ?_
    simp only [hy, cis]; ring
  have hXu : ∀ u ∈ Icc (0 : ℝ) L, X (s + u.toNNReal) ∈ Ioo 0 (2 * π) := fun u hu =>
    hX _ le_self_add (add_le_add le_rfl (Real.toNNReal_le_iff_le_coe.2 hu.2))
  have hWc : Continuous (shiftW r.W s) := hg.W.comp (continuous_const.add continuous_id)
  have hyW : ∀ u ∈ Icc (0 : ℝ) L, y u * cis (-(shiftW r.W s) u.toNNReal) =
      cis (X (s + u.toNNReal)) := fun u hu => by
    simp only [hy, shiftW]
    rw [← cis_add, hVX u hu]; congr 1; ring
  obtain ⟨ρ, hρ, h⟩ := flow_nbhd hWc L (y := y)
    (continuous_iff_continuousAt.2 fun u => (hyd u).continuousAt).continuousOn
    (fun u _ => norm_cis_one _) (fun u hu hc => by
      refine cis_ne_one (hXu u hu) ?_
      rw [← hyW u hu, hc, ← cis_add, add_neg_cancel]
      simp [cis]) (fun u hu => by
      refine ((hyd u).congr_deriv ?_).hasDerivWithinAt
      rw [hyW u hu, radQ, radQ_cis (cis_ne_one (hXu u hu)), hftv _ (hmem u hu)]
      simp only [hf, hnn u hu.1]
      ring)
  have hy0 : y 0 = cis (r.W s + X s) := by
    have h1 := hVX 0 ⟨le_rfl, L.coe_nonneg⟩
    simp only [Real.toNNReal_zero, add_zero] at h1
    simp only [hy, h1]
  exact ⟨ρ, hρ, fun z hz hd => h z hz (by rwa [hy0])⟩

theorem diskMob_continuousAt {α y : ℂ} (hα : ‖α‖ < 1) (hy : ‖y‖ ≤ 1) :
    ContinuousAt (diskMob α) y :=
  (continuousAt_id.sub continuousAt_const).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (diskMob_den hα hy)

theorem radialDomain_time_le {W : Angle}
    (hW : ∀ x : ℝ≥0, ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (x : ℝ))) {T T' : ℝ≥0}
    (h : radialDomain W T = radialDomain W T') : T ≤ T' := by
  set N : ℂ → ℂ := radialMap W T ∘ radialInv W T' with hN
  have hmaps : MapsTo (radialInv W T') IGBlueprint.D (radialDomain W T) := by
    rw [h]; exact (bijOn_radialInv (hW T')).mapsTo
  have hNd : DifferentiableOn ℂ N IGBlueprint.D :=
    (differentiableOn_radialMap (hW T)).comp (radialInv_differentiableOn (hW T')) hmaps
  have hN0 : N 0 = 0 := by
    rw [hN, Function.comp_apply, radialInv_zero (hW T'), radialMap_zero (hW T)]
  have hNm : MapsTo N (ball 0 1) (closedBall (N 0) 1) := by
    rw [hN0]
    exact fun x hx => ball_subset_closedBall (IGBlueprint.Lib.radialMap_mem (hmaps hx))
  have hder : HasDerivAt N ((Real.exp T : ℂ) * Complex.exp (-(((T' : ℝ) : ℂ)))) 0 := by
    have h1 := hasDerivAt_radialMap_zero (hW T)
    rw [← radialInv_zero (hW T')] at h1
    exact h1.comp 0 (radialInv_hasDerivAt_zero (hW T'))
  have hs := Complex.norm_deriv_le_one_of_mapsTo_ball hNd hNm one_pos
  rw [hder.deriv, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
    neg_re, ofReal_re, ← Real.exp_add, Real.exp_le_one_iff] at hs
  exact_mod_cast (show (T : ℝ) ≤ T' by linarith)

section Split

variable {K : ℝ} {w : Word} {i : ℕ} {h : HField} {u v : ℂ}

theorem target_not_mem (hv : 0 < v.im) {a : CircleWord} {j : a.Idx}
    (hg : GoodBranch a j (radialTarget K w v h)) (x : ℝ≥0) :
    pt v ∉ pos K w h v '' Icc 0 x := by
  set r := radialTarget K w v h with hr
  rintro ⟨q, -, e⟩
  change diskToHalf v (pt (r.tip q)) = pt v at e
  rw [← diskToHalf_pt_zero v] at e
  have h0 : r.tip q = 0 := diskToHalf_pt_inj hv e
  have hc : ContinuousOn (fun x : ℝ => r.W x.toNNReal) (Icc 0 (q : ℝ)) :=
    (hg.W.comp continuous_real_toNNReal).continuousOn
  have h1 := RadGen.zero_mem_radialDomain (T := q) hc
  rw [hg.domain q] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨q, ⟨bot_le, le_rfl⟩, h0⟩

/-- The capacity of the past of a branch is read from its trace in the half plane. -/
theorem time_unique (hv : 0 < v.im) {a : CircleWord} {j : a.Idx}
    (hg : GoodBranch a j (radialTarget K w v h)) {T T' : ℝ≥0}
    (he : pos K w h v '' Icc 0 T = pos K w h v '' Icc 0 T') : T = T' := by
  set r := radialTarget K w v h with hr
  have hnot := target_not_mem hv hg
  have h1 := cc_half hv (r := r) (Pu := pos K w h v '' Icc 0 T) (τ := T) rfl (hnot T) (hg.domain T)
  have h2 := cc_half hv (r := r) (Pu := pos K w h v '' Icc 0 T') (τ := T') rfl (hnot T')
    (hg.domain T')
  have hsub : ∀ x, radialDomain r.W x ⊆ IGBlueprint.D := fun x =>
    (cay_domain hv (r := r) (Pu := pos K w h v '' Icc 0 x) (τ := x) rfl (hnot x)
      (hg.domain x)).2
  have hdom : radialDomain r.W T = radialDomain r.W T' := by
    rw [he, h2] at h1
    have h3 : cay v '' radialDomain r.W T' = cay v '' radialDomain r.W T :=
      (OnePoint.coe_injective.image_injective h1)
    have hinj : InjOn (cay v) IGBlueprint.D := by
      intro x hx y hy e
      have hx1 : ‖x‖ < 1 := by simpa [IGBlueprint.D] using hx
      have hy1 : ‖y‖ < 1 := by simpa [IGBlueprint.D] using hy
      rw [← icay_cay hv (ne_one_of_norm_lt hx1), e, icay_cay hv (ne_one_of_norm_lt hy1)]
    exact ((hinj.image_eq_image_iff (hsub T') (hsub T)).1 h3).symm
  have hW : ∀ x : ℝ≥0, ContinuousOn (fun q : ℝ => r.W q.toNNReal) (Icc 0 (x : ℝ)) := fun x =>
    (hg.W.comp continuous_real_toNNReal).continuousOn
  exact le_antisymm (radialDomain_time_le hW hdom) (radialDomain_time_le hW hdom.symm)

theorem split_of_good (hu : 0 < u.im) (hv : 0 < v.im) {a b : CircleWord} {ja : a.Idx}
    {jb : b.Idx} (hja : ja.val = i) (hjb : jb.val = i) (hta : a.turns ja = 0)
    (htb : b.turns jb = 0) (hgu : GoodBranch a ja (radialTarget K w u h))
    (hgv : GoodBranch b jb (radialTarget K w v h))
    (hinit : (a.v ja - a.w = 2 * π ∧ b.v jb - b.w = 2 * π) ∨
      ((a.v ja = 2 * π ∧ a.v ja - a.w ∈ Ioo 0 (2 * π)) ∧
        (b.v jb = 2 * π ∧ b.v jb - b.w ∈ Ioo 0 (2 * π))))
    (hA : agreeToSplit half (exchange (pt u)) (exchange (pt v))
      ((targetBranch K w (pt u) h).map exchange) ((targetBranch K w (pt v) h).map exchange))
    (τ τ' : ℝ≥0)
    (hconn : ∀ t < τ, pt v ∈ connectedComponentIn (half \ pos K w h u '' Icc 0 t) (pt u))
    (hnc : pt v ∉ connectedComponentIn (half \ pos K w h u '' Icc 0 τ) (pt u))
    (htr : pos K w h v '' Icc 0 τ' = pos K w h u '' Icc 0 τ)
    (hXu : (radialTarget K w u h).gap a ja τ ∈ Ioo 0 (2 * π))
    (hXv : (radialTarget K w v h).gap b jb τ' ∈ Ioo 0 (2 * π)) : False := by
  have hnu := target_not_mem hu hgu
  have hnv := target_not_mem hv hgv
  have hD : ∀ z : ℂ, z ∈ IGBlueprint.D ↔ ‖z‖ < 1 := fun z => by simp [IGBlueprint.D]
  set r1 := radialTarget K w u h with hr1
  set r2 := radialTarget K w v h with hr2
  set Tu : ℝ≥0 → Set Sph := fun x => pos K w h u '' Icc 0 x with hTu
  set Tv : ℝ≥0 → Set Sph := fun x => pos K w h v '' Icc 0 x with hTv
  change ∀ t < τ, pt v ∈ connectedComponentIn (half \ Tu t) (pt u) at hconn
  change pt v ∉ connectedComponentIn (half \ Tu τ) (pt u) at hnc
  change Tv τ' = Tu τ at htr
  have hTum : Monotone Tu := fun x y hxy => image_mono (Icc_subset_Icc le_rfl hxy)
  have hTvm : Monotone Tv := fun x y hxy => image_mono (Icc_subset_Icc le_rfl hxy)
  have hcu : ∀ x, connectedComponentIn (half \ Tu x) (pt u) =
      pt '' (cay u '' radialDomain r1.W x) := fun x =>
    cc_half hu (r := r1) (Pu := Tu x) (τ := x) rfl (hnu x) (hgu.domain x)
  have hcv : ∀ x, connectedComponentIn (half \ Tv x) (pt v) =
      pt '' (cay v '' radialDomain r2.W x) := fun x =>
    cc_half hv (r := r2) (Pu := Tv x) (τ := x) rfl (hnv x) (hgv.domain x)
  have hsub1 : ∀ x, radialDomain r1.W x ⊆ IGBlueprint.D := fun x =>
    (cay_domain hu (r := r1) (Pu := Tu x) (τ := x) rfl (hnu x) (hgu.domain x)).2
  have hvH : pt v ∈ half := mem_image_of_mem _ (show v ∈ H from hv)
  have hvτ : pt v ∉ Tu τ := by rw [← htr]; exact hnv τ'
  have hapart : ∀ z ∈ radialDomain r1.W τ, icay v (cay u z) ∈ radialDomain r2.W τ' → False := by
    intro z hz hz'
    have hz1 := (hD z).1 (hsub1 τ hz)
    have h1 : pt (cay u z) ∈ connectedComponentIn (half \ Tu τ) (pt u) := by
      rw [hcu]; exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    have h2 : pt (cay u z) ∈ connectedComponentIn (half \ Tu τ) (pt v) := by
      rw [← htr, hcv]
      refine mem_image_of_mem _ ⟨_, hz', ?_⟩
      exact cay_icay hv (sub_star_ne hv (cay_im_pos hu hz1))
    refine hnc ?_
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn ⟨hvH, hvτ⟩
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h0 => hnc ?_
    have hm : icay u v ∈ IGBlueprint.D := (hD _).2 (icay_norm_lt hu hv)
    have hdom0 : icay u v ∈ radialDomain r1.W 0 := by
      refine ⟨fun _ => icay u v, rfl, fun _ _ => hm, fun x hx => ?_⟩
      rw [NNReal.coe_zero, Icc_self] at hx ⊢
      exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 HasFDerivWithinAt.singleton
    rw [h0, hcu]
    exact mem_image_of_mem _ ⟨_, hdom0, cay_icay hu (sub_star_ne hu hv)⟩
  -- the data just before the split
  have hdata : ∀ s < τ, ∃ T : ℝ≥0, Tv T = Tu s ∧ (0 < s → ∃ l α : ℂ, ‖l‖ = 1 ∧ ‖α‖ < 1 ∧
      (∀ z ∈ radialDomain r1.W s, icay v (cay u z) ∈ radialDomain r2.W T ∧
        radialMap r2.W T (icay v (cay u z)) = l * diskMob α (radialMap r1.W s z)) ∧
      cis (r2.W T + r2.gap b jb T) = l * diskMob α (cis (r1.W s + r1.gap a ja s))) := by
    intro s hs
    obtain ⟨σ, hσc, hσm, hσ0, hσ, hM⟩ :=
      pairData_of_good hu hv hja hjb hta htb hgu hgv hinit hA s (hconn s hs)
    refine ⟨σ s, ?_, fun h0 => hM h0 s le_rfl⟩
    have h0 := ContinuousOn.image_Icc_of_monotoneOn (zero_le : (0 : ℝ≥0) ≤ s) hσc hσm
    rw [hσ0] at h0
    change pos K w h v '' Icc 0 (σ s) = pos K w h u '' Icc 0 s
    rw [← h0, image_image]
    exact image_congr fun x hx => (hσ x hx.2).1.symm
  have huniq : ∀ x y : ℝ≥0, Tv x = Tv y → x = y := fun x y e => time_unique hv hgv e
  have hle : ∀ s < τ, ∀ T, Tv T = Tu s → T ≤ τ' := by
    intro s hs T hT
    by_contra hc
    rw [not_le] at hc
    have e : Tv T = Tv τ' := Subset.antisymm (by rw [hT, htr]; exact hTum hs.le) (hTvm hc.le)
    exact hc.ne' (huniq _ _ e)
  have hmono : ∀ s s' : ℝ≥0, s ≤ s' → ∀ T T', Tv T = Tu s → Tv T' = Tu s' → T ≤ T' := by
    intro s s' hss T T' hT hT'
    by_contra hc
    rw [not_le] at hc
    have e : Tv T = Tv T' := Subset.antisymm (by rw [hT, hT']; exact hTum hss) (hTvm hc.le)
    exact hc.ne' (huniq _ _ e)
  have hτ'0 : 0 < τ' := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨T, hT, -⟩ := hdata 0 hτ0
    have hT0 : T = 0 := nonpos_iff_eq_zero.1 (h0 ▸ hle 0 hτ0 T hT)
    rw [hT0] at hT
    have h00 : Tu τ = Tu 0 := by rw [← htr, h0]; exact hT
    exact hτ0.ne (time_unique hu hgu h00).symm
  have hpc : Continuous (pos K w h u) :=
    (N59_2.diskToHalf_continuous hu).comp (OnePoint.continuous_coe.comp hgu.tip_continuous)
  have hqc : Continuous (pos K w h v) :=
    (N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp hgv.tip_continuous)
  have hnear : ∀ l' < τ', ∃ s0 < τ, ∀ s, s0 ≤ s → s < τ → ∀ T, Tv T = Tu s → l' < T := by
    intro l' hl'
    set S : Set ℝ≥0 := {T | ∃ s < τ, Tv T = Tu s} with hS
    have hSb : BddAbove S := ⟨τ', fun T ⟨s, hs, e⟩ => hle s hs T e⟩
    have hSne : S.Nonempty := by
      obtain ⟨T, hT, -⟩ := hdata 0 hτ0
      exact ⟨T, 0, hτ0, hT⟩
    have hLle : sSup S ≤ τ' := csSup_le hSne fun T ⟨s, hs, e⟩ => hle s hs T e
    have hsubL : Tu τ ⊆ Tv (sSup S) := by
      have hcl : IsClosed (Tv (sSup S)) := (isCompact_Icc.image hqc).isClosed
      have h1 : MapsTo (pos K w h u) (Iio τ) (Tv (sSup S)) := by
        intro s hs
        obtain ⟨T, hT, -⟩ := hdata s hs
        refine hTvm (le_csSup hSb ⟨s, hs, hT⟩) ?_
        rw [hT]
        exact mem_image_of_mem _ ⟨bot_le, le_rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      have h2 : x ∈ closure (Iio τ) := by
        rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0, hτ0⟩)]; exact hx.2
      have h3 := map_mem_closure hpc h2 h1
      rwa [hcl.closure_eq] at h3
    have hL : sSup S = τ' :=
      huniq _ _ (Subset.antisymm (hTvm hLle) (by rw [htr]; exact hsubL))
    obtain ⟨T0, ⟨s0, hs0, e0⟩, hlT⟩ := exists_lt_of_lt_csSup hSne (hL ▸ hl')
    exact ⟨s0, hs0, fun s hss _ T hT => hlT.trans_le (hmono s0 s hss T0 T e0 hT)⟩
  -- the gaps stay open
  have hXc : ∀ {c : CircleWord} {j : c.Idx} {r : Radial}, c.turns j = 0 → GoodBranch c j r →
      Continuous (r.gap c j) := by
    intro c j r htj hg
    have e : r.gap c j = fun s => r.V j.val s - r.W s := funext fun s => by
      simp [Radial.gap, CircleWord.offset, htj]
    rw [e]; exact hg.V.sub hg.W
  obtain ⟨l1, hl1, hl1s⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_Ioo.preimage (hXc hta hgu)).mem_nhds hXu) ⟨0, hτ0⟩
  obtain ⟨l2, hl2, hl2s⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_Ioo.preimage (hXc htb hgv)).mem_nhds hXv) ⟨0, hτ'0⟩
  obtain ⟨s0, hs0, hs0'⟩ := hnear l2 hl2
  obtain ⟨s, hsl, hsτ⟩ := exists_between (max_lt hs0 hl1)
  have hs00 : 0 < s := (zero_le.trans (le_max_right s0 l1)).trans_lt hsl
  obtain ⟨T, hT, hM⟩ := hdata s hsτ
  obtain ⟨l, α, hl, hα, hmap, hforce⟩ := hM hs00
  have hlT : l2 < T := hs0' s ((le_max_left _ _).trans hsl.le) hsτ T hT
  have hTτ : T ≤ τ' := hle s hsτ T hT
  have es : s + (τ - s) = τ := add_tsub_cancel_of_le hsτ.le
  have eT : T + (τ' - T) = τ' := add_tsub_cancel_of_le hTτ
  obtain ⟨ρ1, hρ1, hn1⟩ := force_nbhd hta hgu s (τ - s) fun x h1 h2 =>
    hl1s ⟨((le_max_right _ _).trans_lt hsl).trans_le h1, h2.trans es.le⟩
  obtain ⟨ρ2, hρ2, hn2⟩ := force_nbhd htb hgv T (τ' - T) fun x h1 h2 =>
    hl2s ⟨hlT.trans_le h1, h2.trans eT.le⟩
  set y : ℂ := cis (r1.W s + r1.gap a ja s) with hy
  have hy1 : ‖y‖ = 1 := norm_cis_one _
  -- a point of the disk next to the force point
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((1 - ε : ℝ) : ℂ) * y ∈ IGBlueprint.D ∧
      dist (((1 - ε : ℝ) : ℂ) * y) y < ρ1 ∧
      dist (l * diskMob α (((1 - ε : ℝ) : ℂ) * y))
        (cis (r2.W T + r2.gap b jb T)) < ρ2 := by
    have ht : Tendsto (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * y) (𝓝[>] 0) (𝓝 y) := by
      have h1 : Continuous fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * y :=
        (continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h2
    have hm : Tendsto (fun ε : ℝ => l * diskMob α (((1 - ε : ℝ) : ℂ) * y)) (𝓝[>] 0)
        (𝓝 (cis (r2.W T + r2.gap b jb T))) := by
      rw [hforce]
      exact ((diskMob_continuousAt hα hy1.le).tendsto.comp ht).const_mul l
    refine Eventually.and ?_ ((ht.eventually (ball_mem_nhds y hρ1)).and
      (hm.eventually (ball_mem_nhds _ hρ2)))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    rw [hD, norm_mul, norm_real, hy1, mul_one, Real.norm_of_nonneg (by linarith [hε.2])]
    linarith [hε.1]
  obtain ⟨ε, hzD, hzd, hzm⟩ := hev.exists
  set z1 : ℂ := ((1 - ε : ℝ) : ℂ) * y with hz1
  have hW1 : ContinuousOn (fun q : ℝ => r1.W q.toNNReal) (Icc 0 (s : ℝ)) :=
    (hgu.W.comp continuous_real_toNNReal).continuousOn
  have hW2 : ContinuousOn (fun q : ℝ => r2.W q.toNNReal) (Icc 0 (T : ℝ)) :=
    (hgv.W.comp continuous_real_toNNReal).continuousOn
  set z0 := radialInv r1.W s z1 with hz0
  have hz0s : z0 ∈ radialDomain r1.W s := (bijOn_radialInv hW1).mapsTo hzD
  have hgz : radialMap r1.W s z0 = z1 := (invOn_radial hW1).1 hzD
  have hz0τ : z0 ∈ radialDomain r1.W τ := by
    rw [← es, mem_radialDomain_add_iff, hgz]
    exact ⟨hz0s, hn1 z1 hzD hzd⟩
  refine hapart z0 hz0τ ?_
  obtain ⟨hμ, hμg⟩ := hmap z0 hz0s
  rw [hgz] at hμg
  rw [← eT, mem_radialDomain_add_iff]
  exact ⟨hμ, hn2 _ (IGBlueprint.Lib.radialMap_mem hμ) (by rw [hμg]; exact hzm)⟩

end Split

theorem bare_split_ends {K : ℝ} (hK4 : 4 < K) (z : SeedList) (hz : ∀ q, 0 < (z q).im)
    (hG : ∀ q, interiorGraph K .bare (z q))
    (hagree : ∀ v' ∈ closure half, ∀ u' ∈ closure half, u' ≠ v' →
      ∀ᵐ h ∂Word.bare.field K, agreeToSplit half (exchange v') (exchange u')
        ((targetBranch K .bare v' h).map exchange) ((targetBranch K .bare u' h).map exchange)) :
    ∀ᵐ h ∂Word.bare.field K, ∀ p q (τ τ' : ℝ≥0),
      (∀ t < τ, rdConn K .bare z h p q t) → ¬ rdConn K .bare z h p q τ →
      rdTr K .bare z h q τ' = rdTr K .bare z h p τ →
      rdEnds K .bare 1 z h p τ ∨ rdEnds K .bare 1 z h q τ' := by
  have hcl : ∀ x : ℂ, 0 < x.im → pt x ∈ closure half := fun x hx =>
    subset_closure (mem_image_of_mem pt hx)
  have hlen : ∀ x : ℂ, (Word.bare.circular K x).data.length = 3 := fun _ => rfl
  have hinit : ∀ x : ℂ, 0 < x.im → ∃ j : (Word.bare.circular K x).Idx, j.val = 1 ∧
      (Word.bare.circular K x).turns j = 0 ∧ (Word.bare.circular K x).v j = 2 * π ∧
      (Word.bare.circular K x).v j - (Word.bare.circular K x).w ∈ Ioo 0 (2 * π) := by
    intro x hx
    refine ⟨⟨1, by rw [hlen]; omega⟩, rfl, rfl, rfl, ?_⟩
    have e : (Word.bare.circular K x).v ⟨1, by rw [hlen]; omega⟩ - (Word.bare.circular K x).w =
        2 * π - 2 * x.arg := by
      change fullTurn - 2 * (x - ((0 : ℝ) : ℂ)).arg = 2 * π - 2 * x.arg
      rw [ofReal_zero, sub_zero, fullTurn]
    have h1 : 0 < x.arg := by
      refine lt_of_le_of_ne (arg_nonneg_iff.2 hx.le) fun h0 => ?_
      exact hx.ne' (arg_eq_zero_iff.1 h0.symm).2
    have h2 : x.arg < π := arg_lt_pi_iff.2 (Or.inr hx.ne')
    rw [e]
    exact ⟨by linarith, by linarith⟩
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  obtain ⟨ja, hja, hta, hva, hgapa⟩ := hinit (z p) (hz p)
  obtain ⟨jb, hjb, htb, hvb, hgapb⟩ := hinit (z q) (hz q)
  have hgp := ae_goodBranch (by linarith : (0 : ℝ) < K) (hG p) ja
  have hgq := ae_goodBranch (by linarith : (0 : ℝ) < K) (hG q) jb
  by_cases hpq : z p = z q
  · filter_upwards [hgp] with h hg τ τ' _ hnc _
    refine absurd ?_ hnc
    change pt (z q) ∈ connectedComponentIn (half \ rdTr K .bare z h p τ) (pt (z p))
    rw [← hpq]
    exact mem_connectedComponentIn
      ⟨mem_image_of_mem _ (show z p ∈ H from hz p), target_not_mem (hz p) hg τ⟩
  have hA := hagree (pt (z p)) (hcl _ (hz p)) (pt (z q)) (hcl _ (hz q))
    (fun e => hpq (OnePoint.coe_injective e).symm)
  filter_upwards [hgp, hgq, hA] with h hgu hgv hAh τ τ' hconn hnc htr
  by_contra hc
  rw [not_or] at hc
  have hint : ∀ {x : ℂ} {c : CircleWord} {j : c.Idx}, j.val = 1 → c.turns j = 0 →
      GoodBranch c j (radialTarget K .bare x h) → ∀ s : ℝ≥0,
      ¬ (gapAt (radialTarget K .bare x h) 1 s = 0 ∨
        gapAt (radialTarget K .bare x h) 1 s = fullTurn) →
      (radialTarget K .bare x h).gap c j s ∈ Ioo 0 (2 * π) := by
    intro x c j hj htj hg s hs
    set r := radialTarget K .bare x h with hr
    have e : gapAt r 1 s = 2 * π - r.gap c j s := by
      have : r.gap c j s = r.V j.val s - r.W s := by
        simp [Radial.gap, CircleWord.offset, htj]
      rw [this, gapAt, fullTurn, hj]; ring
    have hrg := (hg.gap s).range (s : ℝ)
    simp only [Real.toNNReal_coe] at hrg
    rw [not_or, e, show fullTurn = 2 * π from rfl] at hs
    refine ⟨lt_of_le_of_ne hrg.1 fun h0 => hs.2 ?_, lt_of_le_of_ne hrg.2 fun h0 => hs.1 ?_⟩
    · rw [← h0, sub_zero]
    · rw [h0, sub_self]
  exact split_of_good (i := 1) (hz p) (hz q) hja hjb hta htb hgu hgv
    (Or.inr ⟨⟨hva, hgapa⟩, ⟨hvb, hgapb⟩⟩) hAh τ τ' hconn hnc htr
    (hint hja hta hgu τ hc.1) (hint hjb htb hgv τ' hc.2)

end IGBlueprint.Lib.N36_3
