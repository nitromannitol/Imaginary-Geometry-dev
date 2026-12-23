import IGBlueprint.Lib.N11_4AwtTip

/-!
# Node 11.4, B4: the hull `hullA J` and the way through it from the end to the box

`hull_way`: a compact connected part of `hullA J` which is off the slit and off the end, holds the point `F (-1/2)` of the box and reaches the
level `7L`. It runs along the outer part of a chord which uses the label, from the last time in the middle of the box on.
`push`: a compact connected set in the closed half plane is moved a little into the open one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint.Lib.N11_4Wlk (Fit)

variable {J : Junction} {k : Key}

/-- A little shift into the open half plane. -/
theorem push {K B U₁ U₂ : Set Sph} (hK : IsCompact K) (hKc : IsPreconnected K) (hKh : K ⊆ closure half) (hKp : pole ∉ K) (hB : IsClosed B)
    (hKB : Disjoint K B) {p q : Sph} (hp : p ∈ K) (hq : q ∈ K) (h1 : IsOpen U₁) (h2 : IsOpen U₂) (hp1 : p ∈ U₁) (hq2 : q ∈ U₂) :
    ∃ K' : Set Sph, IsPreconnected K' ∧ K' ⊆ half ∧ Disjoint K' B ∧ (K' ∩ U₁).Nonempty ∧ (K' ∩ U₂).Nonempty := by
  have hpc : Continuous pt := OnePoint.continuous_coe
  have hK1 : IsCompact (pt ⁻¹' K) := ((OnePoint.isClosed_iff_of_notMem hKp).1 hK.isClosed).2
  have hφ : Continuous fun a : ℝ × ℂ => pt (a.2 + a.1 * I) := hpc.comp (by fun_prop)
  have ev : ∀ {U : Set Sph}, IsOpen U → ∀ z : ℂ, pt z ∈ U → ∀ᶠ a : ℝ × ℂ in 𝓝 ((0 : ℝ), z), pt (a.2 + a.1 * I) ∈ U := fun hU z hz =>
    hφ.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hz))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ z ∈ pt ⁻¹' K, pt (z + ε * I) ∈ Bᶜ :=
    hK1.eventually_forall_of_forall_eventually fun z hz => ev hB.isOpen_compl z (disjoint_left.1 hKB hz)
  have ev' : ∀ {U : Set Sph}, IsOpen U → ∀ z : ℂ, pt z ∈ U → ∀ᶠ ε : ℝ in 𝓝 0, pt (z + ε * I) ∈ U := fun hU z hz => by
    have hc : Continuous fun ε : ℝ => pt (z + ε * I) := hpc.comp (by fun_prop)
    exact hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hz))
  have fin : ∀ {q : Sph}, q ∈ K → ∃ z : ℂ, pt z = q := fun {q} hq => by
    induction q using OnePoint.rec with
    | infty => exact absurd hq hKp
    | coe w => exact ⟨w, rfl⟩
  obtain ⟨zp, rfl⟩ := fin hp
  obtain ⟨zq, rfl⟩ := fin hq
  obtain ⟨ε, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := ((((e1.and (ev' h1 zp hp1)).and (ev' h2 zq hq2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε : (0 : ℝ) < ε := h6
  have hKe : K = pt '' (pt ⁻¹' K) := by
    ext q
    constructor
    · intro hq
      obtain ⟨z, rfl⟩ := fin hq
      exact mem_image_of_mem _ hq
    · rintro ⟨z, hz, rfl⟩; exact hz
  have hK2 : IsPreconnected (pt ⁻¹' K) := by
    rw [hKe] at hKc
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 hKc
  refine ⟨(fun z : ℂ => pt (z + ε * I)) '' (pt ⁻¹' K), hK2.image _ (hpc.comp (by fun_prop)).continuousOn, ?_, ?_,
    ⟨_, mem_image_of_mem _ hp, h4⟩, ⟨_, mem_image_of_mem _ hq, h5⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h7 : 0 ≤ z.im := N9_3.im_nonneg_of_mem_closure_half (hKh hz)
    refine (N11_4FrD.half_eq _).2 ?_
    simp
    linarith
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    exact h3 z hz h

/-! ### The hull -/

theorem mid_sub : {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2} ⊆ EndBox.frame := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩

theorem mid_compact (hJ : Fit J) : IsCompact ((J.box .free).F.box.F '' {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2}) :=
  N11_4FrD.box_compact hJ.box.valid.1 (((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)).inter
    (isClosed_le (continuous_abs.comp continuous_im) continuous_const)) mid_sub

theorem hullA_closed (hJ : Fit J) : IsClosed (hullA J) :=
  isClosed_closure.union ((mid_compact hJ).isClosed.union (isClosed_closure.inter isClosed_closure))

theorem hullA_half (hJ : Fit J) : hullA J ⊆ closure half := by
  refine union_subset (closure_minimal (iUnion₂_subset fun i _ => inter_subset_right) isClosed_closure)
    (union_subset ?_ inter_subset_right)
  rintro _ ⟨z, hz, rfl⟩
  exact subset_closure (hJ.box.valid.1.2.2 ⟨z, mid_sub hz, rfl⟩)

theorem hullA_near (hJ : Fit J) : hullA J ⊆ J.e.near (-(5 * J.L)) := by
  have hL := hJ.pos
  obtain ⟨n, hn, hthr⟩ := hJ.thr
  refine union_subset ((closure_mono (iUnion₂_subset fun i hi => hthr.banks i hi)).trans (N11_4Fre.closure_near J.e (by linarith)))
    (union_subset ?_ fun p hp => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact N11_4Wlk.Rba.area_near hJ (by linarith) ⟨z, mid_sub hz, rfl⟩
  · exact near_sub _ (by linarith) (N11_4Rfl.closure_near_sub (show 5 * J.L < 6 * J.L by linarith) hp.1)

theorem patch_hull {i : ℕ} (hi : i < (J.A.mid J.i).broad.n) {p : Sph} (h : p ∈ (J.A.mid J.i).broad.patch i) (hh : p ∈ closure half) :
    p ∈ hullA J := Or.inl (subset_closure (mem_iUnion₂.2 ⟨i, hi, h, hh⟩))

theorem near_hull (hJ : Fit J) : half ∩ J.e.near (7 * J.L) ⊆ hullA J := fun _ hp =>
  Or.inr (Or.inr ⟨subset_closure (near_sub _ (by linarith [hJ.pos]) hp.2), subset_closure hp.1⟩)

/-- The patches from the second on are off the slit. -/
theorem late_off (hJ : Fit J) (hA : Arcs J) (hk : SlitA J k) {i : ℕ} (hi0 : 1 ≤ i) (hi : i < (J.A.mid J.i).broad.n) {p : Sph}
    (hpi : p ∈ (J.A.mid J.i).broad.patch i) (hh : p ∈ closure half) : p ∉ k.2.trace := by
  intro hpk
  obtain ⟨n, hn, hthr⟩ := hJ.thr
  obtain ⟨c, hc, -, -, hsub⟩ := hk.fam
  obtain ⟨-, htube, hst, -⟩ := hA.arc c hc
  have hpc : p ∈ c.trace := hsub hpk
  rcases Nat.lt_or_ge (i + 1) (J.A.mid J.i).broad.n with h1 | h1
  · refine disjoint_left.1 (htube i hi0 h1) (subset_closure ⟨p, hpi, ?_⟩) hpc
    rw [mul_zero, Real.exp_zero]
    exact N8_1Fin.dilation_one p
  · have h2 : i = (J.A.mid J.i).broad.n - 1 := by omega
    have h3 := hthr.ends.2.2.1 ⟨h2 ▸ hpi, hh⟩
    exact disjoint_left.1 hst.1 hpc (subset_closure (near_sub J.e (by nlinarith [hJ.pos]) h3))

/-- The outer part of a chord of the label, from the box to the end. -/
theorem outer_part (hJ : Fit J) {c : Curve} (hc : Uses (J.A.mid J.i) J.e c) : ∃ d : Curve,
    (J.A.mid J.i).broad.follows d ∧ d.trace ⊆ closure half ∧ d.finish = J.e.turn (pt 0) ∧ d.start ∈ (J.box .free).F.box.v ∧
    Disjoint d.trace ((J.box .free).F.box.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
  have hbox := hJ.box
  have hBe : (J.box .free).F.box = (J.A.mid J.i).B := hbox.box
  have hOe : (J.box .free).F.outer = (J.A.mid J.i).broad := hbox.outer
  have hB : (J.A.mid J.i).B.valid := hJ.vband.1
  set B := (J.A.mid J.i).B with hBd
  set z := J.e.outward c with hz
  have hzC := N11_3Fin.run_cont z
  obtain ⟨T, σ, q, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨q.σ_mem.1, q.σ_mem.2.trans q.T_mem.2⟩
  have hpass : B.passes z := hc.2.2.1
  have hσv : z.run σ ∈ B.v := by
    have h := hpass.2.1.2.1
    rwa [q.cross, (N11_3Fin.seg_ends hzC hσ q.T_mem).1] at h
  have h1 : (B.toV z).trace = z.run '' Icc 0 σ := by
    rw [q.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
  have hfol : (J.A.mid J.i).broad.follows (B.toV z).rev := hc.2.2.2.2
  have hst : (B.toV z).rev.start ∈ B.v := by
    rw [N31_6.start_rev, q.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).2]
    exact hσv
  refine ⟨(B.toV z).rev, hfol, ?_, ?_, hBe ▸ hst, ?_⟩
  · rw [N14_1.trace_rev_eq, h1]
    have h2 : z.trace = c.trace := by
      rw [hz]
      cases J.e
      · rfl
      · exact N14_1.trace_rev_eq c
    exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans ((show z.trace ⊆ closure half by rw [h2]; exact hc.1.2.2))
  · rw [N31_6.finish_rev, q.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).1]
    exact N11_4FrD.outward_start J.e hc.1
  · have h := (hbox.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hOe ▸ hfol) (by rw [show (J.mid J.i).box = B from hBe]; exact hst)).2
    rwa [N14_1.trace_rev_eq] at h

/-- **The way through the hull.** -/
theorem hull_way (hJ : Fit J) (hA : Arcs J) (hU : ∃ c, Uses (J.A.mid J.i) J.e c) (hk : SlitA J k) : ∃ Q : Set Sph,
    IsCompact Q ∧ IsPreconnected Q ∧ Q ⊆ hullA J ∧ Disjoint Q k.2.trace ∧ J.e.turn (pt 0) ∉ Q ∧
    (J.box .free).F.box.F ⟨-1 / 2, 0⟩ ∈ Q ∧ (Q ∩ J.e.near (7 * J.L)).Nonempty := by
  have hL := hJ.pos
  obtain ⟨c, hc⟩ := hU
  obtain ⟨n, hn, hthr⟩ := hJ.thr
  obtain ⟨d, hfol, hdh, hdf, hdv, hdo⟩ := outer_part hJ hc
  have hdc := N11_3Fin.run_cont d
  have hB : (J.box .free).F.box.valid := hJ.box.valid.1
  have hOe : (J.box .free).F.outer = (J.A.mid J.i).broad := hJ.box.outer
  have hin : closure ((J.A.mid J.i).broad.patch 0) ⊆ (J.box .free).F.box.F '' {z ∈ EndBox.frame | |z.im| ≤ 2} := hOe ▸ hJ.inner.start
  set B := (J.box .free).F.box with hBd
  set K₀ : Set ℂ := {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2} with hK₀
  have hpat := N11_4FrD.follows_patch hthr.ends.1 hfol
  have I0 : (0 : ℝ) ∈ unitInterval := N11_3Fin.I0
  have hd1 : d.run 1 = J.e.turn (pt 0) := hdf
  -- the last time in the middle of the box
  have hst : d.run 0 ∈ B.F '' K₀ := by
    obtain ⟨w, hw, e⟩ := hdv
    obtain ⟨w', hw', e'⟩ := hin (subset_closure hpat.1)
    obtain rfl := hB.2.1 hw'.1 hw.1 (e'.trans e.symm)
    exact ⟨w', ⟨⟨by rw [hw.2]; norm_num, by rw [hw.2]; norm_num⟩, hw'.2⟩, e'⟩
  have hKc : IsCompact (B.F '' K₀) := mid_compact hJ
  have hS : IsCompact {u ∈ unitInterval | d.run u ∈ B.F '' K₀} :=
    isCompact_Icc.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed isClosed_Icc hKc.isClosed) fun v hv => hv.1
  obtain ⟨t, ⟨ht, htK⟩, hmax⟩ := hS.exists_isGreatest ⟨0, I0, hst⟩
  obtain ⟨ζ, hζ, hζe⟩ := htK
  have hζf : ζ ∈ EndBox.frame := mid_sub hζ
  have ht1 : t < 1 := ht.2.lt_of_ne fun h => by
    have h2 : d.run 1 ∈ half := by rw [← h, ← hζe]; exact hB.2.2 ⟨ζ, hζf, rfl⟩
    rw [hd1] at h2
    exact N11_4FrC.turn_ne _ h2
  have hafter : ∀ u ∈ Ioc t 1, d.run u ∉ B.F '' K₀ := fun u hu h =>
    absurd (hmax ⟨⟨ht.1.trans hu.1.le, hu.2⟩, h⟩) (not_le.2 hu.1)
  have hζr : ζ.re < 1 / 2 := by
    by_contra h
    exact disjoint_left.1 hdo (mem_image_of_mem _ ht) ⟨ζ, ⟨hζf, not_lt.1 h, hζ.2⟩, hζe⟩
  have hζb : ζ.re = -1 ∨ |ζ.im| = 2 := by
    by_contra h
    rw [not_or] at h
    set O : Set ℂ := {z : ℂ | (-1 < z.re ∧ z.re < 2) ∧ |z.im| < 2} with hO
    have hOo : IsOpen O := ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    have hOi : O ⊆ ins := fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩
    have hζO : ζ ∈ O := ⟨⟨lt_of_le_of_ne hζ.1.1 (Ne.symm h.1), by linarith⟩, lt_of_le_of_ne hζ.2 h.2⟩
    have h1 : d.run ⁻¹' (B.F '' O) ∈ 𝓝[Icc t 1] t :=
      ((hdc t ht).mono (Icc_subset_Icc_left ht.1)) ((N11_4FrD.box_isOpen hB hOo hOi).mem_nhds (hζe ▸ mem_image_of_mem _ hζO))
    have h2 : (𝓝[Ioc t 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ioc ht1.ne]; exact ⟨le_rfl, ht1.le⟩)
    obtain ⟨u, hu, hu'⟩ := Filter.nonempty_of_mem (inter_mem (nhdsWithin_mono t Ioc_subset_Icc_self h1) self_mem_nhdsWithin)
    obtain ⟨w, hw, e⟩ := hu
    exact hafter u hu' ⟨w, ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩, e⟩
  -- from then on the chord is off the slit
  have hdk : ∀ u ∈ Icc t 1, d.run u ∉ k.2.trace := by
    intro u hu hs
    have huI : u ∈ unitInterval := ⟨ht.1.trans hu.1, hu.2⟩
    have hum : d.run u ∈ d.trace := mem_image_of_mem _ huI
    rcases hu.1.eq_or_lt with rfl | h
    · rw [← hζe] at hs
      obtain ⟨h1, h2⟩ := slit_in_box hJ hk hζf (by linarith) hζ.2 hs
      rcases hζb with h3 | h3
      · rw [h3] at h1; linarith
      · rw [h3] at h2; linarith
    · obtain ⟨i, hi, h1⟩ := hpat.2 _ hum
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · obtain ⟨w, hw, e⟩ := hin (subset_closure h1)
        have h2 : w.re < 1 / 2 := by
          by_contra h
          exact disjoint_left.1 hdo hum ⟨w, ⟨hw.1, not_lt.1 h, hw.2⟩, e⟩
        rw [← e] at hs
        obtain ⟨h3, -⟩ := slit_in_box hJ hk hw.1 (by linarith) hw.2 hs
        exact hafter u ⟨h, hu.2⟩ ⟨w, ⟨⟨by linarith, by linarith⟩, hw.2⟩, e⟩
      · exact late_off hJ hA hk hi0 hi h1 (hdh hum) hs
  -- the first time close to the end
  have h8 : closure (J.e.near (8 * J.L)) ⊆ J.e.near (7 * J.L) := N11_4Rfl.closure_near_sub (by linarith)
  have hsI : Icc t 1 ⊆ unitInterval := Icc_subset_Icc_left ht.1
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := N11_4Avt.first_exit ht1.le (hdc.mono hsI) (O := (closure (J.e.near (8 * J.L)))ᶜ)
    isClosed_closure.isOpen_compl (fun h => by
      refine disjoint_left.1 (N11_4Wlk.Rba.area_off hJ (show J.L < 7 * J.L by linarith)) ?_ (subset_closure (h8 h))
      exact hζe ▸ ⟨ζ, hζf, rfl⟩) (fun h => h (subset_closure (hd1 ▸ N11_4Rfl.end_near _ _)))
  have hue : d.run u ∈ closure (J.e.near (8 * J.L)) := not_not.1 hu1
  have hend : ∀ v ∈ Icc t u, d.run v ≠ J.e.turn (pt 0) := by
    intro v hv e
    have he : J.e.turn (pt 0) ∈ J.e.near (8 * J.L) := N11_4Rfl.end_near _ _
    rcases hv.2.lt_or_eq with h | rfl
    · exact hu2 v ⟨hv.1, h⟩ (subset_closure (e ▸ he))
    · obtain ⟨q, hq, ⟨w, hw, rfl⟩⟩ := mem_closure_iff.1 hu3 _ (N10_9Fin.isOpen_near J.e (8 * J.L)) (e ▸ he)
      exact hu2 w hw (subset_closure hq)
  -- the part in the box
  set X₁ : Set ℂ := {z : ℂ | (-1 ≤ z.re ∧ z.re ≤ ζ.re) ∧ (ζ.im ≤ z.im ∧ z.im ≤ ζ.im)} with hX₁
  set X₂ : Set ℂ := {z : ℂ | (-1 ≤ z.re ∧ z.re ≤ -1 / 2) ∧ (-2 ≤ z.im ∧ z.im ≤ 2)} with hX₂
  have cv : ∀ a b c d : ℝ, Convex ℝ {z : ℂ | (a ≤ z.re ∧ z.re ≤ b) ∧ (c ≤ z.im ∧ z.im ≤ d)} := fun a b c d =>
    ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter ((convex_halfSpace_im_ge c).inter (convex_halfSpace_im_le d))
  have cl : ∀ a b c d : ℝ, IsClosed {z : ℂ | (a ≤ z.re ∧ z.re ≤ b) ∧ (c ≤ z.im ∧ z.im ≤ d)} := fun a b c d =>
    ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)).inter
      ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const))
  have hζi := abs_le.1 hζ.2
  have s1 : X₁ ⊆ K₀ := fun z hz => ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, abs_le.2 ⟨by linarith [hz.2.1, hζi.1], by linarith [hz.2.2, hζi.2]⟩⟩
  have s2 : X₂ ⊆ K₀ := fun z hz => ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hX : IsPreconnected (X₁ ∪ X₂) := IsPreconnected.union (⟨-1, ζ.im⟩ : ℂ) ⟨⟨le_rfl, hζ.1.1⟩, le_rfl, le_rfl⟩
    ⟨⟨le_rfl, by norm_num⟩, hζi.1, hζi.2⟩ (cv _ _ _ _).isPreconnected (cv _ _ _ _).isPreconnected
  have hXK : X₁ ∪ X₂ ⊆ K₀ := union_subset s1 s2
  have hζX : ζ ∈ X₁ ∪ X₂ := Or.inl ⟨⟨hζ.1.1, le_rfl⟩, le_rfl, le_rfl⟩
  have hIu : Icc t u ⊆ unitInterval := (Icc_subset_Icc_right hu.2).trans hsI
  refine ⟨B.F '' (X₁ ∪ X₂) ∪ d.run '' Icc t u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (N11_4FrD.box_compact hB ((cl _ _ _ _).union (cl _ _ _ _)) (hXK.trans mid_sub)).union
      (isCompact_Icc.image_of_continuousOn (hdc.mono hIu))
  · exact IsPreconnected.union (d.run t) (hζe ▸ mem_image_of_mem _ hζX) (mem_image_of_mem _ ⟨le_rfl, hu.1.le⟩)
      (hX.image _ (hB.1.mono (hXK.trans mid_sub))) (isPreconnected_Icc.image _ (hdc.mono hIu))
  · rintro p (hp | ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inl (image_mono hXK hp))
    · have h1 : d.run v ∈ d.trace := mem_image_of_mem _ (hIu hv)
      obtain ⟨i, hi, h2⟩ := hpat.2 _ h1
      exact patch_hull hi h2 (hdh h1)
  · rw [disjoint_left]
    rintro _ (⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩) hs
    · obtain ⟨h1, h2⟩ := slit_in_box hJ hk (mid_sub (hXK hw)) (by
        rcases hw with hw | hw
        · linarith [hw.1.2]
        · linarith [hw.1.2]) (hXK hw).2 hs
      rcases hw with hw | hw
      · rcases hζb with h3 | h3
        · linarith [hw.1.2]
        · rw [show w.im = ζ.im from le_antisymm hw.2.2 hw.2.1, h3] at h2; linarith
      · linarith [hw.1.2]
    · exact hdk v ⟨hv.1, hv.2.trans hu.2⟩ hs
  · rintro (⟨w, hw, e⟩ | ⟨v, hv, e⟩)
    · exact N11_4FrC.turn_ne J.e (e ▸ hB.2.2 ⟨w, mid_sub (hXK hw), rfl⟩)
    · exact hend v hv e
  · refine Or.inl (mem_image_of_mem _ (Or.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩)) <;> norm_num
  · exact ⟨d.run u, Or.inr (mem_image_of_mem _ ⟨hu.1.le, le_rfl⟩), h8 hue⟩

end Lib.N11_4Awt
end IGBlueprint
