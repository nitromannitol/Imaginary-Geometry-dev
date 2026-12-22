import IGBlueprint.Lib.N29_8FinTrk

/-!
# Node 29.8: the driver of an injective half path sits at the tip

`tip_eq`: the hydrodynamic inverse takes the driver to the tip. `Fi_mid`: it takes the points between the
edges to the track.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE
open InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {s t T : ℝ≥0} {d : Side} {x y : ℝ} {W : ℝ≥0 → ℝ}

theorem cap_strict (ha : a.valid) (hi : Function.Injective a.η) : StrictMono a.cap :=
  ((n29_3 a ha).2.2.2.2.2.2.2 hi).1

theorem driven_cont (ha : a.valid) (hW : a.driven W) : Continuous W := capCont ha hW.2.1

theorem driven_flat (hW : a.driven W) (s t : ℝ≥0) (h : a.cap s = a.cap t) : W s = W t := by
  obtain ⟨-, -, w, rfl, -⟩ := hW
  simp only [Function.comp_apply, h]

theorem driven_hull (ha : a.valid) (hi : Function.Injective a.η) (hW : a.driven W) (ht : t < T) :
    Kf a t = fwdHull (Wc a W T) (a.cap t) := by
  have hc := driven_cont ha hW
  have hf := driven_flat hW
  obtain ⟨h0, -, w, hw, he⟩ := hW
  have hlt : (a.cap t : ℝ) < a.cap T := by exact_mod_cast cap_strict ha hi ht
  have h1 : fwdHull (Wc a W T) (a.cap t) = fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) := by
    refine N29_3.fwdHull_eq_of_eqOn_margin (Wc_cont ha hc hf) (NNReal.coe_nonneg _) hlt fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := exists_time ha hr
    rw [Wc_cap ha hf hq, Real.toNNReal_coe, hw]; rfl
  have h2 := he t
  rw [ext_eq ha] at h2
  have h3 : fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) ⊆ QH := by
    rw [← h1]; exact (isHPHull_fwdHull (Wc_cont ha hc hf) (NNReal.coe_nonneg _)).1
  have h4 : Kf a t ⊆ QH := (hull ha t).1
  rw [h1]
  change QH \ _ = QH \ _ at h2
  rw [← sdiff_sdiff_cancel_left h4, h2, sdiff_sdiff_cancel_left h3]

theorem driven_map (ha : a.valid) (hi : Function.Injective a.η) (hW : a.driven W) (ht : t < T) :
    EqOn (Gf a t) (fun z => fwdMap (Wc a W T) (a.cap t) z + W t) (QH \ Kf a t) := by
  have hc := driven_cont ha hW
  have hf := driven_flat hW
  have h1 := isMapOut_fwdMap (Wc_cont (T := T) ha hc hf) (Wc_zero ha hf hW.1) (NNReal.coe_nonneg (a.cap t))
  rw [← driven_hull ha hi hW ht, Wc_cap ha hf ht.le] at h1
  exact IsMapOut.eqOn (hull ha t) (mapOut ha t) h1

/-- **The driver goes to the tip.** -/
theorem tip_eq (ha : a.valid) (hi : Function.Injective a.η) (hW : a.driven W) (t : ℝ≥0) :
    Fi a t (W t) = a.η t := by
  have hc := driven_cont ha hW
  have hf := driven_flat hW
  set T : ℝ≥0 := t + 1 with hT
  have htT : t < T := by rw [hT]; exact lt_add_one t
  set u := Wc a W T with hu
  have huc : Continuous u := Wc_cont ha hc hf
  have hu0 : u 0 = 0 := Wc_zero ha hf hW.1
  have hcs := cap_strict ha hi
  have hinv : ∀ r, inv a (a.cap r) = r := fun r => hcs.injective (cap_inv (t := r) ha le_rfl)
  have htr : IsLoewnerTraceLT u (a.cap T) (fun r : ℝ => a.η (inv a r.toNNReal)) := by
    refine ⟨?_, ?_, fun q hq hqT => ?_⟩
    · have : inv a (0 : ℝ).toNNReal = 0 := by
        have h := hinv 0
        rw [cap_zero ha] at h
        rw [Real.toNNReal_zero]; exact h
      simp only [this]; exact ha.2.1
    · exact (hat_cont (T := T) ha (fun s t h => congrArg a.η (hcs.injective h)) ha.1.continuousOn).mono
        Ico_subset_Icc_self
    · obtain ⟨r, hr, rfl⟩ := exists_time ha (T := T) ⟨hq, hqT.le⟩
      have hrT : r < T := hcs.lt_iff_lt.1 (by exact_mod_cast hqT)
      rw [← driven_hull ha hi hW hrT]
      unfold Kf
      congr 1
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨a.cap q, ⟨NNReal.coe_nonneg _, by exact_mod_cast cap_mono ha hq.2⟩, by simp only [Real.toNNReal_coe, hinv]⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨q', hq', rfl⟩ := exists_time ha (T := r) hq
        exact ⟨q', ⟨zero_le, hq'⟩, by simp only [Real.toNNReal_coe, hinv]⟩
  have hlt : (a.cap t : ℝ) < a.cap T := by exact_mod_cast hcs htT
  have h1 := htr.tendsto_fwdMapInv_tip huc hu0 (NNReal.coe_nonneg (a.cap t)) hlt
  simp only [Real.toNNReal_coe, hinv] at h1
  have h2 : Tendsto (fun z : ℂ => fwdMapInv u (a.cap t) (z - W t)) (𝓝[QH] (W t : ℂ)) (𝓝 (a.η t)) := by
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun z : ℂ => z - W t) (𝓝 (W t : ℂ)) (𝓝 ((W t : ℂ) - W t)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z - (W t : ℂ)).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz
  have := N29_3R.neBot (W t)
  refine tendsto_nhds_unique (Fi_lim ha t (W t)) (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h3 : fwdMap u (a.cap t) (Fi a t z) = z - W t := by
    have h4 := driven_map ha hi hW htT ((Fi_conf ha t).2.mapsTo hz)
    rw [Gf_Fi ha hz] at h4
    simp only at h4
    rw [eq_sub_iff_add_eq]; exact h4.symm
  rw [← h3]
  have h5 := (Fi_conf ha t).2.mapsTo hz
  rw [driven_hull ha hi hW htT] at h5
  exact QuantumZipper.RS.fwdMapInv_fwdMap huc hu0 (NNReal.coe_nonneg _) h5

theorem driven_mem (ha : a.valid) (hi : Function.Injective a.η) (hW : a.driven W) (t : ℝ≥0) :
    W t ∈ Icc (a.edge .left t) (a.edge .right t) := by
  have key : ∀ d : Side, d.sign * W t ≤ d.sign * a.edge d t := fun d => by
    by_contra h
    obtain ⟨x, -, hx, hn⟩ := Fi_out ha (not_le.1 h)
    rw [tip_eq ha hi hW] at hx
    exact hn (by rw [← hx]; exact ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
  have h1 := key .left
  have h2 := key .right
  simp only [Side.sign] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem driven_drv (ha : a.valid) (hi : Function.Injective a.η) (hW : a.driven W) (T : ℝ≥0) :
    Drv a (Wc a W (T + 1)) W T where
  val := ha
  c := Wc_cont ha (driven_cont ha hW) (driven_flat hW)
  z := Wc_zero ha (driven_flat hW) hW.1
  eq _ ht := Wc_cap ha (driven_flat hW) (ht.trans (le_add_of_nonneg_right zero_le_one))
  hullE _ ht := driven_hull ha hi hW (ht.trans_lt (lt_add_one T))
  mapE t ht z hz := by
    rw [Wc_cap ha (driven_flat hW) (ht.trans (le_add_of_nonneg_right zero_le_one))]
    exact driven_map ha hi hW (ht.trans_lt (lt_add_one T)) hz
  mem t _ := driven_mem ha hi hW t

/-- **Points between the edges** go to the track. -/
theorem Fi_mid (ha : a.valid) (hi : Function.Injective a.η) (hW : a.driven W)
    (hy : y ∈ Ioo (a.edge .left t) (a.edge .right t)) : Fi a t y ∈ a.track t := by
  by_contra hn
  obtain ⟨h1, h2, h3⟩ := Fi_bdry ha (t := t) y
  have him : (Fi a t y).im = 0 := h3.resolve_right hn
  set x : ℝ := (Fi a t y).re with hx
  have hxe : Fi a t y = (x : ℂ) := Complex.ext rfl (by simp [him])
  rw [hxe] at h1 h2 hn
  have hx0 : x ≠ 0 := fun h => hn (by
    rw [h]; exact ⟨0, ⟨le_rfl, zero_le⟩, by rw [ha.2.1]; simp⟩)
  have hKc : IsCompact (a.η '' Icc 0 t) := N29_3.isCompact_image ha.1 t
  have hfree : HalfPlaneSep.IsFreeAt (a.η '' Icc 0 t) (x : ℂ) := by
    refine (HalfPlaneSep.isFreeAt_or_isTrappedAt hKc.isClosed hn).resolve_right ?_
    rintro ⟨ε, hε, hdis⟩
    obtain ⟨z, hz, hzb⟩ := Metric.mem_closure_iff.1 h1 ε hε
    exact Set.disjoint_left.1 hdis (by rw [mem_ball, dist_comm]; exact hzb) hz
  obtain ⟨ε, hε, hsub⟩ := hfree
  have hdr := driven_drv ha hi hW t
  have hd : Disjoint (ball (x : ℂ) ε) (fwdHull (Wc a W (t + 1)) (a.cap t)) := by
    rw [← hdr.hullE t le_rfl]
    refine Set.disjoint_left.2 fun z hz hK => ?_
    exact (hsub ⟨hz, (hull ha t).1 hK⟩).2 hK
  obtain ⟨v, hv⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball hdr.c hdr.z hx0
    (NNReal.coe_nonneg (a.cap t)) hε hd
  -- the side of the free point
  obtain ⟨d, hdx⟩ : ∃ d : Side, 0 < d.sign * x := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have hal : Alive (fun r => d.sign * Wc a W (t + 1) r) (d.sign * x) (a.cap t) := by
    have hc : Continuous fun r => d.sign * Wc a W (t + 1) r := continuous_const.mul hdr.c
    obtain ⟨v', hv'⟩ : ∃ v', QuantumZipper.IsForwardSol (fun r => d.sign * Wc a W (t + 1) r)
        ((d.sign * x : ℝ) : ℂ) (a.cap t) v' := by
      rcases sign_or d with h | h
      · rw [h]; simp only [one_mul]; exact ⟨v, hv⟩
      · rw [h]; simp only [neg_mul, one_mul]
        exact (exists_isForwardSol_neg_iff).2 ⟨v, hv⟩
    exact Sec7.Lemma76E.alive_of_isForwardSol hc (NNReal.coe_nonneg _) (by simp only [hdr.z, mul_zero]; exact hdx) hv'
  have hext : a.extent d t < d.sign * x := by
    by_contra h
    exact hdr.not_alive le_rfl (not_lt.1 h) hal
  obtain ⟨ρ, hρ, hρd⟩ := N29_4Fin.free ha hext
  have h5 := N29_3R.tendsto_bv (hull ha t) (mapOut ha t) hρ hρd
  have h6 := Fi_lim ha t y
  rw [hxe] at h6
  have h7 := h5.comp (tendsto_nhdsWithin_iff.2 ⟨h6, by
    filter_upwards [self_mem_nhdsWithin] with z hz using ((Fi_conf ha t).2.mapsTo hz).1⟩)
  have := N29_3R.neBot y
  have h8 : N29_3R.bv (Gf a t) x = (y : ℂ) := by
    refine tendsto_nhds_unique h7 (Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with z hz using (Gf_Fi ha hz).symm
  have h9 : d.sign * a.edge d t ≤ d.sign * y := by
    obtain ⟨hbd, he⟩ := edge_sInf (s := d) (t := t) ha
    rw [he]
    refine csInf_le hbd ⟨d.sign * x, hext, ?_⟩
    show d.sign * (N29_3R.bv (Gf a t) (d.sign * (d.sign * x))).re = _
    rw [sgn_mul, h8, Complex.ofReal_re]
  cases d <;> simp only [Side.sign] at h9
  · linarith [hy.1]
  · linarith [hy.2]

end IGBlueprint.Lib.N29_8Fin
