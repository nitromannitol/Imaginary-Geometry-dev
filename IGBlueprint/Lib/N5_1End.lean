import IGBlueprint.Lib.N5_1F
import IGBlueprint.Lib.N5_1
import IGBlueprint.Lib.N2_8
import InteractingSLE.Spec.Exist.StagedLaw3Pos
import InteractingSLE.Spec.Supplement.GW4LeafConn

/-!
# Node 5.1: the end point at a finite lifetime

Along one path with a finite lifetime `T = ζ`, suppose that the trace ends at a real point
`x > 0` that is alive before `T`, and that the right marks up to `x` weigh more than `-2`.
This is impossible (`end_core`):

* `x` is swallowed at `T`, so `G_r(x) → 0` as `r ↑ T` (Lemma (F), `N5_1F.tendsto_fwdMap_of_tip`);
* a right mark `x_j ≤ x` stays between the driver and the real flow of `x` (Leo's
  `Exist.StagedLaw.le_re_of_mark`, `markPos_eq`), so it collides with the driver at `T`;
* a right mark `x_j > x` is alive before `T`; if it collided at `T`, its real flow would tend to
  `0` and the trace at `T` would be a real point `≥ x_j` (Leo's
  `Aux25.exists_eq_ray_of_tendsto_fwdMap`);
* the driver at `T` is at least `x > 0`, so no left mark collides;
* hence the colliding right group is the set of marks `≤ x`, of weight above `-2`, against the
  threshold condition at the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (fwdMap IsForwardSol)

namespace IGBlueprint.Lib.N5_1End

open IGBlueprint InteractingSLE InteractingSLE.Exist.StagedLaw

section Path

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- A right mark, centred, is a mark of the real-time driver on `[0, S]` before the lifetime. -/
theorem isMark_vR (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ) (j : Fin nR) {S : ℝ}
    (hS : 0 ≤ S) (hSζ : (S.toNNReal : ℝ≥0∞) < ζ) :
    IsMark (fun r : ℝ => w r.toNNReal) S (xR j) (fun r => vR j r.toNNReal - w r.toNNReal) := by
  have hle : ∀ r : ℝ, r ≤ S → (r.toNNReal : ℝ≥0∞) < ζ := fun r hr =>
    lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_toNNReal hr) hSζ
  refine ⟨fun r hr => sub_nonneg.2 (h.w_le_vR (hle r hr.2) j), fun r hr => ?_, ?_, ?_⟩
  · have e := h.vR_eq (hle r hr.2) j
    rw [Real.coe_toNNReal r hr.1] at e
    show vR j r.toNNReal - w r.toNNReal = xR j - w r.toNNReal +
      ∫ s in (0 : ℝ)..r, 2 / (vR j s.toNNReal - w s.toNNReal)
    rw [e]
    ring
  · have hi := (h.integrable_gapR hSζ j).const_mul (-2)
    rw [Real.coe_toNNReal S hS] at hi
    refine hi.congr fun r _ => ?_
    change -2 * (w r.toNNReal - vR j r.toNNReal)⁻¹ = 2 / (vR j r.toNNReal - w r.toNNReal)
    rw [show w r.toNNReal - vR j r.toNNReal = -(vR j r.toNNReal - w r.toNNReal) by ring, inv_neg]
    ring
  · refine measure_mono_null (fun r hr => ?_) (h.volume_collisionR j)
    exact ⟨hr.1.1, hle r hr.1.2, (sub_eq_zero.1 hr.2).symm⟩

/-- **The end point at a finite lifetime** is not a real point `x > 0`, alive before the
lifetime, with right weight up to `x` above `-2`. -/
theorem end_core (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ) (hord : IsOrderedForceWord xL xR)
    (hwc : Continuous w) (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j))
    {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w ζ η) {T : ℝ≥0} (hTζ : (T : ℝ≥0∞) = ζ)
    {x : ℝ} (hx : 0 < x) (hηT : η T = x)
    (halive : ∀ s : ℝ≥0, s < T → ∃ u, IsForwardSol (fun r : ℝ => w r.toNNReal) (x : ℂ) s u)
    (hS : -2 < ∑ j ∈ Finset.univ.filter (fun j => xR j ≤ x), ρR j) : False := by
  set U : ℝ → ℝ := fun r => w r.toNNReal with hUdef
  have hU : Continuous U := hwc.comp continuous_real_toNNReal
  have hU0 : U 0 = 0 := by
    show w (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact h.w_zero
  have hT0 : 0 < T := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, hη.1] at hηT
    have := congrArg Complex.re hηT
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hTR : (0 : ℝ) < T := NNReal.coe_pos.2 hT0
  have hlt : ∀ s : ℝ≥0, s < T → (s : ℝ≥0∞) < ζ := fun s hs => hTζ ▸ ENNReal.coe_lt_coe.2 hs
  have hrlt : ∀ r ∈ Ico (0 : ℝ) T, r.toNNReal < T := fun r hr =>
    (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
  -- the trace in real time
  set γ : ℝ → ℂ := fun r => η r.toNNReal with hγdef
  have hγc : ContinuousOn γ (Icc 0 (T : ℝ)) :=
    hη.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTζ.le
  have hfill : ∀ t ∈ Ico (0 : ℝ) T, IsFilling (QuantumZipper.fwdHull U t) (γ '' Icc 0 t) := by
    intro t ht
    have hf := hη.2.2 t.toNNReal (hlt _ (hrlt t ht))
    rw [Real.coe_toNNReal _ ht.1] at hf
    rw [hγdef, N2_8.image_real_Icc η ht.1]
    exact hf
  have hγ0 : γ 0 = 0 := by
    show η (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hη.1
  have hγT : γ T = x := by
    show η (T : ℝ).toNNReal = x
    rw [Real.toNNReal_coe]; exact hηT
  have halr : ∀ r ∈ Ico (0 : ℝ) T, ∃ u, IsForwardSol U (x : ℂ) r u := fun r hr => by
    have := halive _ (hrlt r hr)
    rwa [Real.coe_toNNReal _ hr.1] at this
  -- Lemma (F)
  have hlim := N5_1F.tendsto_fwdMap_of_tip hU hU0 hTR hx hγ0 hγc hfill halr hγT
  have hGx : Tendsto (fun r => (fwdMap U r x).re) (𝓝[<] (T : ℝ)) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp hlim
    simpa [Function.comp_def] using this
  have hev : ∀ᶠ r in 𝓝[<] (T : ℝ), r ∈ Ico (0 : ℝ) T := by
    filter_upwards [Ioo_mem_nhdsLT hTR] with r hr using ⟨hr.1.le, hr.2⟩
  have hUT : Tendsto U (𝓝[<] (T : ℝ)) (𝓝 (w T)) := by
    have := (hU.tendsto (T : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (T : ℝ)))
    simpa [hUdef] using this
  have hvT : ∀ j, Tendsto (fun r : ℝ => vR j r.toNNReal - w r.toNNReal) (𝓝[<] (T : ℝ))
      (𝓝 (vR j T - w T)) := fun j => by
    have hc : Continuous (fun r : ℝ => vR j r.toNNReal - w r.toNNReal) :=
      ((hRc j).comp continuous_real_toNNReal).sub hU
    have := (hc.tendsto (T : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (T : ℝ)))
    simpa using this
  -- the driver at `T` is at least `x`
  have hwT : x ≤ w T := by
    have hge : ∀ᶠ r in 𝓝[<] (T : ℝ), x ≤ (fwdMap U r x).re + U r := by
      filter_upwards [hev] with r hr
      obtain ⟨u, hu⟩ := halr r hr
      have hm := re_add_monotoneOn hU hU0 hx hr.1 hu ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
      simp only at hm
      rw [re_sol_zero hU0 hr.1 hu, hU0, add_zero] at hm
      rwa [fwdMap_eq_of_isForwardSol hU hu ⟨hr.1, le_rfl⟩]
    have := ge_of_tendsto (hGx.add hUT) hge
    simpa using this
  -- marks up to `x` collide at `T`
  have hcoll : ∀ j, xR j ≤ x → vR j T = w T := by
    intro j hjx
    have h1 : w T ≤ vR j T := N2_7Run.le_at hwc (hRc j) hT0 fun s hs => h.w_le_vR (hlt s hs) j
    have hle : ∀ᶠ r in 𝓝[<] (T : ℝ),
        vR j r.toNNReal - w r.toNNReal ≤ (fwdMap U r x).re := by
      filter_upwards [hev] with r hr
      obtain ⟨u, hu⟩ := halr r hr
      have hd := isMark_vR h j hr.1 (hlt _ (hrlt r hr))
      rw [fwdMap_eq_of_isForwardSol hU hu ⟨hr.1, le_rfl⟩]
      rcases hjx.lt_or_eq with hjx | hjx
      · exact le_re_of_mark hU hU0 hr.1 hd hjx hu r ⟨hr.1, le_rfl⟩
      · have e1 := markPos_eq hU hU0 hr.1 hd
        have e2 := markPos_eq hU hU0 hr.1 (isMark_of_isForwardSol hU hU0 hx hr.1 hu)
        rw [hjx] at e1
        exact (e1.symm.trans e2).le
    have h2 := le_of_tendsto_of_tendsto (hvT j) hGx hle
    linarith
  -- marks beyond `x` do not collide at `T`
  have hfar : ∀ j, x < xR j → vR j T ≠ w T := by
    intro j hjx he
    have hy : 0 < xR j := hx.trans hjx
    have haly : ∀ r ∈ Ico (0 : ℝ) T, ∃ u, IsForwardSol U (xR j : ℂ) r u := fun r hr =>
      Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol hU hU0 hx hjx hr.1 (halr r hr)
    have hlimy : Tendsto (fun r => fwdMap U r (xR j)) (𝓝[<] (T : ℝ)) (𝓝 0) := by
      have hc : Tendsto (fun r : ℝ => ((vR j r.toNNReal - w r.toNNReal : ℝ) : ℂ)) (𝓝[<] (T : ℝ))
          (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto _).comp (hvT j)
        rw [he, sub_self, Complex.ofReal_zero] at this
        exact this
      refine hc.congr' ?_
      filter_upwards [hev] with r hr
      obtain ⟨u, hu⟩ := haly r hr
      have hd := isMark_vR h j hr.1 (hlt _ (hrlt r hr))
      have e1 := markPos_eq hU hU0 hr.1 hd
      have e2 := markPos_eq hU hU0 hr.1 (isMark_of_isForwardSol hU hU0 hy hr.1 hu)
      rw [fwdMap_eq_ofReal_re hU hu ⟨hr.1, le_rfl⟩, fwdMap_eq_of_isForwardSol hU hu ⟨hr.1, le_rfl⟩]
      exact congrArg _ (e1.symm.trans e2)
    obtain ⟨b, hb, hγb⟩ := Aux25.exists_eq_ray_of_tendsto_fwdMap hU hU0 hTR hy hγ0 hγc hfill
      haly hlimy
    rw [hγT] at hγb
    have := Complex.ofReal_injective hγb
    linarith
  -- the threshold condition at the lifetime
  have hTend : Tendsto (fun s => (w s, fun i => vL i s, fun i => vR i s)) (𝓝[<] T)
      (𝓝 (w T, fun i => vL i T, fun i => vR i T)) := by
    have hc : Continuous (fun s => (w s, fun i => vL i s, fun i => vR i s)) :=
      hwc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hthr := h.threshold_of_tendsto hT0 hTζ hTend
  have hL : ∑ i ∈ Finset.univ.filter (fun i => vL i T = w T), ρL i = 0 := by
    refine Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 ?_
    have h1 : vL i T ≤ xL i :=
      N2_7Run.le_at (hLc i) continuous_const hT0 fun s hs => h.vL_le_xL (hlt s hs) i
    have h3 := hord.2.1 i
    intro he
    linarith
  have hR : Finset.univ.filter (fun j => vR j T = w T) =
      Finset.univ.filter (fun j => xR j ≤ x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      by_contra hlt'
      exact hfar j (lt_of_not_ge hlt') he
    · exact hcoll j
  rcases hthr with h1 | h1
  · rw [hL] at h1; linarith
  · rw [hR] at h1; linarith

end Path

/-! ### On a stage -/

theorem cum_right_eq (w : Word) (hw : w.ordered) (x : ℝ) :
    w.cum .right x = ∑ j ∈ Finset.univ.filter (fun j => w.xR j ≤ x), w.ρR j := by
  have h : w.cum .right x = ∑ i : Fin w.right.length, if |w.xR i| ≤ x then w.ρR i else 0 := rfl
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hw.2.2.2 i)]

theorem cum_left_eq (w : Word) (hw : w.ordered) {x : ℝ} (hx : x < 0) :
    w.cum .left |x| = ∑ j ∈ Finset.univ.filter (fun j => (-w.xL) j ≤ -x), w.ρL j := by
  have h : w.cum .left |x| = ∑ i : Fin w.left.length, if |w.xL i| ≤ |x| then w.ρL i else 0 := rfl
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    rw [abs_of_nonpos (hw.2.1 i), abs_of_neg hx, Pi.neg_apply]

/-- **The end point of a stage at a finite lifetime is not in `J`**, given that the rationals of
`J` stay exposed before the lifetime. -/
theorem end_stage {q : ℝ} {w : Word} (hw : w.ordered) (a : Stage) {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life)
    (hfr : a.toDrive.frozen w) (hgen : a.generated) {s : Side} {J : Set ℝ} {r : ℝ}
    (hJ : OpenReading w s J r) (hr : -2 < r)
    (hexp : ∀ q : ℚ, (q : ℝ) ∈ J → ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.exposed q t) :
    a.life ≠ ⊤ → ∀ x ∈ J, a.η a.life.toNNReal ≠ (x : ℂ) := by
  intro hl x hx hηx
  have hfp := hp.isForcePath
  have hWc : Continuous a.W := hfr.1
  have hW0 : a.W 0 = 0 := hfp.w_zero
  have hTζ : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
  have hlt : ∀ t : ℝ≥0, t < a.life.toNNReal → (t : ℝ≥0∞) < a.life := fun t ht =>
    hTζ ▸ ENNReal.coe_lt_coe.2 ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ.1 x hx
  have hxs : 0 < s.sign * x := hJ.2.2.1 hx
  have hcum := hJ.2.2.2 x hx
  cases s with
  | right =>
    have hx0 : 0 < x := by simp only [Side.sign] at hxs; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show max (x - ε) 0 < x from max_lt (by linarith) hx0)
    have hq0 : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
    have hqJ : (q : ℝ) ∈ J := hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨(le_max_left _ _).trans_lt hq1, by linarith⟩)
    refine end_core hfp hw hWc (fun i => hfr.2.1 .left i) (fun j => hfr.2.1 .right j) hgen.1
      hTζ hx0 hηx (fun t ht => N2_7Run.exposed_of_le a.toDrive hWc hW0 hq0 hq2.le
        (hexp q hqJ t (hlt t ht))) ?_
    rw [← cum_right_eq w hw x, ← abs_of_pos hx0, hcum]
    exact hr
  | left =>
    have hx0 : x < 0 := by simp only [Side.sign] at hxs; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show x < min (x + ε) 0 from lt_min (by linarith) hx0)
    have hq0 : (q : ℝ) < 0 := hq2.trans_le (min_le_right _ _)
    have hqJ : (q : ℝ) ∈ J := hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, hq2.trans_le (min_le_left _ _)⟩)
    have hnW : Continuous (N15_2.negDrive a.toDrive).W := hWc.neg
    have hnW0 : (N15_2.negDrive a.toDrive).W 0 = 0 := by
      show -a.W 0 = 0
      rw [hW0, neg_zero]
    have hord : IsOrderedForceWord (-w.xR) (-w.xL) :=
      ⟨fun i j hij => neg_le_neg (hw.2.2.1 hij), fun i => neg_nonpos.2 (hw.2.2.2 i),
        fun i j hij => neg_le_neg (hw.1 hij), fun i => neg_nonneg.2 (hw.2.1 i)⟩
    refine end_core hp.reflect.isForcePath hord hWc.neg
      (fun i => (hfr.2.1 .right i).neg) (fun j => (hfr.2.1 .left j).neg)
      (LP.isGeneratingTrace_reflect hgen.1) hTζ (x := -x) (by linarith) ?_
      (fun t ht => ?_) ?_
    · simp [LP.reflectC, hηx]
    · have h1 := (N15_2.exposed_negDrive a.toDrive q t).2 (hexp q hqJ t (hlt t ht))
      exact N2_7Run.exposed_of_le (N15_2.negDrive a.toDrive) hnW hnW0 (by linarith)
        (by linarith) h1
    · rw [← cum_left_eq w hw hx0, hcum]
      exact hr

/-- **Node 5.1 from the passive core**: if every rational of `J` stays exposed before the
lifetime almost surely, the chord misses `J`. -/
theorem n5_1_of_core {k : ℝ} {w : Word} {s : Side} {J : Set ℝ} {r : ℝ} (hk : ordinary k)
    (hw : w.ready) (hJ : OpenReading w s J r) (hr : avoid k ≤ r)
    (hcore : ∀ q : ℚ, (q : ℝ) ∈ J → ∀ᵐ a ∂stageLaw k w,
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.exposed q t) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J := by
  have hr2 : -2 < r := by
    have : avoid k = k / 2 - 2 := rfl
    linarith [hk.1]
  have hc : ∀ᵐ a ∂stageLaw k w, ∀ q : ℚ, (q : ℝ) ∈ J →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.exposed q t := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ J
    · filter_upwards [hcore q hq] with a ha _ using ha
    · exact Eventually.of_forall fun a h => absurd h hq
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  rw [← hlaw] at hc
  have h' := ae_of_ae_map hXa hc
  rw [N6_3.chordal_eq_raw hk.1 hw.1 hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
    (N5_1.measurableSet_disjoint hJ.1)).2 ?_
  have hdr := N9_2Flow.ae_driver hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [h', hdr, hE.2.2.2.2, hae] with ω hω hd hp hfg
  show Disjoint (Curve.ofRaw (PathMeasurable.raw (X ω))).realTrace J
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hd.1)]
  refine Set.disjoint_left.2 fun x hx hxJ => ?_
  obtain ⟨t, ht, hη⟩ := N5_1.hit_time hd.1 hx
  exact N5_1.side_path hd.1 hd.2.1 hd.2.2 hJ.1 hJ.2.2.1 hω
    (end_stage hw.1 (X ω) hp hfg.1 hfg.2 hJ hr2 hω) t ht x hxJ hη

end IGBlueprint.Lib.N5_1End
