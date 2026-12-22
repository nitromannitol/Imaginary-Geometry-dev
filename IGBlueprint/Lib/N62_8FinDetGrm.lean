import IGBlueprint.Lib.N62_8FinDetSplit
import IGBlueprint.Lib.N62_8FinDetDsc
import IGBlueprint.Lib.N36_1FinTime
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N4_6ForwardValue
import InteractingSLE.Spec.RealContact.TermChart

/-!
# Node 62.8: the cap after the restart

`off_hull`: a connected set off the trace with a point off the hull is off the hull.
`im_zero`: the forward map tends to the real line where the curve comes to the real line or to the trace.
`exists_germ`: in the picture of `Cut` the forward map takes the cap to a real conformal germ.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open InteractingSLE
open QuantumZipper (Hbar fwdMapInv fwdMap fwdHull)

local notation "HH" => QuantumZipper.H

theorem off_hull {W : ℝ → ℝ} {t : ℝ} {K P : Set ℂ} (hK : IsCompact K) (he : fwdHull W t = fillH K)
    (hP : IsPreconnected P) (hPH : P ⊆ HH) (hd : ∀ z ∈ P, z ∉ K) {z₀ : ℂ} (hz₀ : z₀ ∈ P) (h₀ : z₀ ∉ fwdHull W t) :
    P ⊆ HH \ fwdHull W t := by
  intro z hz
  refine ⟨hPH hz, fun hzK => ?_⟩
  rw [he] at hzK h₀
  have hc := hK.isClosed.closure_eq
  rcases hzK.2 with h | h
  · rw [hc] at h; exact hd z hz h
  · refine h₀ ⟨hPH hz₀, Or.inr (h.subset ?_)⟩
    have h1 : P ⊆ connectedComponentIn (HH \ closure K) z :=
      hP.subset_connectedComponentIn hz fun y hy => ⟨hPH hy, by rw [hc]; exact hd y hy⟩
    rw [connectedComponentIn_eq (h1 hz₀)]

theorem trace_sub_hull {W : ℝ → ℝ} {t : ℝ} {K : Set ℂ} (he : fwdHull W t = fillH K) {z : ℂ} (hz : z ∈ K) (hH : z ∈ HH) :
    z ∈ fwdHull W t := by
  rw [he]; exact ⟨hH, Or.inl (subset_closure hz)⟩

/-- Near a live real point the half-plane is off the hull. -/
theorem live_off {W : ℝ → ℝ} (hW : Continuous W) {t : ℝ} (ht : 0 ≤ t) {p : ℂ} {u : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol W p t u) : ∃ e > 0, ∀ z ∈ HH, ‖z - p‖ < e → z ∉ fwdHull W t := by
  obtain ⟨δ, hδ, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol ht hu
  have hE : 0 < Real.exp (2 / δ ^ 2 * t) := Real.exp_pos _
  exact ⟨δ / Real.exp (2 / δ ^ 2 * t), div_pos hδ hE, fun z hz h =>
    not_mem_fwdHull_of_isForwardSol hW hu hδ hlow hz ((lt_div_iff₀ hE).1 h)⟩

/-- **The boundary values are real.** -/
theorem im_zero {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) {T : ℂ → ℂ} {l : Filter ℂ} {p : ℂ}
    [l.IsCountablyGenerated] (hT : Tendsto T l (𝓝 p)) (hl : ∀ᶠ z in l, T z ∈ HH \ fwdHull W t)
    (hp : p ∉ HH \ fwdHull W t) : Tendsto (fun z => (fwdMap W t (T z)).im) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := RealContact.Term.exists_norm_fwdMap_sub_le hW h0 ht
  by_contra hn
  obtain ⟨ε, hε, hfr⟩ : ∃ ε > 0, ∃ᶠ z in l, ε ≤ (fwdMap W t (T z)).im := by
    rw [Metric.tendsto_nhds] at hn
    push Not at hn
    obtain ⟨ε, hε, h⟩ := hn
    refine ⟨ε, hε, (h.and_eventually hl).mono fun z hz => ?_⟩
    have h1 : 0 < (fwdMap W t (T z)).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht hz.2
    have := hz.1
    rwa [Real.dist_eq, sub_zero, abs_of_pos h1] at this
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently
    (hfr.and_eventually (hl.and (hT.eventually (ball_mem_nhds p one_pos))))
  have hb : ∀ n, fwdMap W t (T (u n)) ∈ closedBall p (C + 1) := fun n => by
    have h1 := hC _ (hu' n).2.1
    have h2 := (hu' n).2.2
    rw [mem_closedBall]
    refine (dist_triangle _ (T (u n)) _).trans (add_le_add ?_ h2.le)
    rwa [dist_eq_norm]
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_closedBall p (C + 1)).tendsto_subseq hb
  have hvH : v ∈ HH := by
    have h1 : ε ≤ v.im := ge_of_tendsto ((Complex.continuous_im.tendsto v).comp hv)
      (Eventually.of_forall fun n => (hu' (φ n)).1)
    exact hε.trans_le h1
  have h2 := (((QuantumZipper.RS.differentiableOn_fwdMapInv hW h0 ht) v hvH).continuousWithinAt.continuousAt
    (QuantumZipper.isOpen_H.mem_nhds hvH)).tendsto.comp hv
  have h3 : Tendsto (fun n => T (u (φ n))) atTop (𝓝 (fwdMapInv W t v)) := h2.congr fun n =>
    QuantumZipper.RS.fwdMapInv_fwdMap hW h0 ht (hu' (φ n)).2.1
  have h4 : Tendsto (fun n => T (u (φ n))) atTop (𝓝 p) := hT.comp (hu.comp hφ.tendsto_atTop)
  rw [tendsto_nhds_unique h4 h3] at hp
  exact hp (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 ht hvH)

variable {a : Stage} {w : Word} {s : Side} {q : ℝ} {τ : ℝ≥0} {T : ℂ → ℂ}

theorem ray_cases (s : Side) (x : ℝ) : x = 0 ∨ x ∈ s.ray ∨ x ∈ s.opp.ray := by
  rcases lt_trichotomy x 0 with h | h | h <;> cases s <;> simp [Side.ray, Side.opp, Side.sign, h]

theorem half_pre : IsPreconnected (halfDisk 2) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) 2)).isPreconnected

/-- **The cap after the restart.** -/
theorem exists_germ (hw : w.ordered) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (he : a.landingEnd w s q τ) (hc : ContinuousOn T (closure (halfDisk 2)))
    (hi : InjOn T (closure (halfDisk 2))) (hd : DifferentiableOn ℂ T (halfDisk 2)) (hH : MapsTo T (halfDisk 2) HH)
    (h00 : T 0 = a.η τ) (hwall : ∀ x ∈ s.ray, |x| ≤ 2 → (T x).im = 0 ∧ s.sign * (a.η τ).re < s.sign * (T x).re)
    (harc : ∀ x ∈ s.opp.ray, |x| ≤ 2 → T x ∈ a.η '' Iic τ) (hoff : ∀ z ∈ halfDisk 2, ∀ u ≤ τ, T z ≠ a.η u)
    (hwin : ∀ z ∈ closure (halfDisk 2), (T z).im = 0 → (T z).re ∉ w.marks ∧ 0 < s.sign * (T z).re) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 2) ∧ InjOn G (ball 0 2) ∧ G 0 = 0 ∧ MapsTo G (halfDisk 2) HH ∧
      (∀ x : ℝ, |x| < 2 → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re) ∧
      (∀ z ∈ base 2, a.zipChart τ (pt (G z)) = pt (T z)) ∧ (0 < τ) ∧
      (∀ z ∈ halfDisk 2, T z ∈ HH \ fwdHull a.toDrive.realDriver τ ∧ G z = fwdMap a.toDrive.realDriver τ (T z)) ∧
      (∀ s', ∀ y ∈ (a.reword w τ).sites s', ∀ u : ℝ, |u| < 2 → y = (G u).re → y = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 2, z.im < 0 → (G z).im < 0 := by
  set W := a.toDrive.realDriver with hWd
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0 = 0 := by simpa [W, Drive.realDriver] using h0
  have ht := he.1
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hη0 : a.η 0 = 0 := hg.1.1
  have hreal : (a.η τ).im = 0 := he.2.1.1
  have hray : (a.η τ).re ∈ s.ray := he.2.1.2.1
  have hτ : 0 < τ := pos_iff_ne_zero.2 fun h => by
    rw [h, hη0] at hray
    cases s <;> simp [Side.ray] at hray
  obtain ⟨T₀, U, hT₀, -, -, -, hη, hUE, -⟩ := tip_data hg hW h0 htr ht
  set K := (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (τ : ℝ) with hK
  have hKc : IsCompact K := hη.isCompact_image hT₀
  have hhull : fwdHull W τ = fillH K := by
    rw [← hη.2.2 τ hτ0 hT₀]
    exact (fwdHull_eq_of_eqOn hτ0 hT₀ fun r hr => hUE hr).symm
  have hKm : ∀ u ≤ τ, a.η u ∈ K := fun u hu => ⟨u, ⟨u.coe_nonneg, hu⟩, by dsimp only; rw [Real.toNNReal_coe]⟩
  have hKo : ∀ z ∈ halfDisk 2, T z ∉ K := fun z hz ⟨r, hr, h⟩ =>
    hoff z hz _ (Real.toNNReal_le_iff_le_coe.2 hr.2) h.symm
  obtain ⟨-, hsite, p, hp, hp'⟩ := landing_facts hw hg hW h0 htr he
  have hrc : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx => N36_1Fin.real_mem_cap (abs_le.1 hx)
  -- off the hull
  have hmH : ∀ z ∈ halfDisk 2, T z ∈ HH \ fwdHull W τ := by
    have h1 : s.sign ∈ s.ray ∧ |s.sign| ≤ 2 := by cases s <;> simp [Side.sign, Side.ray]
    obtain ⟨h2, h3⟩ := hwall _ h1.1 h1.2
    obtain ⟨-, u, hu⟩ := hp' _ h3
    obtain ⟨e, he0, hl⟩ := live_off hW' hτ0 hu
    have h4 : (((T s.sign).re : ℝ) : ℂ) = T s.sign := Complex.ext (by simp) (by simp [h2])
    rw [h4] at hl
    obtain ⟨δ, hδ, h5⟩ := Metric.continuousOn_iff.1 hc _ (hrc _ h1.2) e he0
    obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 (hrc _ h1.2) δ hδ
    have h6 := off_hull hKc hhull (half_pre.image _ (hc.mono subset_closure)) (image_subset_iff.2 hH)
      (by rintro _ ⟨y, hy, rfl⟩; exact hKo y hy) (mem_image_of_mem T hz)
      (hl _ (hH hz) (by rw [← dist_eq_norm]; exact h5 z (subset_closure hz) (by rwa [dist_comm])))
    exact fun z hz => h6 (mem_image_of_mem T hz)
  have hlim : ∀ x : ℝ, |x| < 2 → Tendsto T (𝓝[HH] (x : ℂ)) (𝓝 (T x)) := fun x hx => by
    refine (hc _ (hrc x hx.le)).tendsto.mono_left ?_
    have h1 : 𝓝[HH] (x : ℂ) = 𝓝[HH ∩ ball 0 2] (x : ℂ) := (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])))).symm
    rw [h1]
    exact nhdsWithin_mono _ subset_closure
  have hevb : ∀ x : ℝ, |x| < 2 → ∀ᶠ z in 𝓝[HH] (x : ℂ), z ∈ halfDisk 2 := fun x hx => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (show (x : ℂ) ∈ ball (0 : ℂ) 2 by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]))] with z h1 h2 using ⟨h1, h2⟩
  have hnot : ∀ x : ℝ, |x| < 2 → T x ∉ HH \ fwdHull W τ := fun x hx h => by
    have h1 : 0 < (T x).im := h.1
    rcases ray_cases s x with rfl | h2 | h2
    · rw [Complex.ofReal_zero, h00, hreal] at h1; exact lt_irrefl _ h1
    · rw [(hwall x h2 hx.le).1] at h1; exact lt_irrefl _ h1
    · obtain ⟨u, hu, hu'⟩ := harc x h2 hx.le
      exact h.2 (trace_sub_hull hhull (by rw [← hu']; exact hKm u hu) h.1)
  have hzero : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hbx : ∀ x : ℝ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) 2 ↔ |x| < 2 := fun x => by
    rw [hzero, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hset : HH ∩ ball ((0 : ℝ) : ℂ) 2 = halfDisk 2 := by rw [hzero]; rfl
  obtain ⟨G, hG⟩ := Sec5.Aux61TwoS.exists_isPosReflect (Ξ := fun z => fwdMap W τ (T z)) (v := 0) (ε := 2) two_pos
    (by rw [hset]; exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW' hτ0).comp hd hmH)
    (by rw [hset]; exact fun z hz => QuantumZipper.FwdHolo.mapsTo_fwdMap hW' hτ0 (hmH z hz))
    (by rw [hset]
        exact (QuantumZipper.FwdHolo.injOn_fwdMap hW' hτ0).comp (hi.mono subset_closure) hmH)
    (fun x hx => im_zero hW' h0' hτ0 (hlim x ((hbx x).1 hx)) ((hevb x ((hbx x).1 hx)).mono fun z hz => hmH z hz)
      (hnot x ((hbx x).1 hx)))
  have hGe : ∀ z ∈ halfDisk 2, G z = fwdMap W τ (T z) := fun z hz => hG.eqOn (by rw [hset]; exact hz)
  have hGH : MapsTo G (halfDisk 2) HH := fun z hz => by
    rw [hGe z hz]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW' hτ0 (hmH z hz)
  have hGr : ∀ x : ℝ, |x| < 2 → (G x).im = 0 := fun x hx => hG.im_eq_zero ((hbx x).2 hx)
  have hZ := N4_6PostPhys.zipChart_geom hg hW h0 hτ ht
  have hzipH : ∀ z ∈ halfDisk 2, a.zipChart τ (pt (G z)) = pt (T z) := fun z hz => by
    rw [hZ.2.2.1 _ (hGH hz), hGe z hz]
    exact congrArg pt (QuantumZipper.RS.fwdMapInv_fwdMap hW' h0' hτ0 (hmH z hz))
  have hzip : ∀ z ∈ base 2, a.zipChart τ (pt (G z)) = pt (T z) := fun z hz => by
    rcases hz.1.lt_or_eq with h | h
    · exact hzipH z ⟨h, mem_ball_zero_iff.2 hz.2⟩
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext (by simp) (by simp [← h])⟩
      have hx : |x| < 2 := by have := hz.2; rwa [Complex.norm_real, Real.norm_eq_abs] at this
      have hne := FiniteEndpoint.neBot_nhdsWithin_H (Complex.ofReal_im x)
      have h1 : Tendsto (fun z => pt (G z)) (𝓝[HH] (x : ℂ)) (𝓝[closure half] (pt (G x))) :=
        tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp ((hG.diff.differentiableAt
          (isOpen_ball.mem_nhds ((hbx x).2 hx))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
          (hevb x hx).mono fun z hz => IGBlueprint.Lib.N1_1.pt_mem_cl (le_of_lt (hGH hz))⟩
      have h2 := (hZ.1 _ (IGBlueprint.Lib.N1_1.pt_mem_cl (hGr x hx).ge)).tendsto.comp h1
      have h3 := (OnePoint.continuous_coe.tendsto _).comp (hlim x hx)
      exact tendsto_nhds_unique h2 (h3.congr' ((hevb x hx).mono fun z hz => (hzipH z hz).symm))
  have hinj : InjOn G (ball 0 2) := by
    have h1 := N4_1.injOn_reflection (f := G) (g := G) (x := 0) (δ := 2)
      (fun z hz h => hGH ⟨h, by rwa [hzero] at hz⟩)
      (fun z hz h => by
        have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h])
        rw [← this] at hz ⊢; exact hGr _ ((hbx _).1 hz))
      (fun z hz v hv h => by
        rw [hzero] at hz hv
        have hz' : z ∈ base 2 := ⟨hz.2, mem_ball_zero_iff.1 hz.1⟩
        have hv' : v ∈ base 2 := ⟨hv.2, mem_ball_zero_iff.1 hv.1⟩
        refine hi (base_sub_closure hz') (base_sub_closure hv') (pt_inj ?_)
        rw [← hzip z hz', ← hzip v hv', h])
      (fun _ _ _ => rfl) (fun z hz _ => by rw [hG.conj_eq z hz, Complex.conj_conj])
    rwa [hzero] at h1
  have hGre : ∀ x : ℝ, |x| < 2 → realPt (G x).re = pt (G x) := fun x hx =>
    congrArg pt (Complex.ext (by simp) (by simp [hGr x hx]))
  have hbase : ∀ x : ℝ, |x| < 2 → (x : ℂ) ∈ base 2 := fun x hx =>
    ⟨by simp, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  refine ⟨G, by have := hG.diff; rwa [hzero] at this, hinj, ?_, hGH, fun x hx => ⟨hGr x hx, hG.deriv_pos ((hbx x).2 hx)⟩,
    hzip, hτ, fun z hz => ⟨hmH z hz, hGe z hz⟩, fun s' y hy u hu hyu => ?_, fun z hz hzi => ?_⟩
  · -- the opening
    have hne : (𝓝[s.ray] (0 : ℝ)).NeBot := by
      have h1 : s.ray = if s = .left then Iio 0 else Ioi 0 := by
        cases s <;> ext x <;> simp [Side.ray, Side.sign]
      rw [h1]; split_ifs <;> infer_instance
    have hsm : ∀ᶠ x : ℝ in 𝓝[s.ray] 0, x ∈ s.ray ∧ |x| < 2 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) two_pos)]
        with x h1 h2 using ⟨h1, abs_lt.2 h2⟩
    have hT0 : Tendsto (fun x : ℝ => (T x).re) (𝓝[s.ray] 0) (𝓝 (a.η τ).re) := by
      have h1 := hc 0 (by have := hrc 0 (by simp); rwa [hzero] at this)
      rw [ContinuousWithinAt, h00] at h1
      refine (Complex.continuous_re.tendsto _).comp (h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hsm.mono fun x hx => hrc x hx.2.le⟩))
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := s.ray))
      rwa [hzero] at this
    have h2 := hp.comp (tendsto_nhdsWithin_iff.2 ⟨hT0, hsm.mono fun x hx => (hwall x hx.1 hx.2.le).2⟩)
    have h3 : Tendsto (fun x : ℝ => (G x).re) (𝓝[s.ray] 0) (𝓝 (G 0).re) := by
      have h4 := (hG.diff.differentiableAt (isOpen_ball.mem_nhds ((hbx 0).2 (by simp)))).continuousAt.tendsto
      rw [hzero] at h4
      have := ((Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := s.ray)))
      rw [hzero] at this
      exact (Complex.continuous_re.tendsto _).comp (h4.comp this)
    have h5 : (G 0).re = 0 := by
      refine tendsto_nhds_unique h3 (h2.congr' (hsm.mono fun x hx => ?_))
      obtain ⟨w1, w2⟩ := hwall x hx.1 hx.2.le
      obtain ⟨e1, e2⟩ := hp' _ w2
      have e3 : a.zipChart τ (realPt (G x).re) = realPt (T x).re := by
        rw [hGre x hx.2, hzip _ (hbase x hx.2)]
        exact congrArg pt (Complex.ext (by simp) (by simp [w1]))
      have e4 := N4_6ForwardValue.forward_eq_of_zip_live hg hW h0 hτ ht e1 e2
      have e5 := N4_6ForwardValue.forward_eq_of_zip_live hg hW h0 hτ ht e3 e2
      exact Complex.ofReal_injective (e4.symm.trans e5)
    have h6 := hGr 0 (by simp)
    rw [hzero] at h6
    exact Complex.ext h5 h6
  · by_contra hy0
    obtain ⟨r, h1, h2⟩ := hsite s' y hy hy0
    rw [hyu, hGre u hu, hzip _ (hbase u hu)] at h1
    have h3 : T u = r := pt_inj h1
    have h4 := hwin _ (hrc u hu.le) (by rw [h3, Complex.ofReal_im])
    rw [h3, Complex.ofReal_re] at h4
    rcases h2 with h2 | h2
    · exact h4.1 h2
    · exact h4.2.not_ge h2
  · have h1 : (starRingEnd ℂ) z ∈ halfDisk 2 :=
      ⟨show 0 < ((starRingEnd ℂ) z).im by rw [Complex.conj_im]; linarith,
        by rw [mem_ball_zero_iff, RCLike.norm_conj]; exact mem_ball_zero_iff.1 hz⟩
    have h2 : 0 < (G ((starRingEnd ℂ) z)).im := hGH h1
    rw [hG.conj_eq z (by rwa [hzero]), Complex.conj_im] at h2
    linarith

end IGBlueprint.Lib.N62_8Fin
