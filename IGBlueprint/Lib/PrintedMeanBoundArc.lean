import IGBlueprint.Lib.PrintedP1Persist
import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.PrintedMeanBoundDisk

/-!
For the bound on the mean near an old arc.  At every time before the upper end, the coordinate
of the exterior domain read along a map of the half disk extends across the segment to a
univalent function of a disk, its value at the centre is not the tip, and the centre is an old
point of a flat side of the radial maps.
-/

open Set Filter Topology Metric Complex
open scoped Real NNReal ComplexConjugate

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N21_2Fin
  N27_5 N20_1

theorem radialDomain_ne_disk {W : Angle} {t : ℝ≥0}
    (hw : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ))) (ht : 0 < t) :
    radialDomain W t ≠ D := by
  intro hdom
  let f := radialInv W t
  have hf : DifferentiableOn ℂ f D := radialInv_differentiableOn hw
  have hbij : BijOn f D (radialDomain W t) := RadGen.bijOn_radialInv hw
  have hD : IsOpen D := isOpen_ball
  let e := QuantumZipper.CA.univalentOPH hD hf hbij.injOn
  have hge : EqOn (radialMap W t) e.symm (radialDomain W t) := by
    intro z hz
    have hs : radialMap W t z ∈ D := radialMap_mem hz
    have hse : radialMap W t z ∈ e.source := hs
    have he := e.left_inv hse
    change e.symm (radialInv W t (radialMap W t z)) = radialMap W t z at he
    rw [radialInv_radialMap hz] at he
    exact he.symm
  have hderiv := QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hf hbij.injOn
  rw [hbij.image_eq] at hderiv
  have h₀ : radialMap W t 0 = 0 := RadGen.radialMap_zero hw
  have hd : DifferentiableOn ℂ (radialMap W t) (ball (0 : ℂ) 1) := by
    change DifferentiableOn ℂ (radialMap W t) D
    rw [← hdom]
    exact hderiv.congr hge
  have hmap : MapsTo (radialMap W t) (ball (0 : ℂ) 1) (closedBall (radialMap W t 0) 1) := by
    rw [h₀]
    intro z hz
    have hz' : z ∈ radialDomain W t := by rw [hdom]; exact hz
    exact ball_subset_closedBall (radialMap_mem hz')
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmap zero_lt_one
  rw [RadGen.deriv_radialMap_zero hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbound
  exact (not_le_of_gt (Real.one_lt_exp_iff.2 (NNReal.coe_pos.2 ht))) hbound

/-- No fixed neighbourhood of the tip lies, inside the disk, in all the short time domains. -/
theorem tip_not_collar {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {u s1 : ℝ} (hs1 : 0 < s1)
    (huB : u + s1 ≤ B) {V : Set ℂ} (hV : IsOpen V) (hVt : cis (e.w u) ∈ V)
    (hVd : ∀ s : ℝ≥0, 0 < s → (s : ℝ) ≤ s1 → V ∩ D ⊆ radialDomain (e.inward u).W s) :
    False := by
  have huB' : u ≤ B := by linarith
  have hg := he.2.2.2 u huB'
  have hgen : ∀ t : ℝ≥0, u + (t : ℝ) ≤ B → diskGenerated (e.inward u).W t :=
    fun t ht => (hg.2.2.2 t ht).1
  have hW0 : (e.inward u).W 0 = e.w u := by simp [PlaneRay.inward]
  have h0 : (0 : ℝ≥0) ∈ {t : ℝ≥0 | u + (t : ℝ) ≤ B} := by simpa using huB'
  have htip0 : (e.inward u).tip 0 = cis (e.w u) := by
    rw [← hW0]; exact N20_2.radialTip_time_zero (hgen 0 h0)
  have hc := (hg.2.2.1 0 h0).preimage_mem_nhdsWithin (hV.mem_nhds (by rw [htip0]; exact hVt))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hc
  set s : ℝ≥0 := (min s1 (ε / 2)).toNNReal with hs
  have hm : 0 < min s1 (ε / 2) := lt_min hs1 (half_pos hε)
  have hsr : (s : ℝ) = min s1 (ε / 2) := Real.coe_toNNReal _ hm.le
  have hs0 : 0 < s := Real.toNNReal_pos.2 hm
  have hsB : u + (s : ℝ) ≤ B := by
    have := min_le_left s1 (ε / 2); rw [hsr]; linarith
  have hw := inward_continuous_to he u s hsB
  obtain ⟨r, hr, hrD⟩ : ∃ r ∈ Icc (0 : ℝ≥0) s, radialTip (e.inward u).W r ∈ D := by
    by_contra h
    push Not at h
    apply radialDomain_ne_disk hw hs0
    have hset : D \ radialTip (e.inward u).W '' Icc (0 : ℝ≥0) s = D := by
      refine Subset.antisymm diff_subset fun z hz => ⟨hz, ?_⟩
      rintro ⟨r, hr, rfl⟩
      exact h r hr hz
    rw [(hgen s hsB).2.2.2.2.2, hset]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (mem_ball_self one_pos)
  have hrs : (r : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.2 hr.2
  have hrB : u + (r : ℝ) ≤ B := by linarith
  have h1 : radialTip (e.inward u).W r ∈ V := by
    refine hsub ⟨?_, hrB⟩
    rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg r.coe_nonneg]
    have := min_le_right s1 (ε / 2)
    linarith
  have h2 := hVd s hs0 (by rw [hsr]; exact min_le_left _ _) ⟨h1, hrD⟩
  rw [(hgen s hsB).2.2.2.2.2] at h2
  exact (connectedComponentIn_subset _ _ h2).2 (mem_image_of_mem _ hr)

/-- The coordinate along the map, continued across the segment. -/
theorem arc_coordinate {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {t0 T : ℝ} (hTB : T ≤ B)
    {f : ℂ → ℂ} {z0 : ℂ} (hfc : ContinuousOn f (closure (halfDisk 1)))
    (hfi : InjOn f (closure (halfDisk 1))) (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hext : ∀ t ∈ Ico t0 T, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ}
    (hτ : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), τ y ≤ t0 ∧ f y - z0 = e.η (τ y))
    {u : ℝ} (hu : u ∈ Ico t0 T) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball (x0 : ℂ) δ) ∧ InjOn E (ball (x0 : ℂ) δ) ∧
      (∀ w ∈ ball (x0 : ℂ) δ, E w ≠ 0) ∧
      (∀ w ∈ IGBlueprint.H, E w = e.jCoord u (f w - z0)) ∧ ‖E x0‖ = 1 ∧
      Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] (E x0)) ∧
      E x0 ≠ cis (e.w u) := by
  have huB : u < B := lt_of_lt_of_le hu.2 hTB
  have htip : ∀ v ≤ B, e.atTip v := fun v hv => (he.2.2.2 v hv).2.1
  have hrec := (htip u huB.le).1
  have hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := hext u hu
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (x0 : ℂ) δ ↔ x ∈ Ioo (x0 - δ) (x0 + δ) := by
    intro x
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt,
      mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hcl : ∀ y ∈ Ioo (-1 : ℝ) 1, (y : ℂ) ∈ closure (halfDisk 1) := fun y hy =>
    mem_closure_iff_nhdsWithin_neBot.2 (neBot_halfDisk_one hy)
  have hlim : ∀ y ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (y : ℂ)) (𝓝 (e.η (τ y))) := by
    intro y hy
    rw [← (hτ y hy).2]
    exact (((hfc _ (hcl y (hI hy))).mono subset_closure).sub_const z0)
  have hold : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), e.η (τ y) ∉ e.exterior u := by
    intro y hy h
    exact exterior_subset_outside (e := e) (s := u) (htip u huB.le).1 h
      (mem_insert_of_mem _ (mem_image_of_mem _ (show τ y ∈ Iic u from (hτ y hy).1.trans hu.1)))
  have hnh : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), 𝓝[halfDisk 1] (x : ℂ) = 𝓝[IGBlueprint.H] (x : ℂ) := by
    intro x hx
    have h1 : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hI hx
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1))
  have hco : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      e.inv u (pt ζ) = pt (e.η (τ x)) ∧
      Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x : ℂ)) (𝓝[D] ζ) := by
    intro x hx
    have hx' : |x - x0| < δ := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set d := δ - |x - x0| with hd
    have hd0 : 0 < d := by linarith
    have hsubI : Ioo (x - d) (x + d) ⊆ Ioo (x0 - δ) (x0 + δ) := by
      intro y hy
      have h1 := le_abs_self (x - x0)
      have h2 := neg_abs_le (x - x0)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsubb : ball (x : ℂ) d ⊆ ball (x0 : ℂ) δ := by
      intro v hv
      have h1 : dist (x : ℂ) x0 = |x - x0| := by
        rw [Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h2 : dist v x < d := hv
      exact lt_of_le_of_lt (dist_triangle v x x0) (by linarith)
    exact coord_limit hrec hfd hfm hd0 ((inter_subset_inter_left _ hsubb).trans hsub)
      (hsubI.trans hI) (fun y hy => ⟨_, hold y (hsubI hy), hlim y (hsubI hy)⟩) (hlim x hx)
  choose! Z hZ1 hZ2 hZ3 using hco
  set F : ℂ → ℂ := fun w => e.jCoord u (f w - z0) with hF
  have hmemD : ∀ w ∈ IGBlueprint.H ∩ ball (x0 : ℂ) δ, w ∈ halfDisk 1 := fun w hw =>
    hsub ⟨hw.2, hw.1⟩
  have hFm : ∀ w ∈ halfDisk 1, F w ≠ 0 ∧ ‖F w‖ < 1 := by
    intro w hw
    have h := jCoord_mem (e := e) hrec (hfm w hw)
    exact ⟨fun h0 => h.2 h0, mem_ball_zero_iff.1 h.1⟩
  have hFd : DifferentiableOn ℂ F (IGBlueprint.H ∩ ball (x0 : ℂ) δ) :=
    (differentiableOn_jCoord hrec).comp ((hfd.mono hmemD).sub_const z0)
      (fun w hw => hfm w (hmemD w hw))
  have hFi : InjOn F (IGBlueprint.H ∩ ball (x0 : ℂ) δ) := by
    intro a ha b hb hab
    have h1 := chart_jCoord (e := e) hrec (hfm a (hmemD a ha))
    have h2 := chart_jCoord (e := e) hrec (hfm b (hmemD b hb))
    have h3 : f a - z0 = f b - z0 := by
      rw [← h1, ← h2]; exact congrArg (chart (e.inv u)) hab
    exact hfi (subset_closure (hmemD a ha)) (subset_closure (hmemD b hb))
      (sub_left_inj.1 h3)
  have hZF : ∀ x : ℝ, (x : ℂ) ∈ ball (x0 : ℂ) δ →
      ‖Z x‖ = 1 ∧ Tendsto F (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 (Z x)) := by
    intro x hx
    have hx' := (hreal x).1 hx
    refine ⟨hZ1 x hx', ?_⟩
    rw [← hnh x hx']
    exact (hZ3 x hx').mono_right nhdsWithin_le_nhds
  have hZi : ∀ x y : ℝ, (x : ℂ) ∈ ball (x0 : ℂ) δ → (y : ℂ) ∈ ball (x0 : ℂ) δ →
      Z x = Z y → x = y := by
    intro x y hx hy h
    have hx' := (hreal x).1 hx
    have hy' := (hreal y).1 hy
    have h1 : pt (e.η (τ x)) = pt (e.η (τ y)) := by rw [← hZ2 x hx', ← hZ2 y hy', h]
    have h2 : f x - z0 = f y - z0 := by
      rw [(hτ x hx').2, (hτ y hy').2]; exact pt_injective h1
    exact ofReal_injective (hfi (hcl x (hI hx')) (hcl y (hI hy')) (sub_left_inj.1 h2))
  obtain ⟨hEd, hEi, hE0⟩ := circleReflect_univalent hFd hFi
    (fun w hw => hFm w (hmemD w hw)) hZF hZi
  have hx0I : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
  have hx0b : (x0 : ℂ) ∈ ball (x0 : ℂ) δ := mem_ball_self hδ
  have hEx0 : circleReflect F Z (x0 : ℂ) = Z x0 := by simp [circleReflect]
  have hEup : ∀ w ∈ IGBlueprint.H, circleReflect F Z w = F w := fun w hw => by
    unfold circleReflect
    exact if_pos hw
  refine ⟨circleReflect F Z, hEd, hEi, hE0, hEup, by rw [hEx0]; exact hZ1 x0 hx0I,
    by rw [hEx0]; exact hZ3 x0 hx0I, fun htipc => ?_⟩
  set E := circleReflect F Z with hE
  have hd0 : deriv E x0 ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hEd hEi hx0b
  set V := ball (E x0) (δ * ‖deriv E x0‖ / 4) with hV
  have hVsub : V ⊆ E '' ball (x0 : ℂ) δ :=
    IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk hδ hEd hEi
  have hVt : cis (e.w u) ∈ V := by
    rw [← htipc]
    have : 0 < ‖deriv E x0‖ := norm_pos_iff.2 hd0
    exact mem_ball_self (by positivity)
  refine tip_not_collar he (u := u) (s1 := (T - u) / 2) (by linarith [hu.2])
    (by linarith [hu.2]) isOpen_ball hVt (fun s hs0 hs y hy => ?_)
  obtain ⟨w, hw, hwy⟩ := hVsub hy.1
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy.2
  have hwim : 0 < w.im := by
    by_contra h
    push Not at h
    have hle : 1 ≤ ‖E w‖ := by
      rcases h.lt_or_eq with h1 | h1
      · have hcw : conj w ∈ IGBlueprint.H ∩ ball (x0 : ℂ) δ := by
          refine ⟨show 0 < (conj w).im by rw [conj_im]; linarith, ?_⟩
          rw [mem_ball, dist_eq_norm, ← conj_ofReal x0, ← map_sub, RCLike.norm_conj,
            ← dist_eq_norm]
          exact hw
        have hm := hFm _ (hmemD _ hcw)
        have : E w = (conj (F (conj w)))⁻¹ := by
          rw [hE]; unfold circleReflect
          rw [if_neg (not_lt.2 h1.le), if_pos h1]
        rw [this, norm_inv, RCLike.norm_conj]
        exact (one_le_inv₀ (norm_pos_iff.2 hm.1)).2 hm.2.le
      · have hwr : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h1])
        have : E w = Z w.re := by
          rw [hE]; unfold circleReflect
          rw [if_neg (by rw [h1]; exact lt_irrefl _), if_neg (by rw [h1]; exact lt_irrefl _)]
        rw [this, (hZF w.re (by rw [hwr]; exact hw)).1]
    rw [hwy] at hle
    linarith
  have hwD := hmemD w ⟨hwim, hw⟩
  have hv : u + (s : ℝ) < T := by linarith [hu.2]
  have hvI : u + (s : ℝ) ∈ Ico t0 T := ⟨by have := hu.1; linarith [s.coe_nonneg], hv⟩
  have huv : u < u + (s : ℝ) := by
    have : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
    linarith
  have hzv := hext _ hvI w hwD
  have hsew := (exterior_anchor_sew_to he huv (le_of_lt (lt_of_lt_of_le hv hTB)) hzv).1
  have hsT : (u + (s : ℝ) - u).toNNReal = s := by rw [add_sub_cancel_left, Real.toNNReal_coe]
  rw [hsT] at hsew
  have hD := (jCoord_mem (e := e) (htip _ (le_of_lt (lt_of_lt_of_le hv hTB))).1 hzv).1
  rw [← hwy, hEup w hwim]
  change e.jCoord u (f w - z0) ∈ _
  rw [hsew]
  exact N20_2.radialInv_mem ((he.2.2.2 u huB.le).2.2.2 s
    (le_of_lt (lt_of_lt_of_le hv hTB))).1 hD

end IGBlueprint.PrintedP5
