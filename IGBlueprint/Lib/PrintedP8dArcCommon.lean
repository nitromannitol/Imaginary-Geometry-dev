import IGBlueprint.Lib.PrintedP8dArcNear

/-!
A ray and the canonical ray of one of its simple arcs, compared near a once-visited point of the arc.
The statement about two rays through a common arc applies to them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7

/-- What the canonical ray `E` of the arc `η [s,r]` is used for. -/
structure ArcCopy (e : PlaneRay) (s r : ℝ) (E : PlaneRay) (T : ℝ) : Prop where
  lt : s < r
  inj : InjOn e.η (Icc s r)
  can : E.canonicalTo T
  pre : E.prefixTo T
    = (Curve.ofFun fun u => pt (e.η (s + (r - s) * u))).map (translate (-e.η s))

theorem image_Icc_of_monotone {ψ : ℝ → ℝ} {u t : ℝ} (hut : u ≤ t) (hc : ContinuousOn ψ (Icc u t))
    (hm : MonotoneOn ψ (Icc u t)) : ψ '' Icc u t = Icc (ψ u) (ψ t) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc hut hc)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hm (left_mem_Icc.2 hut) hx hx.1, hm hx (right_mem_Icc.2 hut) hx.2⟩

/-- The trace of `E` is the translated arc, and its complement is its exterior domain. -/
theorem ArcCopy.trace_exterior {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ} {E : PlaneRay}
    {T : ℝ} (hE : ArcCopy e s r E T) :
    (∀ z, z ∈ E.trace T ↔ z + e.η s ∈ e.η '' Icc s r) ∧
      (∀ z, z + e.η s ∉ e.η '' Icc s r → z ∈ E.exterior T) := by
  have hηc := continuous_eta h
  obtain ⟨ψ, -, -, hm, hsur, hv⟩ := exists_times hE.lt hηc.continuousOn hE.inj hE.can.1 hE.pre
  have hmem : ∀ z, z ∈ E.trace T ↔ z + e.η s ∈ e.η '' Icc s r := by
    intro z
    constructor
    · rintro (h0 | ⟨w, hw, rfl⟩)
      · rw [show z = 0 from h0, zero_add]
        exact mem_image_of_mem _ (left_mem_Icc.2 hE.lt.le)
      · rw [hv w hw, sub_add_cancel]
        exact mem_image_of_mem _ (Ioc_subset_Icc_self (hm hw))
    · rintro ⟨x, hx, hxz⟩
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · refine Or.inl (show z = 0 from ?_)
        rw [← h0] at hxz
        exact add_right_cancel (b := e.η s) (by rw [zero_add]; exact hxz.symm)
      · obtain ⟨w, hw, hwx⟩ := hsur ⟨h0, hx.2⟩
        refine Or.inr ⟨w, hw, ?_⟩
        rw [hv w hw, hwx, hxz, add_sub_cancel_right]
  refine ⟨hmem, fun z hz => ?_⟩
  set w : ℝ → ℂ := fun τ => e.η (s + (r - s) * τ) - e.η s with hw
  have hrs : (0:ℝ) < r - s := sub_pos.2 hE.lt
  have haff : MapsTo (fun τ : ℝ => s + (r - s) * τ) (Icc 0 1) (Icc s r) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hwc : ContinuousOn w (Icc 0 1) :=
    ((hηc.comp (by fun_prop)).sub continuous_const).continuousOn
  have hwi : InjOn w (Icc 0 1) := fun x hx y hy hxy => by
    have := hE.inj (haff hx) (haff hy) (sub_left_injective hxy)
    exact mul_left_cancel₀ hrs.ne' (add_left_cancel this)
  have hwim : ∀ x, x ∈ w '' Icc 0 1 → x + e.η s ∈ e.η '' Icc s r := by
    rintro _ ⟨τ, hτ, rfl⟩
    rw [hw]
    simp only [sub_add_cancel]
    exact mem_image_of_mem _ (haff hτ)
  have htr : E.trace T ⊆ w '' Icc 0 1 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hmem x).1 hx
    refine ⟨(y - s) / (r - s), ⟨div_nonneg (by linarith [hy.1]) hrs.le,
      (div_le_one hrs).2 (by linarith [hy.2])⟩, ?_⟩
    have : s + (r - s) * ((y - s) / (r - s)) = y := by
      rw [mul_div_cancel₀ _ hrs.ne']; ring
    rw [hw]
    simp only [this, hyx, add_sub_cancel_right]
  have hcon : IsPreconnected (pt '' (w '' Icc 0 1))ᶜ :=
    (N30_1ArcSphereChart.isConnected_sphere_compl_arc hwc hwi).isPreconnected
  have hp : pole ∈ (pt '' E.trace T)ᶜ := by
    rintro ⟨x, _, hx⟩
    exact OnePoint.coe_ne_infty x hx
  have hsub : (pt '' (w '' Icc 0 1))ᶜ ⊆ (pt '' E.trace T)ᶜ := compl_subset_compl.2 (image_mono htr)
  refine hcon.subset_connectedComponentIn ?_ hsub ?_
  · rintro ⟨x, _, hx⟩
    exact OnePoint.coe_ne_infty x hx
  · rintro ⟨x, hx, hxz⟩
    exact hz (OnePoint.coe_injective hxz ▸ hwim x hx)

/-- Near a once-visited point of the arc the means of the ray and of the copy differ by a whole
number of periods. -/
theorem common_near (hS : CommonArc) {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hcan : e.canonical) {s r : ℝ} {E : PlaneRay} {T : ℝ}
    (hE : ArcCopy e s r E T) {t : ℝ} (ht : t ∈ Ioo s r) (hsingle : Single e r t) :
    ∃ a b : ℝ, s < a ∧ a < t ∧ t < b ∧ b < r ∧ b ∈ range ((↑) : ℚ → ℝ) ∧
      (∀ u ∈ Icc a b, Single e r u) ∧
      ∃ (n : ℤ) (δ : ℝ), 0 < δ ∧
        (∀ z ∈ closedBall (e.η t) δ, z ∈ e.trace b → z ∈ e.η '' Icc a b) ∧
        (∀ z ∈ ball (e.η t) δ, z ∉ e.η '' Icc a b →
          z ∈ e.exterior b ∧ z - e.η s ∈ E.exterior T ∧ z ∉ e.η '' Icc s r) ∧
        ∀ y ∈ e.η '' Icc a b ∩ ball (e.η t) δ,
          Tendsto (fun z => e.mean (Seed.flow k 0 0) b z -
              E.mean (Seed.flow k 0 0) T (z - e.η s))
            (𝓝[ball (e.η t) δ \ e.η '' Icc a b] y) (𝓝 (n * period k)) := by
  have hηc := continuous_eta h
  have htr : t < r := ht.2
  have hev := eventually_single h htr hsingle
  obtain ⟨d, hd, hdsub⟩ := Metric.eventually_nhds_iff.1
    (hev.and ((eventually_gt_nhds ht.1).and (eventually_lt_nhds ht.2)))
  obtain ⟨bq, hq1, hq2⟩ := exists_rat_btwn (show t < t + d/2 by linarith)
  set b : ℝ := (bq : ℝ) with hb
  set a := 2*t - b with ha
  have hat : a < t := by linarith
  have htb : t < b := hq1
  have hIcc : ∀ u ∈ Icc a b, Single e r u ∧ s < u ∧ u < r := by
    intro u hu
    refine hdsub ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hsa : s < a := (hIcc a (left_mem_Icc.2 (hat.trans htb).le)).2.1
  have hbr : b < r := (hIcc b (right_mem_Icc.2 (hat.trans htb).le)).2.2
  refine ⟨a, b, hsa, hat, htb, hbr, ⟨bq, rfl⟩, fun u hu => (hIcc u hu).1, ?_⟩
  have hsb : ∀ u ∈ Icc a b, Single e b u := fun u hu v hv hvu =>
    (hIcc u hu).1 v (hv.trans hbr.le) hvu
  obtain ⟨ρ1, hρ1, hn1, hx1, ha1, hb1⟩ := near_once h hat htb hsb
  have hsub : Icc a b ⊆ Icc s r := Icc_subset_Icc hsa.le hbr.le
  have htI : t ∈ Icc s r := Ioo_subset_Icc_self ht
  set C := e.η '' (Icc s a ∪ Icc b r) with hC
  have hCc : IsClosed C := ((isCompact_Icc.union isCompact_Icc).image hηc).isClosed
  have htC : e.η t ∉ C := by
    rintro ⟨u, hu, hut⟩
    have huI : u ∈ Icc s r := by
      rcases hu with hu | hu
      · exact ⟨hu.1, hu.2.trans (hat.trans (htb.trans hbr)).le⟩
      · exact ⟨(hsa.trans (hat.trans htb)).le.trans hu.1, hu.2⟩
    have := hE.inj huI htI hut
    rcases hu with hu | hu
    · linarith [hu.2]
    · linarith [hu.1]
  obtain ⟨ρ2, hρ2, hρ2C⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl _ htC
  set ρ := min ρ1 (ρ2/2) with hρdef
  have hρ : 0 < ρ := lt_min hρ1 (by linarith)
  have hfar : ∀ z ∈ closedBall (e.η t) ρ, z ∈ e.η '' Icc s r → z ∈ e.η '' Icc a b := by
    rintro z hz ⟨u, hu, rfl⟩
    have hzC : e.η u ∉ C := hρ2C (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))))
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · by_contra hcon
      exact hzC ⟨u, Or.inl ⟨hu.1, (not_le.1 hcon).le⟩, rfl⟩
    · by_contra hcon
      exact hzC ⟨u, Or.inr ⟨(not_le.1 hcon).le, hu.2⟩, rfl⟩
  have hρ1' : closedBall (e.η t) ρ ⊆ closedBall (e.η t) ρ1 :=
    closedBall_subset_closedBall (min_le_left _ _)
  set κ : ℝ → ℂ := fun x => e.η (a + (b - a) * x) with hκ
  have hba : 0 < b - a := by linarith
  have haff : MapsTo (fun x : ℝ => a + (b - a) * x) (Icc 0 1) (Icc a b) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hκim : κ '' Icc 0 1 = e.η '' Icc a b := by
    have h3 : (fun x : ℝ => a + (b - a) * x) '' Icc 0 1 = Icc a b := by
      have hf : (fun x : ℝ => a + (b - a) * x) = (fun y => a + y) ∘ fun x => (b - a) * x := rfl
      rw [hf, image_comp, image_mul_left_Icc hba.le zero_le_one, image_const_add_Icc]
      congr 1 <;> ring
    rw [← h3, image_image]
  have hκc : ContinuousOn κ (Icc 0 1) := (hηc.comp (by fun_prop)).continuousOn
  have hκi : InjOn κ (Icc 0 1) := fun x hx y hy hxy => by
    have := hE.inj (hsub (haff hx)) (hsub (haff hy)) hxy
    exact mul_left_cancel₀ hba.ne' (add_left_cancel this)
  have hκ0 : κ 0 = e.η a := by rw [hκ]; simp
  have hκ1 : κ 1 = e.η b := by
    rw [hκ]; simp only [mul_one]; congr 1; ring
  have hκt : κ (1/2) = e.η t := by
    rw [hκ]; simp only; congr 1; simp only [ha]; ring
  have hinjab : InjOn e.η (Icc a b) := hE.inj.mono hsub
  have hA1 : ArcRay e b 0 κ (e.η t) ρ := by
    refine ⟨hcan.2 b, ⟨a, b, hat.trans htb, le_rfl, hinjab, ?_, ?_, ?_⟩, fun z hz htr' => ?_,
      fun z hz => ?_⟩
    · rw [add_zero, hκ0]
    · rw [add_zero, hκ1]
    · simp only [add_zero]; rw [hκim]
    · rw [sub_zero] at htr'
      rw [hκim]
      exact hn1 z (hρ1' hz) htr'
    · rw [sub_zero]
      rw [hκim] at hz
      exact hx1 z (ball_subset_ball (min_le_left _ _) hz.1) hz.2
  obtain ⟨htrE, hextE⟩ := hE.trace_exterior h
  obtain ⟨ψ, hψc, hψm, hm, hsur, hv⟩ :=
    exists_times hE.lt hηc.continuousOn hE.inj hE.can.1 hE.pre
  obtain ⟨u1, hu1T, hu1⟩ := hsur ⟨hsa, (hat.trans (htb.trans hbr)).le⟩
  obtain ⟨u2, hu2T, hu2⟩ := hsur ⟨hsa.trans (hat.trans htb), hbr.le⟩
  have hu12 : u1 < u2 := (hψm.lt_iff_lt hu1T hu2T).1 (by rw [hu1, hu2]; exact hat.trans htb)
  have huT : Icc u1 u2 ⊆ Iic T := fun x hx => hx.2.trans hu2T
  have hψim : ψ '' Icc u1 u2 = Icc a b := by
    rw [image_Icc_of_monotone hu12.le (hψc.mono huT) (hψm.monotoneOn.mono huT), hu1, hu2]
  have hA2 : ArcRay E T (e.η s) κ (e.η t) ρ := by
    refine ⟨hE.can, ⟨u1, u2, hu12, hu2T, ?_, ?_, ?_, ?_⟩, fun z hz htr' => ?_, fun z hz => ?_⟩
    · intro x hx y hy hxy
      rw [hv x (huT hx), hv y (huT hy)] at hxy
      have h2 := hE.inj (Ioc_subset_Icc_self (hm (huT hx))) (Ioc_subset_Icc_self (hm (huT hy)))
        (sub_left_injective hxy)
      exact hψm.injOn (huT hx) (huT hy) h2
    · rw [hv u1 hu1T, hu1, sub_add_cancel, hκ0]
    · rw [hv u2 hu2T, hu2, sub_add_cancel, hκ1]
    · rw [hκim, ← hψim, image_image]
      refine image_congr fun x hx => ?_
      rw [hv x (huT hx), sub_add_cancel]
    · have h2 := (htrE _).1 htr'
      rw [sub_add_cancel] at h2
      rw [hκim]
      exact hfar z hz h2
    · rw [hκim] at hz
      refine hextE _ ?_
      rw [sub_add_cancel]
      exact fun hc => hz.2 (hfar z (ball_subset_closedBall hz.1) hc)
  have hτ : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : κ 0 ∉ closedBall (κ (1/2)) ρ := by
    rw [hκ0, hκt]; exact fun hc => ha1 (hρ1' hc)
  have h1 : κ 1 ∉ closedBall (κ (1/2)) ρ := by
    rw [hκ1, hκt]; exact fun hc => hb1 (hρ1' hc)
  obtain ⟨n, δ, hδ, hlim⟩ := hS k hk hk4 κ hκc hκi (1/2) hτ ρ hρ h0 h1 e E b T 0 (e.η s)
    (hκt.symm ▸ hA1) (hκt.symm ▸ hA2)
  rw [hκt] at hlim
  have hδρ : closedBall (e.η t) δ ⊆ closedBall (e.η t) ρ := closedBall_subset_closedBall hδ.2
  have hball : ball (e.η t) δ ⊆ ball (e.η t) ρ := ball_subset_ball hδ.2
  refine ⟨n, δ, hδ.1, fun z hz htr' => hn1 z (hρ1' (hδρ hz)) htr', fun z hz hzn => ?_,
    fun y hy => ?_⟩
  · have hzρ : z ∈ closedBall (e.η t) ρ := ball_subset_closedBall (hball hz)
    have hzs : z ∉ e.η '' Icc s r := fun hc => hzn (hfar z hzρ hc)
    refine ⟨hx1 z (ball_subset_ball (min_le_left _ _) (hball hz)) hzn, hextE _ ?_, hzs⟩
    rwa [sub_add_cancel]
  · have h2 := hlim y (by rwa [hκim])
    rw [hκim] at h2
    simpa only [sub_zero] using h2

end IGBlueprint.PrintedIV.P8d
