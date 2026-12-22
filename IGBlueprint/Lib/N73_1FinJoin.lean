import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N24_5Scale

/-! Joining two generated plane rays at a cut. The first ray is kept up to the
cut `s`; afterwards the driver follows the increments of the second ray from
its time zero. When the two states agree at the joining cuts, the result is a
generated plane ray whose inward views after the cut are those of the second
ray. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 RadSew

/-- The state of a plane ray at a cut: circle-valued driver and gap. -/
def st (t : ℝ) (a : PlaneRay) : ℂ × ℝ := (cis (a.U t), a.X t)

def joinU (U : ℝ → ℝ) (s : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ s then U t else U s + (V (t - s) - V 0)

def joinX (X : ℝ → ℝ) (s : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ s then X t else Y (t - s)

def join (e : PlaneRay) (s : ℝ) (a : PlaneRay) : PlaneRay :=
  ⟨joinU e.U s a.U, joinX e.X s a.X, exteriorTipM (joinU e.U s a.U)⟩

theorem joinU_add (U : ℝ → ℝ) (s : ℝ) (V : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    joinU U s V (s + u) = U s + (V u - V 0) := by
  unfold joinU
  split_ifs with h
  · obtain rfl : u = 0 := by linarith
    simp
  · simp

theorem joinU_of_le (U : ℝ → ℝ) {s : ℝ} (V : ℝ → ℝ) {t : ℝ} (ht : t ≤ s) :
    joinU U s V t = U t := if_pos ht

theorem joinX_of_le (X : ℝ → ℝ) {s : ℝ} (Y : ℝ → ℝ) {t : ℝ} (ht : t ≤ s) :
    joinX X s Y t = X t := if_pos ht

theorem joinX_add {X : ℝ → ℝ} {s : ℝ} {Y : ℝ → ℝ} (h : X s = Y 0) {u : ℝ} (hu : 0 ≤ u) :
    joinX X s Y (s + u) = Y u := by
  unfold joinX
  split_ifs with h'
  · obtain rfl : u = 0 := by linarith
    simpa using h
  · simp

theorem continuous_joinU {U V : ℝ → ℝ} (hU : Continuous U) (hV : Continuous V) (s : ℝ) :
    Continuous (joinU U s V) := by
  refine Continuous.if_le hU (continuous_const.add ((hV.comp (continuous_id.sub continuous_const)).sub
    continuous_const)) continuous_id continuous_const fun t ht => ?_
  subst ht
  simp

theorem continuous_joinX {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) {s : ℝ}
    (h : X s = Y 0) : Continuous (joinX X s Y) := by
  refine Continuous.if_le hX (hY.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    fun t ht => ?_
  subst ht
  simpa using h

theorem cis_neg' (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]

theorem cis_joinU {U V : ℝ → ℝ} {s : ℝ} (h : cis (U s) = cis (V 0)) {u : ℝ} (hu : 0 ≤ u) :
    cis (joinU U s V (s + u)) = cis (V u) := by
  rw [joinU_add U s V hu, ← cis_mul_cis, h, cis_mul_cis]
  congr 1
  ring

theorem fracTurn_congr {x y : ℝ} (h : cis x = cis y) : fracTurn x = fracTurn y := by
  unfold fracTurn; rw [h]

variable {e a : PlaneRay} {s : ℝ}

theorem inward_join (h : st s e = st 0 a) {u : ℝ} (hu : 0 ≤ u) :
    (join e s a).inward (s + u) = a.inward u := by
  have hc : cis (e.U s) = cis (a.U 0) := congrArg Prod.fst h
  have hx : e.X s = a.X 0 := congrArg Prod.snd h
  have hw : (join e s a).w (s + u) = a.w u := by
    exact congrArg Neg.neg (fracTurn_congr (cis_joinU hc hu))
  have hd (t : ℝ≥0) : (join e s a).U (s + u + t) - (join e s a).U (s + u) = a.U (u + t) - a.U u := by
    change joinU e.U s a.U (s + u + t) - joinU e.U s a.U (s + u) = _
    rw [add_assoc, joinU_add _ _ _ hu, joinU_add _ _ _ (by positivity)]
    ring
  have hX (t : ℝ≥0) : (join e s a).X (s + u + t) = a.X (u + t) := by
    change joinX e.X s a.X (s + u + t) = _
    rw [add_assoc, joinX_add hx (by positivity)]
  unfold PlaneRay.inward
  simp only [hw, hd, hX]

theorem st_join (h : st s e = st 0 a) {u : ℝ} (hu : 0 ≤ u) : st (s + u) (join e s a) = st u a :=
  Prod.ext (cis_joinU (congrArg Prod.fst h) hu) (joinX_add (congrArg Prod.snd h) hu)

theorem st_join_of_le {t : ℝ} (ht : t ≤ s) : st t (join e s a) = st t e := by
  unfold st join
  simp only [joinU_of_le _ _ ht, joinX_of_le _ _ ht]

theorem exteriorGenerated_joinU {U V : ℝ → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hgU : exteriorGenerated U) (hgV : exteriorGenerated V) {s : ℝ} (h : cis (U s) = cis (V 0)) :
    exteriorGenerated (joinU U s V) := by
  have hJ := continuous_joinU hU hV s
  have hlate (r : ℝ) (hr : 0 ≤ r) (u : ℝ≥0) :
      cis (exteriorDriver (joinU U s V) (s + r) u) = cis (exteriorDriver V r u) := by
    simp only [exteriorDriver, cis_neg']
    rw [add_assoc, cis_joinU h (by positivity)]
  have hL (r : ℝ) (hr : 0 ≤ r) : Continuous (radialTip (exteriorDriver (joinU U s V) (s + r))) ∧
      ∀ u : ℝ≥0, diskGenerated (exteriorDriver (joinU U s V) (s + r)) u := by
    refine ⟨?_, fun u => (diskGenerated_of_cis (hlate r hr) u).2 ((hgV r).2 u)⟩
    rw [(radial_geometry_of_cis (hlate r hr)).2.2.2]
    exact (hgV r).1
  intro t
  rcases le_total s t with hst | hts
  · obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ t = s + r := ⟨t - s, sub_nonneg.2 hst, by ring⟩
    exact hL r hr
  let W := exteriorDriver (joinU U s V) t
  have hW : Continuous W := continuous_exteriorDriver hJ t
  let p : ℝ≥0 := (s - t).toNNReal
  have hp : (p : ℝ) = s - t := Real.coe_toNNReal _ (sub_nonneg.2 hts)
  have hearly : ∀ u ≤ p, cis (W u) = cis (exteriorDriver U t u) := by
    intro u hu
    have hu' : (u : ℝ) ≤ s - t := hp ▸ NNReal.coe_le_coe.2 hu
    simp only [W, exteriorDriver]
    rw [joinU_of_le _ _ (by linarith)]
  have h1 (u : ℝ≥0) (hu : u ≤ p) : diskGenerated W u :=
    (diskGenerated_prefix_of_cis fun v hv => hearly v (hv.trans hu)).2 ((hgU t).2 u)
  have h1c : ContinuousOn (radialTip W) (Icc 0 p) :=
    ((hgU t).1.continuousOn).congr fun u hu => (radial_geometry_prefix_of_cis hearly u hu.2).2.2.2
  have hsh : shiftW W p = exteriorDriver (joinU U s V) (s + 0) := by
    funext u
    simp only [shiftW, W, exteriorDriver, NNReal.coe_add, hp]
    congr 2
    ring
  have h2 : ∀ u : ℝ≥0, diskGenerated (shiftW W p) u := by rw [hsh]; exact (hL 0 le_rfl).2
  have h2c : Continuous (radialTip (shiftW W p)) := by rw [hsh]; exact (hL 0 le_rfl).1
  refine ⟨?_, fun u => ?_⟩
  · refine continuous_iff_continuousAt.2 fun u => ?_
    have hc := continuousOn_tip_add hW (h1 p le_rfl) (ρ := u + 1) (fun v _ => h2 v) h1c h2c.continuousOn
    refine (hc u ⟨zero_le, ?_⟩).continuousAt ?_
    · exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_left zero_le)
    · have hlt : u < p + (u + 1) :=
        (lt_add_one u).trans_le (le_add_of_nonneg_left zero_le)
      refine mem_of_superset (Iio_mem_nhds hlt) fun v hv => ⟨zero_le, le_of_lt hv⟩
  · rcases le_total u p with hu | hu
    · exact h1 u hu
    · have := diskGenerated_add hW (h1 p le_rfl) (ρ := u - p) fun v _ => h2 v
      rwa [add_tsub_cancel_of_le hu] at this

theorem mem_Icc_of_generated (he : e.generated) (t : ℝ) : e.X t ∈ Icc 0 (2 * π) :=
  ((he t).2.2.2 t le_rfl).1

theorem join_generated (he : e.generated) (ha : a.generated) (h : st s e = st 0 a) :
    (join e s a).generated := by
  have hU := (continuous_of_generated he).1
  have hV := (continuous_of_generated ha).1
  refine generated_of_exteriorGenerated (continuous_joinU hU hV s)
    (exteriorGenerated_joinU hU hV (exteriorGenerated_of_generated he)
      (exteriorGenerated_of_generated ha) (congrArg Prod.fst h)) fun t => ?_
  unfold joinX
  split_ifs
  · exact mem_Icc_of_generated he t
  · exact mem_Icc_of_generated ha _

theorem join_η_of_le (he : e.generated) (ha : a.generated) {t : ℝ} (ht : t ≤ s) :
    (join e s a).η t = e.η t :=
  exteriorTipM_of_prefix he (continuous_joinU (continuous_of_generated he).1 (continuous_of_generated ha).1 s)
    fun r hr => by rw [joinU_of_le _ _ (hr.trans ht)]

theorem join_past (he : e.generated) (ha : a.generated) {t : ℝ} (ht : t ≤ s) :
    (join e s a).past t = e.past t := by
  funext r
  have hr : min r t ≤ s := (min_le_right _ _).trans ht
  simp only [PlaneRay.past, join_η_of_le he ha hr]
  simp only [join, joinU_of_le _ _ hr, joinX_of_le _ _ hr]

/-- Joining is associative. -/
theorem join_assoc (e a b : PlaneRay) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    join (join e s a) (s + r) b = join e s (join a r b) := by
  have hU : joinU (joinU e.U s a.U) (s + r) b.U = joinU e.U s (joinU a.U r b.U) := by
    funext t
    rw [show joinU (joinU e.U s a.U) (s + r) b.U t = if t ≤ s + r then joinU e.U s a.U t else
      joinU e.U s a.U (s + r) + (b.U (t - (s + r)) - b.U 0) from rfl, joinU_add _ _ _ hr]
    have h0 : joinU a.U r b.U 0 = a.U 0 := joinU_of_le _ _ hr
    by_cases h1 : t ≤ s
    · rw [if_pos (by linarith), joinU_of_le _ _ h1, joinU_of_le _ _ h1]
    · rw [show joinU e.U s (joinU a.U r b.U) t = e.U s + (joinU a.U r b.U (t - s) - joinU a.U r b.U 0) from
        if_neg h1, h0, show joinU e.U s a.U t = e.U s + (a.U (t - s) - a.U 0) from if_neg h1]
      by_cases h2 : t ≤ s + r
      · rw [if_pos h2, joinU_of_le _ _ (by linarith)]
      · rw [if_neg h2, show joinU a.U r b.U (t - s) = a.U r + (b.U (t - s - r) - b.U 0) from
          if_neg (by linarith)]
        rw [show t - (s + r) = t - s - r by ring]
        ring
  have hX : joinX (joinX e.X s a.X) (s + r) b.X = joinX e.X s (joinX a.X r b.X) := by
    funext t
    unfold joinX
    by_cases h1 : t ≤ s
    · rw [if_pos (by linarith), if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : t ≤ s + r
      · rw [if_pos h2, if_pos (by linarith)]
      · rw [if_neg h2, if_neg (by linarith)]
        congr 1
        ring
  unfold join
  simp only [hU, hX]

/-- Joining commutes with moving the capacity origin to the joining cut. -/
theorem join_viewedAt (he : e.generated) (ha : a.generated) (h : st s e = st 0 a) :
    (join e s a).viewedAt s = join (e.viewedAt s) 0 a := by
  have h0 : st 0 (e.viewedAt s) = st 0 a := by
    rw [← h]
    unfold st
    rw [viewedAt_cis]
    simp [PlaneRay.viewedAt]
  refine generated_unique_of_shared_angles (generated_viewedAt (join_generated he ha h) s)
    (join_generated (generated_viewedAt he s) ha h0) ?_ ?_
  · funext t
    change fracTurn (joinU e.U s a.U s) + (joinU e.U s a.U (t + s) - joinU e.U s a.U s) =
      joinU (e.viewedAt s).U 0 a.U t
    rw [joinU_of_le _ _ le_rfl]
    unfold joinU PlaneRay.viewedAt
    by_cases ht : t ≤ 0
    · rw [if_pos (by linarith), if_pos ht]
    · rw [if_neg (by linarith), if_neg ht]
      simp only [add_sub_cancel_right, sub_zero, zero_add]
      ring
  · funext t
    change joinX e.X s a.X (t + s) = joinX (e.viewedAt s).X 0 a.X t
    unfold joinX PlaneRay.viewedAt
    by_cases ht : t ≤ 0
    · rw [if_pos (by linarith), if_pos ht]
    · rw [if_neg (by linarith), if_neg ht]
      simp only [add_sub_cancel_right, sub_zero]

theorem early_norm_le (he : e.generated) {t : ℝ} (ht : t ≤ s) : ‖e.η t‖ ≤ 4 * Real.exp s := by
  refine (KoebeAreaBound.generated_exterior_estimates he s).1 _ fun h => ?_
  exact connectedComponentIn_subset _ _ h (mem_image_of_mem _ (mem_insert_of_mem _ ⟨t, ht, rfl⟩))

/-- The trace after a cut is near the reciprocal of the inward tip. -/
theorem late_tip_dist (he : e.generated) (s : ℝ) (u : ℝ≥0) :
    ‖e.η (s + u) - (Real.exp s : ℂ) / (e.inward s).tip u‖ ≤ 5 * Real.exp s ∧
      (e.inward s).tip u ≠ 0 ∧ (e.inward s).tip u ∈ closure D := by
  have hst : s ≤ s + (u : ℝ) := le_add_of_nonneg_right u.2
  have hstep := ((he (s + u)).2.2.2 s hst).2.2.2 u le_rfl
  let z := (e.inward s).tip u
  have hsub : radialDomain (e.inward s).W u ⊆ D := N20_1.radialDomain_subset
  have hz : z ∈ closure D := closure_mono hsub (N20_2.radialTip_mem_closure hstep.1)
  have hAz : e.inv s (pt z) = pt (e.η (s + u)) := hstep.2.1
  have hz₀ : z ≠ 0 := by
    intro h
    have hA₀ : e.inv s (pt 0) = pole := (((he (s + u)).2.2.2 s hst).2.1.1).2.1
    rw [h, hA₀] at hAz
    exact SphereRiemann.pt_ne_pole _ hAz.symm
  refine ⟨?_, hz₀, hz⟩
  simpa only [hAz, SphereRiemann.value_pt] using
    (KoebeAreaBound.generated_exterior_estimates he s).2 z hz hz₀

/-- Two rays with the same inward view at a cut have uniformly close traces. -/
theorem η_dist_of_inward (he : e.generated) (ha : a.generated) (h : e.inward s = a.inward s) (t : ℝ) :
    ‖e.η t - a.η t‖ ≤ 10 * Real.exp s := by
  rcases le_total s t with hst | hts
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, t = s + u :=
      ⟨(t - s).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring⟩
    have h1 := (late_tip_dist he s u).1
    have h2 := (late_tip_dist ha s u).1
    rw [h] at h1
    have h3 := norm_sub_le (e.η (s + u) - (Real.exp s : ℂ) / (a.inward s).tip u)
      (a.η (s + u) - (Real.exp s : ℂ) / (a.inward s).tip u)
    rw [sub_sub_sub_cancel_right] at h3
    linarith
  · have h3 := norm_sub_le (e.η t) (a.η t)
    linarith [early_norm_le he hts, early_norm_le ha hts, Real.exp_pos s]

/-- The joined trace is close to the rescaled second trace, uniformly. -/
theorem join_η_dist (he : e.generated) (ha : a.generated) (h : st s e = st 0 a) (t : ℝ) :
    ‖(join e s a).η t - (a.viewedAt (-s)).η t‖ ≤ 10 * Real.exp s := by
  refine η_dist_of_inward (join_generated he ha h) (generated_viewedAt ha (-s)) ?_ t
  rw [N24_5Scale.inward_viewedAt, add_neg_cancel]
  simpa using inward_join h (le_refl (0 : ℝ))

end IGBlueprint.Lib.N73_1Fin
