import IGBlueprint.Lib.N38_6FinCount

/-!
# Node 38.6: the counts for the disk process and for the plane ray

`le_visits_disk`, `le_visits_plane`: `k ≤ visits (pt z)` exactly when there are `k` times at `z`, for `z ≠ 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N15_1 (tauI tau_lt_one tau_strictMono tau_surj)

attribute [-instance] curveTopology

/-- The function whose class is the completed disk path. -/
def radFun (r : Radial) (u : ℝ) : Sph := if u < 1 then pt (r.tip (u / (1 - u)).toNNReal) else pt 0

theorem continuous_radFun {r : Radial} (hc : Continuous r.tip) (hl : Tendsto r.tip atTop (𝓝 0)) :
    Continuous fun u : unitInterval => radFun r u := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases u.2.2.lt_or_eq with h | h
  · have h1 : ContinuousAt (fun v : unitInterval => pt (r.tip ((v : ℝ) / (1 - v)).toNNReal)) u := by
      refine OnePoint.continuous_coe.continuousAt.comp (hc.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp ?_))
      exact continuous_subtype_val.continuousAt.div (continuousAt_const.sub continuous_subtype_val.continuousAt)
        (sub_pos.2 h).ne'
    refine h1.congr ?_
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds (show (u : ℝ) < 1 from h)] with v hv
    exact (ite_eq_left hv).symm
  · have e : radFun r u = pt 0 := ite_eq_right (by rw [h]; exact lt_irrefl _)
    show Tendsto _ _ (𝓝 (radFun r u))
    rw [e]
    refine tendsto_def.2 fun N hN => ?_
    have h1 : Tendsto (fun t => pt (r.tip t)) atTop (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto 0).comp hl
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually hN)
    have hT1 : (T : ℝ) / (1 + T) < u := by rw [h, div_lt_one (by positivity)]; linarith
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hT1] with v hv
    show radFun r v ∈ N
    by_cases hv1 : (v : ℝ) < 1
    · rw [show radFun r v = pt (r.tip ((v : ℝ) / (1 - v)).toNNReal) from ite_eq_left hv1]
      refine hT _ (NNReal.le_toNNReal_of_coe_le ?_)
      have hv' : (T : ℝ) / (1 + T) < v := hv
      rw [div_lt_iff₀ (by positivity)] at hv'
      rw [le_div_iff₀ (sub_pos.2 hv1)]
      linarith
    · rw [show radFun r v = pt 0 from ite_eq_right hv1]
      exact mem_of_mem_nhds hN

theorem radFun_tau (r : Radial) (x : ℝ≥0) : radFun r (tauI x) = pt (r.tip x) := by
  have hq : (tauI x : ℝ) / (1 - tauI x) = x := by
    have h1 : 0 < 1 + (x : ℝ) := by linarith [x.2]
    show (x : ℝ) / (1 + x) / (1 - x / (1 + x)) = x
    field_simp; ring
  unfold radFun
  rw [ite_eq_left (tau_lt_one x), hq, Real.toNNReal_coe]

/-- A time of the completed path at a point other than the centre is a time of the path. -/
theorem exists_tau {r : Radial} {u : unitInterval} {z : ℂ} (hz : z ≠ 0) (h : radFun r u = pt z) :
    ∃ x : ℝ≥0, tauI x = u ∧ r.tip x = z := by
  have h1 : (u : ℝ) < 1 := by
    by_contra h1
    rw [radFun, ite_eq_right h1] at h
    exact hz (OnePoint.coe_injective h).symm
  obtain ⟨x, hx⟩ := tau_surj u.2.1 h1
  have hx' : tauI x = u := Subtype.ext hx
  rw [← hx'] at h
  exact ⟨x, hx', OnePoint.coe_injective ((radFun_tau r x).symm.trans h)⟩

/-- **The visits of the completed disk path.** -/
theorem le_visits_disk {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    (k : ℕ∞) ≤ r.path.visits (pt z) ↔ Vis r.W k z := by
  let p : RawCurve := ⟨fun u => radFun r u, continuous_radFun hA.tip0 hl⟩
  have hp : r.path = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have h0 : p 0 ≠ p 1 := by
    have e0 : p 0 = pt (cis (r.W 0)) := by
      have h1 : tauI 0 = 0 := Subtype.ext (by show ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = 0; simp)
      rw [← tip_zero hA, ← h1]
      exact radFun_tau r 0
    have e1 : p 1 = pt 0 := ite_eq_right (by simp)
    rw [e0, e1]
    intro h
    have h2 := congrArg norm (OnePoint.coe_injective h)
    rw [norm_cis, norm_zero] at h2
    exact one_ne_zero h2
  rw [hp, le_visits_iff p h0 (z := pt z)]
  · constructor
    · rintro ⟨t, htm, ht⟩
      have hx : ∀ i, ∃ x : ℝ≥0, tauI x = t i ∧ r.tip x = z := fun i => exists_tau hz (ht i)
      choose x hx1 hx2 using hx
      refine ⟨x, fun i j hij => tau_strictMono.lt_iff_lt.1 ?_, hx2⟩
      rw [hx1, hx1]; exact htm hij
    · rintro ⟨t, htm, ht⟩
      exact ⟨fun i => tauI (t i), tau_strictMono.comp htm, fun i => (radFun_tau r _).trans (congrArg pt (ht i))⟩
  · intro a b hab
    have hab' : (a : ℝ) < b := hab
    have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have ha0 : (0 : ℝ) ≤ a := a.2.1
    obtain ⟨x, hx⟩ := tau_surj ha0 (by linarith)
    obtain ⟨y, hy⟩ := tau_surj (w := ((a : ℝ) + b) / 2) (by linarith) (by linarith)
    have hxy : x < y := tau_strictMono.lt_iff_lt.1 (by
      show (tauI x : ℝ) < tauI y
      rw [hx, hy]; linarith)
    obtain ⟨m, hm, hne⟩ := tip_moves hA hxy z
    have h1 : (tauI x : ℝ) ≤ tauI m := tau_strictMono.monotone hm.1
    have h2 : (tauI m : ℝ) ≤ tauI y := tau_strictMono.monotone hm.2
    refine ⟨tauI m, ⟨?_, ?_⟩, fun h => hne (OnePoint.coe_injective ((radFun_tau r m).symm.trans h))⟩
    · show (a : ℝ) ≤ tauI m
      rwa [← hx]
    · show (tauI m : ℝ) ≤ b
      rw [hy] at h2; linarith

/-- **The visits of the completed plane ray.** -/
theorem le_visits_plane {e : PlaneRay} (hg : e.generated) (hl : Tendsto e.η atTop (Bornology.cobounded ℂ)) {z : ℂ}
    (hz : z ≠ 0) (k : ℕ) : (k : ℕ∞) ≤ e.path.visits (pt z) ↔ VisP e k z := by
  let p := N24_5Ray.rawPath hg hl
  let S : ℝ → unitInterval := fun u => ⟨N24_5Ray.sig u, N24_5Ray.sig_mem u⟩
  have hS : StrictMono S := fun u v h => N24_5Ray.sig_strictMono h
  have hpS : ∀ u, p (S u) = pt (e.η u) := N24_5Ray.pathFun_sig e
  have h1 : p 1 = pole := by
    show N24_5Ray.pathFun e ((1 : unitInterval) : ℝ) = pole
    simp [N24_5Ray.pathFun]
  have h0 : p 0 = pt 0 := N24_5Ray.pathFun_zero e
  have hinv : ∀ u : unitInterval, p u = pt z → ∃ x, S x = u := fun u h => by
    have hu0 : (0 : ℝ) < u := u.2.1.lt_of_ne fun h2 => hz (by
      have h3 : u = 0 := Subtype.ext h2.symm
      rw [h3, h0] at h
      exact (OnePoint.coe_injective h).symm)
    have hu1 : (u : ℝ) < 1 := u.2.2.lt_of_ne fun h2 => by
      have h3 : u = 1 := Subtype.ext h2
      rw [h3, h1] at h
      exact OnePoint.infty_ne_coe _ h
    exact ⟨_, Subtype.ext (N24_5.sig_log hu0 hu1)⟩
  rw [N24_5Ray.path_eq_ofRaw hg hl, le_visits_iff _ (by rw [h0, h1]; exact OnePoint.coe_ne_infty _) (z := pt z)]
  · constructor
    · rintro ⟨t, htm, ht⟩
      choose x hx using fun i => hinv (t i) (ht i)
      refine ⟨x, fun i j hij => hS.lt_iff_lt.1 (by rw [hx, hx]; exact htm hij), fun i => ?_⟩
      exact OnePoint.coe_injective ((hpS (x i)).symm.trans (by rw [hx]; exact ht i))
    · rintro ⟨t, htm, ht⟩
      exact ⟨fun i => S (t i), hS.comp htm, fun i => (hpS _).trans (congrArg pt (ht i))⟩
  · intro a b hab
    by_contra! h
    obtain ⟨c, hc⟩ := exists_between hab
    obtain ⟨x, hx⟩ := hinv a (h a ⟨le_rfl, hab.le⟩)
    obtain ⟨y, hy⟩ := hinv b (h b ⟨hab.le, le_rfl⟩)
    have hxy : x < y := hS.lt_iff_lt.1 (by rw [hx, hy]; exact hab)
    refine N24_5Ray.not_const_eta hg hxy fun u hu => ?_
    have h2 : ∀ u ∈ Icc x y, e.η u = z := fun u hu => OnePoint.coe_injective ((hpS u).symm.trans
      (h (S u) ⟨by rw [← hx]; exact hS.monotone hu.1, by rw [← hy]; exact hS.monotone hu.2⟩))
    rw [h2 u hu, h2 x ⟨le_rfl, hxy.le⟩]

/-- **`DiskCount` holds.** -/
theorem diskCount : DiskCount := by
  intro r hA hl m h
  have h1 : ∀ x ∈ disc \ {pt 0}, r.path.visits x ≤ ((m + 1 : ℕ) : ℕ∞) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
    have hz0' : z ≠ 0 := fun h => hz0 (by rw [h]; rfl)
    by_contra h2
    refine h.upper z hz hz0' ((le_visits_disk hA hl hz0' _).1 ?_)
    exact_mod_cast Order.add_one_le_of_lt (not_le.1 h2)
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · obtain ⟨z, hz, hz0, hv⟩ := h.reach
    have h2 : pt z ∈ disc \ {pt 0} := ⟨⟨z, hz, rfl⟩, fun h => hz0 (OnePoint.coe_injective h)⟩
    exact ⟨pt z, h2, le_antisymm (h1 _ h2) ((le_visits_disk hA hl hz0 _).2 hv)⟩
  · rintro _ ⟨z, hz, rfl⟩ hne
    have hz0 : z ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.1 hz
      rw [h, norm_zero] at this
      exact zero_ne_one this
    by_contra h2
    refine h.rim z hz (fun h => hne (by rw [h]; rfl)) ((le_visits_disk hA hl hz0 _).1 ?_)
    rw [Nat.add_sub_cancel] at h2
    exact_mod_cast Order.add_one_le_of_lt (not_le.1 h2)

/-- **`PlaneCount` holds.** -/
theorem planeCount : PlaneCount := by
  intro e hg hl hne M hM
  have hmem : ∀ {z : ℂ}, z ≠ 0 → pt z ∈ (({pt 0, pole} : Region)ᶜ) := fun {z} hz h => by
    rcases h with h | h
    · exact hz (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h
  have h1 : M ≠ 0 := by
    rintro rfl
    have h2 := hM.1 _ (hmem (hne 0))
    have h3 := (le_visits_plane hg hl (hne 0) 1).2 ⟨fun _ => 0, fun i j hij => absurd hij (by omega), fun _ => rfl⟩
    have h4 := h3.trans h2
    exact absurd h4 (by norm_num)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
  refine ⟨m, rfl, ⟨fun z hz hv => ?_, ?_⟩⟩
  · have h2 := ((le_visits_plane hg hl hz _).2 hv).trans (hM.1 _ (hmem hz))
    have h3 : m + 2 ≤ m + 1 := by exact_mod_cast h2
    omega
  · obtain ⟨x, hx, hv⟩ := hM.2
    induction x using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hx
    | coe z =>
      have hz : z ≠ 0 := fun h => hx (Or.inl (by rw [h]; rfl))
      exact ⟨z, hz, (le_visits_plane hg hl hz _).1 (le_of_eq hv.symm)⟩

end IGBlueprint.Lib.N38_6Fin
