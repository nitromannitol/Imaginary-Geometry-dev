import IGBlueprint.Lib.N65_4FinGo
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N65_4FinMat
import IGBlueprint.Lib.N64_3FinRoot
import IGBlueprint.Lib.N65_3FinRul
import IGBlueprint.Lib.N64_3Fin

/-!
# Node 65.4: the closed ray and its clock

`stem_clock`: the closed ray from a point in terms of the positions of the ray (without simplicity). `stem_rides`: it runs along the ray. `stem_from`: a curve
which has a common start with the closed ray, runs along rays of the list in the half-plane and ends outside, has the closed ray as its piece before the first point of
the frontier.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv path_of_fine closeStep trk_fine lands_iff)
open IGBlueprint.Lib.N43_3Fin (exists_clk whl whl_cont whl_zero whl_one whl_mid limit_whole limit_unique)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc arc)
open IGBlueprint.Lib.N59_1Fin (Ahead)

local notation "I" => unitInterval

theorem locArc_fine {k θ : ℝ} {b : Steps} {v : ℂ} {h : HField} (hG : N64_3Fin.Good k θ b v h) : ∀ τ ∈ Lv k θ b v h, LocArc (Xr k θ b v h) τ :=
  fun τ hτ => N43_2Fin.locArc_of_fine hG.1.1 τ hτ

theorem half_not_front {x : Sph} (h : x ∈ frontier half) : x ∉ half := by
  rw [N17_2Far.isOpen_half.frontier_eq] at h; exact h.2

/-- **The clock of the closed ray.** -/
theorem stem_clock {k θ : ℝ} {b : Steps} {v : ℂ} {h : HField} (hG : N64_3Fin.Good k θ b v h) :
    (∃ κ : ℝ → ℝ, ContinuousOn κ (Ioo 0 1) ∧ StrictMonoOn κ (Ioo 0 1) ∧ MapsTo κ (Ioo 0 1) (Lv k θ b v h) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (halfPath k θ b v h).run t = pt (Xr k θ b v h (κ t))) ∧
    (halfPath k θ b v h).run 0 = pt v ∧ (halfPath k θ b v h).run 1 ∈ frontier half ∧
    ∀ n, (Ray.geometry hWin v (halfRay k θ b v h) n).Prefix (halfPath k θ b v h) := by
  have hl := locArc_fine hG
  obtain ⟨⟨hf, -⟩, q, hq, hld⟩ := hG
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b v h, ∀ s ≤ t, s ∈ Lv k θ b v h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hld) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin v) (halfRay k θ b v h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin v (halfRay k θ b v h)) (trk_fine hf)
  have e : halfPath k θ b v h = Curve.ofRaw (N43_3Fin.whole v (Xr k θ b v h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => IGBlueprint.directedLimit atTop (Ray.geometry hWin v (halfRay k θ b v h)) c)
      ⟨_, hlim⟩) hlim
  set F : ℝ → Sph := whl v (Xr k θ b v h) q φ with hF
  have hE : Curve.ofFun F = halfPath k θ b v h := by rw [e]; exact N1_2.ofFun_eq_ofRaw fun u => rfl
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, F u = pt (Xr k θ b v h (φ u)) := fun u hu => whl_mid hu
  -- the ray is constant on no interval
  have hnc : ∀ a b' : ℝ, 0 ≤ a → a < b' → b' ≤ 1 → ∃ c ∈ Icc a b', F c ≠ F a := fun a c' ha hac hc' => by
    by_contra hcon
    push Not at hcon
    set m := (a + c') / 2 with hm
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨d, hd0, -, h2⟩ := hl (φ m) (hc.maps hmI)
    have h3 := hc.cont.continuousAt (Ioo_mem_nhds hmI.1 hmI.2)
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousAt_iff.1 h3 d hd0
    set m' := m + min (δ / 2) ((c' - m) / 2)
    have hpos : 0 < min (δ / 2) ((c' - m) / 2) := lt_min (by linarith) (by linarith)
    have hm' : m' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmI.1], by linarith [min_le_right (δ / 2) ((c' - m) / 2)]⟩
    have h5 := h4 (show dist m' m < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (δ / 2) ((c' - m) / 2)])
    rw [Real.dist_eq, abs_lt] at h5
    have h6 : F m' = F m := (hcon m' ⟨by linarith, by linarith [min_le_right (δ / 2) ((c' - m) / 2)]⟩).trans (hcon m ⟨by linarith, by linarith⟩).symm
    rw [hin m' hm', hin m hmI] at h6
    have h7 := h2 ⟨by linarith [h5.1], by linarith [h5.2]⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective h6)
    exact absurd (hc.mono hmI hm' (show m < m' by linarith)) (by rw [h7]; exact lt_irrefl _)
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hcont.continuousOn
  have hs := hψ.strict hnc
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := N65_3Fin.inv_clock zero_le_one hψ.cont hs
  have hr : ∀ u ∈ I, (halfPath k θ b v h).run (ψ u) = F u := fun u hu => by rw [← hE]; exact hψ.run u hu
  rw [hψ.zero, hψ.one] at k1 k2 k5
  rw [hψ.zero] at k3
  rw [hψ.one] at k4
  have hκ : MapsTo κ (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_⟩
    · rw [← k3]; exact k2 ⟨le_rfl, zero_le_one⟩ ht' ht.1
    · rw [← k4]; exact k2 ht' ⟨zero_le_one, le_rfl⟩ ht.2
  refine ⟨⟨φ ∘ κ, hc.cont.comp (k1.mono Ioo_subset_Icc_self) hκ, hc.mono.comp (k2.mono Ioo_subset_Icc_self) hκ, hc.maps.comp hκ, fun t ht => ?_⟩, ?_, ?_, fun n => ?_⟩
  · have h1 := k5 t (Ioo_subset_Icc_self ht)
    have h2 := hr (κ t) h1.1
    rw [h1.2, hin _ (hκ ht)] at h2
    exact h2
  · have := hr 0 ⟨le_rfl, zero_le_one⟩
    rw [hψ.zero] at this; rw [this]; exact whl_zero
  · have := hr 1 ⟨zero_le_one, le_rfl⟩
    rw [hψ.one] at this; rw [this]; show whl _ _ q φ 1 ∈ _; rw [whl_one]; exact hq
  · obtain ⟨ht, he⟩ := trk_fine hf n
    have hT : Ray.endTime (around hWin v) (halfRay k θ b v h) n ∈ Lv k θ b v h := ⟨n, le_rfl⟩
    have hE1 := (hc.back _ hT).1
    set x := E (Ray.endTime (around hWin v) (halfRay k θ b v h) n)
    have hxI : x ∈ I := Ioo_subset_Icc_self hE1
    refine ⟨ψ x, hψ.maps hxI, ?_⟩
    rw [he, N43_3Fin.crv_part hc hd hcont hT ht]
    have h1 : (halfPath k θ b v h).part (ψ 0) (ψ x) = Curve.ofFun fun s => F (0 + (x - 0) * s) :=
      N47_2Fin.part_of hxI.1 (hψ.cont.mono (Icc_subset_Icc_right hxI.2)) (hψ.mono.mono (Icc_subset_Icc_right hxI.2)) fun t ht =>
        hr t ⟨ht.1, ht.2.trans hxI.2⟩
    rw [hψ.zero] at h1
    rw [h1]
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    show F (projIcc 0 1 _ (0 + (x - 0) * (u : ℝ))) = _
    rw [projIcc_of_mem zero_le_one ⟨by nlinarith [hxI.1, u.2.1], by nlinarith [hxI.1, hxI.2, u.2.1, u.2.2]⟩]

/-- The closed ray runs along the ray. -/
theorem ride_stem {K : ℝ} {w : Word} {z : ℕ → ℂ} {s : Side} {g : HField} {i : ℕ}
    (hG : N64_3Fin.Good (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Rides K w z s g (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t := by
  obtain ⟨⟨κ, h1, h2, h3, h4⟩, -⟩ := stem_clock hG
  have hm : 0 < min t (1 - t) / 2 := half_pos (lt_min ht.1 (by linarith [ht.2]))
  have hsub : Icc (t - min t (1 - t) / 2) (t + min t (1 - t) / 2) ⊆ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1, min_le_left t (1 - t), ht.1], by linarith [hr.2, min_le_right t (1 - t), ht.2]⟩
  refine ⟨i, κ t, h3 ht, _, hm, κ, rfl, h1.mono hsub, h2.mono hsub, fun r hr => ?_⟩
  exact (congrArg value (h4 r (hsub hr))).symm

/-- **The piece before the frontier is the closed ray.** -/
theorem stem_from {K : ℝ} {w : Word} {z : ℕ → ℂ} {s : Side} {g : HField} {i : ℕ} (hz : z i ∈ H) (hR : RayGood K w z g) {X : Curve}
    (hX : ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ half → Rides K w z s g X t) (hfin : X.run 1 ∉ half) {t₀ t₀' : ℝ} (ht₀ : t₀ ∈ I) (ht₀' : t₀' ∈ I)
    (h0 : X.part 0 t₀ = (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)).part 0 t₀') (hne : X.run t₀ ≠ X.run 0) :
    X.through (frontier half) = halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) := by
  set Y := halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) with hY
  obtain ⟨⟨κ, -, -, h3, h4⟩, h5, h6, -⟩ := stem_clock (hR.good i s)
  have hYin : ∀ r ∈ Ico (0 : ℝ) 1, Y.run r ∈ half := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, h5]; exact ⟨_, hz, rfl⟩
    · rw [h4 r ⟨h, hr.2⟩]; exact ⟨_, (path_of_fine (hR.good i s).1.1).maps (h3 ⟨h, hr.2⟩), rfl⟩
  have hl : ∀ i, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), LocArc (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) τ :=
    fun i => locArc_fine (hR.good i s)
  obtain ⟨t, ht, t', ht', -, he, h7⟩ := go_far (P := fun t => X.run t ∈ half) ht₀ ht₀' h0 hne fun t ht t' ht' _ he hP =>
    go_ride hR hl ht ht' hP he (hX t ht hP) (ride_stem (hR.good i s) ht')
  have h8 := (head_iff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self ht')).1 he
  have h9 : X.run t = Y.run t' := by simpa using h8 1 ⟨zero_le_one, le_rfl⟩
  have ht1 : t' = 1 := by
    by_contra hc
    have h10 : Y.run t' ∈ half := hYin t' ⟨ht'.1.le, lt_of_le_of_ne ht'.2 hc⟩
    rcases h7 with h | h | h
    · rw [← h9, h] at h10; exact hfin h10
    · exact hc h
    · exact h (h9 ▸ h10)
  subst ht1
  have h11 : X.firstTime (frontier half) = t := by
    refine N47_4Fin.firstTime_eq (Ioc_subset_Icc_self ht) (h9 ▸ h6) fun r hr hf => half_not_front hf ?_
    have h12 := h8 (r / t) ⟨div_nonneg hr.1 ht.1.le, (div_le_one ht.1).2 hr.2.le⟩
    rw [mul_div_cancel₀ _ ht.1.ne', one_mul] at h12
    rw [h12]; exact hYin _ ⟨div_nonneg hr.1 ht.1.le, (div_lt_one ht.1).2 hr.2⟩
  show X.part 0 (X.firstTime (frontier half)) = Y
  rw [h11, he]; exact N60_4Fin.part_all Y

end IGBlueprint.Lib.N65_4Fin
