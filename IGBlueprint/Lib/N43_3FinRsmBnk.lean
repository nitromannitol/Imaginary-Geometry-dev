import IGBlueprint.Lib.N43_3FinRsmMea
import IGBlueprint.Lib.N27_1Q15
import IGBlueprint.Lib.N43_3FinInnC
import IGBlueprint.Lib.N74_1Full

/-!
# Node 43.3, `MeanStep`: the mean at the banks of the ray

`ae_plane`: up to a live time the ray is a fine plane ray `e` (27.1, here for all heights). `exterior_eq`: for a simple past
the exterior of `e` is all of the complement, so `e.mean` is `e.extMean` there. `ae_bank`: the values at the banks, from
`N30_4Fin.sched_bank`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rsm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N22_1Fin (SamePast)

local notation "𝕀" => unitInterval

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem ae_rg (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, N25_1Fin.Rg (.flow k 0 0) (around hWin z) (halfRay k θ b z h) :=
  N43_1Fin.ae_rg_one (b := .proper hWin b.mean) (h := id) (N26_1Fin.flow_good k hk) (half_fits hb) (version (θ := θ) hk hb hz).2

/-- **The ray up to a live time is a stopped fine plane ray.** -/
theorem ae_plane (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ q, Ray.live (around hWin z) (halfRay k θ b z h) q →
      ∃ e : PlaneRay, N29_7Fin.Fine e ∧ Ray.atClock (around hWin z) (halfRay k θ b z h) q = e.absolute q := by
  have hP := isProb_law hk hb
  have hp := N26_1Fin.flow_good k hk
  have hs := (version (θ := θ) hk hb hz).2
  have hfits := half_fits (k := k) hb
  obtain ⟨W, hW⟩ := N25_1Fin.exists_wins (O := hWin) (z := z) hz
  have hstop : ∀ᵐ x ∂b.law, ∀ n, ∃ e, N29_7Fin.Fine e ∧ Ray.stop (around hWin z) (W n) (halfRay k θ b z x) = e.exitRay (W n) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨O, -, -, hO, -⟩ := N27_3K8.exists_windows (b := .proper hWin b.mean) (z := fun _ => z) (V := fun _ => W n)
      (fun _ => hW.zero n) (fun _ => hW.conn n) (fun _ => hW.cpt n) (fun _ => hW.sub n)
    exact N27_3K8.upper hp hfits hs (hO 0) (N27_1Q15.refAe_fine hp hk.2 (W n) (around O z))
  filter_upwards [ae_rg (θ := θ) hk hb hz, ae_fine_half (θ := θ) hk hb hz, hstop] with x h1 h2 h3 q hq
  obtain ⟨n, hn⟩ := N27_3K8.exists_window h1 h2 hW hq
  obtain ⟨e, he, h4⟩ := h3 n
  refine ⟨e, he, ?_⟩
  have hin : insideCompactly (W n) (around hWin z) :=
    ⟨hW.cpt n, fun w hw => (N28_2Fin.points_around' hWin z).2 (hW.sub n w hw)⟩
  have hl := N27_1Q15.fine_leaves he (hW.zero n) (hW.cpt n)
  rw [N27_3K8.clock_stop h1 (hW.zero n) hin hn.le, h4]
  rw [h4] at hn
  have h5 : (e.exitRay (W n)).exitTime (W n) = e.exitTime (W n) :=
    N22_1Fin.exitTime_congr (N22_1Fin.SamePast.absolute e _) hl le_rfl
  rw [h5] at hn
  exact N22_1Fin.absolute_absolute e hn.le

/-- **A path which is injective up to `T` has a simple curve.** -/
theorem crv_simple {β : ℝ → ℂ} {w : ℂ} {T : ℝ} (h : Trk β w T) (hi : InjOn β (Iic T)) (h0 : ∀ t ≤ T, β t ≠ w) :
    h.crv.Simple := by
  refine N4_5B.simple_ofRaw ?_
  have key : ∀ u v : 𝕀, u < v → h.raw u ≠ h.raw v := fun u v huv he => by
    have huv' : (u : ℝ) < v := huv
    rw [← ex_coe, ← ex_coe] at he
    obtain ⟨t, ht, h3⟩ := Trk.exists_ti (T := T) v.2 (u.2.1.trans_lt huv')
    rw [← h3, h.at_ti ht] at he
    rcases u.2.1.eq_or_lt with h4 | h4
    · rw [← h4, h.at_zero] at he
      exact h0 t ht (OnePoint.coe_injective he).symm
    · obtain ⟨s, hs, h5⟩ := Trk.exists_ti (T := T) u.2 h4
      rw [← h5, h.at_ti hs] at he
      have h6 := hi hs ht (OnePoint.coe_injective he)
      rw [← h5, ← h3, h6] at huv'
      exact lt_irrefl _ huv'
  intro u v he
  rcases lt_trichotomy u v with h3 | h3 | h3
  · exact absurd he (key u v h3)
  · exact h3
  · exact absurd he.symm (key v u h3)

/-- **The exterior at a time with a simple past.** -/
theorem exterior_eq {e : PlaneRay} (he : N29_7Fin.Fine e) {q : ℝ} (hi : InjOn e.η (Iic q)) : e.exterior q = e.outside q := by
  have hexp : e.η = fun t => Complex.exp (e.tipLog t) := funext fun t => (he.exp t).symm
  have hT : Trk e.η 0 q := ⟨(by rw [hexp]; exact he.cont.cexp : Continuous e.η).continuousOn, N27_1Fin.eta_bot he⟩
  have h1 := (N74_1Full.isConnected_compl_trace (crv_simple hT hi fun t _ => he.ne t)).isPreconnected
  rw [Trk.trace_crv] at h1
  have h2 : pole ∈ (pt '' e.trace q)ᶜ := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  have h3 : e.domain q = (pt '' e.trace q)ᶜ := h1.connectedComponentIn h2
  show pt ⁻¹' e.domain q = (e.trace q)ᶜ
  rw [h3, preimage_compl]
  exact congrArg compl (preimage_image_eq _ (OnePoint.coe_injective (X := ℂ)))

/-- **The mean at the banks of the ray.** -/
theorem ae_bank (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H) {M : HField → HField}
    (hMh : ∀ᵐ h ∂b.law, HarmonicDist (M h) (points ((run k θ b z).complement h)))
    (hC : N30_2Fin.Compares (srv k θ b z).b b.law (id : HField → HField) (srv k θ b z).z (rays k θ b z)
      (run k θ b z).complement M) :
    ∀ᵐ h ∂b.law, ∀ q : ℚ, Ray.live (around hWin z) (halfRay k θ b z h) q →
      ∃ e : PlaneRay, N29_7Fin.Fine e ∧ N27_1Fin.Reads hWin z (halfRay k θ b z h) e q ∧
        ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ e.trace q) →
          MapsTo f (halfDisk R) (H \ (halfPath k θ b z h).finiteTrace) → ∀ y ∈ Ioo (-R) R,
            Tendsto (fun w => hvalue (M h) (f w) - (e.extMean (.flow k 0 0) q (f w - z) - θ * chi k)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have hs := samples (θ := θ) hk hb hz
  have hbk := ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun n : ℕ =>
    N30_4Fin.sched_bank hs (A := (run k θ b z).complement) hC hMh (fun x => N25_1Fin.outside_le _ _ _ _) 0 (some (q : ℝ)) n
  filter_upwards [hbk, ae_rg (θ := θ) hk hb hz, ae_fine_half (θ := θ) hk hb hz, ae_plane (θ := θ) hk hb hz,
    ae_level_simple (θ := θ) hk hk' hb hz, ae_complement (θ := θ) hk hb hz, ae_range (θ := θ) hk hb hz]
    with h h1 hr hf hpl hsi hco hra q hq
  obtain ⟨e, he, hc⟩ := hpl q hq
  have hR := N27_1Fin.reads_of_clock hr hf hq hc
  refine ⟨e, he, hR, fun f R hfR hbank hmap y hy => ?_⟩
  obtain ⟨n, hn⟩ := id hq
  set g := halfRay k θ b z h with hg
  have hT : N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n) = q := min_eq_left hn
  have h2 := (h1 q n).2
  change points ((run k θ b z).complement h) ⊆ points hWin \ (· + z) '' (g n).trace
    (N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n)) → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ (g n).trace (N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n))) →
        MapsTo f (halfDisk R) (points ((run k θ b z).complement h)) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => hvalue (M h) (f w) - ((g n).mean (.flow k 0 0)
            (N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n)) (f w - z) - θ * chi k))
              (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) at h2
  rw [hT, hco] at h2
  -- the level `n` and `e` have the same past
  have ha : (g n).absolute q = e.absolute q := by
    rw [← hc]; exact (hr.level_absolute (Nat.sInf_le hn) (N25_1Fin.Rg.clock_le hq)).symm
  have hsp : SamePast (g n) e q := by
    have a1 := SamePast.absolute (g n) (q : ℝ)
    have a2 := SamePast.absolute e (q : ℝ)
    rw [ha] at a1
    exact ⟨a1.U.trans a2.U.symm, a1.X.trans a2.X.symm, a1.η.trans a2.η.symm⟩
  have h0 : Tendsto (g n).η atBot (𝓝 0) := (hr.adm n).tendsto
  -- the past is simple
  obtain ⟨i1, -⟩ := ray_inj hf hsi
  have hpos : ∀ t ≤ (q : ℝ), Xr k θ b z h t = e.η t + z := fun t ht => by
    have a1 := hR.pos (k := k) (θ := θ) he ht
    rwa [ray_pos_eq hf (N28_2Fin.low_alive hq ht)] at a1
  have hinj : InjOn e.η (Iic (q : ℝ)) := fun s hs t ht hst =>
    i1 (N28_2Fin.low_alive hq hs) (N28_2Fin.low_alive hq ht) (by rw [hpos s hs, hpos t ht, hst])
  have hext := exterior_eq he hinj
  have hsub : H \ (halfPath k θ b z h).finiteTrace ⊆ points hWin \ (· + z) '' (g n).trace q := by
    rw [hra]
    refine sdiff_subset_sdiff_right (Subset.trans ?_ (subset_iUnion _ n))
    rw [N25_1Fin.Rg.geometry_trace hr n]
    exact image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hn)))
  have h3 := h2 hsub f R hfR (fun y hy => by rw [hsp.trace le_rfl]; exact hbank y hy) hmap y hy
  refine h3.congr' ?_
  filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with w hw
  have hout : f w - z ∈ (g n).outside q := fun h' => (hsub (hmap hw)).2 ⟨_, h', sub_add_cancel _ _⟩
  rw [hsp.mean h0 le_rfl _ (N22_1Fin.ne_zero_of_outside hout)]
  have h5 : f w - z ∈ e.exterior q := by rw [hext, ← hsp.outside le_rfl]; exact hout
  have h6 : e.mean (.flow k 0 0) q (f w - z) = e.extMean (.flow k 0 0) q (f w - z) := by
    unfold PlaneRay.mean; rw [ite_eq_left h5]
  rw [h6]

end IGBlueprint.Lib.N43_3Fin.Rsm
