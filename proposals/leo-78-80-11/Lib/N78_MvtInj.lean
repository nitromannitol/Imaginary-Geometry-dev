import IGBlueprint.Lib.N78_MvsLow
import IGBlueprint.Lib.N62_7FinStm

/-!
# Node 78.1, `AfterInjStep`

`no_double`: a piece of a line with an injective logarithm seen from `z`, which lies in a simple line `X` to the pole off `z`, does not come back to
its first point: the logarithm of `X - z` is a function on `X`, so both logarithms agree there. `afterInj : AfterInjStep`: the seed line has such a logarithm
before its landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mvt

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (whl whl_mid whl_zero whl_one whl_cont limit_whole limit_unique exists_clk)

theorem cont_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

/-- A simple line to the pole which misses `z` has a continuous logarithm seen from `z`, up to its end. -/
theorem line_log {X : Curve} (hX : X.Simple) (hp : X.run 1 = pole) {z : ℂ} (hz : pt z ∉ X.trace) :
    ∃ m : ℝ → ℂ, ContinuousOn m (Iio 1) ∧ ∀ v ∈ Ico (0 : ℝ) 1, Complex.exp (m v) = value (X.run v) - z := by
  have hmem : ∀ v ∈ Iio (1 : ℝ), max v 0 ∈ Ico (0 : ℝ) 1 := fun v hv => ⟨le_max_right _ _, max_lt hv one_pos⟩
  have hne : ∀ v ∈ Ico (0 : ℝ) 1, X.run v ≠ pole := fun v hv h =>
    hv.2.ne (hX ⟨hv.1, hv.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hp.symm))
  have hc : ContinuousOn (fun v : ℝ => value (X.run (max v 0)) - z) (Iio 1) := by
    have h1 : ContinuousOn (fun v : ℝ => X.run (max v 0)) (Iio 1) :=
      (N1_2.continuousOn_run X).comp (continuous_id.max continuous_const).continuousOn fun v hv => ⟨(hmem v hv).1, (hmem v hv).2.le⟩
    exact ContinuousOn.sub (fun v hv => ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => X.run (max v 0)) (cont_value (hne _ (hmem v hv))) (h1 v hv)) continuousOn_const
  obtain ⟨m, h1, h2⟩ := N29_5Fin.exists_log_convex (convex_Iio (1 : ℝ)) isOpen_Iio ⟨0, mem_Iio.2 one_pos⟩ hc fun v hv h => by
    refine hz ⟨max v 0, ⟨(hmem v hv).1, (hmem v hv).2.le⟩, ?_⟩
    rw [← sub_eq_zero.1 h, pt_value (hne _ (hmem v hv))]
  refine ⟨m, h1, fun v hv => ?_⟩
  have := h2 v hv.2
  rwa [max_eq_left hv.1] at this

/-- **A piece of a line which lies in a simple line has no double point.** -/
theorem no_double {X : Curve} (hX : X.Simple) (hp : X.run 1 = pole) {z : ℂ} (hz : pt z ∉ X.trace) {x : ℝ → ℂ} {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ContinuousOn φ (Icc a b)) (hφm : StrictMonoOn φ (Icc a b)) {l : ℝ → ℂ} (l1 : ContinuousOn l (Iic (φ b))) (l2 : InjOn l (Iic (φ b)))
    (l3 : ∀ τ ≤ φ b, Complex.exp (l τ) = x τ - z) (hsub : ∀ u ∈ Icc a b, pt (x (φ u)) ∈ X.trace) : x (φ a) ≠ x (φ b) := by
  intro he
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hle : MapsTo φ (Icc a b) (Iic (φ b)) := fun u hu => hφm.monotoneOn hu hb hu.2
  have hlc : ContinuousOn (fun u => l (φ u)) (Icc a b) := l1.comp hφ hle
  have hxc : ContinuousOn (fun u => x (φ u)) (Icc a b) :=
    ((Complex.continuous_exp.comp_continuousOn hlc).add (continuousOn_const (c := z))).congr fun u hu => by
      show x (φ u) = Complex.exp (l (φ u)) + z
      rw [l3 _ (hle hu)]; ring
  obtain ⟨G, hG, hGv⟩ := N78_Mvm.inv_cont hX
  obtain ⟨m, m1, m2⟩ := line_log hX hp hz
  have hσ : ∀ u ∈ Icc a b, G (pt (x (φ u))) ∈ Ico (0 : ℝ) 1 ∧ X.run (G (pt (x (φ u)))) = pt (x (φ u)) := fun u hu => by
    obtain ⟨v, hv, e⟩ := hsub u hu
    rw [← e, hGv v hv]
    refine ⟨⟨hv.1, hv.2.lt_of_ne fun h => ?_⟩, rfl⟩
    rw [h, hp] at e
    exact OnePoint.coe_ne_infty _ e.symm
  have hσc : ContinuousOn (fun u => G (pt (x (φ u)))) (Icc a b) := hG.comp (OnePoint.continuous_coe.comp_continuousOn hxc) hsub
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (isPreconnected_Icc (a := a) (b := b))
    (f₁ := fun u => l (φ u)) (f₂ := fun u => m (G (pt (x (φ u))))) hlc (m1.comp hσc fun u hu => (hσ u hu).1.2) fun u hu => by
      show Complex.exp (l (φ u)) = Complex.exp (m (G (pt (x (φ u)))))
      rw [l3 _ (hle hu), m2 _ (hσ u hu).1, (hσ u hu).2]
      rfl
  have e1 := hn a ha
  have e2 := hn b hb
  simp only [he] at e1
  have e3 : l (φ a) = l (φ b) := e1.trans e2.symm
  exact hab.ne (hφm.injOn ha hb (l2 (hle ha) (hle hb) e3))

/-- **`AfterInjStep`** in its exact words. -/
theorem afterInj : N78_Mvs.AfterInjStep := by
  intro q w z hq _ hw hz
  have h1 := ae_fine_half (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  have h2 := landStep N31_2Fin.n31_2 q 0 (N7_1H.stepsOf q w) z hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at h1 h2
  filter_upwards [h1, h2, N78_Mom.ae_chordX hq hw, N78_Mvs.ae_off hq hw hz] with h hf ⟨Q, hQ, hl⟩ hX hoff
  intro t ht hsub
  rw [show seedCurve q w z 0 h = halfPath q 0 (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h] at hsub ⊢
  -- the seed line as a function of a clock (as in `N62_7Fin.liftStep`)
  have hP := path_of_fine hf
  have hw' := hf.walks
  have hd : ∀ t ∈ Lv q 0 (N7_1H.stepsOf q w) z h, ∀ s ≤ t, s ∈ Lv q 0 (N7_1H.stepsOf q w) z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont : Continuous (whl z (Xr q 0 (N7_1H.stepsOf q w) z h) Q φ) := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay q 0 (N7_1H.stepsOf q w) z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw'.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw'.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay q 0 (N7_1H.stepsOf q w) z h)) (trk_fine hf)
  have he : halfPath q 0 (N7_1H.stepsOf q w) z h = Curve.ofRaw (N43_3Fin.whole z (Xr q 0 (N7_1H.stepsOf q w) z h) Q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay q 0 (N7_1H.stepsOf q w) z h)) c)
      ⟨_, hlim⟩) hlim
  have he' : halfPath q 0 (N7_1H.stepsOf q w) z h = Curve.ofFun (whl z (Xr q 0 (N7_1H.stepsOf q w) z h) Q φ) := by
    rw [he, N17_2Chart.ofFun_eq (p := N43_3Fin.whole z (Xr q 0 (N7_1H.stepsOf q w) z h) Q φ hcont) fun u => rfl]
  rw [he'] at hsub ⊢
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hcont.continuousOn
  -- two times
  have key : ∀ s ∈ Icc t 1, ∀ s' ∈ Icc t 1, s < s' → (Curve.ofFun (whl z (Xr q 0 (N7_1H.stepsOf q w) z h) Q φ)).run s ≠
      (Curve.ofFun (whl z (Xr q 0 (N7_1H.stepsOf q w) z h) Q φ)).run s' := by
    intro s hs s' hs' hss e
    obtain ⟨a, ha, rfl⟩ := hψ.surj ⟨ht.1.le.trans hs.1, hs.2⟩
    obtain ⟨b, hb, rfl⟩ := hψ.surj ⟨ht.1.le.trans hs'.1, hs'.2⟩
    have hab : a < b := lt_of_not_ge fun h => absurd (hψ.mono hb ha h) (not_le.2 hss)
    have ha0 : 0 < a := ha.1.lt_of_ne fun h0 => by
      have h3 := hψ.zero
      have h4 : t ≤ ψ a := hs.1
      rw [← h0, h3] at h4
      exact absurd h4 (not_le.2 ht.1)
    have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, hab.trans_le hb.2⟩
    rw [hψ.run a ha, hψ.run b hb, whl_mid haI] at e
    rcases hb.2.eq_or_lt with h1 | h1
    · rw [h1, whl_one] at e
      exact N78_Mvr.frontier_off hQ (e ▸ ⟨_, hP.maps (hc.maps haI), rfl⟩)
    · have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hab, h1⟩
      rw [whl_mid hbI] at e
      have hI : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨ha0.trans_le hu.1, hu.2.trans_lt h1⟩
      obtain ⟨n, hn⟩ := hc.maps hbI
      obtain ⟨-, ⟨l, a1, a2, a3⟩, -⟩ := hf.ord n
      refine no_double hX.1 hX.2.1 hoff (x := Xr q 0 (N7_1H.stepsOf q w) z h) hab (hc.cont.mono hI) (hc.mono.mono hI) (a1.mono (Iic_subset_Iic.2 hn))
        (a2.mono (Iic_subset_Iic.2 hn)) (fun τ hτ => ?_) (fun u hu => ?_) (OnePoint.coe_injective e)
      · rw [a3 τ (hτ.trans hn)]
        show _ = (N25_6Fin.posAt _ _ _ + z) - z
        rw [(hw'.read (hτ.trans hn)).2, add_sub_cancel_right]
      · have huI : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hI hu)
        rw [← whl_mid (z := z) (q := Q) (hI hu), ← hψ.run u huI]
        exact hsub ⟨ψ u, ⟨hs.1.trans (hψ.mono ha huI hu.1), (hψ.maps huI).2⟩, rfl⟩
  intro s hs s' hs' e
  rcases lt_trichotomy s s' with h3 | h3 | h3
  · exact absurd e (key s hs s' hs' h3)
  · exact h3
  · exact absurd e.symm (key s' hs' s hs h3)

/-- For all `q`: from a time on at which the seed line has entered the boundary line for good, it has no double point. -/
theorem ae_after {q : ℝ} {w : Word} {z : ℂ} (hq : flowing q) (hw : w.legal) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, ∀ t ∈ Ioo (0 : ℝ) 1,
    (seedCurve q w z 0 h).run '' Icc t 1 ⊆ (graphPath q w h).trace → InjOn (seedCurve q w z 0 h).run (Icc t 1) := by
  by_cases hq' : q ≤ 8 / 3
  · filter_upwards [N78_Mvs.seedSimple q w z hq hq' hz] with h a t ht _
    exact InjOn.mono (Icc_subset_Icc ht.1.le le_rfl) a
  · exact afterInj q w z hq (not_le.1 hq') hw hz

end IGBlueprint.Lib.N78_Mvt
