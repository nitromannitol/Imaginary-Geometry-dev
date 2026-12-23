import IGBlueprint.Lib.N62_5FinCrv
import IGBlueprint.Lib.N53_1FinKClk

/-!
# Node 78.1, `success_merged`, `ArcStep`: clocks

`ray_times`: the closed curve of a ray is the ray at an increasing time. `image_time`: a curve whose image under a chart is a beginning of a curve `s` runs along `s`
with an increasing time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N63_1Fin (Mvs clk_inv clk_cont clk_strict)

variable {z : ℂ} {γ : Ray} {c : Curve} {q : Sph}

/-- **The closed curve of a ray is the ray at an increasing time.** -/
theorem ray_times (h : Wlk z γ c q) : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Ioo 0 1) ∧ StrictMonoOn ρ (Ioo 0 1) ∧
    ∀ r ∈ Ioo (0:ℝ) 1, ρ r ∈ Alive (around hWin z) γ ∧ c.run r = pt (N43_1Fin.pos hWin z γ (ρ r)) := by
  have hP := path_of_fine h.fine
  have hw := h.fine.walks
  have hd : ∀ t ∈ Alive (around hWin z) γ, ∀ s ≤ t, s ∈ Alive (around hWin z) γ := fun t ht s hs => N28_2Fin.low_alive ht hs
  obtain ⟨φ, E, hc⟩ := N43_3Fin.exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine h.fine 0).choose.bot h.lim hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) γ) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z γ) (trk_fine h.fine)
  have he : c = Curve.ofFun (whl z (N43_1Fin.pos hWin z γ) q φ) := by
    rw [limit_unique h.clo.1 hlim]
    exact (N1_2.ofFun_eq_ofRaw fun u => rfl).symm
  -- the curve rests on no interval
  have hM : Mvs (whl z (N43_1Fin.pos hWin z γ) q φ) := by
    intro a ha b hb hab
    obtain ⟨x, hx⟩ := exists_between hab
    have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
    obtain ⟨d, hd0, -, hi⟩ := N28_2Fin.locArc_of ((h.fine.isPath (p := Seed.flow 1 0 0) (θ := 0) (j := 0)).arc _ (hc.maps hxI))
    have h0 : ∀ᶠ y in 𝓝 x, φ y ∈ Icc (φ x - d) (φ x + d) := (hc.cont.continuousAt (Ioo_mem_nhds hxI.1 hxI.2)).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
    have h1 : ∀ᶠ y in 𝓝[>] x, φ y ∈ Icc (φ x - d) (φ x + d) ∧ y ∈ Ioo x b := (h0.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hx.2)
    obtain ⟨y, h2, hy, hyb⟩ := h1.exists
    have h3 : y ∈ Ioo a b := ⟨hx.1.trans hy, hyb⟩
    have h4 : y ∈ Ioo (0:ℝ) 1 := ⟨hxI.1.trans hy, hyb.trans_le hb.2⟩
    by_contra! hcon
    have e1 := hcon x ⟨hx.1.le, hx.2.le⟩
    have e2 := hcon y ⟨h3.1.le, h3.2.le⟩
    rw [whl_mid hxI] at e1
    rw [whl_mid h4, ← e1] at e2
    have e3 : (Passage.fromRay hWin z γ (Seed.flow 1 0 0) 0 0).pos (φ y) = (Passage.fromRay hWin z γ (Seed.flow 1 0 0) 0 0).pos (φ x) := by
      rw [h.fine.pos_eq (hc.maps h4), h.fine.pos_eq (hc.maps hxI)]; exact OnePoint.coe_injective e2
    exact (hc.mono hxI h4 hy).ne' (hi h2 ⟨by linarith, by linarith⟩ e3)
  obtain ⟨χ, k⟩ := clocked_fun hcont.continuousOn
  obtain ⟨ψ, p1, p2, p3, p4, -⟩ := clk_inv k hM
  have p5 : ∀ r ∈ Ioo (0:ℝ) 1, ψ r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨(p3 ⟨le_rfl, zero_le_one⟩).1.trans_lt (p2 ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2.le⟩ hr.1),
      (p2 ⟨hr.1.le, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2).trans_le (p3 ⟨zero_le_one, le_rfl⟩).2⟩
  refine ⟨φ ∘ ψ, hc.cont.comp (p1.mono Ioo_subset_Icc_self) p5, fun a ha b hb hab =>
    hc.mono (p5 a ha) (p5 b hb) (p2 (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab), fun r hr => ⟨hc.maps (p5 r hr), ?_⟩⟩
  rw [he, p4 r (Ioo_subset_Icc_self hr), whl_mid (p5 r hr)]; rfl

/-- **The time of the image.** -/
theorem image_time {m s : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hm : m.trace ⊆ closure half)
    (hne : m.run 0 ≠ m.run 1) (h : (m.map f).Prefix s) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Icc 0 1) ∧ StrictMonoOn T (Icc 0 1) ∧ MapsTo T (Icc 0 1) (Icc 0 1) ∧ ∀ r ∈ Icc (0:ℝ) 1, s.run (T r) = f (m.run r) := by
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ r ∈ Icc (0:ℝ) 1, m.run r ∈ closure half := fun r hr => hm ⟨r, hr, rfl⟩
  have hc : ContinuousOn (fun r => f (m.run r)) (Icc 0 1) := hf.comp (N17_2Window.continuous_run m).continuousOn hin
  obtain ⟨φ, k⟩ := clocked_fun hc
  have hM : Mvs fun r => f (m.run r) := fun a ha b hb hab => by
    obtain ⟨x, hx, h1⟩ := N53_1Fin.mvs_run z0 z1 hne a ha b hb hab
    exact ⟨x, hx, fun e => h1 (hi (hin x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩) (hin a ha) e)⟩
  have hrun : ∀ r ∈ Icc (0:ℝ) 1, (m.map f).run (φ r) = f (m.run r) := k.run
  have k0 : (m.map f).run 0 = f (m.run 0) := by
    obtain ⟨x, hx, e⟩ := k.surj z0
    have : φ 0 = 0 := le_antisymm (e ▸ k.mono z0 hx hx.1) (k.maps z0).1
    rw [← hrun 0 z0, this]
  obtain ⟨σ, s1, s2, s3, -, s5⟩ := N53_1Fin.pre_clk h ⟨φ 1, k.maps z1, fun e => hne (hi (hin 0 z0) (hin 1 z1) (by rw [← k0, ← e, hrun 1 z1]))⟩
  exact ⟨σ ∘ φ, s1.comp (clk_cont k) k.maps, s2.comp (clk_strict k hM) k.maps, s3.comp k.maps, fun r hr => (s5 _ (k.maps hr)).trans (hrun r hr)⟩

end IGBlueprint.Lib.N78_Msm
