import IGBlueprint.S43Landing
import IGBlueprint.Lib.N43_1FinStg
import IGBlueprint.Lib.N43_1FinPce
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N37_4FinGrpClk
import IGBlueprint.Lib.N27_5BankTail
import IGBlueprint.Lib.N27_4FinKit
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N10_6Stop
import IGBlueprint.Lib.N42_1FinVisit
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.PrintedP4Start
import IGBlueprint.Lib.N49_5FinLog

/-! IG IV, P4, statement (1): the covering of a stretch of the boundary line by one ray
from a dense start, as a stretch shared by the two passages. It is read off the curve
statement `interiorPieces` of node 43.1. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K3

open IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N27_5 (tailClock tailClock_coe ofFun_eq_ofRaw)
open IGBlueprint.Lib.N27_3 (startField)

/-- Matched curves split at matched points: the initial parts have the same image and the
tails are matched. -/
theorem split {p q : RawCurve} (h : matchCost p q = 0) (a : unitInterval) (ha : (a : ℝ) < 1) :
    ∃ b : unitInterval, p a = q b ∧ p '' Iic a = q '' Iic b ∧
      matchCost (p.comp (tailClock a)) (q.comp (tailClock b)) = 0 := by
  have he : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc p q e < 1 / ((n : ℝ) + 1) :=
    fun n => exists_mc_lt (by rw [h]; positivity)
  choose e he using he
  obtain ⟨b, -, φ, hφ, hb⟩ := (isCompact_univ (X := unitInterval)).tendsto_subseq
    (x := fun n => e n a) fun _ => mem_univ _
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hcost : ∀ k u, sdist (p u) (q (e k u)) ≤ 1 / ((k : ℝ) + 1) := fun k u =>
    (le_mc p q (e k) u).trans (he k).le
  letI : MetricSpace Sph := sphMetric
  have hpt : p a = q b := by
    have hq : Tendsto (fun k => q (e (φ k) a)) atTop (𝓝 (q b)) := (q.continuous.tendsto b).comp hb
    have hp : Tendsto (fun k => q (e (φ k) a)) atTop (𝓝 (p a)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hε)
      rw [dist_comm]
      exact (dist_le_sdist _ _).trans (hcost (φ k) a)
    exact tendsto_nhds_unique hp hq
  refine ⟨b, hpt, Subset.antisymm ?_ ?_, le_antisymm (le_of_forall_pos_le_add fun ε hε' => ?_)
    (matchCost_nonneg _ _)⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, -, ψ, hψ, hv⟩ := (isCompact_univ (X := unitInterval)).tendsto_subseq
      (x := fun k => e (φ k) u) fun _ => mem_univ _
    have hvb : v ≤ b := le_of_tendsto_of_tendsto hv (hb.comp hψ.tendsto_atTop)
      (Eventually.of_forall fun k => (e (φ (ψ k))).monotone hu)
    have hpv : p u = q v := by
      have hq' : Tendsto (fun k => q (e (φ (ψ k)) u)) atTop (𝓝 (q v)) := (q.continuous.tendsto v).comp hv
      have hp' : Tendsto (fun k => q (e (φ (ψ k)) u)) atTop (𝓝 (p u)) := by
        refine tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (hε.comp hψ.tendsto_atTop))
        rw [dist_comm]
        exact (dist_le_sdist _ _).trans (hcost (φ (ψ k)) u)
      exact tendsto_nhds_unique hp' hq'
    exact ⟨v, hvb, hpv.symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    rcases (show v ≤ b from hv).eq_or_lt with rfl | hvlt
    · exact ⟨a, self_mem_Iic, hpt⟩
    · have hev : ∀ᶠ k in atTop, v < e (φ k) a := hb.eventually (Ioi_mem_nhds hvlt)
      obtain ⟨u, -, ψ, hψ, hu⟩ := (isCompact_univ (X := unitInterval)).tendsto_subseq
        (x := fun k => (e (φ k)).symm v) fun _ => mem_univ _
      have hua : u ≤ a := by
        refine le_of_tendsto hu ?_
        filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
        exact ((e (φ (ψ k))).symm.monotone hk.le).trans (by rw [OrderIso.symm_apply_apply])
      have hpu : p u = q v := by
        have hp' : Tendsto (fun k => p ((e (φ (ψ k))).symm v)) atTop (𝓝 (p u)) :=
          (p.continuous.tendsto u).comp hu
        have hq' : Tendsto (fun k => p ((e (φ (ψ k))).symm v)) atTop (𝓝 (q v)) := by
          refine tendsto_iff_dist_tendsto_zero.2
            (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (hε.comp hψ.tendsto_atTop))
          have h1 := hcost (φ (ψ k)) ((e (φ (ψ k))).symm v)
          rw [OrderIso.apply_symm_apply] at h1
          exact (dist_le_sdist _ _).trans h1
        exact tendsto_nhds_unique hp' hq'
      exact ⟨u, hua, hpu⟩
  · rw [zero_add]
    have huc : UniformContinuous (fun x : unitInterval => q x) :=
      CompactSpace.uniformContinuous_of_continuous q.continuous
    obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuous_iff.1 huc (ε / π) (by positivity)
    obtain ⟨n, hn1, hn2⟩ : ∃ n, dist (e (φ n) a) b < δ ∧ 1 / ((φ n : ℝ) + 1) < ε / 2 :=
      (((Metric.tendsto_nhds.1 hb) δ hδ).and (hε.eventually (gt_mem_nhds (half_pos hε')))).exists
    set f := e (φ n) with hf
    set c := f a with hc
    have hc1 : (c : ℝ) < 1 := by
      have h1 : f a < f 1 := f.strictMono (by exact_mod_cast ha)
      have h2 : f 1 = 1 := f.map_top
      rw [h2] at h1
      exact_mod_cast h1
    have hc0 : (0 : ℝ) < 1 - c := sub_pos.2 hc1
    have ha0 : (0 : ℝ) < 1 - a := sub_pos.2 ha
    have hmem (r : unitInterval) : ((f (tailClock a r) : ℝ) - c) / (1 - c) ∈ unitInterval := by
      have h1 : c ≤ f (tailClock a r) := f.monotone (by
        change (a : ℝ) ≤ a + (1 - a) * r
        nlinarith [r.2.1])
      have h2 : (c : ℝ) ≤ f (tailClock a r) := h1
      have h3 := (f (tailClock a r)).2.2
      exact ⟨div_nonneg (by linarith) hc0.le, (div_le_one hc0).2 (by linarith)⟩
    let g : unitInterval → unitInterval := fun r => ⟨_, hmem r⟩
    have hgf (r) : tailClock c (g r) = f (tailClock a r) := by
      apply Subtype.ext
      change (c : ℝ) + (1 - c) * (((f (tailClock a r) : ℝ) - c) / (1 - c)) = _
      rw [mul_div_cancel₀ _ hc0.ne']
      ring
    have gmono : StrictMono g := by
      intro x y hxy
      change ((f (tailClock a x) : ℝ) - c) / (1 - c) < ((f (tailClock a y) : ℝ) - c) / (1 - c)
      have h1 : tailClock a x < tailClock a y := by
        change (a : ℝ) + (1 - a) * x < a + (1 - a) * y
        have : (x : ℝ) < y := hxy
        nlinarith
      have h2 : (f (tailClock a x) : ℝ) < f (tailClock a y) := f.strictMono h1
      exact div_lt_div_of_pos_right (by linarith) hc0
    have gsurj : Function.Surjective g := by
      intro w
      set x := f.symm (tailClock c w) with hx
      have h1 : a ≤ x := by
        rw [hx, f.le_symm_apply, ← hc]
        change (c : ℝ) ≤ c + (1 - c) * w
        nlinarith [w.2.1]
      have h1' : (a : ℝ) ≤ x := h1
      have hr : ((x : ℝ) - a) / (1 - a) ∈ unitInterval :=
        ⟨div_nonneg (by linarith) ha0.le, (div_le_one ha0).2 (by linarith [x.2.2])⟩
      refine ⟨⟨_, hr⟩, ?_⟩
      have hx' : tailClock a ⟨_, hr⟩ = x := by
        apply Subtype.ext
        change (a : ℝ) + (1 - a) * (((x : ℝ) - a) / (1 - a)) = x
        rw [mul_div_cancel₀ _ ha0.ne']
        ring
      apply Subtype.ext
      change ((f (tailClock a ⟨_, hr⟩) : ℝ) - c) / (1 - c) = w
      rw [hx', hx, f.apply_symm_apply, tailClock_coe, div_eq_iff hc0.ne']
      ring
    refine (matchCost_le_mc _ _ (gmono.orderIsoOfSurjective g gsurj)).trans (mc_le _ _ _ fun r => ?_)
    change sdist (p (tailClock a r)) (q (tailClock b (g r))) ≤ ε
    have h1 : sdist (p (tailClock a r)) (q (f (tailClock a r))) ≤ ε / 2 :=
      (hcost (φ n) _).trans hn2.le
    have h2 : sdist (q (f (tailClock a r))) (q (tailClock b (g r))) ≤ ε / 2 := by
      rw [← hgf]
      have hd : dist (tailClock c (g r)) (tailClock b (g r)) < δ := by
        refine lt_of_le_of_lt ?_ hn1
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, tailClock_coe,
          tailClock_coe, show (c : ℝ) + (1 - c) * (g r) - (b + (1 - b) * (g r))
            = (c - b) * (1 - g r) by ring, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
        · linarith [(g r).2.2]
        · linarith [(g r).2.1]
      refine (sdist_le_dist _ _).trans ?_
      have h3 := (hG hd).le
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ π / 2)
      refine h4.trans_eq ?_
      field_simp
    exact (sdist_triangle _ _ _).trans (by linarith)

/-- A strictly increasing map of the unit interval onto itself is continuous. -/
theorem cont_of_image {η : ℝ → ℝ} (hm : StrictMonoOn η (Icc 0 1)) (hs : η '' Icc 0 1 = Icc 0 1) :
    ContinuousOn η (Icc 0 1) := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u => ⟨η u, hs.subset (mem_image_of_mem η u.2)⟩
  have hf : StrictMono f := fun x y hxy => hm x.2 y.2 hxy
  have hsur : Function.Surjective f := fun w => by
    obtain ⟨u, hu, h⟩ : (w : ℝ) ∈ η '' Icc 0 1 := by rw [hs]; exact w.2
    exact ⟨⟨u, hu⟩, Subtype.ext h⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (hf.orderIsoOfSurjective f hsur).continuous

theorem zero_of_image {η : ℝ → ℝ} (hm : StrictMonoOn η (Icc 0 1)) (hs : η '' Icc 0 1 = Icc 0 1) :
    η 0 = 0 ∧ η 1 = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m0 : η 0 ∈ Icc (0 : ℝ) 1 := hs.subset (mem_image_of_mem η h0)
  have m1 : η 1 ∈ Icc (0 : ℝ) 1 := hs.subset (mem_image_of_mem η h1)
  constructor
  · obtain ⟨u, hu, e⟩ : (0 : ℝ) ∈ η '' Icc 0 1 := by rw [hs]; exact h0
    exact le_antisymm ((hm.monotoneOn h0 hu hu.1).trans_eq e) m0.1
  · obtain ⟨u, hu, e⟩ : (1 : ℝ) ∈ η '' Icc 0 1 := by rw [hs]; exact h1
    exact le_antisymm m1.2 (e.symm.trans_le (hm.monotoneOn hu h1 hu.2))

theorem pt_inj {x y : ℂ} (h : pt x = pt y) : x = y := OnePoint.coe_injective h

/-- The deterministic step: an open piece of the ray that starts with a small curve and goes
on along an arc gives a time interval on which the ray follows the arc. -/
theorem stretch {U : Window} {z : ℂ} {γ : Ray} (h : N28_2Fin.Fine (around U z) γ) (n : ℕ)
    {α : ℝ → ℂ} {s v : ℝ} (hsv : s < v) (hα : ContinuousOn α (Icc s v)) (hi : InjOn α (Icc s v))
    {d : Curve} (hd : d.Nontrivial) (hfin : d.finish = pt (α s)) {S : Set Sph} (hdS : d.trace ⊆ S)
    (hpre : (d.join (Curve.ofFun fun r => pt (α (s + (v - s) * r)))).Prefix (Ray.geometry U z γ n)) :
    ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ Iic t₂ ⊆ N25_6Fin.Alive (around U z) γ ∧
      (∀ t ≤ t₁, pt (N25_6Fin.posAt (around U z) γ t + z) ∈ S) ∧
      StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
      ∀ t ∈ Icc t₁ t₂, N25_6Fin.posAt (around U z) γ t + z = α (clk t) := by
  set V := around U z with hV
  set T := Ray.endTime V γ n with hTdef
  have hT : T ∈ N25_6Fin.Alive V γ := ⟨n, le_rfl⟩
  set P : ℝ → ℂ := N25_6Fin.posAt V γ with hP
  set H : ℝ → Sph := fun u => if u ≤ 0 then pt z else pt (P (T + Real.log u) + z) with hH
  have hHt : H = translate z ∘ N37_4Fin.headF V γ T := by
    funext u
    simp only [hH, Function.comp_apply, N37_4Fin.headF]
    split_ifs
    · show pt z = pt (0 + z)
      rw [zero_add]
    · rfl
  have hHc : ContinuousOn H (Icc 0 1) := by
    rw [hHt]
    exact (N5_2.continuous_translate z).comp_continuousOn (N37_4Fin.head_cont h hT)
  have hHm : N37_4Fin.Moves H := by
    intro a b ha hab hb
    obtain ⟨c, hc, hne⟩ := N37_4Fin.head_moves h hT a b ha hab hb
    refine ⟨c, hc, fun e => hne ?_⟩
    rw [hHt] at e
    exact (Homeomorph.addRight z).onePointCongr.injective e
  have hgeo : Ray.geometry U z γ n = Curve.ofFun H := by
    have e0 : Ray.code V γ n = Curve.ofFun (N37_4Fin.headF V γ T) := by
      unfold Ray.code PlaneRay.exitPath PlaneRay.prefixTo
      refine N77_4Narrow.ofFun_congr fun u hu => ?_
      dsimp only [N37_4Fin.headF]
      split_ifs with h0
      · rfl
      · have hle : T + Real.log u ≤ Ray.endTime V γ n := by
          have := Real.log_nonpos (not_le.1 h0).le hu.2
          linarith
        exact congrArg pt (h.walks.read hle).2.symm
    show (Ray.code V γ n).map (translate z) = _
    rw [e0, N5_2.map_ofFun (N37_4Fin.head_cont h hT) (N5_2.continuous_translate z), hHt]
  set c : Curve := Curve.ofFun H with hcdef
  have hcs : c.start = pt z := by
    rw [hcdef, N4_3Rep.start_ofFun hHc]
    simp [hH]
  have hcf : c.finish = pt (P T + z) := by
    rw [hcdef, N77_4Narrow.finish_ofFun hHc]
    simp [hH]
  have hcne : c.start ≠ c.finish := by
    rw [hcs, hcf]
    intro e
    have e' := pt_inj e
    have e2 : P T = 0 := add_right_cancel (e'.symm.trans (zero_add z).symm)
    exact h.ne_zero hT e2
  have hcm : N37_4Fin.Moves c.run := fun a b ha hab hb => N49_5Fin.run_moves hcne ha hab hb
  obtain ⟨η, ηm, ηs, ηrun⟩ := N37_4Fin.clock_of_eq (N17_2Window.continuous_run c).continuousOn hHc hcm hHm
    (N77_4Narrow.ofFun_run_eq c)
  have ηc := cont_of_image ηm ηs
  have η0 := (zero_of_image ηm ηs).1
  obtain ⟨τ, hτ, e⟩ := hpre
  rw [hgeo] at e
  set Y : Curve := Curve.ofFun fun r => pt (α (s + (v - s) * r)) with hY
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdn : ∀ x : Sph, ¬ d.trace ⊆ {x} := fun x hx => by
    obtain ⟨a, ha, b, hb, hab⟩ := hd
    exact hab ((hx ha).trans (hx hb).symm)
  -- the matched functions
  set J : ℝ → Sph := fun t => if t ≤ 1 / 2 then d.run (2 * t) else Y.run (2 * t - 1) with hJ
  have hdj : d.join Y = Curve.ofFun J := rfl
  set G : ℝ → Sph := fun r => pt (α (s + (v - s) * r)) with hG
  have hmaps : ∀ r ∈ Icc (0 : ℝ) 1, s + (v - s) * r ∈ Icc s v := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hGc : ContinuousOn G (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hα.comp (by fun_prop) hmaps)
  have hY0 : Y.run 0 = G 0 := N4_3Rep.start_ofFun hGc
  have hY1 : Y.run 1 = G 1 := N77_4Narrow.finish_ofFun hGc
  have hG0 : G 0 = pt (α s) := by simp [hG]
  have hG1 : G 1 = pt (α v) := by simp [hG]
  have hd1 : d.run 1 = pt (α s) := hfin
  have hJc : Continuous J := by
    refine Continuous.if_le ((N17_2Window.continuous_run d).comp (by fun_prop))
      ((N17_2Window.continuous_run Y).comp (by fun_prop)) continuous_id continuous_const fun x hx => ?_
    rw [hx]
    norm_num [hd1, hY0, hG0]
  -- the initial part of the ray's curve
  have hτ' : η τ ∈ Icc (0 : ℝ) 1 := ηs.subset (mem_image_of_mem η hτ)
  set τ' := η τ with hτ'def
  set F : ℝ → Sph := fun w => H (τ' * w) with hF
  have hmulmem : ∀ w ∈ Icc (0 : ℝ) 1, τ' * w ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨mul_nonneg hτ'.1 hw.1, mul_le_one₀ hτ'.2 hw.1 hw.2⟩
  have hFc : ContinuousOn F (Icc 0 1) := hHc.comp (by fun_prop) hmulmem
  have hτm : ∀ w ∈ Icc (0 : ℝ) 1, τ * w ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨mul_nonneg hτ.1 hw.1, mul_le_one₀ hτ.2 hw.1 hw.2⟩
  have hpart : d.join Y = Curve.ofFun fun w => H (η (τ * w)) := by
    rw [← e]
    refine N77_4Narrow.ofFun_congr fun w hw => ?_
    show c.run (0 + (τ - 0) * w) = H (η (τ * w))
    rw [zero_add, sub_zero, ηrun _ (hτm w hw)]
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h0 => ?_
    have hc0 : d.join Y = Curve.ofFun fun _ => H 0 := by
      rw [hpart]
      exact N77_4Narrow.ofFun_congr fun w _ => by rw [← h0, zero_mul, η0]
    have hcost : matchCost ⟨fun u : unitInterval => J u, hJc.comp continuous_subtype_val⟩
        ⟨fun _ : unitInterval => H 0, continuous_const⟩ = 0 := by
      refine matchCost_eq_zero_of_ofRaw_eq ?_
      rw [← ofFun_eq_ofRaw J hJc.continuousOn, ← ofFun_eq_ofRaw (fun _ => H 0) continuousOn_const,
        ← hdj, hc0]
    obtain ⟨b, -, hb, -⟩ := split hcost ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num)
    refine hdn (H 0) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx2 : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have : J (x / 2) ∈ (fun _ : unitInterval => H 0) '' Iic b := by
      change J (x / 2) ∈ (⟨fun _ : unitInterval => H 0, continuous_const⟩ : RawCurve) '' Iic b
      rw [← hb]
      exact ⟨⟨x / 2, hx2⟩, show x / 2 ≤ 1 / 2 by linarith [hx.2], rfl⟩
    obtain ⟨_, _, hq⟩ := this
    change H 0 = J (x / 2) at hq
    have hJx : J (x / 2) = d.run x := by
      simp only [hJ]
      rw [if_pos (by linarith [hx.2])]
      congr 1; ring
    rw [hJx] at hq
    exact hq.symm
  have hτ'0 : 0 < τ' := by
    have := ηm h01 hτ hτ0
    rwa [η0] at this
  have hFm : N37_4Fin.Moves F := by
    intro a b ha hab hb
    obtain ⟨c', hc', hne⟩ := hHm (τ' * a) (τ' * b) (mul_nonneg hτ'.1 ha) (mul_lt_mul_of_pos_left hab hτ'0)
      (mul_le_one₀ hτ'.2 (ha.trans hab.le) hb)
    refine ⟨c' / τ', ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hτ'0, mul_comm]; exact hc'.1
    · rw [div_le_iff₀ hτ'0, mul_comm]; exact hc'.2
    · show H (τ' * (c' / τ')) ≠ H (τ' * a)
      rwa [mul_div_cancel₀ _ hτ'0.ne']
  have hJF : d.join Y = Curve.ofFun F := by
    set g : ℝ → ℂ := fun u => if u ≤ 0 then z else P (T + Real.log u) + z with hg
    have hHg : ∀ u, H u = pt (g u) := fun u => by
      simp only [hH, hg]; split_ifs <;> rfl
    have hgc : ContinuousOn (fun w => g (τ' * w)) (Icc 0 1) := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
      refine hFc.congr fun w _ => ?_
      exact (hHg _).symm
    rw [hpart]
    have key := N27_4Fin.ofFun_reparam (f := fun w => g (η (τ * w))) (g := fun w => g (τ' * w))
      (ψ := fun w => η (τ * w) / τ') hgc ?_ ?_ ?_
    · calc Curve.ofFun (fun w => H (η (τ * w))) = Curve.ofFun (fun w => pt (g (η (τ * w)))) := by
            simp only [hHg]
        _ = Curve.ofFun (fun w => pt (g (τ' * w))) := key
        _ = Curve.ofFun F := by simp only [hF, hHg]
    · intro a ha b hb hab
      exact div_le_div_of_nonneg_right (ηm.monotoneOn (hτm a ha) (hτm b hb)
        (mul_le_mul_of_nonneg_left hab hτ.1)) hτ'.1
    · have hc1 : ContinuousOn (fun w => η (τ * w) / τ') (Icc 0 1) :=
        (ηc.comp (by fun_prop) hτm).div_const _
      have f0 : η (τ * 0) / τ' = 0 := by rw [mul_zero, η0, zero_div]
      have f1 : η (τ * 1) / τ' = 1 := by rw [mul_one, ← hτ'def, div_self hτ'0.ne']
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        refine ⟨div_nonneg (ηs.subset (mem_image_of_mem η (hτm w hw)) : η (τ * w) ∈ Icc (0 : ℝ) 1).1 hτ'.1,
          (div_le_one hτ'0).2 ?_⟩
        exact ηm.monotoneOn (hτm w hw) hτ (mul_le_of_le_one_right hτ.1 hw.2)
      · have := intermediate_value_Icc zero_le_one hc1
        simp only [f0, f1] at this
        exact this
    · intro u _
      show g (η (τ * u)) = g (τ' * (η (τ * u) / τ'))
      rw [mul_div_cancel₀ _ hτ'0.ne']
  -- split the matching at the end of the small curve
  set p : RawCurve := ⟨fun u : unitInterval => J u, hJc.comp continuous_subtype_val⟩ with hp
  set q : RawCurve := ⟨fun u : unitInterval => F u, hFc.domRestrict⟩ with hq
  have hpq : matchCost p q = 0 := by
    refine matchCost_eq_zero_of_ofRaw_eq ?_
    rw [hp, hq, ← ofFun_eq_ofRaw J hJc.continuousOn, ← ofFun_eq_ofRaw F hFc, ← hdj, hJF]
  set half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hhalf
  obtain ⟨b, hpa, himg, htail⟩ := split hpq half (by norm_num [hhalf])
  have hJd : ∀ x : ℝ, x ≤ 1 / 2 → J x = d.run (2 * x) := fun x hx => by
    simp only [hJ]; rw [if_pos hx]
  have hpa' : p half = pt (α s) := by
    show J (1 / 2) = _
    rw [hJd _ le_rfl]; norm_num [hd1]
  have hpimg : p '' Iic half = d.trace := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : (u : ℝ) ≤ 1 / 2 := hu
      exact ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, (hJd _ hu').symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx2 : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨⟨x / 2, hx2⟩, show x / 2 ≤ 1 / 2 by linarith [hx.2], ?_⟩
      show J (x / 2) = d.run x
      rw [hJd _ (by linarith [hx.2])]; congr 1; ring
  have hFS : ∀ w ∈ Icc (0 : ℝ) 1, w ≤ b → F w ∈ d.trace := fun w hw hwb => by
    rw [← hpimg, himg]; exact ⟨⟨w, hw⟩, hwb, rfl⟩
  have hFb : F b = pt (α s) := (hpa.symm.trans hpa')
  have hb0 : 0 < (b : ℝ) := by
    refine b.2.1.lt_of_ne fun h0 => ?_
    refine hdn (F 0) ?_
    rw [← hpimg, himg]
    rintro _ ⟨u, hu, rfl⟩
    have : u = b := le_antisymm hu (show (b : ℝ) ≤ u by rw [← h0]; exact u.2.1)
    show F u = F 0
    rw [this, ← h0]
  have hb1 : (b : ℝ) < 1 := by
    refine b.2.2.lt_of_ne fun h1 => ?_
    obtain ⟨s', hs', -⟩ := N26_1.exists_match_prefix_image htail 1
    have e1 : (p.comp (tailClock half)) 1 = pt (α v) := by
      show J (tailClock half 1) = _
      have : ((tailClock half 1 : unitInterval) : ℝ) = 1 := by
        rw [tailClock_coe]; norm_num [hhalf]
      rw [this]
      simp only [hJ]
      rw [if_neg (by norm_num)]
      norm_num [hY1, hG1]
    have e2 : (q.comp (tailClock b)) s' = pt (α s) := by
      show F (tailClock b s') = _
      have : ((tailClock b s' : unitInterval) : ℝ) = b := by
        rw [tailClock_coe, h1]; ring
      rw [this, hFb]
    rw [e1, e2] at hs'
    exact hsv.ne' (hi (right_mem_Icc.2 hsv.le) (left_mem_Icc.2 hsv.le) (pt_inj hs'))
  -- the tails
  set F' : ℝ → Sph := fun r => F (b + (1 - b) * r) with hF'
  have hbm : ∀ r ∈ Icc (0 : ℝ) 1, (b : ℝ) + (1 - b) * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hF'c : ContinuousOn F' (Icc 0 1) := hFc.comp (by fun_prop) hbm
  have hF'm : N37_4Fin.Moves F' := by
    intro a a' ha haa ha1
    have h1b : (0 : ℝ) < 1 - b := sub_pos.2 hb1
    obtain ⟨c', hc', hne⟩ := hFm (b + (1 - b) * a) (b + (1 - b) * a') (hbm a ⟨ha, by linarith⟩).1
      (by nlinarith) (hbm a' ⟨by linarith, ha1⟩).2
    have e1 : (b : ℝ) + (1 - b) * ((c' - b) / (1 - b)) = c' := by
      rw [mul_div_cancel₀ _ h1b.ne']; ring
    refine ⟨(c' - b) / (1 - b), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ h1b]; nlinarith [hc'.1]
    · rw [div_le_iff₀ h1b]; nlinarith [hc'.2]
    · show F (b + (1 - b) * ((c' - b) / (1 - b))) ≠ F (b + (1 - b) * a)
      rwa [e1]
  have hGm : N37_4Fin.Moves G := by
    intro a a' ha haa ha1
    refine ⟨a', right_mem_Icc.2 haa.le, fun e' => ?_⟩
    have := hi (hmaps a' ⟨by linarith, ha1⟩) (hmaps a ⟨ha, by linarith⟩) (pt_inj e')
    have : (v - s) * a' = (v - s) * a := by linarith
    exact haa.ne' (mul_left_cancel₀ (sub_pos.2 hsv).ne' this)
  have hFG : Curve.ofFun F' = Curve.ofFun G := by
    have h1 : Curve.ofRaw (p.comp (tailClock half)) = Curve.ofRaw (q.comp (tailClock b)) :=
      Quot.sound htail
    have h2 : Curve.ofFun F' = Curve.ofRaw (q.comp (tailClock b)) := by
      rw [ofFun_eq_ofRaw F' hF'c]; rfl
    have h3 : Curve.ofFun Y.run = Curve.ofRaw (p.comp (tailClock half)) := by
      rw [ofFun_eq_ofRaw Y.run (N17_2Window.continuous_run Y).continuousOn]
      congr 1
      ext1 r
      show Y.run r = J (tailClock half r)
      have hr : ((tailClock half r : unitInterval) : ℝ) = 1 / 2 + r / 2 := by
        rw [tailClock_coe]; simp only [hhalf]; ring
      rw [hr]
      rcases r.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        rw [show (1 : ℝ) / 2 + 0 / 2 = 1 / 2 by ring, hJd _ le_rfl]
        norm_num [hd1, hY0, hG0]
      · simp only [hJ]
        rw [if_neg (by linarith)]
        congr 1; ring
    rw [h2, ← h1, ← h3, N77_4Narrow.ofFun_run_eq]
  obtain ⟨ψ, ψm, ψs, ψrun⟩ := N37_4Fin.clock_of_eq hF'c hGc hF'm hGm hFG
  have ψc := cont_of_image ψm ψs
  have ψ01 := zero_of_image ψm ψs
  -- the times
  set t₂ := T + Real.log τ' with ht₂
  set t₁ := t₂ + Real.log b with ht₁
  set ρ : ℝ → ℝ := fun t => (Real.exp (t - t₂) - b) / (1 - b) with hρ
  have h1b : (0 : ℝ) < 1 - b := sub_pos.2 hb1
  have hlt : t₁ < t₂ := by
    have := Real.log_neg hb0 hb1
    linarith
  have hexp1 : Real.exp (t₁ - t₂) = b := by
    rw [ht₁, add_sub_cancel_left, Real.exp_log hb0]
  have hFt : ∀ t ≤ t₂, F (Real.exp (t - t₂)) = pt (P t + z) := fun t ht => by
    have hpos : 0 < τ' * Real.exp (t - t₂) := mul_pos hτ'0 (Real.exp_pos _)
    show H (τ' * Real.exp (t - t₂)) = _
    simp only [hH]
    rw [if_neg (not_le.2 hpos), Real.log_mul hτ'0.ne' (Real.exp_ne_zero _), Real.log_exp]
    congr 3
    rw [ht₂]; ring
  have hρmem : ∀ t ∈ Icc t₁ t₂, ρ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : (b : ℝ) ≤ Real.exp (t - t₂) := hexp1.symm.le.trans (Real.exp_le_exp.2 (by linarith [ht.1]))
    have h2 : Real.exp (t - t₂) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.2])
    exact ⟨div_nonneg (by linarith) h1b.le, (div_le_one h1b).2 (by linarith)⟩
  have hρm : StrictMono ρ := fun x y hxy =>
    div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.2 (by linarith)) _) h1b
  have hρc : Continuous ρ := by rw [hρ]; fun_prop
  have hρ1 : ρ t₁ = 0 := by simp only [hρ]; rw [hexp1, sub_self, zero_div]
  have hρ2 : ρ t₂ = 1 := by
    simp only [hρ]; rw [sub_self, Real.exp_zero, div_self h1b.ne']
  refine ⟨fun t => s + (v - s) * ψ (ρ t), t₁, t₂, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hl : Real.log τ' ≤ 0 := Real.log_nonpos hτ'0.le hτ'.2
    exact ⟨n, le_trans ht (show t₂ ≤ T by linarith)⟩
  · intro t ht
    have ht' : t ≤ t₂ := ht.trans hlt.le
    have hwb : Real.exp (t - t₂) ≤ b := (Real.exp_le_exp.2 (by linarith)).trans hexp1.le
    rw [← hFt t ht']
    exact hdS (hFS _ ⟨(Real.exp_pos _).le, hwb.trans hb1.le⟩ hwb)
  · intro x hx y hy hxy
    have := ψm (hρmem x hx) (hρmem y hy) (hρm hxy)
    exact add_lt_add_right (mul_lt_mul_of_pos_left this (sub_pos.2 hsv)) s
  · exact continuousOn_const.add (continuousOn_const.mul (ψc.comp hρc.continuousOn hρmem))
  · show s + (v - s) * ψ (ρ t₁) = s
    rw [hρ1, ψ01.1, mul_zero, add_zero]
  · show s + (v - s) * ψ (ρ t₂) = v
    rw [hρ2, ψ01.2]; ring
  · intro t ht
    have h1 := ψrun _ (hρmem t ht)
    have h2 : F' (ρ t) = pt (P t + z) := by
      rw [← hFt t ht.2]
      show F (b + (1 - b) * ρ t) = _
      congr 1
      simp only [hρ]
      rw [mul_div_cancel₀ _ h1b.ne']; ring
    exact (pt_inj (h1.trans h2)).symm

/-- P4, statement (1): almost surely, before each stretch of the boundary line from `x`
inside the half plane, one ray from a dense start comes from near the beginning of the
stretch and then follows the line. The line is `t ↦ a.η t + x` for the stage `a`. -/
theorem cover_shared (k x θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k x θ).ready) (hz : denseList hWin z) :
    ∀ᵐ h ∂b.law, let a := sampleStage (k, b.word k x θ, startField k x θ h)
      ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < a.life →
      a.η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 (a.η r + (x : ℂ)),
      ∃ i, ∃ s ∈ Ioo r u, ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        Iic t₂ ⊆ (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).I ∧
        (∀ t ≤ t₁, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t ∈ O) ∧
        StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
          = a.η (clk t).toNNReal + (x : ℂ) := by
  have hpieces := IGBlueprint.PrintedIV.pieces_at (x := x) hk hb hr hz
  have hH : ∀ n, HalfVersion k θ b (z n) (halfRay k θ b (z n)) := fun n =>
    N43_1Fin.half_version n27_3 n28_3 hk hb (hz.1 ⟨n, rfl⟩)
  have hfine : ∀ᵐ h ∂b.law, ∀ i, N28_2Fin.Fine (around hWin (z i)) (halfRay k θ b (z i) h) :=
    ae_all_iff.2 fun i => N43_1Fin.ae_fine_proper hk (N43_1Fin.half_fits hb) (hH i).2
  have hw : ordinary k := ⟨hk.1, hk.2.le⟩
  have hr' : ((b.moved x).word k 0 θ).ready := by rw [IGBlueprint.PrintedIV.word_moved]; exact hr
  have hstage : ∀ᵐ h ∂b.law, (sampleStage (k, b.word k x θ, startField k x θ h)).generated ∧
      InjOn (sampleStage (k, b.word k x θ, startField k x θ h)).η
        {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (sampleStage (k, b.word k x θ, startField k x θ h)).life} := by
    have h0 : ∀ᵐ g ∂(b.moved x).law, (boundarySample k θ (b.moved x) g).generated ∧
        InjOn (boundarySample k θ (b.moved x) g).η
          {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (boundarySample k θ (b.moved x) g).life} := by
      refine N43_1Fin.ae_sample hk (N42_2.moved_valid422 b x hb) hr' (Q := fun p => p.1.generated ∧
        InjOn p.1.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ p.1.life}) ?_
      have h1 : ∀ᵐ a ∂stageLaw k ((b.moved x).word k 0 θ), a.generated ∧
          InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := by
        filter_upwards [N10_6.ae_fine hw hr', N42_1Fin.ae_inj hk hr'] with a h1 h2
        exact ⟨(N10_6.gen_facts h1.gen).1, h2⟩
      rw [← N15_6.coupled_fst hk.1 hr'.1] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    have hm := N42_2.steps_translate422 b x hb
    rw [← hm.2] at h0
    refine (ae_of_ae_map hm.1 h0).mono fun h hh => ?_
    have e : boundarySample k θ (b.moved x) (moveField hWin (x : ℂ) 0 h) =
        sampleStage (k, b.word k x θ, startField k x θ h) := by
      unfold boundarySample
      rw [IGBlueprint.PrintedIV.word_moved]
      exact congrArg (fun f => sampleStage (k, b.word k x θ, f)) (N43_4Fin.shift_moved x (θ * chi k) h)
    rwa [e] at hh
  filter_upwards [hpieces, hfine, hstage] with h hp hf hs
  intro a r u v hru huv hv hH' O hO
  have hO0 : (fun w : ℂ => w + (x : ℂ)) ⁻¹' O ∈ 𝓝 (a.η r) :=
    (continuous_add_const (x : ℂ)).continuousAt.preimage_mem_nhds hO
  obtain ⟨i, n, s, hs', d, hd, hdt, hfin, hpre⟩ := hp r u v hru huv hv hH' _ hO0
  have hsv : s < v := hs'.2.trans huv
  have hηc : Continuous a.η := N4_3Start.eta_continuous hs.1
  have hα : Continuous (N43_1Fin.tr a) := hηc.comp continuous_real_toNNReal
  have hinj : InjOn (N43_1Fin.tr a) (Icc 0 (v : ℝ)) := by
    intro y hy y' hy' e
    have hm : ∀ w ∈ Icc (0 : ℝ) v, (w.toNNReal : ℝ≥0∞) ≤ a.life := fun w hw =>
      le_trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hw.2)) hv.le
    have := hs.2 (hm y hy) (hm y' hy') e
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    simpa [Real.coe_toNNReal _ hy.1, Real.coe_toNNReal _ hy'.1] using this
  have hsub : Icc (s : ℝ) v ⊆ Icc (0 : ℝ) v := Icc_subset_Icc_left s.coe_nonneg
  set α : ℝ → ℂ := fun t => N43_1Fin.tr a t + (x : ℂ) with hαx
  have harc : (a.segment v).after (a.segment s)
      = Curve.ofFun fun r' => pt (N43_1Fin.tr a (s + (v - s) * r')) := by
    have := N43_1Fin.after_seg (a := a) hηc (s := s) (v := v) s.coe_nonneg (by exact_mod_cast hsv) hinj
    simpa [Real.toNNReal_coe, N28_2Fin.arc] using this
  have hmap : ((a.segment v).after (a.segment s)).map (translate (x : ℂ))
      = Curve.ofFun fun r' => pt (α (s + (v - s) * r')) := by
    rw [harc, N5_2.map_ofFun _ (N5_2.continuous_translate _)]
    · rfl
    · exact (OnePoint.continuous_coe.comp (hα.comp (by fun_prop))).continuousOn
  change (d.join (((a.segment v).after (a.segment s)).map (translate (x : ℂ)))).Prefix _ at hpre
  rw [hmap] at hpre
  have hfin' : d.finish = pt (α s) := by
    rw [hfin]
    show pt (a.η s + (x : ℂ)) = pt (N43_1Fin.tr a s + (x : ℂ))
    simp [N43_1Fin.tr, Real.toNNReal_coe]
  have hdS : d.trace ⊆ pt '' (O ∩ H) := by
    refine hdt.trans ?_
    rintro _ ⟨_, ⟨w, ⟨hwO, hwH⟩, rfl⟩, rfl⟩
    refine ⟨w + x, ⟨hwO, ?_⟩, rfl⟩
    show 0 < (w + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hwH
  obtain ⟨clk, t₁, t₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ := stretch (hf i) n (α := α)
    (s := s) (v := v) (by exact_mod_cast hsv) (hα.add_const _).continuousOn
    (fun y hy y' hy' e => hinj (hsub hy) (hsub hy') (add_right_cancel e)) hd hfin' hdS hpre
  have hpos : ∀ t ≤ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
      = N25_6Fin.posAt (around hWin (z i)) (halfRay k θ b (z i) h) t + z i := fun t ht =>
    (hf i).pos_eq (h2 ht)
  refine ⟨i, s, hs', clk, t₁, t₂, h1, h2, fun t ht => ?_, h4, h5, h6, h7, fun t ht => ?_⟩
  · obtain ⟨y, hy, e⟩ := h3 t ht
    rw [hpos t (ht.trans h1.le), ← pt_inj e]
    exact hy.1
  · rw [hpos t ht.2]
    exact h8 t ht

end IGBlueprint.Lib.P4K3
