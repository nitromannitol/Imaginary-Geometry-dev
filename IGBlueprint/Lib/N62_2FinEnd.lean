import IGBlueprint.Lib.N43_3FinRsmRun
import IGBlueprint.Lib.N62_2FinDefs
import IGBlueprint.Lib.N62_2FinTl

/-!
# Node 62.2: the curve of a ray

`Wlk z γ c q`: the ray `γ` from `z` tends to `q`, and `c` is its curve. No simplicity is assumed. `ae_wlk`: this holds for almost
every ray. `endStep`: a ray with a real limit has landed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N25_6Fin (Alive)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The ray `γ` tends to `q`, and `c` is its curve. -/
structure Wlk (z : ℂ) (γ : Ray) (c : Curve) (q : Sph) : Prop where
  fine : N28_2Fin.Fine (around hWin z) γ
  lim : Tendsto (fun t => pt (N43_1Fin.pos hWin z γ t)) (late (Alive (around hWin z) γ)) (𝓝 q)
  front : q ∈ frontier half
  start : c.start = pt z
  finish : c.finish = q
  clo : Ray.closedAt hWin z γ c
  open_sub : c.openTrace ⊆ half
  trace : ∀ u, u ∈ c.trace ↔ u = q ∨ u = pt z ∨ ∃ s ∈ Alive (around hWin z) γ, u = pt (N43_1Fin.pos hWin z γ s)

theorem ae_wlk (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∃ q, Wlk z (halfRay k θ b z h) (halfPath k θ b z h) q := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have he : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
      ⟨_, hlim⟩) hlim
  have hhalf : ∀ t ∈ Lv k θ b z h, pt (Xr k θ b z h t) ∈ half := fun t ht => ⟨_, hP.maps ht, rfl⟩
  have hcl := closeStep z _ q hz hf hq hl
  have hst : (halfPath k θ b z h).start = pt z := by
    rw [he, N4_3Rep.start_ofRaw]
    show whl z _ _ φ 0 = _
    rw [whl_zero]
  have hfin : (halfPath k θ b z h).finish = q := by
    rw [he, N4_3Rep.finish_ofRaw]
    show whl z _ _ φ 1 = _
    rw [whl_one]
  refine ⟨q, hf, lands_iff.1 hl, hq, hst, hfin, hcl.1, ?_, fun u => ?_⟩
  · -- the open curve
    have h1 : Curve.ofFun (whl z (N43_1Fin.pos hWin z (halfRay k θ b z h)) q φ) = halfPath k θ b z h := by
      rw [he]; exact N1_2.ofFun_eq_ofRaw fun u => rfl
    obtain ⟨ψ, m1, m2, m3⟩ := N5_2Fin.exists_clock hcont.continuousOn
    rw [h1] at m3
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := m2 ⟨s, hs.1.le, hs.2.le⟩
    have h2 := m3 u
    rw [hu] at h2
    change (halfPath k θ b z h).run s = _ at h2
    rw [h2]
    have h1u : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h3 => by
      obtain ⟨v, hv⟩ := m2 1
      have h4 : ψ v ≤ ψ u := m1 (show v ≤ u from (show (v : ℝ) ≤ u by rw [h3]; exact v.2.2))
      rw [hv, hu] at h4
      exact absurd (show (1 : ℝ) ≤ s from h4) (not_le.2 hs.2)
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0, whl_zero]; exact ⟨z, hz, rfl⟩
    · rw [whl_mid ⟨h0, h1u⟩]; exact hhalf _ (hc.maps ⟨h0, h1u⟩)
  · rw [he, N15_3G1Cut.trace_ofRaw]
    constructor
    · rintro ⟨u, rfl⟩
      show whl z (Xr k θ b z h) q φ u = _ ∨ whl z (Xr k θ b z h) q φ u = _ ∨ ∃ s ∈ _, whl z (Xr k θ b z h) q φ u = _
      rcases u.2.1.eq_or_lt with h0 | h0
      · rw [← h0, whl_zero]; exact Or.inr (Or.inl rfl)
      rcases u.2.2.eq_or_lt with h3 | h3
      · rw [h3, whl_one]; exact Or.inl rfl
      · rw [whl_mid ⟨h0, h3⟩]
        exact Or.inr (Or.inr ⟨_, hc.maps ⟨h0, h3⟩, rfl⟩)
    · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
      · exact ⟨1, whl_one⟩
      · exact ⟨0, whl_zero⟩
      · obtain ⟨h3, h4⟩ := hc.back t ht
        refine ⟨⟨E t, h3.1.le, h3.2.le⟩, ?_⟩
        show whl z (Xr k θ b z h) q φ (E t) = _
        rw [whl_mid h3, h4]; rfl

variable {γ : Ray} {c : Curve} {q : Sph} {x : ℝ}

theorem Wlk.lnd (h : Wlk z γ c (realPt x)) (hz : z ∈ H) : Lnd z γ x :=
  ⟨hz, h.fine, (N4_5.continuousAt_value (p := realPt x) (OnePoint.coe_ne_infty _)).tendsto.comp h.lim⟩

theorem Wlk.eq_of_tendsto (h : Wlk z γ c q) (hx : Tendsto (N43_1Fin.pos hWin z γ) (late (Alive (around hWin z) γ)) (𝓝 (x : ℂ))) :
    q = realPt x := by
  have hP := path_of_fine h.fine
  have : (late (Alive (around hWin z) γ)).NeBot := neBot_late hP.ne hP.op
  exact tendsto_nhds_unique h.lim ((OnePoint.continuous_coe.tendsto (x : ℂ)).comp hx)

/-- **A ray with a real limit has landed.** -/
theorem endStep : EndStep := by
  intro k θ b z hk hb hz
  filter_upwards [ae_wlk (θ := θ) hk hb hz] with h ⟨q, hw⟩ x a hx
  have h1 : Tendsto (N43_1Fin.pos hWin z (halfRay k θ b z h)) (late (Alive (around hWin z) (halfRay k θ b z h))) (𝓝 (x : ℂ)) := by
    have hP := path_of_fine hw.fine
    refine Tendsto.congr' ?_ hx
    obtain ⟨s, hs⟩ := hP.ne
    exact (mem_late hP.ne).2 ⟨s, hs, fun t ht => N43_1Fin.ray_pos_eq hw.fine ht.1⟩
  have h2 : q = realPt x := hw.eq_of_tendsto h1
  subst h2
  have h3 : a.x = x := by
    show (value (halfPath k θ b z h).finish).re = x
    rw [hw.finish]; rfl
  exact ⟨⟨hw.clo, hw.open_sub, by rw [h3]; exact hw.finish⟩, h3⟩

end IGBlueprint.Lib.N62_2Fin
