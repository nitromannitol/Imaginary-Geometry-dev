import IGBlueprint.Lib.N77_5FinPrdFlwLog
import IGBlueprint.Lib.N77_5FinPrdFlwSpl
import IGBlueprint.Lib.N77_5FinPrdFlwLen
import IGBlueprint.Lib.N77_2FinNeg
import IGBlueprint.Lib.N34_5FinPrjGeo

/-!
# 77.5, the law given the first path: the stubs on the lift

`gg a u` is the point of the path at the parameter `u ∈ [0,1]` of its lift `a`. `Win A D X a α β`: the inner stub is the part up to `α`,
the outer one the part from `β`, and the path comes back to a point only before `α` or after `β`. `win_exists`: this holds for every
lift of a held path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => unitInterval

/-- The point of the path at a parameter of its lift. -/
def gg (a : Passage) (u : ℝ) : Sph := expPacked (pt (lineArc a.pos u))

variable {a : Passage} {A D X : Curve}

theorem gg_mid {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : gg a u = pt (Complex.exp (a.pos (lt u))) := by
  unfold gg; rw [lineArc_mid hu, N34_5FinPrj.expPacked_pk]

theorem gg_zero : gg a 0 = pt 0 := by unfold gg; rw [lineArc_zero, N34_3.expPacked_neg_one]
theorem gg_one : gg a 1 = pole := by unfold gg; rw [lineArc_one, N34_3.expPacked_one]

theorem pl' (ha : a.line) : N29_1.ProperLine a.pos := (N77_2Fin.proper_of_line ha).1

/-- The path as a raw curve with the parameter of the lift. -/
theorem gg_raw (h : a.lifts X) : ∃ G : RawCurve, X = Curve.ofRaw G ∧ ∀ u : 𝕀, G u = gg a u := by
  have hc := N77_2Fin.exp_arc_cont (pl' h.1)
  refine ⟨⟨fun u : 𝕀 => gg a u, hc.domRestrict⟩, ?_, fun u => rfl⟩
  rw [← h.2, N77_2Fin.exp_fun (pl' h.1)]
  exact N1_2.ofFun_eq_ofRaw fun u => rfl

theorem gg_mem (h : a.lifts X) {u : ℝ} (hu : u ∈ 𝕀) : gg a u ∈ X.trace := by
  obtain ⟨G, e, hG⟩ := gg_raw h
  rw [e, N4_7Dim.trace_ofRaw]; exact ⟨⟨u, hu⟩, hG _⟩

/-- **One time on two representatives.** -/
theorem pull_one {g g' : RawCurve} (hg : Curve.ofRaw g = Curve.ofRaw g') (s : 𝕀) :
    ∃ u : 𝕀, g u = g' s ∧ (∀ r ≤ s, ∃ w ≤ u, g w = g' r) ∧ ∀ r, s ≤ r → ∃ w, u ≤ w ∧ g w = g' r := by
  have hcost : matchCost g g' = 0 := by
    rw [← CurveBorel.fd_ofRaw, hg]; exact dist_self (Curve.ofRaw g')
  have hm : ∀ n : ℕ, ∃ e : 𝕀 ≃o 𝕀, mc g g' e < 1 / ((n:ℝ) + 1) :=
    fun n => CurveBorel.exists_mc_lt (by rw [hcost]; positivity)
  choose e he using hm
  have lim : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (r w : 𝕀), Tendsto (fun n => (e (ψ n)).symm r) atTop (𝓝 w) → g w = g' r := by
    intro ψ hψ r w hw
    have h1 : Tendsto (fun n => g ((e (ψ n)).symm r)) atTop (𝓝 (g w)) := (g.continuous.tendsto w).comp hw
    have h2 : Tendsto (fun n => g ((e (ψ n)).symm r)) atTop (𝓝 (g' r)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
      have := (dist_le_sdist _ _).trans ((le_mc g g' (e (ψ n)) ((e (ψ n)).symm r)).trans (he (ψ n)).le)
      rwa [OrderIso.apply_symm_apply] at this
    exact tendsto_nhds_unique h1 h2
  obtain ⟨u, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq (fun n => (e n).symm s)
  refine ⟨u, lim φ hφ s _ hu, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq (fun n => (e (φ n)).symm r)
    exact ⟨w, le_of_tendsto_of_tendsto' hw (hu.comp hψ.tendsto_atTop) fun n => (e (φ (ψ n))).symm.monotone hr, lim _ (hφ.comp hψ) r w hw⟩
  · obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq (fun n => (e (φ n)).symm r)
    exact ⟨w, le_of_tendsto_of_tendsto' (hu.comp hψ.tendsto_atTop) hw fun n => (e (φ (ψ n))).symm.monotone hr, lim _ (hφ.comp hψ) r w hw⟩

/-- **A point which is visited once cuts all representatives in the same two pieces.** -/
theorem cut_pt (h : a.lifts X) {x : Sph} (h1 : X.visits x = 1) (h0 : x ≠ pt 0) (hp : x ≠ pole) :
    ∃ α ∈ Ioo (0:ℝ) 1, gg a α = x ∧ (∀ u ∈ 𝕀, gg a u = x → u = α) ∧
      gg a '' Icc 0 α = X.run '' Icc 0 (X.firstTime {x}) ∧ gg a '' Icc α 1 = X.run '' Icc (X.firstTime {x}) 1 := by
  obtain ⟨G, hG, hGv⟩ := gg_raw h
  obtain ⟨τ, hτ⟩ := encard_eq_one.1 h1
  have hτ' : τ ∈ 𝕀 ∧ X.run τ = x := (show τ ∈ X.times x by rw [hτ]; rfl)
  have ef := one_time h1 hτ'.1 hτ'.2
  rw [ef]
  have hrep : Curve.ofRaw G = Curve.ofRaw X.rep := by rw [← hG, N17_2Chart.ofRaw_rep]
  have hr : ∀ r : 𝕀, X.rep r = X.run r := fun r => (N17_2Chart.run_coe X r).symm
  obtain ⟨u, k1, k2, k3⟩ := pull_one hrep ⟨τ, hτ'.1⟩
  rw [hr] at k1
  have hux : gg a u = x := by rw [← hGv, k1]; exact hτ'.2
  have hu : (u : ℝ) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨u.2.1.lt_of_ne fun e => h0 ?_, u.2.2.lt_of_ne fun e => hp ?_⟩
    · rw [← hux, ← e, gg_zero]
    · rw [← hux, e, gg_one]
  obtain ⟨z, hz, ez⟩ : ∃ z : ℂ, z ≠ 0 ∧ x = pt z := ⟨_, Complex.exp_ne_zero _, by rw [← hux, gg_mid hu]⟩
  have huniq : ∀ v ∈ 𝕀, gg a v = x → v = u := by
    intro v hv e
    have hv' : v ∈ Ioo (0:ℝ) 1 := by
      refine ⟨hv.1.lt_of_ne fun e' => h0 ?_, hv.2.lt_of_ne fun e' => hp ?_⟩
      · rw [← e, ← e', gg_zero]
      · rw [← e, e', gg_one]
    rw [gg_mid hv', ez] at e
    rw [gg_mid hu, ez] at hux
    have := N77_5Tips.single_time (N77_5Tips.properLine_of_line h.1) h.2 hz (ez ▸ N77_5Tips.once_of_times hτ)
      (OnePoint.coe_injective e) (OnePoint.coe_injective hux)
    exact lt_strictMono.injOn hv' hu this
  obtain ⟨t, m1, m2, m3⟩ := pull_one hrep.symm u
  have ht : (t : ℝ) = τ := by
    have : (t : ℝ) ∈ X.times x := ⟨t.2, by rw [← hr, m1, hGv]; exact hux⟩
    rw [hτ] at this; exact this
  refine ⟨u, hu, hux, huniq, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, e⟩ := m2 ⟨v, hv.1, hv.2.trans u.2.2⟩ hv.2
    exact ⟨w, ⟨w.2.1, ht ▸ hw⟩, by rw [← hr, e, hGv]⟩
  · rintro _ ⟨r, hr', rfl⟩
    obtain ⟨w, hw, e⟩ := k2 ⟨r, hr'.1, hr'.2.trans hτ'.1.2⟩ hr'.2
    exact ⟨w, ⟨w.2.1, hw⟩, by rw [← hGv, e, hr]⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, e⟩ := m3 ⟨v, u.2.1.trans hv.1, hv.2⟩ hv.1
    exact ⟨w, ⟨ht ▸ hw, w.2.2⟩, by rw [← hr, e, hGv]⟩
  · rintro _ ⟨r, hr', rfl⟩
    obtain ⟨w, hw, e⟩ := k3 ⟨r, hτ'.1.1.trans hr'.1, hr'.2⟩ hr'.1
    exact ⟨w, ⟨hw, w.2.2⟩, by rw [← hGv, e, hr]⟩

end IGBlueprint.Lib.N77_5FinPrd.Flw
