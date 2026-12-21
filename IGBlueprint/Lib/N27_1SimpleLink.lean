import IGBlueprint.Lib.N27_1FreshAE
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N27_1PrefixMap
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N27_1StoppedRead

/-! Node 27.1 (board draft, igc-c2): **(e2) transfer, the reparametrization link.**

`PrefixState.Inv` only matches traces, so a simple decoded state says nothing about the clock of
the ray. The link used here is parametrized: the `i`-th decoded geometry *is* the translated
stopped prefix `((γ i).prefixTo (endTime i)).map (translate z)`, a `Curve.ofFun` of `η` along the
logarithmic clock.

* `weak_inj_of_match`: if a raw curve matches an injective one at cost zero, then it is injective
  up to pauses (equal values at `u ≤ v` force a constant value on `[u, v]`). The matchings are
  monotone, and a common subsequence of three matched times passes the order to the limit.
* `weak_inj_of_simple`: the same for any raw representative of a simple curve.
* No pause before `T` for a ray with geometry up to `T`: `StoppedRead.not_const_eta_to` (capacity
  uniqueness).
* `injOn_of_simple_geometry`: a simple translated stopped prefix forces `η` injective on `Iic T`
  and never at the seed.
* `stages_of_simple_geometry` / `fresh_of_simple_geometry`: the stage conditions of
  `Fresh.fresh_of_eta_stages`, hence freshness, from simple decoded geometries.
* `ae_fresh_of_simple`: the same under the wall law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace SimpleLink

attribute [local instance] CurveBorel.sphMetric

/-- **Injective up to pauses** for a raw curve matching an injective raw curve at cost zero. -/
theorem weak_inj_of_match {p q : RawCurve} (hm : matchCost p q = 0)
    (hq : Function.Injective q) {u w v : unitInterval} (huw : u ≤ w) (hwv : w ≤ v)
    (he : p u = p v) : p w = p u := by
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval,
      CurveBorel.mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    CurveBorel.exists_mc_lt (by rw [hm]; positivity)
  choose e he' using hex
  have hcost : ∀ k x, dist (q (e k x)) (p x) ≤ 1 / ((k : ℝ) + 1) := fun k x => by
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans
      ((CurveBorel.le_mc p q (e k) x).trans (he' k).le)
  obtain ⟨⟨a, b, c⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k u, e k w, e k v)) (fun k => mem_univ _)
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have ha : Tendsto (fun k => e (φ k) u) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (fun k => e (φ k) w) atTop (𝓝 b) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hc : Tendsto (fun k => e (φ k) v) atTop (𝓝 c) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hqa : q a = p u := N61_1.eq_of_lim_dist ha hε fun k => hcost (φ k) u
  have hqb : q b = p w := N61_1.eq_of_lim_dist hb hε fun k => hcost (φ k) w
  have hqc : q c = p v := N61_1.eq_of_lim_dist hc hε fun k => hcost (φ k) v
  have hab : (a : ℝ) ≤ b := le_of_tendsto_of_tendsto'
    ((continuous_subtype_val.tendsto a).comp ha) ((continuous_subtype_val.tendsto b).comp hb)
    fun k => Subtype.coe_le_coe.2 ((e (φ k)).monotone huw)
  have hbc : (b : ℝ) ≤ c := le_of_tendsto_of_tendsto'
    ((continuous_subtype_val.tendsto b).comp hb) ((continuous_subtype_val.tendsto c).comp hc)
    fun k => Subtype.coe_le_coe.2 ((e (φ k)).monotone hwv)
  have hac : a = c := hq (hqa.trans (he.trans hqc.symm))
  have hba' : (b : ℝ) ≤ a := by rw [hac]; exact hbc
  have hba : b = a := Subtype.ext (le_antisymm hba' hab)
  rw [← hqb, ← hqa, hba]

/-- **Injective up to pauses** for a raw representative of a simple curve. -/
theorem weak_inj_of_simple {p : RawCurve} (hs : (Curve.ofRaw p).Simple)
    {u w v : unitInterval} (huw : u ≤ w) (hwv : w ≤ v) (he : p u = p v) : p w = p u :=
  weak_inj_of_match (by rw [CurveBorel.matchCost_comm]; exact N17_2Rev.matchCost_rep_ofRaw p)
    (N7_1C.injective_rep hs) huw hwv he

/-- **A simple logarithmic prefix without pauses is injective and avoids its seed.** -/
theorem inj_of_simple_prefixRaw {η : ℝ → ℂ} {z : ℂ} {T : ℝ} {hc : ContinuousOn η (Iic T)}
    {hl : Tendsto η atBot (𝓝 z)}
    (hs : (Curve.ofRaw (N30_1PrefixParts.prefixRaw η z T hc hl)).Simple)
    (hnp : ∀ a b, a < b → b ≤ T → ¬ ∀ x ∈ Icc a b, η x = η a) :
    InjOn η (Iic T) ∧ ∀ t ≤ T, η t ≠ z := by
  set p := N30_1PrefixParts.prefixRaw η z T hc hl with hp
  have hW : ∀ u w v : unitInterval, u ≤ w → w ≤ v → p u = p v → p w = p u :=
    fun u w v h1 h2 h3 => weak_inj_of_simple hs h1 h2 h3
  have hE : ∀ t ≤ T, Real.exp (t - T) ∈ unitInterval := fun t ht =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hpE : ∀ t (ht : t ≤ T), p ⟨_, hE t ht⟩ = pt (η t) := fun t ht => by
    show pt (N30_1PrefixParts.prefixParam η z T (Real.exp (t - T))) = pt (η t)
    rw [N30_1PrefixParts.prefixParam, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
    congr 2
    ring
  have hp0 : p 0 = pt z := by
    show pt (N30_1PrefixParts.prefixParam η z T ((0 : unitInterval) : ℝ)) = pt z
    rw [N30_1PrefixParts.prefixParam, if_pos (by simp)]
  have hconst : ∀ x y, x < y → y ≤ T → η x = η y → ∀ r ∈ Icc x y, η r = η x := by
    intro x y hxy hy he r hr
    have hxT : x ≤ T := hxy.le.trans hy
    have hrT : r ≤ T := hr.2.trans hy
    have h := hW ⟨_, hE x hxT⟩ ⟨_, hE r hrT⟩ ⟨_, hE y hy⟩
      (Subtype.mk_le_mk.2 (Real.exp_le_exp.2 (by linarith [hr.1])))
      (Subtype.mk_le_mk.2 (Real.exp_le_exp.2 (by linarith [hr.2])))
      (by rw [hpE x hxT, hpE y hy, he])
    rw [hpE r hrT, hpE x hxT] at h
    exact OnePoint.coe_injective h
  refine ⟨fun x hx y hy he => ?_, fun t ht he => ?_⟩
  · rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact (hnp x y hxy hy (hconst x y hxy hy he)).elim
    · rfl
    · exact (hnp y x hxy hx (hconst y x hxy hx he.symm)).elim
  · have hz : ∀ r ≤ t, η r = z := by
      intro r hr
      have hrT : r ≤ T := hr.trans ht
      have h := hW 0 ⟨_, hE r hrT⟩ ⟨_, hE t ht⟩ unitInterval.nonneg'
        (Subtype.mk_le_mk.2 (Real.exp_le_exp.2 (by linarith))) (by rw [hp0, hpE t ht, he])
      rw [hpE r hrT, hp0] at h
      exact OnePoint.coe_injective h
    exact hnp (t - 1) t (by linarith) ht fun x hx => by
      rw [hz x hx.2, hz (t - 1) (by linarith)]

/-- **A simple translated stopped prefix** forces `η` injective up to `T` and away from the seed. -/
theorem injOn_of_simple_geometry {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) (z : ℂ)
    (hs : ((e.prefixTo T).map (translate z)).Simple) :
    InjOn e.η (Iic T) ∧ ∀ t ≤ T, e.η t ≠ 0 := by
  have h := PrefixMap.prefixTo_map_eq_raw hg z
  dsimp at h
  rw [h] at hs
  obtain ⟨hi, hz⟩ := inj_of_simple_prefixRaw hs fun a b hab hb hcst =>
    StoppedRead.not_const_eta_to hg hab hb fun x hx => add_right_cancel (hcst x hx)
  refine ⟨fun x hx y hy he => hi hx hy (by simp only [he]), fun t ht he => hz t ht ?_⟩
  simp only [he, zero_add]

/-- **The stage conditions of freshness from simple decoded geometries.** -/
theorem stages_of_simple_geometry {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hs : Ray.live (around U z) γ s)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around U z) γ i))
    (hsimp : ∀ i, (Ray.geometry U z γ i).Simple) :
    (∀ i, InjOn (γ i).η (Icc s (Ray.endTime (around U z) γ i))) ∧
      ∀ i, ∀ t ∈ Ioc s (Ray.endTime (around U z) γ i),
        (γ i).η t + z ∉ (Ray.front U z γ s).finiteTrace := by
  have hI : ∀ i, InjOn (γ i).η (Iic (Ray.endTime (around U z) γ i)) ∧
      ∀ t ≤ Ray.endTime (around U z) γ i, (γ i).η t ≠ 0 := fun i =>
    injOn_of_simple_geometry (hgeo i) z (hsimp i)
  refine ⟨fun i => (hI i).1.mono Icc_subset_Iic_self, fun i t ht hmem => ?_⟩
  set m := sInf {n | s ≤ Ray.endTime (around U z) γ n} with hm
  have hn : s ≤ Ray.endTime (around U z) γ m :=
    Nat.sInf_mem (s := {n | s ≤ Ray.endTime (around U z) γ n}) hs
  have hg' := N30_1PastGeometry.geometricTo_absolute (hgeo m) hn
  have hF : (Ray.front U z γ s).finiteTrace =
      insert z ((fun r => ((γ m).absolute s).η r + z) '' Iic s) :=
    PrefixMap.finiteTrace_prefixTo_map hg' z
  rw [hF] at hmem
  rcases hmem with h0 | ⟨r, hr, hre⟩
  · exact (hI i).2 t ht.2 (by linear_combination h0)
  · have hr' : r ≤ s := hr
    have hre' : (γ m).η (min s r) + z = (γ i).η t + z := hre
    rw [min_eq_right hr'] at hre'
    have hmi : (γ m).η r = (γ i).η r := by
      have h1 := atPoint_agree hmono hstep (i := m) (hr'.trans hn)
      have h2 := atPoint_agree hmono hstep (i := i) (hr'.trans (ht.1.le.trans ht.2))
      exact add_right_cancel (h1.symm.trans h2)
    rw [hmi] at hre'
    have hrt := (hI i).1 (show r ≤ Ray.endTime (around U z) γ i from
      hr'.trans (ht.1.le.trans ht.2)) ht.2 (add_right_cancel hre')
    linarith [ht.1]

/-- **Freshness from simple decoded geometries.** -/
theorem fresh_of_simple_geometry {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hs : Ray.live (around U z) γ s)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around U z) γ i))
    (hsimp : ∀ i, (Ray.geometry U z γ i).Simple) : Ray.fresh U z γ s := by
  obtain ⟨hinj, hav⟩ := stages_of_simple_geometry hmono hstep hs hgeo hsimp
  exact Fresh.fresh_of_eta_stages hmono hstep hs hinj hav

/-- **(e2) under the wall law from simple decoded geometries.** -/
theorem ae_fresh_of_simple (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), ∀ s : ℝ,
      Ray.live (around hWin Complex.I) y.1 s →
      (∀ i, (y.1 i).geometricTo (Ray.endTime (around hWin Complex.I) y.1 i)) →
      (∀ i, (Ray.geometry hWin Complex.I y.1 i).Simple) →
      Ray.fresh hWin Complex.I y.1 s := by
  have hp := flow_good' hk
  have hU := properData_aroundI m
  have hex := exhausts_exhauster h22 hp hU
  obtain ⟨-, hcons, -⟩ := maximal_spec h22 hp hU
  filter_upwards [hcons] with y hc s hs hgeo hsimp
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  exact fresh_of_simple_geometry hmono hstep hs hgeo hsimp

end SimpleLink

end IGBlueprint.Lib.N27_1
