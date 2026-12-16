import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 17.2: strip charts are unique up to a dilation

Step (a) of report 168. Two strip charts `f g` of the same region `U` (with `pole ∉ U`) with the
same marked points differ by a dilation on `closure half`: `θ = G⁻¹ ∘ F` is a conformal self-map
of `H` tending to `∞` at `∞`, hence `z ↦ a z + b` (`N1_1.affine_of_aut_H`), and `b = 0` since both
charts send `0` to the same point and `g` is injective on `closure half`.

Then the law read in a strip chart does not depend on the chart, for a dilation invariant law
whose curves stay in `closure half` (`inChart_eq_of_stripChart`). For this we show that
`c ↦ c.map g` is continuous on the curves with trace in a compact set on which `g` is continuous,
and that `(c.map h).map g = c.map (g ∘ h)` there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology MeasureTheory

namespace IGBlueprint.Lib.N17_2Chart

open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Points of the sphere -/

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => rfl

theorem mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    have h : w = z := OnePoint.coe_injective hwz
    subst h
    exact hw
  · intro h
    exact ⟨z, h, rfl⟩

theorem pt_zero_mem : pt 0 ∈ closure half :=
  N1_2.onAxis_mem_closure_half fun z h => by
    have h' : z = 0 := (OnePoint.coe_injective h).symm
    subst h'
    simp

theorem pole_mem : pole ∈ closure half := N1_2.onAxis_mem_closure_half N1_2.onAxis_pole

/-! ### Affine maps of the sphere -/

/-- `z ↦ a z + b` on the sphere. -/
def aff (a b : ℝ) : SphereMap := OnePoint.map fun z : ℂ => (a : ℂ) * z + b

theorem aff_pt (a b : ℝ) (z : ℂ) : aff a b (pt z) = pt ((a : ℂ) * z + b) := rfl

theorem dilation_eq (a : ℝ) : dilation a = aff a 0 := by
  unfold dilation atInfinity aff
  simp

theorem continuous_aff {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous (aff a b) := by
  refine OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  have hlow : Tendsto (fun w : ℂ => a * ‖w‖ + -|b|) (cobounded ℂ) atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      (Filter.Tendsto.const_mul_atTop ha tendsto_norm_cobounded_atTop)
  refine tendsto_atTop_mono (fun w => ?_) hlow
  have h1 := norm_sub_le ((a : ℂ) * w + b) (b : ℂ)
  simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha] at h1
  show a * ‖w‖ + -|b| ≤ ‖(a : ℂ) * w + b‖
  linarith

theorem mapsTo_aff_half {a : ℝ} (ha : 0 < a) (b : ℝ) : MapsTo (aff a b) half half := by
  rintro _ ⟨z, hz, rfl⟩
  rw [aff_pt]
  apply mem_half.2
  have h : (0 : ℝ) < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  exact mul_pos ha h

theorem mapsTo_aff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MapsTo (aff a b) (closure half) (closure half) :=
  (mapsTo_aff_half ha b).closure (continuous_aff ha b)

/-! ### Strip charts -/

section Chart

variable {f : SphereMap} {U : Region} {x y : Sph}

theorem chart_ne_pole (hU : pole ∉ U) (hf : StripChart f U x y) {z : ℂ} (hz : 0 < z.im) :
    f (pt z) ≠ pole := fun h => by
  have hm := hf.1.1.1.2.2.1.mapsTo (mem_half.2 hz)
  rw [h] at hm
  exact hU hm

theorem chart_pt (hU : pole ∉ U) (hf : StripChart f U x y) {z : ℂ} (hz : 0 < z.im) :
    f (pt z) = pt (localCoord f z) :=
  (pt_value (chart_ne_pole hU hf hz)).symm

theorem conformal (hU : pole ∉ U) (hf : StripChart f U x y) :
    IsConformalBijection (localCoord f) QuantumZipper.H {w | pt w ∈ U} := by
  have hbij := hf.1.1.1.2.2.1
  refine ⟨fun z hz => (hf.1.1.1.2.2.2.2 z (mem_half.2 hz)
    (chart_ne_pole hU hf hz)).differentiableWithinAt, ?_, ?_, ?_⟩
  · intro z hz
    show pt (localCoord f z) ∈ U
    rw [← chart_pt hU hf hz]
    exact hbij.mapsTo (mem_half.2 hz)
  · intro z₁ h₁ z₂ h₂ h
    have h' : f (pt z₁) = f (pt z₂) := by rw [chart_pt hU hf h₁, chart_pt hU hf h₂, h]
    exact OnePoint.coe_injective (hbij.injOn (mem_half.2 h₁) (mem_half.2 h₂) h')
  · intro w hw
    obtain ⟨p, hp, hpw⟩ := hbij.surjOn hw
    obtain ⟨z, hz, rfl⟩ := hp
    refine ⟨z, hz, ?_⟩
    show value (f (pt z)) = w
    rw [hpw]
    rfl

theorem chart_tendsto (hf : StripChart f U x y) :
    Tendsto (fun z => f (pt z)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
  have h1 : Tendsto pt (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
      exact h.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact subset_closure (mem_half.2 hz)
  have h2 := (hf.1.1.2 pole pole_mem).tendsto.comp h1
  rw [hf.1.2.2] at h2
  exact h2

end Chart

/-- **Step (a).** Two strip charts of the same region with the same marked points differ by a
dilation on `closure half`. -/
theorem stripChart_unique {f g : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U)
    (hf : StripChart f U x y) (hg : StripChart g U x y) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ dilation a) (closure half) := by
  have hF := conformal hU hf
  have hG := conformal hU hg
  set θ := Function.invFunOn (localCoord g) QuantumZipper.H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  have hGθ : ∀ z ∈ QuantumZipper.H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ QuantumZipper.H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [chart_pt hU hg (hθc.2.mapsTo hz), chart_pt hU hf hz]
    exact congrArg pt (hGθ z hz)
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
      refine (chart_tendsto hf).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hg.1.1.2 q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    have hgq : g q = y := eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
    exact hg.2 hqc pole_mem (hgq.trans hg.1.2.2.symm)
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (aff a b (pt z))
    rw [aff_pt, ← hab z hz, key z hz]
  have hEqc : EqOn f (g ∘ aff a b) (closure half) :=
    hEq.of_subset_closure hf.1.1.2 (hg.1.1.2.comp (continuous_aff ha b).continuousOn
      (mapsTo_aff ha b)) subset_closure subset_rfl
  have hb : b = 0 := by
    have h0 := hEqc pt_zero_mem
    have h1 : g (aff a b (pt 0)) = g (pt 0) := h0.symm.trans (hf.1.2.1.trans hg.1.2.1.symm)
    have h2 := hg.2 (mapsTo_aff ha b pt_zero_mem) pt_zero_mem h1
    rw [aff_pt] at h2
    have h3 : (a : ℂ) * 0 + b = 0 := OnePoint.coe_injective h2
    simpa using h3
  subst hb
  refine ⟨a, ha, ?_⟩
  rw [dilation_eq]
  exact hEqc

/-! ### Curves mapped by a map continuous on a compact set -/

/-- The raw curve `g ∘ p`. -/
def comp (g : SphereMap) (p : RawCurve) {K : Set Sph} (hg : ContinuousOn g K)
    (hp : ∀ u, p u ∈ K) : RawCurve :=
  ⟨g ∘ p, hg.comp_continuous p.continuous hp⟩

theorem comp_apply (g : SphereMap) (p : RawCurve) {K : Set Sph} (hg : ContinuousOn g K)
    (hp : ∀ u, p u ∈ K) (u : unitInterval) : comp g p hg hp u = g (p u) := rfl

theorem run_coe (c : Curve) (u : unitInterval) : c.run u = c.rep u := by
  unfold Curve.run
  rw [dif_pos u.2]

theorem rep_mem_trace (c : Curve) (u : unitInterval) : c.rep u ∈ c.trace :=
  ⟨u, u.2, run_coe c u⟩

theorem ofRaw_rep (c : Curve) : Curve.ofRaw c.rep = c := N1_2.ofRaw_rep (N4_3Rep.hasRep c)

theorem ofFun_eq {p : RawCurve} {F : ℝ → Sph} (h : ∀ u : unitInterval, p u = F u) :
    Curve.ofFun F = Curve.ofRaw p := by
  unfold Curve.ofFun
  congr 1
  have hs := Classical.epsilon_spec (p := fun q : RawCurve => ∀ u : unitInterval, q u = F u) ⟨p, h⟩
  ext u
  rw [hs u, h u]

theorem ofFun_congr {F F' : ℝ → Sph} (h : ∀ u : unitInterval, F u = F' u) :
    Curve.ofFun F = Curve.ofFun F' := by
  unfold Curve.ofFun
  have e : (fun p : RawCurve => ∀ u : unitInterval, p u = F u) =
      fun p => ∀ u : unitInterval, p u = F' u := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u])
  rw [e]

theorem map_congr {c : Curve} {f g : SphereMap} {K : Set Sph} (hc : c.trace ⊆ K)
    (hfg : EqOn f g K) : c.map f = c.map g :=
  ofFun_congr fun u => by
    show f (c.run u) = g (c.run u)
    exact hfg (hc ⟨u, u.2, rfl⟩)

/-- A raw curve approximated by raw curves in a closed set lies in it. -/
theorem mem_of_approx {q : RawCurve} {K : Set Sph} (hK : IsClosed K)
    (h : ∀ ε > 0, ∃ p : RawCurve, (∀ u, p u ∈ K) ∧ matchCost q p < ε) (u : unitInterval) :
    q u ∈ K := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  refine hK.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨p, hp, hqp⟩ := h ε hε
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hqp
  exact ⟨p (e u), hp _,
    (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc q p e u).trans_lt he)⟩

theorem isClosed_traceIn {K : Set Sph} (hK : IsClosed K) :
    IsClosed {c : Curve | c.trace ⊆ K} := by
  refine isClosed_of_closure_subset fun c hc => ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [show c.run t = c.rep ⟨t, ht⟩ from run_coe c ⟨t, ht⟩]
  refine mem_of_approx hK (fun ε hε => ?_) _
  obtain ⟨b, hb, hcb⟩ := Metric.mem_closure_iff.1 hc ε hε
  refine ⟨b.rep, fun u => hb (rep_mem_trace b u), ?_⟩
  rw [← CurveBorel.dist_ofRaw, ofRaw_rep, ofRaw_rep]
  exact hcb

/-- Uniform continuity of `g` on `K` passes to the matching cost. -/
theorem matchCost_comp_le {K : Set Sph} (hK : IsCompact K) {g : SphereMap}
    (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (p q : RawCurve) (hp : ∀ u, p u ∈ K) (hq : ∀ u, q u ∈ K), matchCost p q < δ →
      matchCost (comp g p hg hp) (comp g q hg hq) ≤ ε := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p q hp hq hpq => ?_⟩
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hpq
  refine (CurveBorel.matchCost_le_mc _ _ e).trans (CurveBorel.mc_le _ _ e fun u => ?_)
  have h1 : dist (p u) (q (e u)) < δ :=
    (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc p q e u).trans_lt he)
  have h2 := h (p u) (hp u) (q (e u)) (hq (e u)) h1
  rw [comp_apply, comp_apply]
  calc sdist (g (p u)) (g (q (e u))) ≤ Real.pi / 2 * dist (g (p u)) (g (q (e u))) :=
        CurveBorel.sdist_le_dist _ _
    _ ≤ Real.pi / 2 * (ε / 2) := mul_le_mul_of_nonneg_left h2.le (by positivity)
    _ ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hε.le]

theorem matchCost_comp_eq_zero {K : Set Sph} (hK : IsCompact K) {g : SphereMap}
    (hg : ContinuousOn g K) {p q : RawCurve} (hp : ∀ u, p u ∈ K) (hq : ∀ u, q u ∈ K)
    (h : matchCost p q = 0) : matchCost (comp g p hg hp) (comp g q hg hq) = 0 := by
  refine le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _)
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ, hδ, hδ'⟩ := matchCost_comp_le hK hg (half_pos hlt)
  have h' := hδ' p q hp hq (by rw [h]; exact hδ)
  linarith

theorem map_ofRaw {p : RawCurve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hp : ∀ u, p u ∈ K) (hg : ContinuousOn g K) :
    (Curve.ofRaw p).map g = Curve.ofRaw (comp g p hg hp) := by
  have hq : matchCost (Curve.ofRaw p).rep p = 0 := by
    rw [← CurveBorel.fd_ofRaw, ofRaw_rep]
    exact dist_self (Curve.ofRaw p)
  have hqK : ∀ u, (Curve.ofRaw p).rep u ∈ K :=
    mem_of_approx hK.isClosed fun ε hε => ⟨p, hp, by rw [hq]; exact hε⟩
  show Curve.ofFun (g ∘ (Curve.ofRaw p).run) = _
  refine (ofFun_eq (p := comp g (Curve.ofRaw p).rep hg hqK) fun u => ?_).trans (Quot.sound ?_)
  · show g ((Curve.ofRaw p).rep u) = g ((Curve.ofRaw p).run u)
    rw [run_coe]
  · exact matchCost_comp_eq_zero hK hg hqK hp hq

theorem map_eq {c : Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K)
    (hg : ContinuousOn g K) :
    c.map g = Curve.ofRaw (comp g c.rep hg fun u => hc (rep_mem_trace c u)) := by
  have h := map_ofRaw (p := c.rep) hK (fun u => hc (rep_mem_trace c u)) hg
  rwa [ofRaw_rep] at h

theorem map_map {c : Curve} {h g : SphereMap} {K L : Set Sph} (hK : IsCompact K)
    (hL : IsCompact L) (hc : c.trace ⊆ K) (hh : ContinuousOn h K) (hhK : MapsTo h K L)
    (hg : ContinuousOn g L) : (c.map h).map g = c.map (g ∘ h) := by
  have hp : ∀ u, c.rep u ∈ K := fun u => hc (rep_mem_trace c u)
  rw [map_eq hK hc hh, map_eq hK hc (hg.comp hh hhK),
    map_ofRaw (p := comp h c.rep hh hp) hL (fun u => hhK (hp u)) hg] <;> rfl

theorem continuousOn_map {g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hg : ContinuousOn g K) : ContinuousOn (fun c : Curve => c.map g) {c | c.trace ⊆ K} := by
  refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := matchCost_comp_le hK hg (half_pos hε)
  refine ⟨δ, hδ, fun c hc hcb => ?_⟩
  show dist (c.map g) (b.map g) < ε
  rw [map_eq hK hc hg, map_eq hK hb hg, CurveBorel.dist_ofRaw]
  refine (h _ _ _ _ ?_).trans_lt (half_lt_self hε)
  rw [← CurveBorel.dist_ofRaw, ofRaw_rep, ofRaw_rep]
  exact hcb

theorem continuous_mapCurve {g : SphereMap} (hg : Continuous g) :
    Continuous fun c : Curve => c.map g :=
  continuousOn_univ.1 ((continuousOn_map isCompact_univ hg.continuousOn).mono
    fun c _ => subset_univ c.trace)

theorem aemeasurable_map {P : Measure Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hP : ∀ᵐ c ∂P, c.trace ⊆ K) :
    AEMeasurable (fun c : Curve => c.map g) P := by
  have h := (continuousOn_map hK hg).aemeasurable (μ := P)
    (isClosed_traceIn hK.isClosed).measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (s := {c : Curve | c.trace ⊆ K}) hP] at h

/-- **The law in a strip chart does not depend on the chart.** -/
theorem inChart_eq_of_stripChart {P : Measure Curve}
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P)
    (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half) {f g : SphereMap} {U : Region} {x y : Sph}
    (hU : pole ∉ U) (hf : StripChart f U x y) (hg : StripChart g U x y) :
    inChart f P = inChart g P := by
  obtain ⟨a, ha, hfg⟩ := stripChart_unique hU hf hg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hd : Continuous (dilation a) := by rw [dilation_eq]; exact continuous_aff ha 0
  have hdK : MapsTo (dilation a) (closure half) (closure half) := by
    rw [dilation_eq]; exact mapsTo_aff ha 0
  have hgc : ContinuousOn g (closure half) := hg.1.1.2
  have hP : P.map (fun c : Curve => c.map (dilation a)) = P := hdil a ha
  have hm : AEMeasurable (fun c : Curve => c.map g)
      (P.map fun c : Curve => c.map (dilation a)) := by
    rw [hP]
    exact aemeasurable_map hK hgc htr
  show P.map (fun c : Curve => c.map f) = P.map (fun c : Curve => c.map g)
  calc P.map (fun c : Curve => c.map f)
      = P.map ((fun c : Curve => c.map g) ∘ fun c : Curve => c.map (dilation a)) := by
        refine Measure.map_congr ?_
        filter_upwards [htr] with c hc
        show c.map f = (c.map (dilation a)).map g
        rw [map_map hK hK hc hd.continuousOn hdK hgc]
        exact map_congr hc hfg
    _ = P.map (fun c : Curve => c.map g) := by
        rw [← AEMeasurable.map_map_of_aemeasurable hm (continuous_mapCurve hd).aemeasurable, hP]

end IGBlueprint.Lib.N17_2Chart
