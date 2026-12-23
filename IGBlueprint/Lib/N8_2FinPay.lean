import IGBlueprint.Lib.N8_2FinAx
import IGBlueprint.Lib.N8_1FinWeak

/-!
# Node 8.2: the second pass with converging payoffs

`uc_map`: composition with a continuous self map of the sphere is uniformly continuous on curves.
`pay_axis`: `est_ini` for the payoffs of the second pass with converging retained charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem uc_map {Q : SphereMap} (hQ : Continuous Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Curve, dist a b ≤ δ → dist (a.map Q) (b.map Q) ≤ ε := by
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hQ)
    (2 / Real.pi * ε) (by positivity)
  refine ⟨δ / 2, by positivity, fun a b hab => ?_⟩
  have ea := N17_2Chart.map_eq (c := a) isCompact_univ (subset_univ _) hQ.continuousOn
  have eb := N17_2Chart.map_eq (c := b) isCompact_univ (subset_univ _) hQ.continuousOn
  rw [ea, eb, CurveBorel.dist_ofRaw]
  have h1 : matchCost a.rep b.rep < δ := by
    rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    linarith
  rw [CurveBorel.matchCost_eq] at h1
  have hne : {r | ∃ e : unitInterval ≃o unitInterval, r = CurveBorel.mc a.rep b.rep e}.Nonempty :=
    ⟨_, OrderIso.refl _, rfl⟩
  obtain ⟨_, ⟨e, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hne h1
  refine (CurveBorel.matchCost_le_mc _ _ e).trans (CurveBorel.mc_le _ _ _ fun u => ?_)
  refine (CurveBorel.sdist_le_dist _ _).trans ?_
  have h3 : dist (Q (a.rep u)) (Q (b.rep (e u))) < 2 / Real.pi * ε := by
    refine h ((CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ e u).trans_lt h2))
  have h4 := mul_le_mul_of_nonneg_left h3.le (show 0 ≤ Real.pi / 2 by positivity)
  rw [show Real.pi / 2 * (2 / Real.pi * ε) = ε by field_simp] at h4
  exact h4

/-- The payoff extended to all curves. -/
def Pf (g : Curve → ℝ≥0∞) (A : Curve) (D : Curve) : ℝ≥0∞ :=
  g ((D.map ((ret .left A ∘ exchange) ∘ fold)).rev)

variable {A : Curve}

theorem ret_cont (hA : Emb (ret .left A)) : Continuous ((ret .left A ∘ exchange) ∘ fold) := by
  have h1 : ContinuousOn (ret .left A ∘ exchange) (closure half) :=
    hA.cont.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  exact continuousOn_univ.1 (h1.comp continuous_fold.continuousOn fun p _ => fold_mem p)

theorem pf_uc (hA : Emb (ret .left A)) {g : Curve → ℝ≥0∞} (hg : UC g) : UC (Pf g A) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  obtain ⟨δ', hδ', h'⟩ := uc_map (ret_cont hA) hδ
  exact ⟨δ', hδ', fun a b hab => h _ _ ((N17_2Rev.dist_rev_le _ _).trans (h' a b hab))⟩

theorem pf_cont (hA : Emb (ret .left A)) {g : Curve → ℝ≥0∞} (hg : Continuous g) : Continuous (Pf g A) := by
  refine hg.comp (N17_2Rev.continuous_rev.comp (Metric.continuous_iff.2 fun b ε hε => ?_))
  obtain ⟨δ, hδ, h⟩ := uc_map (ret_cont hA) (half_pos hε)
  exact ⟨δ, hδ, fun a hab => (h a b hab.le).trans_lt (half_lt_self hε)⟩

/-- Arcs in the closed half-plane do not see the folding. -/
theorem pf_eq (hA : Emb (ret .left A)) (g : Curve → ℝ≥0∞) {D : Curve} (hD : D.trace ⊆ closure half) :
    Pf g A D = dnPay g .left A D := by
  unfold Pf dnPay
  congr 2
  have h1 : ContinuousOn (ret .left A ∘ exchange) (closure half) :=
    hA.cont.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  refine dist_le_zero.1 ?_
  have := dist_map_le (f := (ret .left A ∘ exchange) ∘ fold) (ret_cont hA).continuousOn h1 hD le_rfl
    fun p hp => by rw [Function.comp_apply, fold_eq hp, _root_.dist_self]
  simpa using this

theorem arc_ini_sub {k : ℝ} {u : Wall} {c : Curve} (hc : Cont c) :
    (arcOf (ini k .right u) c).trace ⊆ closure half := by
  have h1 := N7_3Fin.map_facts hc.1 (ch_cont (ini k .right u))
  have h2 : (ini k .right u).1.finish = (c.map (ch (ini k .right u))).start := by
    rw [h1.1, hc.2]; exact tipped_bs _
  rw [show (arcOf (ini k .right u) c).trace = _ from N7_3Fin.trace_join h2,
    show (c.map (N3_2.fillChart (ini k .right u).2.2)).trace = _ from h1.2.2]
  refine union_subset ?_ ?_
  · show (Curve.const (pt 0)).trace ⊆ _
    rw [DefectA06.trace_const]
    exact singleton_subset_iff.2 zero_mem
  · rintro _ ⟨p, hp, rfl⟩
    rw [show ch (ini k .right u) p = _ from ch_ini u (hc.1 hp)]
    exact hc.1 hp

/-- Uniform convergence of the retained charts. -/
theorem cc_unif {f : ℕ → SphereMap} {q : SphereMap} (h : CC f q) (hq : ContinuousOn q (closure half))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ p ∈ closure half, dist (f j p) (q p) ≤ ε := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns, hns'⟩ := extraction_of_frequently_atTop hcon
  push Not at hns'
  choose p hp hpe using hns'
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hp
  have h1 : Tendsto (fun i => f (ns (φ i)) (p (φ i))) atTop (𝓝 (q a)) :=
    (h.sub (hns.tendsto_atTop.comp hφ.tendsto_atTop)).at hlim (fun i => hp _) ha
  have h2 : Tendsto (fun i => q (p (φ i))) atTop (𝓝 (q a)) :=
    (hq a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun i => hp _⟩)
  have h3 := (h1.dist h2)
  rw [_root_.dist_self] at h3
  obtain ⟨i, hi⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact lt_asymm hi (hpe (φ i))

variable {k w₀ : ℝ} {m : ℕ}

/-- **The second pass with a bottom step that disappears, and converging payoffs.** -/
theorem pay_axis (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) {g : Curve → ℝ≥0∞} (hg : Continuous g) (hU : UC g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, g c ≤ M) (n : ℕ) {As : ℕ → Curve} (hA : Emb (ret .left A))
    (hAs : ∀ j, Emb (ret .left (As j))) (hR : CC (fun j => ret .left (As j)) (ret .left A))
    {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) {y : Fin m → ℝ}
    {ys : ℕ → Fin m → ℝ} (hys : Tendsto ys atTop (𝓝 y)) (h0 : ∀ i, 0 < y i) (hy : StrictMono y)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hv : ∀ j, (ax w₀ (e j) d (ys j)).valid) :
    val k .right (dnPay g .left A) n (ini k .right ⟨w₀, mk d y⟩) ≤
      liminf (fun j => val k .right (dnPay g .left (As j)) (n + 1) (ini k .right (ax w₀ (e j) d (ys j))))
        atTop := by
  have hu : (⟨w₀, mk d y⟩ : Wall).valid := wall_valid h0 hy
  have hmet : ∀ v : Wall, v.valid → Met k .right (ini k .right v).2.1 := fun v hv =>
    ⟨v, ini k .right v, inv_ini hv, rfl⟩
  have hF := aeFit hk .right
  have h1 : val k .right (dnPay g .left A) n (ini k .right ⟨w₀, mk d y⟩) ≤
      val k .right (Pf g A) n (ini k .right ⟨w₀, mk d y⟩) := by
    have := val_near hk hF (ε := 0) n (Φ := dnPay g .left A) (Φ' := Pf g A)
      (x := ini k .right ⟨w₀, mk d y⟩) rfl (hmet _ hu) (tipped_bs _) (tipped_bs _) fun c hc => by
        rw [add_zero, pf_eq hA g (arc_ini_sub hc)]
    rwa [add_zero] at this
  refine h1.trans ((est_ini hk h81 HD hw (pf_cont hA hg) (pf_uc hA hU) hM (fun c => hb _) n hd hys h0 hy
    he hv).trans ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, h2⟩ := hU ε (ENNReal.coe_pos.2 hε)
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have h3 := cc_unif hR hA.cont (ε := 2 / Real.pi * δ) (by have := Real.pi_pos; positivity)
  have h4 : ∀ᶠ j in atTop, val k .right (Pf g A) (n + 1) (ini k .right (ax w₀ (e j) d (ys j))) ≤
      val k .right (dnPay g .left (As j)) (n + 1) (ini k .right (ax w₀ (e j) d (ys j))) + ε := by
    filter_upwards [h3] with j hj
    refine val_near hk hF (n + 1) rfl (hmet _ (hv j)) (tipped_bs _) (tipped_bs _) fun c hc => ?_
    rw [pf_eq hA g (arc_ini_sub hc)]
    refine h2 _ _ ((N17_2Rev.dist_rev_le _ _).trans ?_)
    have h5 := dist_map_le (f := ret .left A ∘ exchange) (g := ret .left (As j) ∘ exchange)
      (hA.cont.comp hex N17_2Raw.mapsTo_exchange) ((hAs j).cont.comp hex N17_2Raw.mapsTo_exchange)
      (arc_ini_sub (k := k) (u := ax w₀ (e j) d (ys j)) hc) (δ := 2 / Real.pi * δ)
      (by have := Real.pi_pos; positivity) fun p hp => by
        rw [dist_comm]; exact hj _ (N17_2Raw.mapsTo_exchange hp)
    rwa [show Real.pi / 2 * (2 / Real.pi * δ) = δ by have := Real.pi_pos; field_simp] at h5
  rw [← tsub_le_iff_right]
  refine le_trans ?_ (liminf_le_liminf (h4.mono fun j hj => tsub_le_iff_right.2 hj))
  exact (ENNReal.liminf_sub_const _ _ _).ge

end IGBlueprint.Lib.N8_2Fin
