import IGBlueprint.Lib.N35_2FiniteTilt
import IGBlueprint.Lib.N35_2ReferenceEvents

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N20_2 IGBlueprint.Lib.N20_1Z IGBlueprint.Lib.N20_1P
open IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneUnique
open IGBlueprint.Lib.N21_1Pair

private theorem three_large_events {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (ha : (7/8:ℝ≥0∞)≤P A) (hb : (7/8:ℝ≥0∞)≤P B) (hc : (7/8:ℝ≥0∞)≤P C) :
    (1/2:ℝ≥0∞)≤P (A ∩ B ∩ C) := by
  have ha' := ENNReal.toReal_mono (measure_ne_top P A) ha
  have hb' := ENNReal.toReal_mono (measure_ne_top P B) hb
  have hc' := ENNReal.toReal_mono (measure_ne_top P C) hc
  have h₁ := measureReal_union_add_inter (μ := P) (s := A) hB
  have h₂ := measureReal_union_add_inter (μ := P) (s := A ∩ B) hC
  have hu₁ := measureReal_mono (μ := P) (subset_univ (A∪B))
  have hu₂ := measureReal_mono (μ := P) (subset_univ ((A∩B)∪C))
  norm_num [Measure.real] at ha' hb' hc' hu₁ hu₂ h₁ h₂
  have hn : (1/2:ℝ)≤(P (A∩B∩C)).toReal := by linarith
  have h := ENNReal.ofReal_le_ofReal hn
  simpa [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

private theorem probability_limit_inter {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hm : ∀ n,MeasurableSet (E n))
    (hanti : Antitone E) {p : ℝ≥0∞} (hp : ∀ n,p≤P (E n)) :
    p≤P (⋂ n,E n) :=
  ge_of_tendsto' (tendsto_measure_iInter_atTop (μ := P) (fun n=>(hm n).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩) hp

/-- The same deterministic cluster width works at all starting
angles and for all tip thresholds in the noncolliding range. -/
theorem uniform_cluster_convergence {q ρ μ A : ℝ} (hq : 0<q) (hρ : -2<ρ)
    (hsub : q/2-2≤ρ) (hA : 0≤A) :
    ∃ δ>0,∀ a : CircleWord,a.legal → a.total=ρ →
      (∑ i : a.Idx, |a.ρ i|)=A → (∀ i,a.gap i∈Icc (π-δ) π) →
      (1/4:ℝ≥0∞)≤radial q μ a {r | r.W∈EvAll} := by
  have hx : π∈Icc 0 (2*π) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := exists_goodBM
  letI := hP
  let R (w : ℝ) := radProc q ρ μ w π B
  have hRm (w) : Measurable (R w) := measurable_radProc hBm hBc hρ
  have hRc (w) (x : Ω) : Continuous (R w x).W ∧ ∀ i,Continuous ((R w x).V i) :=
    continuous_radProc hBc hρ x
  have hmap (w) : OneRadial q ρ μ w π=P.map (R w) :=
    radial_eq_map hρ hx hB hBm hBc hB0
  let S (w : ℝ) (x : Ω) := (R w x).oneGap
  have hSc (w) (x : Ω) : Continuous (S w x) := ((hRc w x).2 0).sub (hRc w x).1
  have hSm (w) (t : ℝ≥0) : Measurable (fun x=>S w x t) := by
    exact ((IGBlueprint.Lib.RadTransfer.measurable_V 0 t).comp (hRm w)).sub
      ((IGBlueprint.Lib.RadTransfer.measurable_W t).comp (hRm w))
  have hcol := ae_reference_collar (w := 0) (μ := μ) hq hρ hsub (E := 1/16) (by norm_num)
  rw [hmap] at hcol
  have hae := ae_of_ae_map (hRm 0).aemeasurable hcol
  have hcol' : ∀ᵐ x ∂P,(∀ t,S 0 x t∈Ioo 0 (2*π)) ∧ ∃ c>0,∀ t : ℝ≥0,
      c≤Real.sin (S 0 x t/2)*Real.exp (atr (S 0 x) t/16) := by
    filter_upwards [hae] with x hx
    simpa [S,div_eq_mul_inv,mul_comm] using hx
  obtain ⟨c,hc0,C,hCm,hCP,hC⟩ := large_reference_collar (hSm 0) (hSc 0) hcol'
  have hδenergy : ∃ δ>0,δ<c ∧ 8*(A*δ/(2*Real.sqrt q*c^2))^2≤Real.log (17/16) := by
    let f := fun x : ℝ=>8*(A*x/(2*Real.sqrt q*c^2))^2
    have hf : Continuous f := by fun_prop
    have hf0 : f 0=0 := by simp [f]
    have hb : 0<Real.log (17/16) := Real.log_pos (by norm_num)
    have hnb : ∀ᶠ x in 𝓝 (0:ℝ), f x<Real.log (17/16) :=
      (hf.continuousAt.tendsto.eventually (Iio_mem_nhds (by rwa [hf0])))
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.1 hnb
    let δ := min d c/2
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hδd : δ<d := by dsimp [δ]; linarith [min_le_left d c]
    have hδc : δ<c := by dsimp [δ]; linarith [min_le_right d c]
    exact ⟨δ,hδ,hδc,(hball (show δ∈Metric.ball 0 d by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hδ] using hδd)).le⟩
  obtain ⟨δ,hδ,hδc,henergy⟩ := hδenergy
  refine ⟨δ,hδ,fun a ha hat hAa hg=>?_⟩
  haveI : IsProbabilityMeasure (radial q μ a) := by
    obtain ⟨e,F,X,B,hSDE,hLaw⟩ := (Classical.epsilon_spec (existsUnique_radialLaw_all (μ := μ) hq ha.1).exists)
    letI := hSDE.1
    unfold radial
    rw [←hLaw.2]
    exact inferInstance
  let F := radFilt q ρ μ π hBm hBc hρ
  have hRS : RadialSDE q μ (.one a.w (a.w+π) a.total) P F (R a.w) B := by
    rw [hat]
    exact radialSDE_radProc hB hBm hBc hB0 hρ hx
  have hEq : ∀ᵐ x ∂P,S a.w x=S 0 x := by
    filter_upwards [ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx] with x hf
    funext t
    unfold S R radProc
    rw [if_pos hf.1,if_pos hf.1,N20_1G.oneGap_build,N20_1G.oneGap_build]
  obtain ⟨L,hLsub,hLm,hL0⟩ := exists_measurable_superset_of_null (ae_iff.1 hEq)
  let C' := C \ L
  have hC'm : MeasurableSet C' := hCm.diff hLm
  have hC'P : (7/8:ℝ≥0∞)≤P C' := by
    have h := measure_sdiff_null hL0 (s := C)
    simpa [C',h] using hCP
  have hC' (x) (hx : x∈C') : (∀ t,S a.w x t∈Ioo 0 (2*π)) ∧ ∀ t : ℝ≥0,
      c≤Real.sin (S a.w x t/2)*Real.exp (atr (S a.w x) t/16) := by
    have he : S a.w x=S 0 x := not_not.mp (fun hn=>hx.2 (hLsub hn))
    rw [he]
    exact hC x hx.1
  have hcolw := ae_reference_collar (w := a.w) (μ := μ) hq hρ hsub (E := 1/16) (by norm_num)
  rw [hmap] at hcolw
  have hno : ∀ᵐ x ∂P,∀ t,S a.w x t∈Ioo 0 (2*π) :=
    (ae_of_ae_map (hRm _).aemeasurable hcolw).mono fun _ h=>h.1
  have hgood := N20_1G.good hq (w := a.w) (μ := μ) hρ hx
  have htip := N20_1.n20_1_radial q ρ μ hq hρ a.w π hx
  rw [hmap] at hgood htip
  have hEv : ∀ᵐ x ∂P,(R a.w x).W∈EvAll := by
    filter_upwards [ae_of_ae_map (hRm _).aemeasurable hgood,ae_of_ae_map (hRm _).aemeasurable htip] with x hx hy
    exact mem_EvAll hx.2.2.1 hx.2.1 hx.1 hy.1
  have hp (k : ℕ) : (1/4:ℝ≥0∞)≤radial q μ a (Ev (1/((k:ℝ)+1))) := by
    let η := 1/((k:ℝ)+1)
    let U (N : ℕ) := {x : Ω | ∀ j : ℕ,N≤j → ∀ b c : ℕ,‖N20_1T.tipM (grid j b c) (R a.w x).W‖≤η}
    have hUm (N) : MeasurableSet (U N) := by
      unfold U
      rw [show {x : Ω | ∀ j : ℕ,N≤j → ∀ b c : ℕ,‖N20_1T.tipM (grid j b c) (R a.w x).W‖≤η} =
        ⋂ j : ℕ, ⋂ (_ : N≤j), ⋂ b : ℕ, ⋂ c : ℕ, {x : Ω | ‖N20_1T.tipM (grid j b c) (R a.w x).W‖≤η} by ext x; simp]
      exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun b=>MeasurableSet.iInter fun c=>
        measurableSet_le (((N20_1T.measurable_tipM _).comp N20_1T.measurable_W).comp (hRm _)).norm measurable_const
    have hUmono : Monotone U := fun _ _ h _ hx j hj b c=>hx j (h.trans hj) b c
    have hUfull : ∀ᵐ x ∂P,∃ N,x∈U N := by
      filter_upwards [hEv] with x hx
      obtain ⟨N,hN⟩ := hx k
      exact ⟨N,fun j hj b c=>hN j hj b c⟩
    obtain ⟨N,hNP⟩ := large_increasing_event hUmono hUfull (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num : (7/8:ℝ≥0∞)<1)
    have hfinite (n : ℕ) : (1/4:ℝ≥0∞)≤radial q μ a (prefixTail N η n) := by
      obtain ⟨ε,hε,hεπ,D,hDm,hDP,hD⟩ := large_reference_band (hSm a.w) (hSc a.w) hno n
      let E := C'∩U N∩D
      have hE : MeasurableSet E := (hC'm.inter (hUm N)).inter hDm
      have hEP : (1/2:ℝ≥0∞)≤P E := three_large_events (hUm N) hDm hC'P hNP hDP
      apply finite_reference_tilt hq ha (by rwa [hat]) hRS hBc hB0 (hRc a.w) hε hεπ hc0 hδ hδc hg
        (by rw [hAa]; exact henergy) hE hEP
        (fun x hx=>hD x hx.2) (fun x hx t _=>(hC' x hx.1.1).2 t)
        (measurableSet_prefixTail N η n)
        (fun x hx j b c hj _=>hx.1.2 j hj b c)
      exact fun r s hr hs he hm=>prefixTail_transfer hr hs he hm
    exact (probability_limit_inter (P := radial q μ a) (fun n=>measurableSet_prefixTail N η n)
      (fun i j hij=>prefixTail_anti N η (Nat.cast_le.2 hij)) hfinite).trans (measure_mono (tail_all_horizons N η))
  have he : {r : Radial | r.W∈EvAll}=⋂ k : ℕ,Ev (1/((k:ℝ)+1)) := by ext r; simp [EvAll,Ev]
  rw [he]
  exact probability_limit_inter (P := radial q μ a) (fun k=>
    (iSup_le filt.le) _ (measurableSet_Ev _))
    (fun i j hij=>Ev_mono (one_div_le_one_div_of_le (by positivity) (by gcongr))) hp

/-- Global target convergence for every legal radial word above the
continuation threshold, in both the colliding and noncolliding ranges. -/
theorem ae_allword_tip_convergence {q μ : ℝ} (hq : 0<q) {a : CircleWord}
    (ha : a.legal) (hc : -2<a.total) :
    ∀ᵐ r ∂radial q μ a,Tendsto r.tip atTop (𝓝 0) := by
  by_cases hsub : a.total<q/2-2
  · exact ae_subcritical_tip_convergence hq ha hc hsub
  by_cases hn : 0<a.data.length
  · obtain ⟨δ,hδ,hpos⟩ := uniform_cluster_convergence (μ := μ) hq hc (le_of_not_gt hsub)
      (show 0≤∑ i : a.Idx, |a.ρ i| from Finset.sum_nonneg fun _ _=>abs_nonneg _)
    exact ae_tip_of_cluster_positive hq ha hc hn hδ (by norm_num : (0:ℝ≥0∞)<1/4)
      (fun c hcl hct hca _ hcg=>hpos c hcl hct hca hcg)
  · have hn' : a.data.length=0 := Nat.eq_zero_of_not_pos hn
    exact coincident_tip_convergence hq ha (x := 0) (fun i=>by exact False.elim (by have hi := i.isLt; omega))
      hc ⟨le_rfl,by positivity⟩

end IGBlueprint.Lib.N35_2
