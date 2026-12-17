import IGBlueprint.Lib.N15_3Pole
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.Loewner.CaraRZ
import InteractingSLE.Spec.Dimension.TraceBridge

/-!
# Node 15.3: the tip of the first visit on the unbounded component

Clause `h3` of `N15_3P.visit_of`: at the first visit of a real point `x` the tip `realPt x`
lies in the closure of every component of `half \ T` (with `T` the stopped trace) that reaches
`pole`.

* `tip_mem_closure`: deterministic. If `T ⊆ pt '' S`, `K` is the filling of `S` (Leo's
  `IsFilling`), `K` is bounded and `z ∈ closure (ℍ \ K)`, then `pt z` lies in the closure of
  every such component: the component meets `ℍ \ K` near `pole`, hence contains it.
* `through_sub_raw`: the stopped trace of `ofRaw p` lies in `p '' [0, s₀]` with `p s₀` the
  visited point.
* `tip_stage`: for a generated stage of infinite lifetime the tip is the limit of the unzipping
  map (`IsGeneratingTrace.tendsto_fwdMapInv_tip`), which takes values off the hull.
* `ae_tip`: the clause almost surely, for every real point `x ≠ 0` visited almost surely.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3P

open IGBlueprint
open QuantumZipper (fwdMap fwdMapInv fwdHull)

/-! ### The deterministic clause -/

/-- **The tip lies on every component reaching `pole`.** -/
theorem tip_mem_closure {T : Set Sph} {K S : Set ℂ} {z : ℂ} (hTS : T ⊆ pt '' S)
    (hfill : InteractingSLE.IsFilling K S) (hKb : Bornology.IsBounded K)
    (hz : z ∈ closure (QuantumZipper.H \ K)) :
    ∀ U, IsComp (half \ T) U → pole ∈ closure U → pt z ∈ closure U := by
  obtain ⟨⟨z0, -, hcc⟩, -⟩ := hfill
  set V : Set Sph := pt '' (QuantumZipper.H \ K) with hV
  have hVS : QuantumZipper.H \ K ⊆ QuantumZipper.H \ S := by
    rw [← hcc]; exact connectedComponentIn_subset _ _
  have hVsub : V ⊆ half \ T := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y, hy.1, rfl⟩, fun hT => ?_⟩
    obtain ⟨y', hy', e⟩ := hTS hT
    have : y' = y := OnePoint.coe_injective e
    exact (hVS hy).2 (this ▸ hy')
  have hVc : IsPreconnected V := by
    have : IsPreconnected (QuantumZipper.H \ K) := by
      rw [← hcc]; exact isPreconnected_connectedComponentIn
    exact this.image _ OnePoint.continuous_coe.continuousOn
  rintro U ⟨u, -, hU⟩ hpU
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hKb
  have hN : IsOpen ((pt '' closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩
  have hpN : pole ∈ ((pt '' closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
    rintro ⟨y, -, hy⟩
    exact OnePoint.coe_ne_infty y hy
  obtain ⟨q, hqN, hqU⟩ := mem_closure_iff.1 hpU _ hN hpN
  have hqA : q ∈ half \ T := by rw [hU] at hqU; exact connectedComponentIn_subset _ _ hqU
  obtain ⟨y, hyH, rfl⟩ := hqA.1
  have hyK : y ∉ K := fun h => hqN ⟨y, hR h, rfl⟩
  have hqV : pt y ∈ V := ⟨y, ⟨hyH, hyK⟩, rfl⟩
  have hVU : V ⊆ U := by
    rw [hU, connectedComponentIn_eq (hU ▸ hqU)]
    exact hVc.subset_connectedComponentIn hqV hVsub
  have h1 : pt z ∈ closure V := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  exact closure_mono hVU h1

/-! ### The stopped trace of a raw curve -/

theorem run_ofRaw_eq {p : RawCurve} (hL : 0 < Curve.clock p 1) {u : ℝ} (hu : u ∈ unitInterval)
    {s : unitInterval} (hs : N4_3Rep.Phi p s = ⟨u, hu⟩) : (Curve.ofRaw p).run u = p s :=
  (N1_2.run_eq_rep (Curve.ofRaw p) ⟨u, hu⟩).trans (by rw [← hs, N1_1.rep_ofRaw_Phi hL])

/-- **The stopped trace of `ofRaw p` lies in `p '' [0, s₀]`**, `p s₀` being the visited point. -/
theorem through_sub_raw {p : RawCurve} {z : Sph} (h10 : p 1 ≠ p 0) (hz1 : z ≠ p 1)
    (hlt : (Curve.ofRaw p).firstTime {z} < 1) :
    ∃ s₀ : unitInterval, p s₀ = z ∧ (s₀ : ℝ) < 1 ∧
      ((Curve.ofRaw p).through {z}).trace ⊆ p '' Icc 0 s₀ := by
  set c := Curve.ofRaw p with hc
  set τ := c.firstTime {z} with hτ
  have hL : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne (u := 1) h10
  obtain ⟨t, htτ, htA⟩ : ∃ t : unitInterval, (t : ℝ) ≤ τ ∧ c.rep t ∈ ({z} : Set Sph) := by
    rcases (N37_3.firstTime_le_iff isClosed_singleton c τ).1 le_rfl with h | h
    · exact absurd h (not_le.2 hlt)
    · exact h
  have hτt : τ ≤ t := N15_3G1Cut.firstTime_le t.2 (by rw [N1_2.run_eq_rep]; exact htA)
  obtain ⟨s₀, hs₀⟩ := N4_3Rep.Phi_surj p hL t
  have hps₀ : p s₀ = z := by
    rw [← N1_1.rep_ofRaw_Phi hL, hs₀]; exact htA
  have hs₀1 : (s₀ : ℝ) < 1 := by
    refine lt_of_le_of_ne s₀.2.2 fun h => hz1 ?_
    rw [← hps₀, show s₀ = 1 from Subtype.ext h]
  refine ⟨s₀, hps₀, hs₀1, ?_⟩
  rw [N15_3Acc.trace_through_eq]
  rintro _ ⟨u, hu, rfl⟩
  have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans (N15_3G1Cut.firstTime_mem c {z}).2⟩
  obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj p hL ⟨u, huI⟩
  rw [run_ofRaw_eq hL huI hs]
  by_cases hss : (s : ℝ) ≤ s₀
  · exact ⟨s, ⟨s.2.1, hss⟩, rfl⟩
  · have hm : N4_3Rep.Phi p s₀ ≤ N4_3Rep.Phi p s := N4_3Rep.Phi_mono p (le_of_lt (not_le.1 hss))
    have hm' : N4_3Rep.Phi p s ≤ N4_3Rep.Phi p s₀ := by
      rw [hs, hs₀]; show u ≤ (t : ℝ); exact hu.2.trans hτt
    rw [N4_3Rep.eq_of_Phi_eq p hL (le_antisymm hm' hm)]
    exact ⟨s₀, ⟨s₀.2.1, le_rfl⟩, rfl⟩

/-! ### The tip of a generated stage -/

theorem zero_mem_closure_H : (0 : ℂ) ∈ closure QuantumZipper.H := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]; positivity
  · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith

/-- **The tip of a generated stage of infinite lifetime is a limit from off the hull.** -/
theorem tip_stage {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) (σ : ℝ≥0) :
    InteractingSLE.IsFilling (fwdHull (fun s : ℝ => a.W s.toNNReal) σ) (a.η '' Icc 0 σ) ∧
      a.η σ ∈ closure (QuantumZipper.H \ fwdHull (fun s : ℝ => a.W s.toNNReal) σ) := by
  have hσ : (σ : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hW' : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  have hW0' : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by simp [hW0]
  refine ⟨hg.1.2.2 σ hσ, ?_⟩
  have htip := hg.1.tendsto_fwdMapInv_tip hW.continuousOn hW0 hσ
  haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_H
  exact mem_closure_of_tendsto htip (eventually_nhdsWithin_of_forall fun w hw =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW' hW0' σ.2 hw)

theorem hull_bounded {a : Stage} (hW : Continuous a.W) {σ : ℝ≥0} (hσ : 0 < σ) :
    Bornology.IsBounded (fwdHull (fun s : ℝ => a.W s.toNNReal) σ) := by
  have hW' : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := σ)).exists_bound_of_continuousOn
    hW'.continuousOn
  refine (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := M + 3 * √(σ : ℝ))).subset ?_
  exact QuantumZipper.CaraR.fwdHull_subset_closedBall hW' hσ fun r hr => by
    rw [← Real.norm_eq_abs]; exact hM r hr

/-- **Clause `h3` for the path of a stage**, deterministically. -/
theorem tip_path {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hg : a.generated)
    {x : ℝ} (hx0 : x ≠ 0) (hf : (Curve.ofRaw (PathMeasurable.raw a)).finish = pole)
    (hvis : ∃ t ∈ unitInterval, (Curve.ofRaw (PathMeasurable.raw a)).run t = realPt x) :
    ∀ U, IsComp (half \ ((Curve.ofRaw (PathMeasurable.raw a)).through {realPt x}).trace) U →
      pole ∈ closure U → realPt x ∈ closure U := by
  set p := PathMeasurable.raw a with hp
  have hgood := PathMeasurable.good_of_generated hg
  have hpu : ∀ u : unitInterval, (u : ℝ) < 1 →
      p u = pt (a.η ((u : ℝ) / (1 - u)).toNNReal) := fun u hu => by
    rw [hp, PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_of_lt hu]
  have hp1 : p 1 = pole := by rwa [N4_3Rep.finish_ofRaw] at hf
  have hp0 : p 0 = pt 0 := by
    rw [hpu 0 (by norm_num)]
    simp [hg.1.1]
  have hl : a.life = ⊤ := by
    by_contra hne
    rw [hp, PathMeasurable.raw_apply, if_pos hgood, Set.Icc.coe_one, N6_2.fromTime_one,
      Stage.endPoint,
      if_neg hne] at hp1
    exact OnePoint.coe_ne_infty _ hp1
  have h10 : p 1 ≠ p 0 := by rw [hp1, hp0]; exact fun h => OnePoint.coe_ne_infty _ h.symm
  have hz1 : realPt x ≠ p 1 := by rw [hp1]; exact OnePoint.coe_ne_infty _
  obtain ⟨s₀, hps₀, hs₀1, hsub⟩ := through_sub_raw h10 hz1 (firstTime_lt_one hf hvis)
  set σ : ℝ≥0 := ((s₀ : ℝ) / (1 - s₀)).toNNReal with hσ
  have hησ : a.η σ = x := by
    have h := hps₀
    rw [hpu s₀ hs₀1] at h
    exact OnePoint.coe_injective h
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne bot_le fun h => hx0 ?_
    have : (x : ℂ) = 0 := by rw [← hησ, ← h]; exact hg.1.1
    exact_mod_cast this
  have hTS : ((Curve.ofRaw p).through {realPt x}).trace ⊆ pt '' (a.η '' Icc 0 σ) := by
    refine hsub.trans ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu.2 hs₀1
    refine ⟨a.η ((u : ℝ) / (1 - u)).toNNReal, ⟨_, ⟨bot_le, ?_⟩, rfl⟩, (hpu u hu1).symm⟩
    refine Real.toNNReal_le_toNNReal ?_
    have hus : (u : ℝ) ≤ s₀ := hu.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨hfill, hcl⟩ := tip_stage hW hW0 hg hl σ
  have h := tip_mem_closure hTS hfill (hull_bounded hW hσ0) hcl
  rw [hησ] at h
  exact h

/-- The tip event of clause `h3` at `x`. -/
def TipEvent (x : ℝ) : Set Curve :=
  {c | ∀ U, IsComp (half \ (c.through {realPt x}).trace) U → pole ∈ closure U →
    realPt x ∈ closure U}

/-- **Clause `h3` almost surely**, once the tip event is measurable: it holds along every run,
pathwise (`tip_path`). -/
theorem ae_tip {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : x ≠ 0)
    (hv : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace) (hm : MeasurableSet (TipEvent x)) :
    ∀ᵐ c ∂chordal K w, c ∈ TipEvent x := by
  obtain ⟨e, X, hR, -, -⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch] at hc hv ⊢
  have hc' := (ae_map_iff hmeas.aemeasurable N15_3.measurableSet_finish_pole).1 hc
  have hv' := ae_of_ae_map hmeas.aemeasurable hv
  refine (ae_map_iff hmeas.aemeasurable hm).2 ?_
  filter_upwards [hEv.2.2.2.2.2, hae, hc', hv'] with ω hp hfg hf hxv
  obtain ⟨t, ht, e⟩ := hxv
  exact tip_path hfg.1.1 hp.1 hfg.2 hx0 hf ⟨t, ht, e⟩

/-- **Node 15.3 from the measurability of the tip event and the single visit.** -/
theorem n15_3_of_meas (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hm : ∀ x ∈ J, MeasurableSet (TipEvent x))
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  n15_3_of K hK w hw hc s J hs hf
    (fun I hIJ _ _ _ x hx _ => ae_tip (by linarith [hK.1]) hw.1 hc
      (ne_zero_of_ray (hs (hIJ hx))) (hf.mono fun c h => h (hIJ hx)) (hm x (hIJ hx))) h4

end IGBlueprint.Lib.N15_3P
