import IGBlueprint.Lib.N21_1PairChartEvolution
import IGBlueprint.Lib.N21_1PairChartProxy
import IGBlueprint.Lib.N21_1PairChartSplit
import IGBlueprint.Lib.N21_1PairSafeStop
import IGBlueprint.Lib.N21_1PairLifetime

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
open IGBlueprint.Lib.RadialChordalLaw IGBlueprint.Lib.RadialChordalSplit IGBlueprint.Lib.WinDet
open InteractingSLE.Sec2.Assembly2

/-- A positive stopping cut of a local chordal path is a good word,
using the strict separation theorem for positive clock times. -/
theorem local_chordal_goodWord {Ω : Type} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {q : ℝ} {F : Filtration ℝ≥0 mΩ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR Q F W VL VR B ζ)
    (hOrd : IsOrderedForceWord xL xR) {T : Ω → ℝ≥0} (hT0 : ∀ ω,0<T ω)
    (hTζ : ∀ᵐ ω ∂Q,(T ω:ℝ≥0∞)<ζ ω) :
    ∀ᵐ ω ∂Q,GoodWord ρL ρR (contWord W VL VR T ω) := by
  filter_upwards [hE.ae_path,hTζ] with ω hp ht
  refine ⟨fun i j => sub_lt_sub_right (hp.vL_lt_vR_of_pos hOrd (hT0 ω) ht i j) _,
    ⟨fun i k hik => sub_le_sub_right (hp.antitone_vL ht hik) _,
      fun i => sub_nonpos.2 (hp.vL_le_w ht i),
      fun i k hik => sub_le_sub_right (hp.monotone_vR ht hik) _,
      fun j => sub_nonneg.2 (hp.w_le_vR ht j)⟩,?_⟩
  intro hh
  apply hp.not_threshold ht
  rw [← ForceWord.thresholdCondition_sub_iff ρL ρR (W (T ω) ω) (W (T ω) ω),sub_self]
  exact hh

theorem local_chordal_ordered {Ω : Type} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {q : ℝ} {F : Filtration ℝ≥0 mΩ} {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR Q F W VL VR B ζ)
    (hζ : ∀ᵐ ω ∂Q,0<ζ ω) : IsOrderedForceWord xL xR := by
  obtain ⟨ω,hp,hτω⟩ := (hE.ae_path.and hζ).exists
  have ht : ((0:ℝ≥0):ℝ≥0∞)<ζ ω := by simpa using hτω
  refine ⟨fun i j hij => ?_,fun i => ?_,fun i j hij => ?_,fun i => ?_⟩
  · simpa only [hp.vL_zero] using hp.antitone_vL ht hij
  · simpa only [hp.vL_zero,hp.w_zero] using hp.vL_le_w ht i
  · simpa only [hp.vR_zero] using hp.monotone_vR ht hij
  · simpa only [hp.vR_zero,hp.w_zero] using hp.w_le_vR ht i

/-- A canonical pole chart of a live, deterministically started
arbitrary radial word has a continuous chordal trace on every window
strictly before killing and the pole exit. The proxy construction
includes all signed weights, including total zero. -/
theorem ae_chart_window_word {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) {a : CircleWord} (hk : ¬a.killed)
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω,Continuous (B · ω)) (hB₀ : ∀ ω,B 0 ω=0)
    (hXa : Adapted F (fun t ω => (X ω).past t))
    (hXc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {G : Set Ω} (hG : MeasurableSet[F 0] G) (hPG : ∀ᵐ ω ∂P,ω∈G)
    (hX : ∀ ω∈G,(X ω).solves q μ a (B · ω))
    (p : Prm) (hε : 0<p.ε) (hε4 : 4*p.ε≤π)
    (hy : p.x-a.w-2*π*p.k∈Icc (4*p.ε) (2*π-4*p.ε))
    (hav : ∀ i : a.Idx,a.gap i≠p.x-a.w-2*π*p.k)
    {cap : ℝ≥0} (hcap : 0<cap) :
    let w := continuedRadialDriver q μ X B
    ∀ᵐ ω ∂P,∀ T₀ : ℝ,0 ≤ T₀ → T₀<cap → ENNReal.ofReal T₀<(X ω).life →
      (∀ r∈Icc 0 T₀,Yp p.ε (y0 p w ω) (rp w ω) r∈Icc (4*p.ε) (2*π-4*p.ε)) →
      ∃ η : ℝ → ℂ,IsLoewnerTraceLT (chD 1 p.ε (y0 p w ω) (rp w ω) T₀)
        (up 1 p.ε (y0 p w ω) (rp w ω) T₀) η ∧
        ContinuousOn η (Icc 0 (up 1 p.ε (y0 p w ω) (rp w ω) T₀)) := by
  let w := continuedRadialDriver q μ X B
  let y := p.x-a.w-2*π*p.k
  let g0 := a.gap
  let Fp := radialProxyForce a p w X
  let β := radialProxyNoise q a p w B
  have hεπ : p.ε < π := by linarith [Real.pi_pos]
  obtain ⟨Q,hQ,βt,h⟩ := exists_radial_proxy_window hq hB hBc hB₀ hXa hXc hG hX p hε hε4
    (by exact ⟨by linarith [hy.1],by linarith [hy.2]⟩) cap
  letI : IsProbabilityMeasure Q := hQ.isProb
  have hQG := hQ.ac.ae_le hPG
  have hy0 (ω : Ω) (hω : ω∈G) : y0 p w ω=y := by
    have hw0 : w 0 ω=a.w := (continuedRadialDriver_eq zero_le).trans (radial_initial_state (hX ω hω) (hB₀ ω)).1
    simp only [y0,hw0,y]
  let gL (i : Fin (highS g0 y).card) (t : ℝ≥0) (ω : Ω) := (X ω).gap a (eL g0 y i) t
  let gR (i : Fin (lowS g0 y).card) (t : ℝ≥0) (ω : Ω) := (X ω).gap a (eR g0 y i) t
  let ρL (i : Fin (highS g0 y).card) := a.ρ (eL g0 y i)
  let ρR (i : Fin (lowS g0 y).card) := a.ρ (eR g0 y i)
  let xL (i : Fin (highS g0 y).card) := Real.cot ((y-g0 (eL g0 y i))/2)-GapPath.gDrift 1 0 p.ε y
  let xR (i : Fin (lowS g0 y).card) := Real.cot ((y-g0 (eR g0 y i))/2)-GapPath.gDrift 1 0 p.ε y
  have hbb (ω : Ω) (hω : ω∈G) (i : a.Idx) :
      bb p.ε (y0 p w ω) (rp w ω) (fun u => (X ω).gap a i u.toNNReal) 0=(y-g0 i)/2 := by
    rw [← show rp (fun t ω => (X ω).gap a i t) ω=(fun u => (X ω).gap a i u.toNNReal) from rfl,
      bb_zero h.hwc hε hεπ,hy0 ω hω,radial_gap_zero (hX ω hω) (hB₀ ω)]
  have hVh (ω : Ω) (hω : ω∈G) (i : a.Idx) :
      Vh 1 p.ε (y0 p w ω) (rp w ω) (fun u => (X ω).gap a i u.toNNReal) 0=
        Real.cot ((y-g0 i)/2)-GapPath.gDrift 1 0 p.ε y := by
    rw [Vh,hbb ω hω i,Ap_zero,Cp_zero,Zp,IGBlueprint.Lib.WinDet.Yp_zero (continuous_rp h.hwc ω) hε hεπ,hy0 ω hω]
    ring
  have hg0 (i : a.Idx) : g0 i∈Icc 0 (2*π) := by
    obtain ⟨ω,hω⟩ := hPG.exists
    have hOrd := (hX ω hω).2 0 zero_le |>.1
    rw [radial_atCut_zero (hX ω hω) (hB₀ ω)] at hOrd
    exact hOrd.2 i
  have hsideL (ω : Ω) (hω : ω∈G) (i : Fin (highS g0 y).card) :
      Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp (gL i) ω) 0)<0 := by
    change Real.sin (bb p.ε (y0 p w ω) (rp w ω) (fun u => (X ω).gap a (eL g0 y i) u.toNNReal) 0)<0
    rw [hbb ω hω]
    have hl := eL_mem (g0 := g0) (y := y) i
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [(hg0 (eL g0 y i)).2,hy.1])
  have hsideR (ω : Ω) (hω : ω∈G) (i : Fin (lowS g0 y).card) :
      0<Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp (gR i) ω) 0) := by
    change 0<Real.sin (bb p.ε (y0 p w ω) (rp w ω) (fun u => (X ω).gap a (eR g0 y i) u.toNNReal) 0)
    rw [hbb ω hω]
    have hr := eR_mem (g0 := g0) (y := y) i
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hg0 (eR g0 y i)).1,hy.2])
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hXa
  have hgM (i : a.Idx) : StronglyAdapted F (fun t ω => (X ω).gap a i t) :=
    fun t => (((hV i.val t).add measurable_const).sub (hW t)).stronglyMeasurable
  have hgC (i : a.Idx) (ω : Ω) : Continuous (fun t => (X ω).gap a i t) :=
    ((hXc ω).2 i.val |>.add continuous_const).sub (hXc ω).1
  let U (ω : Ω) := min (S2 p w G cap ω) (clippedRadialTime (X ω) cap)
  have hU : IsStoppingTime F (fun ω => (U ω:WithTop ℝ≥0)) := by
    simpa only [U,clippedRadialTime,min_comm,WithTop.coe_min] using
      h.isStoppingTime_S2.min (isStoppingTime_capped_radialLife hXa cap)
  have hUb (ω : Ω) (_ : ω∈G) : U ω≤S2 p w G cap ω := min_le_left _ _
  have hUl (ω : Ω) : (U ω:ℝ≥0∞)≤(X ω).life :=
    (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans (clippedRadialTime_le_life _ _)
  have hgap (ω : Ω) (hω : ω∈G) (i : a.Idx) :
      GapOn (rp w ω) (fun r => (X ω).gap a i r.toNNReal) (U ω) :=
    radial_solves_gapOn (hX ω hω) i (hUl ω) (fun r hr =>
      continuedRadialDriver_eq ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (hUl ω)))
  have horder (ω : Ω) (hω : ω∈G) (r : ℝ) (hr : r∈Icc 0 (U ω:ℝ)) :
      Monotone (fun i : a.Idx => (X ω).gap a i r.toNNReal) :=
    ((ordered_cut_iff a (X ω) r.toNNReal).1
      ((hX ω hω).2 _ ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (hUl ω))).1).1
  have htotal : (∑ i,ρL i)+(∑ i,ρR i)=a.total := by
    symm
    exact sum_split hav a.ρ
  have hforce (ω : Ω) (hω : ω∈G) (r : ℝ) (hr : r∈Icc 0 (U ω:ℝ)) :
      rp Fp ω r=(1-a.total)*Zp p.ε (y0 p w ω) (rp w ω) r+
      (∑ i,ρL i*kg (rp (gL i) ω) r)+(∑ i,ρR i*kg (rp (gR i) ω) r) := by
    change radialProxyForce a p w X r.toNNReal ω=_
    rw [radialProxyForce,radialForceStopped,if_pos ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans (hUl ω))]
    rw [Zt_eq ω hr.1,sum_split hav (fun i => a.ρ i*Real.cot ((X ω).gap a i r.toNNReal/2))]
    dsimp [ρL,ρR,gL,gR,kg,rp]
    ring
  let e := wordSplitEquiv g0 y hav
  have hLive (ω : Ω) (hω : ω∈G) (r : ℝ≥0) (hr : r<U ω) :
      ¬ ForceWord.ThresholdCondition ρL ρR (Wh 1 p.ε (y0 p w ω) (rp w ω) r)
        (fun i => Vh 1 p.ε (y0 p w ω) (rp w ω) (rp (gL i) ω) r)
        (fun i => Vh 1 p.ε (y0 p w ω) (rp w ω) (rp (gR i) ω) r) := by
    have hrL := (ENNReal.coe_lt_coe.2 hr).trans_le (hUl ω)
    have hord := (hX ω hω).2 r hrL.le |>.1
    have hrI : (r:ℝ)∈Icc 0 (U ω:ℝ) := ⟨r.2,NNReal.coe_le_coe.2 hr.le⟩
    have hin (u : ℝ) (hu : u∈Icc 0 (U ω:ℝ)) := h.inside hω u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 (hUb ω hω))⟩
    have hh := chart_threshold_iff e hε one_pos (hin r hrI) hord
      (fun i => by simpa only [e,wordSplitEquiv_inl,gL,rp] using
        (sin_bb_neg (continuous_rp h.hwc ω) hε hεπ (U ω).2
          (hgap ω hω (eL g0 y i)) hin (hsideL ω hω i) hrI))
      (fun i => by simpa only [e,wordSplitEquiv_inr,gR,rp] using
        (sin_bb_pos (continuous_rp h.hwc ω) hε hεπ (U ω).2
          (hgap ω hω (eR g0 y i)) hin (hsideR ω hω i) hrI))
    have hk' : ¬((X ω).atCut a r).killed := fun he => hrL.ne (((hX ω hω).2 r hrL.le).2.1.1 he)
    intro ht
    apply hk'
    apply hh.1
    exact ht
  have hE := h.isSLEEvolutionUpTo_of_cut (c := 1-a.total) one_ne_zero (by rw [← htotal]; ring)
    hQG hU hUb gL gR (fun i => hgM _) (fun i ω => hgC _ ω)
    (fun i => hgM _) (fun i ω => hgC _ ω) hforce
    (fun ω hω i => hgap ω hω _) (fun ω hω i => hgap ω hω _)
    hsideL hsideR
    (fun ω hω r hr i j hij => horder ω hω r hr (antitone_eL hij))
    (fun ω hω r hr i j hij => horder ω hω r hr (monotone_eR hij))
    (xL := xL) (xR := xR) (fun ω hω i => hVh ω hω _) (fun ω hω i => hVh ω hω _) hLive
  obtain ⟨A,hA,hApos,hAlife⟩ := exists_radial_safeStop hk hXa hXc hG hX (fun ω _ => hB₀ ω) hcap
  let S (ω : Ω) := min (A ω) (S3 p w G cap ω)
  have hS3 : IsStoppingTime F (fun ω => (S3 p w G cap ω:WithTop ℝ≥0)) :=
    isStoppingTime_Sx h.hwm h.hwc hε hεπ hG _ _
  have hS : IsStoppingTime F (fun ω => (S ω:WithTop ℝ≥0)) := by
    simpa only [S,WithTop.coe_min] using hA.min hS3
  have hY4 (ω : Ω) (hω : ω∈G) : y0 p w ω∈Icc (4*p.ε) (2*π-4*p.ε) := by rw [hy0 ω hω]; exact hy
  have hS3pos (ω : Ω) (hω : ω∈G) : 0<S3 p w G cap ω := by
    refine lt_Sx h.hwc hε hεπ hω (half_pos hcap) fun t ht => ?_
    rw [le_antisymm ht bot_le,Yt_zero h.hwc hε hεπ]
    exact ⟨by linarith [(hY4 ω hω).1],by linarith [(hY4 ω hω).2]⟩
  have hS3lt (ω : Ω) (hω : ω∈G) : S3 p w G cap ω<S2 p w G cap ω := by
    refine lt_Sx h.hwc hε hεπ hω ((Sx_le ω).trans_lt (half_lt_self hcap)) fun t ht => ?_
    have hY := Yt_mem_of_le_Sx h.hwc hε hεπ hω (by
      rw [Yt_zero h.hwc hε hεπ]
      exact ⟨by linarith [(hY4 ω hω).1],by linarith [(hY4 ω hω).2]⟩) ht
    exact ⟨by linarith [hY.1],by linarith [hY.2]⟩
  have hSpos (ω : Ω) (hω : ω∈G) : 0<S ω := lt_min (hApos ω).1 (hS3pos ω hω)
  have hSU (ω : Ω) (hω : ω∈G) : S ω<U ω := by
    have hl : (S ω:ℝ≥0∞)<(X ω).life :=
      (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt (hAlife ω hω)
    have hc : S ω<cap := (min_le_right _ _).trans_lt ((Sx_le ω).trans_lt (half_lt_self hcap))
    refine lt_min ((min_le_right _ _).trans_lt (hS3lt ω hω)) ?_
    exact ENNReal.coe_lt_coe.1 (by rw [coe_clippedRadialTime]; exact lt_min hl (ENNReal.coe_lt_coe.2 hc))
  have hStop := h.isStoppingTime_chartCut hS (fun ω hω => (hSU ω hω).le.trans (hUb ω hω))
  let 𝓘 := Zhan.Retarget.timeChangeFilt F h.isStoppingTime_invClk h.invClk_mono
  let T (ω : Ω) := if ω∈G then chartCut p (fun _ => 1) w G S ω else 1
  have hT : IsStoppingTime 𝓘 (fun ω => (T ω:WithTop ℝ≥0)) := by
    intro t
    have hGt := h.measurableSet_G_tc t
    have he : {ω | (T ω:WithTop ℝ≥0)≤t}=(G∩{ω | (chartCut p (fun _ => 1) w G S ω:WithTop ℝ≥0)≤t})∪
        (Gᶜ∩{_ω | (1:ℝ≥0)≤t}) := by
      ext ω
      by_cases hw : ω∈G
      · simp [T,hw]
      · simp only [T,hw,ite_false,Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,false_and,true_and,false_or]
        simpa only [not_false_eq_true,true_and] using (WithTop.coe_le_coe (α := ℝ≥0) (a := t) (b := 1))
    rw [he]
    exact (hGt.inter (hStop t)).union (hGt.compl.inter (MeasurableSet.const _))
  have hTpos (ω : Ω) : 0<T ω := by
    by_cases hω : ω∈G
    · have he := h.clkW_eq_chartCut hω ((hSU ω hω).le.trans (hUb ω hω))
      have hh := (h.clkW_strictMono ω) (hSpos ω hω)
      rw [h.clkW_zero,he] at hh
      simpa only [T,hω,ite_true] using (NNReal.coe_pos.1 hh)
    · simp [T,hω]
  have hTζ : ∀ᵐ ω ∂Q,(T ω:ℝ≥0∞)<(chartCut p (fun _=>1) w G U ω:ℝ≥0∞) := by
    filter_upwards [hQG] with ω hω
    simp only [T,hω,ite_true,ENNReal.coe_lt_coe]
    exact (h.chartCut_lt hω ((hSU ω hω).le.trans (hUb ω hω)) (hUb ω hω)).2 (hSU ω hω)
  have hζpos : ∀ᵐ ω ∂Q,0<(chartCut p (fun _=>1) w G U ω:ℝ≥0∞) :=
    hTζ.mono fun ω hw => (ENNReal.coe_pos.2 (hTpos ω)).trans hw
  have hOrd := local_chordal_ordered hE hζpos
  have htrace := local_chordal_trace_of_good_stop hq hOrd hE
    (fun t => Ito.le_usualAugmentation 𝓘 Q t _ (hT t)) hTpos hTζ
    (local_chordal_goodWord hE hOrd hTpos hTζ)
  refine (ae_of_equiv hQ (htrace.and hQG)).mono fun ω hω T₀ hT₀ hTc hTlife hInside => ?_
  obtain ⟨η,hη⟩ := hω.1
  have hωG := hω.2
  have hT₀S : T₀ < (S2 p w G cap ω:ℝ) := by
    have htcap : T₀.toNNReal<cap := by exact_mod_cast (show (T₀.toNNReal:ℝ)<cap by rwa [Real.coe_toNNReal _ hT₀])
    have hh := lt_Sx (ℓ := 2*p.ε) h.hwc hε hεπ hωG htcap (fun t ht => by
      have ht' : (t:ℝ)≤T₀ := by simpa only [Real.coe_toNNReal _ hT₀] using NNReal.coe_le_coe.2 ht
      have hh := hInside t ⟨t.2,ht'⟩
      change Yt p (continuedRadialDriver q μ X B) t ω∈Icc (4*p.ε) (2*π-4*p.ε) at hh
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩)
    change T₀ < (Sx p (continuedRadialDriver q μ X B) G (2*p.ε) cap ω:ℝ)
    simpa only [Real.coe_toNNReal _ hT₀] using NNReal.coe_lt_coe.2 hh
  have hT₀L : T₀<(clippedRadialTime (X ω) cap:ℝ) := by
    have hh : (T₀.toNNReal:ℝ≥0∞)<(clippedRadialTime (X ω) cap:ℝ≥0∞) := by
      rw [coe_clippedRadialTime]
      exact lt_min hTlife (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hT₀).2 hTc))
    simpa only [Real.coe_toNNReal _ hT₀] using NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hh)
  exact h.canon_of_trace_cut hωG (hUb ω hωG) hη hT₀ (by simpa only [U,NNReal.coe_min] using lt_min hT₀S hT₀L)

end IGBlueprint.Lib.N21_1Pair
