import IGBlueprint.Lib.N27_5CoverClock
import IGBlueprint.Lib.N27_5PieceClock
import IGBlueprint.Lib.N27_5LiveHistory
import IGBlueprint.Lib.N27_5FreshDisks
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.S27Arrival

/-! The actual compact prefix of a recruited helper covers every
interior portion of its fresh matched interval. Earlier history can
have self-contacts. Freshness of the matched visits ensures that the
canonical first hits are the correct endpoints of the directed arc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval Real Classical

namespace IGBlueprint.Lib.N27_5FreshCover
open N27_5CoverClock N27_5CoverEvent N27_5PieceClock N27_5LiveHistory
open N27_5SampleLiveLog N27_5FreshDisks N30_1PrefixParts

/-- A compact interval all of whose visits are fresh is a continuous
injective arc. This uses the whole earlier history in the frozen
freshness test. -/
theorem freshInterval_geometry {a : Passage} {s t : ℝ} (h : a.freshInterval s t) :
    ContinuousOn a.pos (Icc s t) ∧ InjOn a.pos (Icc s t) := by
  refine ⟨?_,?_⟩
  · intro u hu
    obtain ⟨d,hd,_,hc,_,_⟩ := (h.2.2 u hu).1
    exact ((hc u ⟨by linarith,by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  · intro u hu v hv he
    rcases lt_trichotomy u v with hl|heq|hl
    · exact False.elim (notMem_earlier (h.2.2 v hv) hl
        (he ▸ subset_closure (mem_image_of_mem _ ⟨h.2.1 hu,le_rfl⟩)))
    · exact heq
    · exact False.elim (notMem_earlier (h.2.2 u hu) hl
        (he.symm ▸ subset_closure (mem_image_of_mem _ ⟨h.2.1 hv,le_rfl⟩)))

/-- Read a fresh compact piece of the actual helper after its merger
and strictly before its later cutoff. This is the exact stopped
physical curve, with the original seed and all earlier visits. -/
theorem covers_actual_prefix {U : Window} {z : ℂ} {γ : Ray}
    (hL : LiveLogGood (around U z) γ) (hH : LiveHistoryGood (around U z) γ)
    (p : Seed) (θ : ℝ) (j : ℤ) {s t T : ℝ}
    (hst : s<t) (htT : t<T)
    (hTI : Ray.live (around U z) γ T)
    (hFresh : (Passage.fromRay U z γ p θ j).freshInterval s t)
    (hLast : (Passage.fromRay U z γ p θ j).pos T≠(Passage.fromRay U z γ p θ j).pos t) :
    Covers (Ray.front U z γ T,(Passage.fromRay U z γ p θ j).piece s t) := by
  let A := Passage.fromRay U z γ p θ j
  let V := around U z
  let e := Ray.atClock V γ T
  obtain ⟨hc,h0,hC⟩ := hH T hTI
  let η (u : ℝ) := e.η u+z
  have hηc : ContinuousOn η (Iic T) := (hc.add continuous_const).continuousOn
  have hη0 : Tendsto η atBot (𝓝 z) := by simpa [η] using h0.add tendsto_const_nhds (c:=z)
  let P := prefixRaw η z T hηc hη0
  let P₀ := prefixRaw e.η 0 T hc.continuousOn h0
  have hActual : Ray.front U z γ T=Curve.ofRaw P := by
    have hpre : e.prefixTo T=Curve.ofRaw P₀ := (N17_2Chart.ofFun_eq fun r=>rfl)
    change (e.prefixTo T).map (translate z)=_
    rw [hpre,N17_2Chart.map_ofRaw isCompact_univ (fun _=>mem_univ _)
      (Homeomorph.addRight z).onePointCongr.continuous.continuousOn]
    congr 1
    ext u
    change translate z (pt (prefixParam e.η 0 T u))=pt (prefixParam η z T u)
    by_cases h : (u:ℝ)≤0
    · simp [prefixParam,h,translate,atInfinity,pt]
    · simp [prefixParam,h,η,translate,atInfinity,pt]
  have hPos (r : ℝ) (hr : r≤T) : A.pos r=η r := by
    change (Passage.fromRay U z γ p θ j).pos r=e.η r+z
    rw [pos_eq_atPoint hL p θ j (hC r hr).1]
    unfold Ray.atPoint
    rw [(hC r hr).2]
    change e.η (min r r)+z=e.η r+z
    rw [min_self]
  have hNeSeed (r : ℝ) : A.pos r≠z := by
    change Complex.exp (deck j (Ray.logPath V γ r))+z≠z
    exact fun h=>Complex.exp_ne_zero _ (add_right_cancel (h.trans (zero_add z).symm))
  have hgeom := freshInterval_geometry hFresh
  let Q := rawPiece A s t hst.le hgeom.1
  let J := A.piece s t
  have hJ : Curve.ofRaw Q=J := rawPiece_eq _ _ _ _ _
  have hJS : J.Simple := hJ ▸ N4_5B.simple_ofRaw
    (rawPiece_injective hst hgeom.1 hgeom.2)
  have hJtrace : J.trace=pt '' (A.pos '' Icc s t) := by
    rw [←hJ,N15_3G1Cut.trace_ofRaw]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact ⟨A.pos (s+(t-s)*x),⟨_,⟨by nlinarith [x.2.1],by nlinarith [x.2.2]⟩,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
      let x : unitInterval := ⟨(r-s)/(t-s),div_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hst.le),
        (div_le_one (sub_pos.2 hst)).2 (sub_le_sub_right hr.2 s)⟩
      refine ⟨x,?_⟩
      change pt (A.pos (s+(t-s)*((r-s)/(t-s))))=pt (A.pos r)
      congr 2
      field_simp [sub_ne_zero.2 hst.ne'] <;> ring
  let a : unitInterval := ⟨Real.exp (s-T),(Real.exp_pos _).le,Real.exp_le_one_iff.2 (by linarith)⟩
  let b : unitInterval := ⟨Real.exp (t-T),(Real.exp_pos _).le,Real.exp_le_one_iff.2 (by linarith)⟩
  have hab : a<b := Real.exp_lt_exp.2 (sub_lt_sub_right hst T)
  have hpa : P a=pt (A.pos s) := by
    change pt (prefixParam η z T (Real.exp (s-T)))=_
    rw [prefixParam,if_neg (Real.exp_pos _).not_ge,Real.log_exp]
    rw [show T+(s-T)=s by ring,hPos s (hst.trans htT).le]
  have hpb : P b=pt (A.pos t) := by
    change pt (prefixParam η z T (Real.exp (t-T)))=_
    rw [prefixParam,if_neg (Real.exp_pos _).not_ge,Real.log_exp]
    rw [show T+(t-T)=t by ring,hPos t htT.le]
  have hP0 : P 0=pt z := by simp [P,prefixRaw,prefixParam]
  have hP1 : P 1=pt (A.pos T) := by
    change pt (prefixParam η z T 1)=_
    rw [prefixParam,if_neg (show ¬(1:ℝ)≤0 by norm_num),Real.log_one,add_zero,hPos T le_rfl]
  have hStart : J.start=pt (A.pos s) := by
    rw [←hJ]
    have h := N4_5B.run_Phi (rawPiece_injective hst hgeom.1 hgeom.2) 0
    rw [Phi_zero Q (N4_5B.clock_pos (rawPiece_injective hst hgeom.1 hgeom.2))] at h
    simpa [J,Curve.start,Q,rawPiece] using h
  have hFinish : J.finish=pt (A.pos t) := by
    rw [←hJ]
    have h := N4_5B.run_Phi (rawPiece_injective hst hgeom.1 hgeom.2) 1
    rw [Phi_one Q (N4_5B.clock_pos (rawPiece_injective hst hgeom.1 hgeom.2))] at h
    change (Curve.ofRaw Q).finish=pt (A.pos t) at ⊢
    change (Curve.ofRaw Q).run 1=pt (A.pos (s+(t-s)*1)) at h
    simpa [Curve.finish] using h
  have hClock (x : unitInterval) (hx : 0<(x:ℝ)) : P x=pt (A.pos (T+Real.log x)) := by
    change pt (prefixParam η z T x)=_
    rw [prefixParam,if_neg hx.not_ge,hPos _ (by linarith [Real.log_nonpos x.2.1 x.2.2])]
  have hAvoid (r v : ℝ) (hrv : r<v) (hv : v∈Icc s t) : A.pos r≠A.pos v := by
    intro h
    exact notMem_earlier (hFresh.2.2 v hv) hrv
      (h ▸ subset_closure (mem_image_of_mem _ ⟨(hC r (hrv.le.trans (hv.2.trans htT.le))).1,le_rfl⟩))
  have hEarly : ∀ x<a,P x∉J.trace := by
    intro x hx he
    rw [hJtrace] at he
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := he
    by_cases hx0 : (x:ℝ)=0
    · have hx' : x=0 := Subtype.ext hx0
      rw [hx',hP0] at he
      exact hNeSeed v (OnePoint.coe_injective he)
    · have hx' : 0<(x:ℝ) := lt_of_le_of_ne x.2.1 hx0.symm
      rw [hClock x hx'] at he
      have hlog := Real.strictMonoOn_log hx' (Real.exp_pos (s-T)) hx
      rw [Real.log_exp] at hlog
      exact hAvoid _ v (by linarith [hv.1]) hv (OnePoint.coe_injective he).symm
  have hEarlierFinish : ∀ x<b,P x≠J.finish := by
    intro x hx he
    rw [hFinish] at he
    by_cases hx0 : (x:ℝ)=0
    · rw [show x=0 from Subtype.ext hx0,hP0] at he
      exact hNeSeed t (OnePoint.coe_injective he).symm
    · have hx' : 0<(x:ℝ) := lt_of_le_of_ne x.2.1 hx0.symm
      rw [hClock x hx'] at he
      have hlog := Real.strictMonoOn_log hx' (Real.exp_pos (t-T)) hx
      rw [Real.log_exp] at hlog
      exact hAvoid _ t (by linarith) ⟨hst.le,le_rfl⟩ (OnePoint.coe_injective he)
  have hAB : P a≠P b := by
    rw [hpa,hpb]
    exact fun h=>hAvoid s t hst ⟨hst.le,le_rfl⟩ (OnePoint.coe_injective h)
  have hLen : 0<Curve.clock P 1 := by
    rcases (clock_nonneg P 1).lt_or_eq with h|h
    · exact h
    · exact (hAB ((N6_2.const_of_clock_one h.symm a).trans (N6_2.const_of_clock_one h.symm b).symm)).elim
  -- On the strictly positive subinterval the logarithmic capacity
  -- parameter is an increasing change of the two normalized clocks.
  let R (x : ℝ) := T+Real.log ((a:ℝ)+((b:ℝ)-(a:ℝ))*x)
  have hArg (x : ℝ) (hx : x∈unitInterval) : 0<(a:ℝ)+((b:ℝ)-(a:ℝ))*x :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (sub_nonneg.2 hab.le) hx.1)
  have hRc : ContinuousOn R unitInterval := by
    exact continuousOn_const.add (Real.continuousOn_log.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun x hx=>(hArg x hx).ne'))
  have hRm : StrictMonoOn R unitInterval := by
    intro x hx y hy hxy
    apply add_lt_add_left
    exact Real.strictMonoOn_log (hArg x hx) (hArg y hy)
      (add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.2 hab)) _)
  have hR0 : R 0=s := by simp [R,a] <;> ring
  have hR1 : R 1=t := by simp [R,b] <;> ring
  obtain ⟨E,hE⟩ := N27_5CarryPieces.normalize_clock zero_lt_one hRc hRm
  have hPart : Curve.ofFun (fun x=>P (projIcc 0 1 zero_le_one ((a:ℝ)+((b:ℝ)-(a:ℝ))*x)))=J := by
    let B (x : unitInterval) : unitInterval :=
      ⟨(a:ℝ)+((b:ℝ)-(a:ℝ))*x,affine_mem a.2 b.2 hab.le x.2⟩
    let L : RawCurve := ⟨P∘B,P.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩
    have hLQ : matchCost L Q=0 := N1_2.matchCost_eq_zero_of E fun x=>by
      have h := hE x
      simp only [sub_zero,one_mul,zero_add,hR0,hR1] at h
      change P (B x)=pt (A.pos (s+(t-s)*(E x:ℝ)))
      rw [hClock (B x) (hArg x x.2),←h] <;> rfl
    rw [←hJ,show Curve.ofFun (fun x=>P (projIcc 0 1 zero_le_one ((a:ℝ)+((b:ℝ)-(a:ℝ))*x)))=Curve.ofRaw L by
      apply N17_2Chart.ofFun_eq
      intro x
      change P (B x)=P (projIcc 0 1 zero_le_one _)
      congr 1
      apply Subtype.ext
      rw [projIcc_of_mem _ (B x).2]]
    exact Quot.sound hLQ
  rw [hActual]
  exact covers_of_raw_interval hLen hab hJS (hpa.trans hStart.symm) (hpb.trans hFinish.symm) hAB
    (by rw [hP0,hpa];exact fun h=>hNeSeed s (OnePoint.coe_injective h).symm)
    (by rw [hP1,hpb];exact fun h=>hLast (OnePoint.coe_injective h))
    hEarly hEarlierFinish hPart

end IGBlueprint.Lib.N27_5FreshCover

#print axioms IGBlueprint.Lib.N27_5FreshCover.freshInterval_geometry
#print axioms IGBlueprint.Lib.N27_5FreshCover.covers_actual_prefix
