import IGBlueprint.Lib.N27_5CoverCanonicalArc
import IGBlueprint.Lib.N27_5FreshCover
import IGBlueprint.Lib.N27_5ActualPassage
import IGBlueprint.Lib.N27_5LocalMatch

/-! Recover the genuinely live matched portion of an ordinary helper
from its successful compact-exit coverage test. The helper's whole
earlier history, including the original seed, is used to establish
freshness on the open interior of that portion. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval Real Classical

namespace IGBlueprint.Lib.N27_5CoverActualRead
open N27_5CoverEvent N27_5CoverRawRead N27_5CoverCanonicalArc
open N27_5LiveHistory N27_5SampleLiveLog N27_5ActualPassage N27_5PieceClock
open N30_1PrefixParts N4_3Rep

/-- The actual physical stopped front has its raw exponential-clock
representative. Its strictly positive parameters read the original
live marked history, not a newly chosen path. -/
theorem physical_prefix_raw {U : Window} {z : ℂ} {γ : Ray}
    (hL : LiveLogGood (around U z) γ) (hH : LiveHistoryGood (around U z) γ)
    (p : Seed) (θ : ℝ) (j : ℤ) {T : ℝ} (hT : Ray.live (around U z) γ T) :
    ∃ P : RawCurve,Ray.front U z γ T=Curve.ofRaw P ∧ P 0=pt z ∧
      (∀ q : unitInterval,0<(q:ℝ)→P q=pt ((Passage.fromRay U z γ p θ j).pos (T+Real.log q))) ∧
      ∀ t≤T,Ray.live (around U z) γ t := by
  let e := Ray.atClock (around U z) γ T
  let η (u : ℝ) := e.η u+z
  let A := Passage.fromRay U z γ p θ j
  obtain ⟨hc,h0,hC⟩ := hH T hT
  have hηc : ContinuousOn η (Iic T) := (hc.add continuous_const).continuousOn
  have hη0 : Tendsto η atBot (𝓝 z) := by simpa [η] using h0.add tendsto_const_nhds (c:=z)
  let P := prefixRaw η z T hηc hη0
  let P₀ := prefixRaw e.η 0 T hc.continuousOn h0
  have hPos (t : ℝ) (ht : t≤T) : A.pos t=η t := by
    change (Passage.fromRay U z γ p θ j).pos t=e.η t+z
    rw [pos_eq_atPoint hL p θ j (hC t ht).1]
    unfold Ray.atPoint
    rw [(hC t ht).2]
    change e.η (min t t)+z=e.η t+z
    rw [min_self]
  refine ⟨P,?_,by simp [P,prefixRaw,prefixParam],?_,fun t ht=>(hC t ht).1⟩
  · have hpre : e.prefixTo T=Curve.ofRaw P₀ := N17_2Chart.ofFun_eq fun r=>rfl
    change (e.prefixTo T).map (translate z)=_
    rw [hpre,N17_2Chart.map_ofRaw isCompact_univ (fun _=>mem_univ _)
      (Homeomorph.addRight z).onePointCongr.continuous.continuousOn]
    congr 1
    ext u
    change translate z (pt (prefixParam e.η 0 T u))=pt (prefixParam η z T u)
    by_cases h : (u:ℝ)≤0
    · simp [prefixParam,h,translate,atInfinity,pt]
    · simp [prefixParam,h,η,translate,atInfinity,pt]
  · intro q hq
    change pt (prefixParam η z T q)=_
    rw [prefixParam,if_neg hq.not_ge,hPos _ (by linarith [Real.log_nonpos q.2.1 q.2.2])]

/-- The exponential-clock matched portion of a successful compact
exit has an ordinary live simple interval with the identical
directed target. Every interior visit is fresh. -/
theorem covers_actual_read {U : Window} {z : ℂ} {γ : Ray}
    (hL : LiveLogGood (around U z) γ) (hH : LiveHistoryGood (around U z) γ)
    (p : Seed) (θ : ℝ) (j : ℤ) {T : ℝ} (hT : Ray.live (around U z) γ T)
    {J : Curve} (hCover : Covers (Ray.front U z γ T,J)) :
    let a := Passage.fromRay U z γ p θ j
    ∃ s t,s<t ∧ t<T ∧ Icc s t⊆a.I ∧
      ContinuousOn a.pos (Icc s t) ∧ InjOn a.pos (Icc s t) ∧
      a.piece s t=J ∧ ∀ r∈Ioo s t,a.fresh r := by
  let a := Passage.fromRay U z γ p θ j
  obtain ⟨P,hP,hP0,hRead,hLive⟩ := physical_prefix_raw hL hH p θ j hT
  have hCover' : Covers (Curve.ofRaw P,J) := hP ▸ hCover
  obtain ⟨hLen,x,y,hx,hxy,hy,hX,hY,hxStart,hyFinish,hBefore,hPart⟩ := covers_raw_read hCover'
  let s := T+Real.log x
  let t := T+Real.log y
  have hst : s<t := add_lt_add_left (Real.strictMonoOn_log hx (hx.trans hxy) hxy) T
  have htT : t<T := by dsimp [t];linarith [Real.log_neg (hx.trans hxy) hy]
  have hI : Icc s t⊆a.I := fun r hr=>hLive r (hr.2.trans htT.le)
  have hc : ContinuousOn a.pos (Icc s t) := by
    have hd : Continuous (deck j) := by unfold deck;fun_prop
    exact ((Complex.continuous_exp.comp_continuousOn (hd.comp_continuousOn hL.2.2.1)).add continuousOn_const).mono hI
  let E (r : ℝ) : unitInterval := projIcc 0 1 zero_le_one (Real.exp (r-T))
  have hExp (r : ℝ) (hr : r≤T) : (E r:ℝ)=Real.exp (r-T) := by
    unfold E
    rw [projIcc_of_mem _ ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.2 (sub_nonpos.2 hr)⟩]
  have hEs : E s=x := by
    apply Subtype.ext
    rw [hExp s (hst.le.trans htT.le)]
    dsimp [s]
    rw [show T+Real.log (x:ℝ)-T=Real.log (x:ℝ) by ring,Real.exp_log hx]
  have hEt : E t=y := by
    apply Subtype.ext
    rw [hExp t htT.le]
    dsimp [t]
    rw [show T+Real.log (y:ℝ)-T=Real.log (y:ℝ) by ring,Real.exp_log (hx.trans hxy)]
  have hEm : MonotoneOn E (Iic T) := by
    intro r hr w hw hrw
    change (E r:ℝ)≤(E w:ℝ)
    rw [hExp r hr,hExp w hw]
    exact Real.exp_le_exp.2 (sub_le_sub_right hrw _)
  have hER (r : ℝ) (hr : r≤T) : P (E r)=pt (a.pos r) := by
    have hPos : 0<(E r:ℝ) := by rw [hExp r hr];exact Real.exp_pos _
    rw [hRead _ hPos,hExp r hr,Real.log_exp,show T+(r-T)=r by ring]
  have hInj : InjOn a.pos (Icc s t) := by
    intro r hr w hw he
    have hNo (r w : ℝ) (hr : r∈Icc s t) (hw : w∈Icc s t) (hrw : r<w)
        (he : a.pos r=a.pos w) : False := by
      have hrT := hr.2.trans htT.le
      have hwT := hw.2.trans htT.le
      have hxr : x≤E r := hEs ▸ hEm (hst.le.trans htT.le) hrT hr.1
      have hwy : E w≤y := hEt ▸ hEm hwT htT.le hw.2
      have hRaw : P (E r)=P (E w) := by rw [hER r hrT,hER w hwT,he]
      have hPause := raw_pause_of_match_eq hCover' hLen hX hY hxr (hEm hrT hwT hrw.le) hwy hRaw
      obtain ⟨d,hd,_,_,hi,_⟩ := localArc_of_liveLog hL p θ j (hLive r hrT)
      let v := r+min (d/2) ((w-r)/2)
      have hv : r<v := by dsimp [v];have h := lt_min (half_pos hd) (half_pos (sub_pos.2 hrw));linarith
      have hvw : v≤w := by dsimp [v];linarith [min_le_right (d/2) ((w-r)/2)]
      have hvD : v∈Icc (r-d) (r+d) :=
        ⟨by linarith,by dsimp [v];linarith [min_le_left (d/2) ((w-r)/2)]⟩
      have hvT := hvw.trans hwT
      have h := hPause (E v) (hEm hrT hvT hv.le) (hEm hvT hwT hvw)
      rw [hER v hvT,hER r hrT] at h
      exact hv.ne' (hi hvD ⟨by linarith,by linarith⟩ (OnePoint.coe_injective h))
    rcases lt_trichotomy r w with hlt|heq|hgt
    · exact (hNo r w hr hw hlt he).elim
    · exact heq
    · exact (hNo w r hw hr hgt he.symm).elim
  have hPiece : a.piece s t=J := by
    let R (q : ℝ) := T+Real.log ((x:ℝ)+((y:ℝ)-(x:ℝ))*q)
    have hPos (q : ℝ) (hq : q∈unitInterval) : 0<(x:ℝ)+((y:ℝ)-(x:ℝ))*q :=
      add_pos_of_pos_of_nonneg hx (mul_nonneg (sub_nonneg.2 hxy.le) hq.1)
    have hRc : ContinuousOn R unitInterval :=
      continuousOn_const.add (Real.continuousOn_log.comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun q hq=>(hPos q hq).ne'))
    have hRm : StrictMonoOn R unitInterval := by
      intro q hq w hw he
      exact add_lt_add_left (Real.strictMonoOn_log (hPos q hq) (hPos w hw)
        (add_lt_add_left (mul_lt_mul_of_pos_left he (sub_pos.2 hxy)) _)) _
    have hR0 : R 0=s := by simp [R,s]
    have hR1 : R 1=t := by simp [R,t] <;> ring
    obtain ⟨F,hF⟩ := N27_5CarryPieces.normalize_clock zero_lt_one hRc hRm
    let Q := rawPiece a s t hst.le hc
    let B (q : unitInterval) : unitInterval :=
      ⟨(x:ℝ)+((y:ℝ)-(x:ℝ))*q,StrongMarkov.affine_mem x.2 y.2 hxy.le q.2⟩
    let L : RawCurve := ⟨P∘B,P.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩
    have hLQ : matchCost L Q=0 := N1_2.matchCost_eq_zero_of F fun q=>by
      have he := hF q
      simp only [sub_zero,one_mul,zero_add,hR0,hR1] at he
      change P (B q)=pt (a.pos (s+(t-s)*(F q:ℝ)))
      rw [hRead _ (hPos q q.2),←he]
      rfl
    have hLJ : Curve.ofRaw L=J := by
      rw [←hPart]
      symm
      apply N17_2Chart.ofFun_eq
      intro q
      change P (B q)=P (projIcc 0 1 zero_le_one _)
      congr 1
      exact Subtype.ext (by rw [projIcc_of_mem _ (B q).2])
    rw [←rawPiece_eq _ _ _ hst.le hc,←hLJ]
    exact (Quot.sound hLQ).symm
  refine ⟨s,t,hst,htT,hI,hc,hInj,hPiece,?_⟩
  intro r hr
  have hrI := Ioo_subset_Icc_self hr
  have hpJ : pt (a.pos r)∈J.trace := by
    rw [←hPiece,←rawPiece_eq a s t hst.le hc,N15_3G1Cut.trace_ofRaw]
    let q : unitInterval := ⟨(r-s)/(t-s),div_nonneg (sub_nonneg.2 hr.1.le) (sub_nonneg.2 hst.le),
      (div_le_one (sub_pos.2 hst)).2 (sub_le_sub_right hr.2.le s)⟩
    refine ⟨q,?_⟩
    change pt (a.pos (s+(t-s)*((r-s)/(t-s))))=pt (a.pos r)
    congr 2
    field_simp [sub_ne_zero.2 hst.ne']
    <;> ring
  apply N27_5LocalMatch.fresh_inside_match hr hI hc hInj
    (localArc_of_liveLog hL p θ j (hI hrI))
  rw [earlier_eq_marked_trace hL hH p θ j (hLive s (hst.le.trans htT.le))]
  rintro ⟨v,hv,he⟩
  rcases hv with rfl|⟨w,hw,rfl⟩
  · have he' : z=a.pos r := by simpa using he
    apply hBefore 0 hx
    rw [hP0,he']
    exact hpJ
  · have hPos := pos_eq_atPoint hL p θ j (hLive w (hw.trans (hst.le.trans htT.le)))
    unfold Ray.atPoint at hPos
    obtain ⟨_,_,hCons⟩ := hH s (hLive s (hst.le.trans htT.le))
    rw [(hCons w hw).2] at hPos
    change a.pos w=(Ray.atClock (around U z) γ s).η (min w w)+z at hPos
    rw [min_self] at hPos
    have hEq : a.pos w=a.pos r := hPos.trans he
    rcases hw.lt_or_eq with hws|hws
    · have hEw : E w<x := by
        change (E w:ℝ)<(x:ℝ)
        rw [hExp w (hw.trans (hst.le.trans htT.le)),←hEs,hExp s (hst.le.trans htT.le)]
        exact Real.exp_lt_exp.2 (sub_lt_sub_right hws T)
      apply hBefore (E w) hEw
      rw [hER w (hw.trans (hst.le.trans htT.le)),hEq]
      exact hpJ
    · exact hr.1.ne (hInj ⟨le_rfl,hst.le⟩ hrI (hws ▸ hEq))

end IGBlueprint.Lib.N27_5CoverActualRead

#print axioms IGBlueprint.Lib.N27_5CoverActualRead.physical_prefix_raw
#print axioms IGBlueprint.Lib.N27_5CoverActualRead.covers_actual_read
