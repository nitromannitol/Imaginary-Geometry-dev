import IGBlueprint.Lib.N28_2FlattenedClosureSide
import IGBlueprint.Lib.N28_2CleanApproachInside
import IGBlueprint.Lib.N28_2ClosureRealCoordinate

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior

/-- The strict side at the actual clean Jordan return is determined
by the charged old-circle clock. The first approach lies inside
the loop, whereas the real late flank and the exterior halfdisk
miss the receiver's whole local arc except on its early real
diameter. -/
theorem actual_closure_side_of_approach {a : PlaneRay} {r₀ u s T : ℝ}
    (hg : a.geometricTo T) (hsT : s≤T) (hru : r₀<u)
    (hc : a.closes u s)
    (hBefore : ∀ v∈Ico r₀ u,a.η v∈jordanIn (a.η '' Icc u s))
    (e : Side) {X : ℝ→ℝ}
    (hXc : ContinuousOn X (Icc u s)) (hXm : StrictMonoOn X (Icc u s))
    (hXu : X u=0) (hXs : X s=fullTurn)
    {ell : ℝ→ℂ} {n : ℤ}
    (hE : ∀ v∈Icc u s,
      ell v=(s:ℂ)+bdLog s (a.inv s) (cis (a.w s+e.sign*X v))-
        ((a.w s+e.sign*X v):ℂ)*Complex.I+(n:ℂ)*(2*Real.pi*Complex.I))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v)
    {A B : Passage} (ha : A.localArc u)
    (hPosA : ∀ v≤s,A.pos v=a.η v)
    (hPosB : ∀ v∈Icc u s,B.pos v=a.η v)
    {F : Flattening} (hF : F.straight A u) :
    ∀ᶠ w in 𝓝[<] s,0<F.height e.opp B w := by
  let G := extendFrom RightHalf (Psi a s)
  let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
  let P := G∘W
  let f := Complex.exp∘P
  let x := fun v=>e.sign*X v
  let y := fun v=>e.sign*(X v-fullTurn)
  have hgs := N30_1PastGeometry.geometricTo_mono hg hsT
  have hf := ((hgs.2.2.2 s le_rfl).2.1).1
  obtain ⟨L,hL,_,hLc,hDiag⟩ := exists_normalized_pairLift_full hf
  obtain ⟨R,hR,_,hfC,hfi,_,hPair,hRead⟩ := actual_closure_sector hgs hc hL hLc hDiag
  obtain ⟨_,hEarly,hLate,_⟩ := closure_real_coordinates hgs hc e hE
  have hsquare : e.sign*e.sign=1 := by cases e <;> norm_num [Side.sign]
  have hfr (v : ℝ) (hv : v∈Icc u s) : f (x v)=a.η v := by
    rw [←hExp v hv,hEarly v hv,exp_deck]
    rfl
  have hfl (v : ℝ) (hv : v∈Icc u s) : f (y v)=a.η v := by
    rw [←hExp v hv,hLate v hv,exp_deck]
    rfl
  obtain ⟨N,hN,hFmono,hFreal⟩ := hF.2.2
  obtain ⟨δ₀,hδ₀,hNB⟩ := Metric.mem_nhds_iff.1 hN
  let ε := min (δ₀/2) (min ((s-u)/4) ((u-r₀)/2))
  have hε : 0<ε := lt_min (half_pos hδ₀) (lt_min (div_pos (sub_pos.2 hc.1) (by norm_num)) (half_pos (sub_pos.2 hru)))
  have hεpast : ε<(u-r₀) := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (sub_pos.2 hru))
  have hεfuture : ε≤(s-u)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεN : ε≤δ₀/2 := min_le_left _ _
  let w₀ := (u+s)/2
  have hw₀ : w₀∈Ioo u s := ⟨by dsimp [w₀];linarith [hc.1],by dsimp [w₀];linarith [hc.1]⟩
  have hεw : u+ε<w₀ := by dsimp [w₀];linarith [hεfuture,hc.1]
  have hu : u∈Icc u s := ⟨le_rfl,hc.1.le⟩
  have hs : s∈Icc u s := ⟨hc.1.le,le_rfl⟩
  have hεI : u+ε∈Icc u s := ⟨by linarith,hεw.le.trans hw₀.2.le⟩
  have hXpos : 0<X (u+ε) := by rw [←hXu];exact hXm hu hεI (lt_add_of_pos_right _ hε)
  have hXtail : 0<fullTurn-X w₀ := by rw [←hXs];exact sub_pos.2 (hXm (Ioo_subset_Icc_self hw₀) hs hw₀.2)
  let r := min (R/2) (min (X (u+ε)/2) ((fullTurn-X w₀)/2))
  have hr : 0<r := lt_min (half_pos hR) (lt_min (half_pos hXpos) (half_pos hXtail))
  have hrR : r<R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrEarly : r<X (u+ε) := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hXpos)
  have hrLate : r<fullTurn-X w₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hXtail)
  let K := closure (halfDisk r)
  have hSub : K⊆closure (halfDisk R) := closure_mono (inter_subset_inter_right _ (ball_subset_ball hrR.le))
  have hNorm : K⊆closedBall 0 r := closure_minimal (fun _ hz=>ball_subset_closedBall hz.2) isClosed_closedBall
  have hPair' : PairLift K f (fun z w=>-(Real.pi/2)+
      extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L) (W z,W w)+expTurn (P z) (P w)) :=
    ⟨hPair.1.mono (fun p hp=>⟨hSub hp.1,hSub hp.2.1,hp.2.2⟩),
      fun z hz w hw hn=>hPair.2 z (hSub hz) w (hSub hw) hn⟩
  have hAvoid (z : ℂ) (hz : z∈K)
      (hSide : 0<z.im ∨ (z.im=0 ∧ z.re∈e.opp.ray)) :
      f z∉A.pos '' Icc (u-ε) (u+ε) := by
    rintro ⟨v,hv,he⟩
    have hvs : v<s := hv.2.trans_lt (hεw.trans hw₀.2)
    rw [hPosA v hvs.le] at he
    rcases hSide with hInt|⟨hReal,hLateRay⟩
    · have hW : W z∈RightHalf := by change 0<(W z).re;simpa [W,Complex.mul_re] using hInt
      have hDom := hf.1.1.2.2.1.mapsTo (show pt (Complex.exp (-W z))∈disc from mem_image_of_mem _ (exp_neg_mem hW).1)
      rw [←hRead z (hSub hz)] at hDom
      rw [←he] at hDom
      exact (connectedComponentIn_subset _ _ hDom) (mem_image_of_mem _ (Or.inr ⟨v,hvs.le,rfl⟩))
    · have hZ : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hReal])
      have hzr : |z.re|≤r := (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 (hNorm hz))
      let c := fullTurn+e.sign*z.re
      have hc1 : X w₀<c := by
        cases e <;> simp [c,Side.opp,Side.ray,Side.sign] at hLateRay ⊢ <;> linarith [(abs_le.1 hzr).1,(abs_le.1 hzr).2]
      have hc2 : c<fullTurn := by cases e <;> simp [c,Side.opp,Side.ray,Side.sign] at hLateRay ⊢ <;> linarith
      obtain ⟨w,hw,hwc⟩ := intermediate_value_Icc hw₀.2.le
        (hXc.mono (Icc_subset_Icc hw₀.1.le le_rfl)) (show c∈Icc (X w₀) (X s) by rw [hXs];exact ⟨hc1.le,hc2.le⟩)
      have hw' : w∈Icc u s := ⟨hw₀.1.le.trans hw.1,hw.2⟩
      have hws : w<s := by
        apply lt_of_le_of_ne hw.2
        intro he';rw [he',hXs] at hwc;linarith
      have hyw : y w=z.re := by dsimp [y,c] at hwc ⊢;rw [hwc];nlinarith [hsquare]
      have hFz : f z=a.η w := by rw [hZ,←hyw,hfl w hw']
      rw [hFz] at he
      by_cases hvu : v<u
      · have hh := hBefore v ⟨by linarith [hv.1,hεpast],hvu⟩
        rw [he] at hh
        exact hh.1 ⟨w,hw',rfl⟩
      · have hEq := hc.2.2.1 ⟨le_of_not_gt hvu,hvs⟩ ⟨hw'.1,hws⟩ he
        linarith [hv.2,hw.1]
  have hFearly (v : ℝ) (hv : v∈Icc u (u+ε)) : v∈N := by
    apply hNB
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hv.1,hv.2,hεN]
  have hEarlyChart (r' : ℝ) (hr' : r'∈Ioo 0 r) : ∃ q d : ℝ,0<d ∧ |q|+d<r' ∧
      (∀ t∈Icc (q-d) (q+d),(F.F (f t)).im=0) ∧
      StrictMonoOn (fun t=>e.sign*(F.F (f t)).re) (Icc (q-d) (q+d)) := by
    let q := e.sign*r'/2
    let d := r'/4
    have hd : 0<d := by dsimp [d];positivity
    have hq : |q|+d<r' := by cases e <;> simp [q,d,Side.sign,abs_of_pos (half_pos hr'.1),abs_of_neg (neg_lt_zero.2 (half_pos hr'.1))] <;> linarith [hr'.1]
    have hPick (t : ℝ) (ht : t∈Icc (q-d) (q+d)) : ∃ v∈Icc u (u+ε),x v=t := by
      have hVal : e.sign*t∈Icc 0 (X (u+ε)) := by
        cases e <;> simp [q,d,Side.sign] at ht ⊢ <;> constructor <;> linarith [ht.1,ht.2,hr'.1,hr'.2,hrEarly]
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hεI.1
        (hXc.mono (Icc_subset_Icc le_rfl hεI.2)) (by rw [hXu];exact hVal)
      refine ⟨v,hv,?_⟩
      dsimp [x];rw [he];nlinarith [hsquare]
    refine ⟨q,d,hd,hq,?_,?_⟩
    · intro t ht
      obtain ⟨v,hv,htv⟩ := hPick t ht
      rw [←htv,hfr v (Icc_subset_Icc le_rfl hεI.2 hv),←hPosA v (hv.2.trans hεI.2)]
      exact hFreal v (hFearly v hv)
    · intro t ht v hv htv
      obtain ⟨b,hb,hbt⟩ := hPick t ht
      obtain ⟨c,hc',hcv⟩ := hPick v hv
      rw [←hbt,←hcv,hfr b (Icc_subset_Icc le_rfl hεI.2 hb),
        hfr c (Icc_subset_Icc le_rfl hεI.2 hc'),←hPosA b (hb.2.trans hεI.2),←hPosA c (hc'.2.trans hεI.2)]
      have hbt' : X b=e.sign*t := by dsimp [x] at hbt;nlinarith [hsquare]
      have hcv' : X c=e.sign*v := by dsimp [x] at hcv;nlinarith [hsquare]
      cases e
      · have hcb : c<b := (hXm.lt_iff_lt (Icc_subset_Icc le_rfl hεI.2 hc') (Icc_subset_Icc le_rfl hεI.2 hb)).1 (by simp [Side.sign] at hbt' hcv';linarith)
        simpa [Side.sign] using hFmono (hFearly c hc') (hFearly b hb) hcb
      · have hbc : b<c := (hXm.lt_iff_lt (Icc_subset_Icc le_rfl hεI.2 hb) (Icc_subset_Icc le_rfl hεI.2 hc')).1 (by simp [Side.sign] at hbt' hcv';linarith)
        simpa [Side.sign] using hFmono (hFearly b hb) (hFearly c hc') hbc
  obtain ⟨_,_,_,_,hy,_,hLateRead⟩ := closure_sector_arms hc.1 hr e hXc hXm hXu hXs
  have hLateRead' : ∀ᶠ w in 𝓝[<] s,y w∈e.opp.ray ∧ f (y w)=B.pos w := by
    filter_upwards [hLateRead] with w hw
    exact ⟨hw.2.1,(hfl w (Ioo_subset_Icc_self hw.1)).trans (hPosB w (Ioo_subset_Icc_self hw.1)).symm⟩
  have h0 : f 0=A.pos u := by
    have h := hfr u hu
    rw [show x u=0 by simp [x,hXu],Complex.ofReal_zero] at h
    rw [h,hPosA u hc.1.le]
  exact flattened_closure_side ha hF hr (hfC.mono hSub) (hfi.mono hSub) hPair' h0 e hε
    hAvoid hEarlyChart hy hLateRead'


/-- Specialization to the whole clean incoming history. -/
theorem actual_closure_side {a : PlaneRay} {r₀ u s T : ℝ}
    (hg : a.geometricTo T) (hsT : s≤T) (hru : r₀<u)
    (hc : a.closes u s) (hD : Disjoint (a.η '' Icc u s) (a.trace r₀))
    (hI : InjOn a.η (Icc r₀ u))
    (hLoop : Disjoint (a.η '' Ioo u s) (a.trace u))
    (e : Side) {X : ℝ→ℝ}
    (hXc : ContinuousOn X (Icc u s)) (hXm : StrictMonoOn X (Icc u s))
    (hXu : X u=0) (hXs : X s=fullTurn)
    {ell : ℝ→ℂ} {n : ℤ}
    (hE : ∀ v∈Icc u s,
      ell v=(s:ℂ)+bdLog s (a.inv s) (cis (a.w s+e.sign*X v))-
        ((a.w s+e.sign*X v):ℂ)*Complex.I+(n:ℂ)*(2*Real.pi*Complex.I))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v)
    {A B : Passage} (ha : A.localArc u)
    (hPosA : ∀ v≤s,A.pos v=a.η v)
    (hPosB : ∀ v∈Icc u s,B.pos v=a.η v)
    {F : Flattening} (hF : F.straight A u) :
    ∀ᶠ w in 𝓝[<] s,0<F.height e.opp B w := by
  exact actual_closure_side_of_approach hg hsT hru hc
    (fun v hv=>clean_approach_inside hg hsT hru hc hD hI hLoop v hv.2)
    e hXc hXm hXu hXs hE hExp ha hPosA hPosB hF

end IGBlueprint.Lib.N28_2
