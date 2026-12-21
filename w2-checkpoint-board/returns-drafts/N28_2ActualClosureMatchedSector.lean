import IGBlueprint.Lib.N28_2ClosureRealCoordinate
import IGBlueprint.Lib.N28_2ClosureSignedGap
import IGBlueprint.S27Secant

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5AccessSecantLimit

/-- Both actual marked visits at a Jordan return realize one
conformal sector, and subtracting its real secant lift leaves the
same carried correction on both flanks. The old-circle normalized
log secant integer and the common marked deck are retained
through the comparison. -/
theorem actual_closure_matched_sector {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (e : Side)
    {X : ℝ→ℝ} (hXc : ContinuousOn X (Icc u s)) (hXm : StrictMonoOn X (Icc u s))
    (hXu : X u=0) (hXs : X s=fullTurn)
    {ell : ℝ→ℂ} {n j : ℤ}
    (hE : ∀ v∈Icc u s,
      ell v=(s:ℂ)+bdLog s (a.inv s) (cis (a.w s+e.sign*X v))-
        ((a.w s+e.sign*X v):ℂ)*Complex.I+(n:ℂ)*(2*Real.pi*Complex.I))
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z)
    {A : ℝ→ℝ→ℝ}
    (hA : let W := fun v=>-((a.w s+e.sign*X v):ℂ)*Complex.I
      let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
      ∀ v∈Icc u s,∀ w∈Icc u s,v<w→
        A v w=-(e.sign)*Real.pi/2+B (W v,W w)+j*fullTurn)
    {a₀ b₀ : Passage} {i m : ℤ}
    (hMark : deck i (ell u)=deck m (ell s))
    (hPosA : ∀ v∈Icc u s,a₀.pos v=Complex.exp (deck i (ell v)))
    (hPosB : ∀ v∈Icc u s,b₀.pos v=Complex.exp (deck m (ell v)))
    (hArgA : ∀ v∈Icc u s,∀ w∈Icc u s,v<w→
      a₀.arg v w=A v w+expTurn (deck i (ell v)) (deck i (ell w)))
    (hArgB : ∀ v∈Icc u s,∀ w∈Icc u s,v<w→
      b₀.arg v w=A v w+expTurn (deck m (ell v)) (deck m (ell w))) :
    ∃ V : Sector,∃ x y : ℝ→ℝ,V.realizes e.opp a₀ b₀ u s x y ∧
      ∀ᶠ v in 𝓝[>] u,∀ᶠ w in 𝓝[<] s,
        b₀.arg w s-V.turn (y w) 0=a₀.arg u v-V.turn 0 (x v) := by
  let G := extendFrom RightHalf (Psi a s)
  let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
  let P := G∘W
  let F := Complex.exp∘P
  let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
  let T := fun z w=>-(Real.pi/2)+B (W z,W w)+expTurn (P z) (P w)
  let k : ℤ := if e=Side.left then 1 else -1
  let x := fun v=>e.sign*X v
  let y := fun v=>e.sign*(X v-fullTurn)
  obtain ⟨r,hr,_,hFc,hFi,hFd,hT,hFRead⟩ := actual_closure_sector hg hc hL hLc hDiag
  obtain ⟨hx,hy,h0,hxt,hyt,hxR,hyR⟩ := closure_sector_arms hc.1 hr e hXc hXm hXu hXs
  obtain ⟨_,hEarly,hLate,hShift⟩ := closure_real_coordinates hg hc e hE
  have hu : u∈Icc u s := ⟨le_rfl,hc.1.le⟩
  have hs : s∈Icc u s := ⟨hc.1.le,le_rfl⟩
  obtain ⟨hDeck,hMarkA,hMarkB⟩ := marked_closure_deck_read hu hs hx hy hEarly hLate hMark
  let V : Sector := ⟨r,F,T⟩
  have har (v : ℝ) (hv : v∈Icc u s) : F (x v)=a₀.pos v := by
    rw [hPosA v hv,hMarkA v hv,exp_deck]
    rfl
  have hbr (v : ℝ) (hv : v∈Icc u s) : F (y v)=b₀.pos v := by
    rw [hPosB v hv,hMarkB v hv,exp_deck]
    rfl
  have hOpp : e.opp.opp=e := by cases e <;> rfl
  refine ⟨V,x,y,?_,?_⟩
  · refine ⟨hr,hFc,hFi,hFd,hT,?_,?_,hxt,hyt,?_,?_⟩
    · simpa [V,hx] using har u hu
    · simpa [V,hy] using hbr s hs
    · filter_upwards [hxR] with v hv
      exact ⟨by rwa [hOpp],har v (Ioo_subset_Icc_self hv.1)⟩
    · filter_upwards [hyR] with v hv
      exact ⟨hv.2.1,hbr v (Ioo_subset_Icc_self hv.1)⟩
  filter_upwards [hxR] with v hv
  filter_upwards [hyR] with w hw
  have hv' := Ioo_subset_Icc_self hv.1
  have hw' := Ioo_subset_Icc_self hw.1
  have hvv : v∈Ioo u s := hv.1
  have hww : w∈Ioo u s := hw.1
  have hWre (t : ℝ) : (W t).re=0 := by simp [W,Complex.mul_re]
  have hwy : (y w:ℂ)≠(y s:ℂ) := by
    intro he
    have hn : X w=fullTurn := by
      have h := Complex.ofReal_injective he
      rw [hy] at h
      cases e <;> simp [y,Side.sign] at h <;> linarith
    have h := hXm hw' hs hww.2
    linarith
  have hPne : P (y w)≠P (y s) := by
    intro he
    apply hwy
    apply hFi hw.2.2 (by simpa [hy] using h0)
    exact congrArg Complex.exp he
  have hWne : W (y w)≠W (y s) := fun he=>hPne (congrArg G he)
  have hPeriod := closure_extended_pair_period hg hc k hL hLc hDiag
    (W (y w)) (right_boundary_mem_closure (hWre _))
    (W (y s)) (right_boundary_mem_closure (hWre _)) hWne hPne
  have hA₁ := hA u hu v hv' hvv.1
  have hA₂ := hA w hw' s hs hww.2
  have hA₁' : A u v=-(e.sign)*Real.pi/2+B (W (x u),W (x v))+j*fullTurn := by
    simpa [W,x,Complex.ofReal_add] using hA₁
  have hA₂' : A w s=-(e.sign)*Real.pi/2+B (W (x w),W (x s))+j*fullTurn := by
    simpa [W,x,Complex.ofReal_add] using hA₂
  rw [hShift w,hShift s,hPeriod] at hA₂'
  rw [hArgA u hu v hv' hvv.1,hArgB w hw' s hs hww.2,
    hMarkA u hu,hMarkA v hv',hMarkB w hw',hMarkB s hs]
  have he := marked_closure_sector_correction hA₁' hA₂' (show n+i=n+i from rfl)
  simpa [V,T,hx,hy,P] using he.symm

end IGBlueprint.Lib.N28_2
