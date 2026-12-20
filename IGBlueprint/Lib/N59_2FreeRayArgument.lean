import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N29_3R
import InteractingSLE.Foundations.Loewner.ConformalImageFullRateMain

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N59_2
open IGBlueprint InteractingSLE

/-- At a free real point the calibrated map-out argument is locally a
constant multiple of one turn plus the principal argument of the
reflected derivative. In particular its limits on a real collar agree. -/
theorem free_real_argument_local {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K) (hg : IsMapOut K g)
    {α : ℂ→ℝ} (ha : Lift (H\K) g α)
    {x ρ : ℝ} (hρ : 0<ρ) (hdis : Disjoint (ball (x:ℂ) ρ) K) :
    ∃ r>0, ∃ c∈N4_5.TT, ∀ y : ℝ, y∈ball x r →
      Tendsto α (𝓝[H] (y:ℂ)) (𝓝 c) := by
  obtain ⟨G,hG,hGx⟩ := ConformalImageFull.IsMapOut.exists_isRefl hK hg hρ hdis
  have hup : ∀ z∈ball (x:ℂ) (ρ/2)∩H,0<(G z).im := by
    intro z hz
    rw [hG.eqOn hz]
    exact hg.1.2.mapsTo ⟨hz.2,fun h => disjoint_left.1 hdis (ball_subset_ball (by linarith) hz.1) h⟩
  have hpos := ConformalImageFull.IsRefl.deriv_pos hρ hG hup
  have hxB : (x:ℂ)∈ball (x:ℂ) (ρ/2) := mem_ball_self (by positivity)
  have hdc : ContinuousAt (deriv G) (x:ℂ) :=
    ((hG.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hxB)).continuousAt
  have hb : {z : ℂ | 0<(deriv G z).re}∩ball (x:ℂ) (ρ/2)∈𝓝 (x:ℂ) :=
    inter_mem ((continuous_re.continuousAt.comp hdc).tendsto.eventually (lt_mem_nhds hpos.1)) (isOpen_ball.mem_nhds hxB)
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 hb
  have hrpos (z : ℂ) (hz : z∈ball (x:ℂ) r) : 0<(deriv G z).re := (hrB hz).1
  have hrsub : ball (x:ℂ) r⊆ball (x:ℂ) (ρ/2) := fun z hz => (hrB hz).2
  let S := ball (x:ℂ) r∩H
  have hS : IsOpen S := isOpen_ball.inter QuantumZipper.isOpen_H
  have hSsub : S⊆H\K := fun z hz => ⟨hz.2,fun h => disjoint_left.1 hdis
    (ball_subset_ball (by linarith) (hrsub hz.1)) h⟩
  have hder (z : ℂ) (hz : z∈S) : deriv g z=deriv G z := by
    have he : g =ᶠ[𝓝 z] G := (hS.eventually_mem hz).mono fun w hw => (hG.eqOn ⟨hrsub hw.1,hw.2⟩).symm
    exact he.deriv_eq
  let d := fun z => α z-(deriv G z).arg
  have hSconn : IsPreconnected S := ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have hdc' : ContinuousOn d S := (ha.1.mono hSsub).sub (fun z hz =>
    ((Complex.continuousAt_arg (Or.inl (hrpos z hz.1))).comp
      (((hG.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hrsub hz.1))).continuousAt)).continuousWithinAt)
  have hTT : MapsTo d S N4_5.TT := by
    intro z hz
    have h := N4_5X.argOf_sub_mem_TT (ha.2 z (hSsub hz))
    simpa only [d,hder z hz] using h
  let z₀ : ℂ := (x:ℂ)+(r/2:ℝ)*I
  have hz₀ : z₀∈S := by
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_eq_norm]
      dsimp [z₀]
      rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<r/2)]
      linarith
    · change 0<z₀.im
      simp [z₀]
      positivity
  let c := d z₀
  have hconst : ∀ z∈S,d z=c := fun z hz =>
    hSconn.constant_of_mapsTo N4_5.isDiscrete_TT hdc' hTT hz hz₀
  refine ⟨r,hr,c,hTT hz₀,fun y hy => ?_⟩
  have hyC : (y:ℂ)∈ball (x:ℂ) r := by
    rwa [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm]
  have hreal : (deriv G y).im=0 := by
    apply N4_5.im_deriv_eq_zero ((hG.diff.differentiableAt (isOpen_ball.mem_nhds (hrsub hyC))).hasDerivAt)
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hrsub hyC))] with u hu
    exact hG.real _ hu (by simp)
  have harg : (deriv G y).arg=0 := by
    have he : deriv G y=((deriv G y).re:ℂ) := Complex.ext rfl (by simp [hreal])
    rw [he]
    exact Complex.arg_ofReal_of_nonneg (hrpos _ hyC).le
  have hlim : Tendsto (fun z => (deriv G z).arg) (𝓝[H] (y:ℂ)) (𝓝 0) := by
    rw [←harg]
    exact ((continuousAt_arg (Or.inl (hrpos _ hyC))).comp
      (((hG.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hrsub hyC))).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
  have hmem : S∈𝓝[H] (y:ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyC)) self_mem_nhdsWithin
  have heq : α =ᶠ[𝓝[H] (y:ℂ)] fun z => (deriv G z).arg+c := (show ∀ᶠ z in 𝓝[H] (y:ℂ),z∈S from hmem).mono fun z hz => by
    have he := hconst z hz
    dsimp [d] at he
    linarith
  exact (by simpa using (hlim.add tendsto_const_nhds).congr' heq.symm :
    Tendsto α (𝓝[H] (y:ℂ)) (𝓝 c))

/-- The real boundary limit of the lift is constant throughout any
connected interval of free real points. -/
theorem free_interval_argument_constant {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K) (hg : IsMapOut K g)
    {α : ℂ→ℝ} (ha : Lift (H\K) g α) {J : Set ℝ} (hJ : IsPreconnected J)
    (hne : J.Nonempty) (hfree : ∀ x∈J,∃ ρ>0,Disjoint (ball (x:ℂ) ρ) K) :
    ∃ c∈N4_5.TT,∀ x∈J,Tendsto α (𝓝[H] (x:ℂ)) (𝓝 c) := by
  let b (x : ℝ) := limUnder (𝓝[H] (x:ℂ)) α
  have hloc (x : ℝ) (hx : x∈J) : ∃ r>0,∃ c∈N4_5.TT,∀ y∈ball x r,b y=c := by
    obtain ⟨ρ,hρ,hdis⟩ := hfree x hx
    obtain ⟨r,hr,c,hc,hlim⟩ := free_real_argument_local hK hg ha hρ hdis
    refine ⟨r,hr,c,hc,fun y hy => ?_⟩
    letI : (𝓝[H] (y:ℂ)).NeBot := N29_3R.neBot y
    exact (hlim y hy).limUnder_eq
  have hbc : ContinuousOn b J := by
    intro x hx
    obtain ⟨r,hr,c,hc,hEq⟩ := hloc x hx
    have hmem : ball x r ∈ 𝓝 x := ball_mem_nhds x hr
    have h : b =ᶠ[𝓝 x] fun _ => c := (show ∀ᶠ y in 𝓝 x,y∈ball x r from hmem).mono hEq
    have hxc : b x=c := hEq x (mem_ball_self hr)
    exact (continuousAt_const.congr h.symm).continuousWithinAt
  have hTT : MapsTo b J N4_5.TT := by
    intro x hx
    obtain ⟨r,hr,c,hc,hEq⟩ := hloc x hx
    rw [hEq x (mem_ball_self hr)]
    exact hc
  obtain ⟨x₀,hx₀⟩ := hne
  refine ⟨b x₀,hTT hx₀,fun x hx => ?_⟩
  have hEq : b x=b x₀ := hJ.constant_of_mapsTo N4_5.isDiscrete_TT hbc hTT hx hx₀
  obtain ⟨ρ,hρ,hdis⟩ := hfree x hx
  obtain ⟨r,hr,c,hc,hlim⟩ := free_real_argument_local hK hg ha hρ hdis
  letI : (𝓝[H] (x:ℂ)).NeBot := N29_3R.neBot x
  have hh := hlim x (mem_ball_self hr)
  have hxc : b x=c := hh.limUnder_eq
  rw [←hEq,hxc]
  exact hh

/-- On an unbounded free real interval, normalization at infinity forces
the literal derivative argument to have boundary limit zero. -/
theorem free_ray_argument_zero {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K) (hg : IsMapOut K g)
    {α : ℂ→ℝ} (ha : Lift (H\K) g α)
    (hInf : Tendsto α (cocompact ℂ ⊓ Filter.principal (H\K)) (𝓝 0))
    {J : Set ℝ} (hJ : IsPreconnected J)
    (hfree : ∀ x∈J,∃ ρ>0,Disjoint (ball (x:ℂ) ρ) K)
    (hunb : ∀ B : ℝ,∃ x∈J,B < |x|) :
    ∀ x∈J,Tendsto α (𝓝[H] (x:ℂ)) (𝓝 0) := by
  obtain ⟨x₀,hx₀,-⟩ := hunb 0
  obtain ⟨c,hc,hlim⟩ := free_interval_argument_constant hK hg ha hJ ⟨x₀,hx₀⟩ hfree
  have hev : ∀ᶠ z in cocompact ℂ ⊓ Filter.principal (H\K), α z∈Ioo (-Real.pi) Real.pi :=
    hInf.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff_superset.1 hev
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hV (0:ℂ)
  have hWsub : H\K⊆W := mem_principal.1 hW
  obtain ⟨x,hx,hxR⟩ := hunb R
  obtain ⟨ρ,hρ,hdis⟩ := hfree x hx
  have hxC : (x:ℂ)∈(closedBall (0:ℂ) R)ᶜ := by
    rw [mem_compl_iff,mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact not_le.2 hxR
  have hA : (closedBall (0:ℂ) R)ᶜ∩ball (x:ℂ) ρ∈𝓝 (x:ℂ) :=
    inter_mem (isClosed_closedBall.isOpen_compl.mem_nhds hxC) (ball_mem_nhds _ hρ)
  have hα : ∀ᶠ z in 𝓝[H] (x:ℂ), α z∈Icc (-Real.pi) Real.pi := by
    have hn : ∀ᶠ z in 𝓝[H] (x:ℂ),z∈H := self_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds hA,hn] with z hz hzH
    exact Ioo_subset_Icc_self (hVW ⟨hR hz.1,hWsub ⟨hzH,fun h => disjoint_left.1 hdis hz.2 h⟩⟩)
  letI : (𝓝[H] (x:ℂ)).NeBot := N29_3R.neBot x
  have hcsmall := isClosed_Icc.mem_of_tendsto (hlim x hx) hα
  have hc0 : c=0 := by
    obtain ⟨n,he⟩ := hc
    have he' : (n:ℝ)*(2*Real.pi)=c := by simpa [zsmul_eq_mul] using he
    by_contra hn
    have hn' : n≠0 := fun h => hn (by simpa [h] using he'.symm)
    have habs : 1≤|(n:ℝ)| := by rw [←Int.cast_abs]; exact_mod_cast Int.one_le_abs hn'
    have hbound : |c|≤Real.pi := abs_le.2 hcsmall
    rw [←he',abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hbound
    nlinarith [Real.pi_pos]
  simpa [hc0] using hlim

end IGBlueprint.Lib.N59_2
