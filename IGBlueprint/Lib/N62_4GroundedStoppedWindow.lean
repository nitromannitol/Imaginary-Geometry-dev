import IGBlueprint.Lib.N62_4StoppedAnchor
import IGBlueprint.Lib.N62_4StoppedNormalize
import IGBlueprint.Lib.N62_4StoppedWindowAssembly
import IGBlueprint.Lib.N62_4StoppedClosed
import IGBlueprint.Lib.N62_4StoppedField
import IGBlueprint.Lib.N62_4MatchedAccess

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar fwdMap fwdHull)

/-- The reflected buffered comparison of the two actual stopped paths
has the same opening, a positive real derivative and a grounded
continued angle. It transports the actual active fields. -/
theorem grounded_stopped_window {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} (ht0 : 0<t) (hu0 : 0<u)
    (ht : (t:ℝ≥0∞)<a.life) (hu : (u:ℝ≥0∞)<b.life)
    {s : Side} (haRec : N2_8.NewRecord a s t) (hbRec : N2_8.NewRecord b s u)
    {K O : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hK0 : (0:ℂ)∈K) (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hO : IsOpen O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hTH : MapsTo T (O∩H) H)
    (hTR : ∀ z∈O,z.im=0 → (T z).im=0)
    (hTrack : T '' a.track t=b.track u) (hTrackO : a.track t⊆O)
    (hKO : MapsTo (zipComplex a t) (K∩Hbar) O)
    (hTip : T ((a.η t).re:ℂ)=((b.η u).re:ℂ))
    (hNear : ∀ᶠ y : ℝ in 𝓝[{y | s.sign*(a.η t).re<s.sign*y}] (a.η t).re,
      (y:ℂ)∈O ∧ s.sign*(b.η u).re<s.sign*(T y).re)
    {θ : ℂ→ℝ} (hθ : Lift O T θ)
    (hθR : ∀ y : ℝ,(y:ℂ)∈O → θ y=0)
    {k : ℝ} {h₁ h₂ : HField}
    (hField : let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V T θ (chi k) h₂) :
    ∃ U : Set ℂ,∃ P : ℂ→ℂ,∃ μ : ℂ→ℝ,
      ∃ hU : IsOpen U,MapsTo conj U U ∧ K⊆U ∧
      DifferentiableOn ℂ P U ∧ InjOn P U ∧ P 0=0 ∧ 0<deriv P 0 ∧
      (∀ z∈U,P (conj z)=conj (P z)) ∧ MapsTo P (U∩H) H ∧
      MapsTo P (U∩Hbar) Hbar ∧
      MapsTo (zipComplex a t) (U∩Hbar) O ∧
      EqOn (zipComplex b u ∘ P) (T ∘ zipComplex a t) (U∩Hbar) ∧
      Lift (U∩H) P μ ∧
      (∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
        ∃ p : ℝ,(p:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (p:ℂ)) (𝓝 0)) ∧
      (let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩;
        restrictField V (a.active k h₁ t)=coordField V P μ (chi k) (b.active k h₂ u)) := by
  let x := (a.η t).re
  let y := (b.η u).re
  let J := {v : ℝ | s.sign*x<s.sign*v}
  let L := 𝓝[J] x
  let Q := fun v : ℝ=>(T v).re
  obtain ⟨p,hpLim,hp⟩ := forward_access ha haW ha0 ht0 ht haRec
  obtain ⟨q,hqLim,hq⟩ := forward_access hb hbW hb0 hu0 hu hbRec
  have hxO : (x:ℂ)∈O := by
    have h : a.η t∈a.track t := ⟨t,⟨by positivity,le_rfl⟩,rfl⟩
    exact (show a.η t=(x:ℂ) from Complex.ext rfl (by simp [haRec.1])) ▸ hTrackO h
  have hJcl : x∈closure J := by
    cases s
    · change x∈closure {v : ℝ | Side.left.sign*x<Side.left.sign*v}
      rw [show {v : ℝ | Side.left.sign*x<Side.left.sign*v}=Iio x by ext v; simp [Side.sign],closure_Iio]
      exact (show x≤x from le_rfl)
    · change x∈closure {v : ℝ | Side.right.sign*x<Side.right.sign*v}
      rw [show {v : ℝ | Side.right.sign*x<Side.right.sign*v}=Ioi x by ext v; simp [Side.sign],closure_Ioi]
      exact (show x≤x from le_rfl)
  haveI : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hJcl
  have hQLim : Tendsto Q L (𝓝[{v | s.sign*y<s.sign*v}] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hNear.mono fun z hz=>hz.2⟩
    have h := continuous_re.continuousAt.comp
      ((hTd.continuousOn.continuousAt (hO.mem_nhds hxO)).comp continuous_ofReal.continuousAt)
    change ContinuousAt Q x at h
    have he : Q x=y := by change (T x).re=y; rw [hTip,ofReal_re]
    rw [←he]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hNearLive : ∀ᶠ z : ℝ in L,(z:ℂ)∈O ∧ ∃ v,QuantumZipper.IsForwardSol b.toDrive.realDriver (T z) u v := by
    filter_upwards [hNear] with z hz
    have hr : T z=(Q z:ℂ) := Complex.ext rfl (by simp [hTR z hz.1 (ofReal_im z)])
    exact ⟨hz.1,hr.symm ▸ (hq (Q z) hz.2).2.2.1⟩
  have hAccess := matched_forward_access ha haW ha0 hbW ht0 ht haRec hO hTd hTH hNearLive
  obtain ⟨U,P,hU,hUs,hKU,hUc,hUZ,hPd,hPi,hPH,hPE,hPs,hInv⟩ :=
    buffered_stopped_transition ha hb haW ha0 hbW hb0 ht0 ht hu hK hKc hK0 hKfull hKs
      hO hTd hTi hTH hTR (by rw [mapsTo_iff_image_subset,hTrack]) hTrackO hTrack hKO hAccess
  have hpCLim : Tendsto (fun z : ℝ=>(p z:ℂ)) L (𝓝 0) := by
    simpa using continuous_ofReal.continuousAt.tendsto.comp hpLim
  have hqCLim : Tendsto (fun z : ℝ=>(q (Q z):ℂ)) L (𝓝 0) := by
    simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp (hqLim.comp hQLim)
  let μ := fun z=>-N37_3.logTerm a.toDrive.realDriver t z+
      θ (a.unzip t z)+N37_3.logTerm b.toDrive.realDriver u (P z)
  have hAnchor : ∀ᶠ z : ℝ in L,P (p z)=(q (Q z):ℂ) ∧
      Tendsto μ (𝓝[U∩H] (p z:ℂ)) (𝓝 0) := by
    have hU0 := hKU hK0
    have hpU : ∀ᶠ z : ℝ in L,(p z:ℂ)∈U := hpCLim (hU.mem_nhds hU0)
    filter_upwards [self_mem_nhdsWithin,hNear,hpU] with z hz hzNear hzU
    have hreal : T z=(Q z:ℂ) := Complex.ext rfl (by simp [hTR z hzNear.1 (ofReal_im z)])
    obtain ⟨v,hv⟩ := (hp z hz).2.2.1
    obtain ⟨w,hw⟩ := (hq (Q z) hzNear.2).2.2.1
    obtain ⟨he,hlim⟩ := stopped_bank_anchor ha haW ha0 hbW ht0 ht hU hO hTd hθ.1 hPd
      hUZ hPE hInv hPH hTH hzU (hp z hz).2.1 hreal (hθR z hzNear.1) hv hw
    exact ⟨he.trans (hq (Q z) hzNear.2).2.2.2,hlim⟩
  obtain ⟨hP0,hPp⟩ := normalize_stopped_window hU (hKU hK0) hPd hPi hPH hPs
    hpCLim hqCLim (hAnchor.mono fun z hz=>hz.1)
  obtain ⟨hPbar,hClosed⟩ := stopped_closed_transition ha hb haW ha0 hbW hb0
    ht0 hu0 ht hu hU hTd hPd hPH hPs hUZ hInv
  have hA : MapsTo (a.unzip t) (U∩H) O := by
    intro z hz
    rw [←(zipComplex_geom ha haW ha0 ht0 ht).2.2.1 hz.2]
    exact hUZ ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
  have hLive : MapsTo (T ∘ a.unzip t) (U∩H) (H \ fwdHull b.toDrive.realDriver u) := by
    intro z hz
    rw [←hInv hz]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull
      (hbW.comp continuous_real_toNNReal) (by simpa [Drive.realDriver] using hb0)
      u.coe_nonneg (hPH hz)
  have hμLift := stopped_transition_lift haW ha0 hbW hb0 (hU.inter QuantumZipper.isOpen_H) hO
    inter_subset_right hTd hθ hA hLive hPE
  let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
  let D : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
  have hAM : MapsTo (a.unzip t) (points D) (points V) := fun z hz=>
    ⟨hA hz,QuantumZipper.RS.fwdMapInv_mem_H (haW.comp continuous_real_toNNReal)
      (by simpa [Drive.realDriver] using ha0) t.coe_nonneg hz.2⟩
  have hField' := stopped_common_field haW ha0 hbW hb0 (D:=D) (V:=V)
    inter_subset_right inter_subset_right (hTd.mono inter_subset_left) (hTi.mono inter_subset_left)
    hTH (hθ.1.mono inter_subset_left) (hPd.mono inter_subset_left) (hPi.mono inter_subset_left)
    hPH hμLift.1 hAM hInv (fun _ _=>rfl) hField
  refine ⟨U,P,μ,hU,hUs,hKU,hPd,hPi,hP0,hPp,hPs,hPH,hPbar,hUZ,hClosed,hμLift,?_,hField'⟩
  intro V' hV' hV'0
  obtain ⟨z,hz,hzAnchor⟩ := (show ∀ᶠ z : ℝ in L,(p z:ℂ)∈V' ∧
    P (p z)=(q (Q z):ℂ) ∧ Tendsto μ (𝓝[U∩H] (p z:ℂ)) (𝓝 0) from
    (hpCLim (hV'.mem_nhds hV'0)).and hAnchor).exists
  exact ⟨p z,hz,hzAnchor.2⟩

end IGBlueprint.Lib.N62_4
