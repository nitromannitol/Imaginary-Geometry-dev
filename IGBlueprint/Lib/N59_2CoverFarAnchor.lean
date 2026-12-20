import IGBlueprint.Lib.N59_2CoverFarReal
import IGBlueprint.Lib.N4_6BoundaryTurn

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open QuantumZipper QuantumZipper.CA

/-- A finite non-seed real point in an injective cover neighborhood of
infinity has a reflected regular comparison chart. -/
theorem cover_real_regular {u : ℂ} (hu : u∈H) {N : Set Sph}
    (hN : IsOpen N) (hN0 : pt 0∉N) (hNPole : pole∈N) (hi : InjOn (coverOut u) N)
    {r : ℝ} (hrN : realPt r∈N) :
    ∃ v : ℝ,coverOut u (realPt r)=realPt v ∧
      ∃ ε>0,∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball (r:ℂ) ε) ∧
        EqOn G (localCoord (coverOut u)) (Hbar∩ball (r:ℂ) ε) ∧
        (∀ z∈ball (r:ℂ) ε,G (conj z)=conj (G z)) ∧
        MapsTo G (ball (r:ℂ) ε∩H) H ∧ InjOn G (ball (r:ℂ) ε∩H) ∧
        ∃ n : ℤ,Tendsto coverArgument (𝓝[H] (r:ℂ)) (𝓝 ((n:ℝ)*(2*Real.pi))) := by
  have hr0 : r≠0 := fun h => hN0 (by simpa [h,realPt] using hrN)
  have hfin (p : Sph) (hp : p∈N) (hpPole : p≠pole) : coverOut u p≠pole := by
    intro he
    apply hpPole
    exact hi hp hNPole (he.trans (coverOut_pole hu).symm)
  have hrf := hfin (realPt r) hrN (OnePoint.coe_ne_infty _)
  obtain ⟨v,hv⟩ := (N17_2Far.frontier_half_cases (coverOut_real_boundary hu hr0)).resolve_left hrf
  have hpre : (r:ℂ)∈pt ⁻¹' N := hrN
  obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.1 ((hN.preimage OnePoint.continuous_coe).mem_nhds hpre)
  let F := localCoord (coverOut u)
  have hNmap (z : ℂ) (hz : z∈ball (r:ℂ) ε) : pt z∈N := hεN hz
  have hFfin (z : ℂ) (hz : z∈ball (r:ℂ) ε) : coverOut u (pt z)≠pole := hfin _ (hNmap z hz) (OnePoint.coe_ne_infty _)
  have hFc : ContinuousOn F (ball (r:ℂ) ε) := by
    intro z hz
    exact ((N4_5.continuousAt_value (hFfin z hz)).comp (f := coverOut u ∘ pt)
      ((coverOut_continuousAt hu (fun h => hN0 (h ▸ hNmap z hz))).comp OnePoint.continuous_coe.continuousAt)).continuousWithinAt
  have hFd : DifferentiableOn ℂ F (H∩ball (r:ℂ) ε) := fun z hz =>
    (differentiableAt_of_deriv_ne_zero ((cover_out_lift hu).2 z hz.1).1).differentiableWithinAt
  have hFreal (z : ℂ) (hz : z∈ball (r:ℂ) ε) (hz0 : z.im=0) : (F z).im=0 := by
    have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz0]
    have hz' : z.re≠0 := fun eq => hN0 (by have hh := hNmap z hz; rwa [he,eq,Complex.ofReal_zero] at hh)
    have hh := coverOut_real_boundary hu hz'
    obtain ⟨a,ha⟩ := (N17_2Far.frontier_half_cases hh).resolve_left (by simpa only [realPt,←he] using hFfin z hz)
    change (value (coverOut u (pt z))).im=0
    rw [he,show pt (z.re:ℂ)=realPt z.re from rfl,ha]
    exact Complex.ofReal_im a
  obtain ⟨G,hGd,hGE,hGsym⟩ := CA.exists_reflection_extension hFd (hFc.mono inter_subset_right) hFreal
  have hGm : MapsTo G (ball (r:ℂ) ε∩H) H := by
    intro z hz
    rw [hGE ⟨(show 0<z.im from hz.2).le,hz.1⟩]
    obtain ⟨w,hw,he⟩ := cover_out_mem_half hu hz.2
    change value (coverOut u (pt z))∈H
    rw [←he]; exact hw
  have hGi : InjOn G (ball (r:ℂ) ε∩H) := by
    intro z hz w hw he
    rw [hGE ⟨(show 0<z.im from hz.2).le,hz.1⟩,hGE ⟨(show 0<w.im from hw.2).le,hw.1⟩] at he
    apply OnePoint.coe_injective
    apply hi (hNmap z hz.1) (hNmap w hw.1)
    rw [←N4_5.pt_value' (hFfin z hz.1),←N4_5.pt_value' (hFfin w hw.1)]
    exact congrArg pt he
  have hGE' : EqOn G F (ball (r:ℂ) ε∩H) := fun z hz => hGE ⟨(show 0<z.im from hz.2).le,hz.1⟩
  have hGr : ∀ z∈ball (r:ℂ) ε,z.im=0 → (G z).im=0 := fun z hz hz0 => (hGE ⟨hz0.ge,hz⟩).symm ▸ hFreal z hz hz0
  obtain ⟨δ,hδ,n,hn⟩ := N4_6BoundaryTurn.local_boundary_turn (cover_out_lift hu) hε hGd hGE' hGr hGm hGi
  exact ⟨v,hv,ε,hε,G,hGd,hGE,hGsym,hGm,hGi,n,hn r (mem_ball_self hδ)⟩

/-- The far positive real cover access has arbitrarily large positive
physical coordinate and literal zero argument limit. -/
theorem cover_far_positive_access {u : ℂ} (hu : u∈H) {N : Set Sph}
    (hN : IsOpen N) (hN0 : pt 0∉N) (hNPole : pole∈N) (hi : InjOn (coverOut u) N) (M : ℝ) :
    ∃ R>0,∀ r∈Ici R,∃ v : ℝ,M<v ∧ coverOut u (realPt r)=realPt v ∧
      Tendsto coverArgument (𝓝[H] (r:ℂ)) (𝓝 0) := by
  let c := 2*u.im/‖u‖^2
  have hu0 : u≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hu
  have hc : 0<c := by dsimp [c]; exact div_pos (mul_pos (by norm_num) hu) (pow_pos (norm_pos_iff.2 hu0) 2)
  have hNfar : ∀ᶠ z : ℂ in cocompact ℂ,pt z∈N := by
    have ht := OnePoint.tendsto_coe_infty (X:=ℂ)
    rw [Filter.coclosedCompact_eq_cocompact] at ht
    exact ht.eventually (hN.mem_nhds hNPole)
  obtain ⟨R₀,hR₀⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hNfar (0:ℂ)
  have hratio := (Complex.continuous_re.tendsto (c:ℂ)).comp (cover_out_ratio_infinity hu)
  have hratio' : ∀ᶠ z in cocompact ℂ⊓𝓟 H,c/2<(localCoord (coverOut u) z/z).re := by
    apply hratio.eventually
    rw [Complex.ofReal_re]
    exact Ioi_mem_nhds (by linarith)
  have harg : ∀ᶠ z in cocompact ℂ⊓𝓟 H,coverArgument z∈Ioo (-Real.pi) Real.pi :=
    cover_argument_infinity.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_inf_iff_superset.1 (hratio'.and harg)
  obtain ⟨R₁,hR₁⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hU (0:ℂ)
  have hWsub : H⊆W := mem_principal.1 hW
  let R := max (max R₀ R₁) 1+2*|M|/c+1
  have hR0 : R₀<R := by dsimp [R]; linarith [le_max_left R₀ R₁,le_max_left (max R₀ R₁) 1,show 0≤2*|M|/c by positivity]
  have hR1 : R₁<R := by dsimp [R]; linarith [le_max_right R₀ R₁,le_max_left (max R₀ R₁) 1,show 0≤2*|M|/c by positivity]
  have hR : 0<R := by dsimp [R]; linarith [le_max_right (max R₀ R₁) 1,show 0≤2*|M|/c by positivity]
  refine ⟨R,hR,?_⟩
  intro r hr
  have hrpos : 0<r := hR.trans_le hr
  have hrealN : realPt r∈N := hR₀ (by rw [mem_compl_iff,mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrpos]; exact not_le.2 (hR0.trans_le hr))
  obtain ⟨v,hv,ε,hε,G,hGd,hGE,hGsym,hGm,hGi,n,hn⟩ := cover_real_regular hu hN hN0 hNPole hi hrealN
  have hrnear : ∀ᶠ z in 𝓝[H] (r:ℂ),‖z‖>R₁ :=
    (nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds (by change R₁<‖(r:ℂ)‖; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrpos]; exact hR1.trans_le hr)))
  have hev : ∀ᶠ z in 𝓝[H] (r:ℂ),c/2<(localCoord (coverOut u) z/z).re ∧ coverArgument z∈Ioo (-Real.pi) Real.pi := by
    filter_upwards [hrnear,self_mem_nhdsWithin (s:=H)] with z hz hzH
    exact hUW ⟨hR₁ (by rwa [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]),hWsub hzH⟩
  have hfin : coverOut u (realPt r)≠pole := by rw [hv]; exact OnePoint.coe_ne_infty _
  have hcont : ContinuousAt (localCoord (coverOut u)) (r:ℂ) := (N4_5.continuousAt_value hfin).comp (f := coverOut u ∘ pt)
    ((coverOut_continuousAt hu (p:=pt (r:ℂ)) (fun he => hN0 (he ▸ hrealN))).comp OnePoint.continuous_coe.continuousAt)
  have hdiv : ContinuousAt (fun z => (localCoord (coverOut u) z/z).re) (r:ℂ) :=
    Complex.continuous_re.continuousAt.comp (hcont.div continuousAt_id (by exact_mod_cast hrpos.ne'))
  have hlim : Tendsto (fun z => (localCoord (coverOut u) z/z).re) (𝓝[H] (r:ℂ)) (𝓝 (v/r)) := by
    have he : (localCoord (coverOut u) (r:ℂ)/(r:ℂ)).re=v/r := by change (value (coverOut u (realPt r))/(r:ℂ)).re=_; rw [hv]; simp [realPt,pt,value,←Complex.ofReal_div]
    simpa only [he] using hdiv.tendsto.mono_left nhdsWithin_le_nhds
  haveI : NeBot (𝓝[H] (r:ℂ)) := N29_3R.neBot r
  have hle : c/2≤v/r := ge_of_tendsto hlim (hev.mono fun _ h => h.1.le)
  have hvlarge : M<v := by
    have hvr := (le_div_iff₀ hrpos).1 hle
    have hrM : 2*|M|/c+1<r := by change max (max R₀ R₁) 1+2*|M|/c+1≤r at hr; linarith [le_max_right (max R₀ R₁) 1]
    have hrM' := (div_lt_iff₀ hc).1 (show 2*|M|/c<r from by linarith)
    nlinarith [le_abs_self M]
  have hsmall := isClosed_Icc.mem_of_tendsto hn (hev.mono fun _ h => Ioo_subset_Icc_self h.2)
  have hn0 : n=0 := by
    by_contra hne
    have h1 : (1:ℝ)≤|(n:ℝ)| := by rw [←Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have h2 := abs_le.2 hsmall
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at h2
    nlinarith [Real.pi_pos]
  exact ⟨v,hvlarge,hv,by simpa [hn0] using hn⟩

end IGBlueprint.Lib.N59_2
