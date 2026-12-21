import IGBlueprint.Lib.N3_2ZhanPositiveIto
import InteractingSLE.Spec.ZhanGT4.DualSeedFin2Remove

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- Positive-time band removal for an arbitrary actual logarithmic
density. This uses the native integral-locality argument and its
endpoint/window identities, without changing the small-kappa
density to the unrelated seeded duality logarithm. -/
theorem intermediate_logIto_of_bands {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B θ : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω,Continuous (B · ω))
    (hp : IsStronglyProgressive 𝓕 θ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ u ω,|θ u ω|≤C) (hr : IsRiemannRegular P θ)
    {T : Ω→ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω=>(T ω:WithTop ℝ≥0))
    {M : Ω→ℝ→ℝ} {ε t : ℝ≥0} (hεt : ε≤t)
    {wk : ℕ→ℝ≥0→Ω→ℝ} {fk : ℕ→Ω→ℝ}
    (hkm : ∀ k,StronglyAdapted 𝓕 (wk k)) (hkr : ∀ k,IsRiemannRegular P (wk k))
    (hkb : ∃ Ck : ℕ→ℝ,∀ k u ω,|wk k u ω|≤Ck k)
    (hIto : ∀ k,fk k=ᵐ[P] fun ω=>stochIntegral P 𝓕 B (wk k) t ω-
      stochIntegral P 𝓕 B (wk k) 0 ω)
    (hstage : ∀ᵐ ω∂P,∀ᶠ k in atTop,
      (∀ u≤t,wk k u ω=seedEndWindow ε (seedFin2Endpoint T (fun u ω=> -θ u ω)) u ω) ∧
      fk k ω=M ω (min t (T ω))-M ω (min ε (T ω))+
        (quadInt θ t ω-quadInt θ ε ω)/2) :
    (fun ω=>M ω (min t (T ω))-M ω (min ε (T ω)))=ᵐ[P]
      fun ω=> -(stochIntegral P 𝓕 B θ t ω-stochIntegral P 𝓕 B θ ε ω)-
        (quadInt θ t ω-quadInt θ ε ω)/2 := by
  let w : ℝ≥0→Ω→ℝ := fun u ω=> -θ u ω
  have hw : StronglyAdapted 𝓕 w := fun u=>(hp.stronglyAdapted u).neg
  have hbw (u : ℝ≥0) (ω : Ω) : |w u ω|≤C := by simpa only [w,abs_neg] using hb u ω
  have hrw : IsRiemannRegular P w := hr.mono fun ω hω=>hω.mono fun _ hu=>hu.neg
  let v := seedFin2Endpoint T w
  have hv := seedFin2Endpoint_adapted hT hw
  have hbv := abs_seedFin2Endpoint_le (S:=T) hC hbw
  have hrv := seedFin2Endpoint_regular (S:=T) hrw
  let win := seedEndWindow ε v
  have hwin := seedEndWindow_adapted (ε:=ε) hv
  have hrwin := seedEndWindow_isRiemannRegular (ε:=ε) hrv
  have hbwin (u : ℝ≥0) (ω : Ω) : |win u ω|≤C := by
    unfold win seedEndWindow
    split_ifs
    · exact hbv _ _
    · simpa only [abs_zero] using hC
  obtain ⟨Ck,hbk⟩ := hkb
  have hremove := seed_stochIntegral_sub_eq_of_eventual_band hB hwin hbwin hrwin
    hkm hbk hkr (ε:=0) (t:=t) bot_le hIto hstage
  have hneg (u : ℝ≥0) : stochIntegral P 𝓕 B w u=ᵐ[P]
      fun ω=> -stochIntegral P 𝓕 B θ u ω := by
    simpa only [neg_one_mul] using seed_stochIntegral_const_mul hB hp.stronglyAdapted hb hr (-1) u
  filter_upwards [hremove,seedStochIntegral_zero_ae hB hwin hbwin hrwin,
    seed_stochIntegral_window hB hBc hv hbv hrv hεt,
    seed_stochIntegral_endpoint hB hBc hT hw hC hbw hrw t,
    seed_stochIntegral_endpoint hB hBc hT hw hC hbw hrw ε,hneg t,hneg ε]
    with ω hh h0 hcut het heε hnt hnε
  change M ω (min t (T ω))-M ω (min ε (T ω))+
    (quadInt θ t ω-quadInt θ ε ω)/2 = _ at hh
  rw [h0,sub_zero,hcut,het,heε,hnt,hnε] at hh
  linarith only [hh]

end IGBlueprint.Lib.N3_2
