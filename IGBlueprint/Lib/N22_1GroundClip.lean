import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1StartExterior
import IGBlueprint.Lib.N21_3Adm

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

theorem exterior_absolute (e : PlaneRay) (T s : ℝ) :
    (e.absolute T).exterior s=e.exterior (min T s) := by
  unfold PlaneRay.exterior PlaneRay.domain
  rw [trace_absolute]

theorem extMean_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed) :
    (e.absolute T).extMean p s=e.extMean p s := by
  have htrace : (e.absolute T).trace s=e.trace s := by rw [trace_absolute,min_eq_right hs]
  have hinv : (e.absolute T).inv s=e.inv s := by unfold PlaneRay.inv; rw [htrace]
  have hj : (e.absolute T).jCoord s=e.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hinv]
  have hext : (e.absolute T).exterior s=e.exterior s := by rw [exterior_absolute,min_eq_right hs]
  have hlog : (e.absolute T).extLog s=e.extLog s := by unfold PlaneRay.extLog;rw [hext]
  have hchart : (e.absolute T).chartTerm p s=e.chartTerm p s := by
    funext z
    simp only [PlaneRay.chartTerm,hlog,hj]
  have hlift : (e.absolute T).lifted p.ρ s=e.lifted p.ρ s := by
    simp only [PlaneRay.lifted,PlaneRay.V,PlaneRay.absolute,Function.comp_apply,min_eq_right hs]
  funext z
  simp only [PlaneRay.extMean,hlift,hj,hchart]

theorem exterior_times_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) {z : ℂ}
    (hz : z∉e.exterior s) : {t | z∈(e.absolute T).exterior t}={t | z∈e.exterior t} := by
  have hn (t : ℝ) (ht : s ≤ t) : z∉e.exterior t := fun h=>hz (unboundedComp_anti (trace_mono e ht) h)
  ext t
  simp only [mem_setOf_eq,exterior_absolute]
  by_cases ht : t ≤ T
  · rw [min_eq_right ht]
  · rw [min_eq_left (le_of_not_ge ht)]
    simp [hn T hs,hn t (hs.trans (le_of_not_ge ht))]

theorem banks_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hc : ContinuousOn e.η (Iic s)) (hb : e.hasBanks p s) :
    EqOn ((e.absolute T).mean p s) (e.mean p s) (e.outside s) ∧ (e.absolute T).hasBanks p s := by
  have htrace : (e.absolute T).trace s=e.trace s := by rw [trace_absolute,min_eq_right hs]
  have hout : (e.absolute T).outside s=e.outside s := by unfold PlaneRay.outside;rw [htrace]
  have hext : (e.absolute T).exterior s=e.exterior s := by rw [exterior_absolute,min_eq_right hs]
  have hlim (z : ℂ) (hz : z∈e.outside s) (hn : z∉e.exterior s) :
      Tendsto (fun t=>(e.absolute T).extMean p t z) (𝓝[<] ((e.absolute T).loss z)) (𝓝 (e.mean p s z)) := by
    have hz0 : z≠0 := fun h=>hz (h.symm ▸ mem_insert 0 _)
    have hne := starts_exterior_of_tendsto h0 hz0
    have hle : e.loss z ≤ s := csSup_le hne fun t ht=>le_of_not_gt fun h=>hn (unboundedComp_anti (trace_mono e h.le) ht)
    have hloss : (e.absolute T).loss z=e.loss z := by unfold PlaneRay.loss;rw [exterior_times_absolute hs hn]
    rw [hloss]
    refine (hb.2 z ⟨hz,hn⟩).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Iio (e.loss z))] with t ht
    exact congrFun (extMean_absolute ((mem_Iio.1 ht).le.trans (hle.trans hs)) p).symm z
  have hM : EqOn ((e.absolute T).mean p s) (e.mean p s) (e.outside s) := by
    intro z hz
    by_cases hn : z∈e.exterior s
    · unfold PlaneRay.mean
      rw [hext,if_pos hn,if_pos hn,extMean_absolute hs p]
    · have h := (hlim z hz hn).limUnder_eq
      simpa only [PlaneRay.mean,hext,if_neg hn] using h
  refine ⟨hM,?_⟩
  constructor
  · rw [hout]
    intro z hz
    have hopen : IsOpen (e.outside s) := (isClosed_trace e s h0 hc).isOpen_compl
    have he : (e.absolute T).mean p s =ᶠ[𝓝 z] e.mean p s := (show ∀ᶠ w in 𝓝 z,w∈e.outside s from hopen.mem_nhds hz).mono hM
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hb.1 z hz)
  · rw [hout,hext]
    intro z hz
    rw [hM hz.1]
    exact hlim z hz.1 hz.2

/-- The full grounded test identity is unchanged by clipping after the
observation time. Derivatives in the smooth source read only the surviving
open set, where the means agree on a neighborhood. -/
theorem grounded_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed)
    {U : Window} (m : ℂ→ℝ) (M : Fld U) (h0 : Tendsto e.η atBot (𝓝 0))
    (hc : ContinuousOn e.η (Iic s)) (hb : e.grounded p m s M) :
    (e.absolute T).grounded p m s M := by
  obtain ⟨hmean,hbanks⟩ := banks_absolute hs p h0 hc hb.1
  have htrace : (e.absolute T).trace s=e.trace s := by rw [trace_absolute,min_eq_right hs]
  have hout : (e.absolute T).outside s=e.outside s := by unfold PlaneRay.outside;rw [htrace]
  have hopen : IsOpen (e.outside s) := (isClosed_trace e s h0 hc).isOpen_compl
  refine ⟨hbanks,?_⟩
  intro ψ hψ φ hφ
  rw [htrace] at hψ hφ
  have hsource : (e.absolute T).sourceTerm p s m ψ=e.sourceTerm p s m ψ := by
    funext z
    unfold PlaneRay.sourceTerm
    rw [hout]
    by_cases hz : z∈e.outside s
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      have he : ψ*((e.absolute T).mean p s-m) =ᶠ[𝓝 z] ψ*(e.mean p s-m) :=
        (show ∀ᶠ w in 𝓝 z,w∈e.outside s from hopen.mem_nhds hz).mono fun w hw=>by
          simp only [Pi.mul_apply,Pi.sub_apply,hmean hw]
      have hD (v : ℂ) : d2 (ψ*((e.absolute T).mean p s-m)) v z=d2 (ψ*(e.mean p s-m)) v z := by
        unfold d2
        have hD' : (fun w=>fderiv ℝ (ψ*((e.absolute T).mean p s-m)) w v) =ᶠ[𝓝 z]
            (fun w=>fderiv ℝ (ψ*(e.mean p s-m)) w v) :=
          (he.fderiv (𝕜:=ℝ)).mono fun w hw=>congrArg (fun L : ℂ →L[ℝ] ℝ=>L v) hw
        rw [hD'.fderiv_eq]
      unfold negLap
      rw [hD 1,hD Complex.I]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]
  have htest : against (m+ψ*((e.absolute T).mean p s-m)) φ=against (m+ψ*(e.mean p s-m)) φ := by
    unfold against
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      by_cases hz : z∈e.outside s
      · simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,hmean hz]
      · have hφz : φ z=0 := image_eq_zero_of_notMem_tsupport fun h=>hz (hφ h).2
        simp [hφz]
  rw [htest,hsource,htrace]
  exact hb.2 ψ hψ φ hφ

end IGBlueprint.Lib.N22_1
