import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2CoverLocalInjection
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2
open N4_3Rep N17_2Chart

/-- The physical disk chart is a continuous spherical fractional-linear map. -/
theorem diskToHalf_continuous {u : ℂ} (hu : u∈H) : Continuous (diskToHalf u) := by
  let c := u-star u
  let S : SphereMap := atInfinity (fun z => c*z)
  have hc : c≠0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [c] at hi
    have hh : 0<u.im := hu
    linarith
  have hS : Continuous S := by
    refine OnePoint.continuous_map (continuous_const.mul continuous_id) ?_
    rw [Filter.coclosedCompact_eq_cocompact]
    exact (Homeomorph.mulLeft₀ c hc).isClosedEmbedding.tendsto_cocompact
  have he : diskToHalf u=translate (star u) ∘ S ∘ exchange ∘ translate (-1) := by
    funext p
    induction p using OnePoint.rec with
    | infty =>
      change pt (star u)=translate (star u) (S (exchange pole))
      rw [N17_2Ends.exchange_pole]
      change pt (star u)=pt (c*0+star u)
      simp
    | coe z =>
      by_cases hz : z=1
      · subst z
        change diskToHalf u (pt 1)=translate (star u) (S (exchange (pt (1+(-1)))))
        rw [show (1:ℂ)+(-1)=0 by ring,N17_2Ends.exchange_pt_zero]
        simp [diskToHalf,pt,S,translate,pole,atInfinity]
      · have hz' : z+(-1:ℂ)≠0 := by intro he; apply hz; linear_combination he
        change diskToHalf u (pt z)=translate (star u) (S (exchange (pt (z+(-1)))))
        rw [N6_3.exchange_pt hz']
        change diskToHalf u (pt z)=pt (c*(-(z+(-1))⁻¹)+star u)
        rw [show diskToHalf u (pt z)=pt ((u-z*star u)/(1-z)) from by simp [diskToHalf,pt,hz]]
        congr 1
        have hden : 1-z≠0 := sub_ne_zero.2 (Ne.symm hz)
        dsimp [c]
        field_simp [hz',hden] <;> ring
  rw [he]
  exact (N30_2Trace.continuous_translate _).comp (hS.comp (N17_2Rev.continuous_exchange.comp (N30_2Trace.continuous_translate _)))

/-- Away from the seed, the outward cover is continuous also at the
compactified real opening. -/
theorem coverOut_continuousAt {u : ℂ} (hu : u∈H) {p : Sph} (hp : p≠pt 0) :
    ContinuousAt (coverOut u) p := by
  have hefin : exchange p≠pole := fun h => hp (N7_1C.exchange_injective (h.trans N17_2Ends.exchange_pt_zero.symm))
  have hcont : ContinuousAt (fun q : Sph => pt (cis (2*u.arg)*exp (I*value (exchange q)))) p :=
    OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        ((N4_5.continuousAt_value hefin).comp N17_2Rev.continuous_exchange.continuousAt))))
  have he : coverDisk u =ᶠ[𝓝 p] fun q : Sph => pt (cis (2*u.arg)*exp (I*value (exchange q))) :=
    (isClosed_singleton.isOpen_compl.eventually_mem hp).mono fun q hq => coverDisk_reciprocal hq
  exact (N17_2Rev.continuous_exchange.comp (diskToHalf_continuous hu)).continuousAt.comp
    (hcont.congr_of_eventuallyEq he)

/-- Local injectivity on the open trace precludes a constant interval in
the mapped raw traversal, including at a singular initial seed. -/
theorem map_raw_no_constant {Y : Curve} {P : SphereMap} (hy : Y.Simple)
    (hP : ContinuousOn P Y.trace)
    (hloc : ∀ p∈Y.openTrace,∃ U∈𝓝 p,InjOn P U) :
    ∀ a b : unitInterval,a<b → ∃ x∈Icc a b,
      N17_2Chart.comp P Y.rep hP (fun u => rep_mem_trace Y u) x ≠
      N17_2Chart.comp P Y.rep hP (fun u => rep_mem_trace Y u) a := by
  let r := N17_2Chart.comp P Y.rep hP (fun u => rep_mem_trace Y u)
  intro a b hab
  let m : ℝ := ((a:ℝ)+(b:ℝ))/2
  have hab' : (a:ℝ)<b := hab
  have hmA : (a:ℝ)< m := by dsimp [m]; linarith
  have hmB : m<(b:ℝ) := by dsimp [m]; linarith
  have hm0 : 0< m := a.property.1.trans_lt hmA
  have hm1 : m<1 := hmB.trans_le b.property.2
  let c : unitInterval := ⟨m,hm0.le,hm1.le⟩
  by_cases hca : r c=r a
  · obtain ⟨U,hU,hi⟩ := hloc (Y.run m) ⟨m,⟨hm0,hm1⟩,rfl⟩
    have hmU : Y.run m∈U := mem_of_mem_nhds hU
    have hnear : ∀ᶠ t in 𝓝[>] m,Y.run t∈U :=
      nhdsWithin_le_nhds ((N17_2Window.continuous_run Y).continuousAt.preimage_mem_nhds hU)
    have hlt : ∀ᶠ t in 𝓝[>] m,t<(b:ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hmB)
    obtain ⟨t,htU,htb,hta⟩ := (hnear.and (hlt.and self_mem_nhdsWithin)).exists
    let q : unitInterval := ⟨t,⟨hm0.le.trans hta.le,htb.le.trans b.property.2⟩⟩
    refine ⟨q,⟨hmA.le.trans hta.le,htb.le⟩,?_⟩
    intro he
    have he' : P (Y.run t)=P (Y.run m) := by
      have hh := he.trans hca.symm
      change P (Y.rep q)=P (Y.rep c) at hh
      rw [←run_coe Y q,←run_coe Y c] at hh
      exact hh
    have h := hy q.property c.property (hi htU hmU he')
    exact hta.ne' h
  · exact ⟨c,⟨hmA.le,hmB.le⟩,hca⟩
/-- The canonical clock of this mapped traversal is strictly increasing. -/
theorem map_clock_of_local_openTrace {Y : Curve} {P : SphereMap} (hy : Y.Simple)
    (hP : ContinuousOn P Y.trace)
    (hloc : ∀ p∈Y.openTrace,∃ U∈𝓝 p,InjOn P U) :
    ∃ E : unitInterval ≃ₜ unitInterval, StrictMono E ∧ StrictMono E.symm ∧
      E 0=0 ∧ E 1=1 ∧ ∀ t : unitInterval,(Y.map P).run (E t)=P (Y.run t) := by
  let r := N17_2Chart.comp P Y.rep hP (fun u => rep_mem_trace Y u)
  have hm : Y.map P=Curve.ofRaw r := map_eq (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Y)) subset_rfl hP
  have hno := map_raw_no_constant hy hP hloc
  obtain ⟨E,hE,hE',h0,h1,hEq⟩ := N30_1RawClock.exists_raw_clock hno
  refine ⟨E,hE,hE',h0,h1,?_⟩
  intro t
  rw [hm,hEq]
  simp [r,N17_2Chart.comp,run_coe]

/-- A locally injective continuous image of a simple traversal is
injective on the complete trace whenever the image curve is simple. -/
theorem injOn_trace_of_simple_map {Y : Curve} {P : SphereMap} (hy : Y.Simple)
    (hP : ContinuousOn P Y.trace) (hT : (Y.map P).Simple)
    (hloc : ∀ p∈Y.trace,∃ U∈𝓝 p,InjOn P U) : InjOn P Y.trace := by
  obtain ⟨E,hE,hE',h0,h1,hEq⟩ := map_clock_of_local_openTrace hy hP
    (fun p hp => hloc p (by obtain ⟨t,ht,rfl⟩ := hp; exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩))
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ he
  let a : unitInterval := ⟨s,hs⟩
  let b : unitInterval := ⟨t,ht⟩
  have ha := hEq a
  have hb := hEq b
  have ht' := hT (E a).property (E b).property (ha.trans (he.trans hb.symm))
  have hab : a=b := E.injective (Subtype.ext ht')
  exact congrArg (fun v : ℝ => Y.run v) (congrArg Subtype.val hab)

end IGBlueprint.Lib.N59_2

namespace IGBlueprint.Lib.N59_2
open Set Filter Topology Metric
attribute [local instance] CurveBorel.sphMetric

/-- The full continuation has a neighborhood on which the same outward
cover is injective, including its terminal opening. -/
theorem joined_cover_injective_neighborhood {u : ℂ} (hu : u∈H) {A Y : Curve}
    (ha : A.liftedStem u) (hy : Y.Simple) (hmap : (Y.map (coverOut u)).Simple)
    (hPc : ContinuousOn (coverOut u) Y.trace) (hdis : Y.trace∩A.trace={A.finish}) :
    ∃ U : Set Sph,IsOpen U ∧ Y.trace⊆U ∧ pt 0∉U ∧ InjOn (coverOut u) U := by
  have hzero : pt 0∉Y.trace := by
    intro h
    have hA0 : pt 0∈A.trace := by rw [←ha.2.1]; exact ⟨0,unitInterval.zero_mem,rfl⟩
    have he : pt 0∈Y.trace∩A.trace := ⟨h,hA0⟩
    rw [hdis] at he
    have hfin := ha.2.2.1.2.1
    rw [←(show pt 0=A.finish from he)] at hfin
    obtain ⟨z,hz,heq⟩ := hfin
    have hz0 : z=0 := OnePoint.coe_injective heq
    simpa [hz0,H,QuantumZipper.H] using hz
  have hloc (p : Sph) (hp : p∈Y.trace) := coverOut_locally_injective hu (fun h => hzero (h ▸ hp))
  have hK : IsCompact Y.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Y)
  have hi := injOn_trace_of_simple_map hy hPc hmap hloc
  obtain ⟨r,hr,hri⟩ := exists_injOn_thickening hK hi
    (fun p hp => coverOut_continuousAt hu (fun h => hzero (h ▸ hp))) hloc
  let U := thickening r Y.trace\{pt 0}
  exact ⟨U,isOpen_thickening.sdiff isClosed_singleton,
    fun p hp => ⟨self_subset_thickening hr _ hp,fun h => hzero (h ▸ hp)⟩,
    fun h => h.2 rfl,hri.mono sdiff_subset⟩

end IGBlueprint.Lib.N59_2
