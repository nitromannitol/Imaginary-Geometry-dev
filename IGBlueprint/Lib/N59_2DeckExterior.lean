import IGBlueprint.Lib.N59_2SlitExterior
import IGBlueprint.Lib.N59_2DeckCalibration
import IGBlueprint.Lib.N59_2CoverActual
import IGBlueprint.Lib.N59_2MobiusSphere
import IGBlueprint.Lib.N28_3MobiusBank

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
namespace IGBlueprint.Lib.N59_2

theorem coverShift_injective (n : ℤ) : Injective (coverShift n) := by
  simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using
    (reciprocal_shift_leftInverse (fullTurn*(n:ℝ))).injective

theorem coverShift_bijOn_half (n : ℤ) : BijOn (coverShift n) half half := by
  simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using
    reciprocal_shift_bijOn_half (fullTurn*(n:ℝ))

theorem coverShift_zero (n : ℤ) : coverShift n (pt 0)=pt 0 := by
  simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using
    reciprocal_shift_zero (fullTurn*(n:ℝ))

theorem coverShift_inverse (n : ℤ) : LeftInverse (coverShift (-n)) (coverShift n) := by
  intro z
  change (coverShift (-n) ∘ coverShift n) z=z
  rw [coverShift_add,neg_add_cancel]
  simpa [coverShift] using congrFun reciprocal_shift_identity z

theorem coverShift_pt {z : ℂ} (hz : z∈H) (n : ℤ) :
    coverShift n (pt z)=pt (z/(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z)) := by
  simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using
    reciprocal_shift_value (fullTurn*(n:ℝ)) hz

theorem coverShift_localCoord {z : ℂ} (hz : z∈H) (n : ℤ) :
    localCoord (coverShift n) z=z/(1-((fullTurn*(n:ℝ):ℝ):ℂ)*z) :=
  Hydro.localCoord_pt (coverShift_pt hz n)

/-- The shifted finite stem satisfies the same exposed-tip and
open-trace hypotheses before the first landing. -/
theorem coverShift_liftedStem {A : Curve} {u : ℂ} (hu : u∈H)
    (ha : A.liftedStem u) (hopen : A.openTrace⊆half) (n : ℤ) :
    (A.map (coverShift n)).liftedStem u ∧ (A.map (coverShift n)).openTrace⊆half := by
  let T := coverShift n
  have hc := coverShift_continuous n
  have hi := coverShift_injective n
  have hm := (coverShift_bijOn_half n).mapsTo
  have hs := map_simple ha.1 hc hi
  obtain ⟨h0,h1⟩ := N74_1Prop.start_finish_map ha.1 hc hi
  have h0' : (A.map T).start=pt 0 := by rw [h0,ha.2.1]; exact coverShift_zero n
  have hfin : (A.map T).finish∈half := by rw [h1]; exact hm ha.2.2.1.2.1
  have ho : (A.map T).openTrace⊆half := by
    rw [map_openTrace ha.1 hc hi]
    exact image_subset_iff.2 (hm.mono_left hopen)
  have htrace : (A.map T).trace=T '' A.trace := N7_1C.trace_map A hc
  have he (z : Sph) (hz : z∈A.trace) : coverOut u (T z)=coverOut u z := by
    obtain ⟨t,ht,rfl⟩ := hz
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · have hz : A.run t=pt 0 := by rw [←ht0]; exact ha.2.1
      rw [hz,show T (pt 0)=pt 0 from coverShift_zero n]
    · obtain ⟨w,hw,he⟩ := simple_slit_run_half hopen ha.2.2.1.2.1 ⟨ht0,ht.2⟩
      rw [←he]
      exact cover_deck_sphere hu hw n
  have hmap : MapsTo (coverShift (-n)) (A.map T).trace A.trace := by
    rw [htrace]
    rintro _ ⟨z,hz,rfl⟩
    change coverShift (-n) (coverShift n z)∈A.trace
    rw [coverShift_inverse n z]
    exact hz
  have hP : ContinuousOn (coverOut u) (A.map T).trace := by
    refine (ha.2.2.2.comp (coverShift_continuous (-n)).continuousOn hmap).congr ?_
    rw [htrace]
    rintro _ ⟨z,hz,rfl⟩
    change coverOut u (T z)=coverOut u (coverShift (-n) (T z))
    rw [show coverShift (-n) (T z)=z from coverShift_inverse n z]
    exact he z hz
  exact ⟨⟨hs,h0',simple_slit_exposed hs h0' ho hfin,hP⟩,ho⟩

/-- The actual geometric deck shift is a conformal bijection of the
finite slit exteriors, which are complements of the traces. -/
theorem coverShift_exterior {A : Curve} {u : ℂ} (hu : u∈H)
    (ha : A.liftedStem u) (hopen : A.openTrace⊆half) (n : ℤ) :
    BijOn (localCoord (coverShift n)) (A.halfCut.exterior 1)
      ((A.map (coverShift n)).halfCut.exterior 1) := by
  let T := coverShift n
  obtain ⟨hb,hopen'⟩ := coverShift_liftedStem hu ha hopen n
  have hA := simple_slit_exterior ha.1 ha.2.1 hopen ha.2.2.1.2.1
  have hB := simple_slit_exterior hb.1 hb.2.1 hopen' hb.2.2.1.2.1
  have hmap := N7_1C.trace_map A (coverShift_continuous n)
  have hT := coverShift_bijOn_half n
  have hi := coverShift_injective n
  have hbij : BijOn T (half\A.trace) (half\(A.map T).trace) := by
    refine ⟨?_,hi.injOn,?_⟩
    · intro z hz
      refine ⟨hT.mapsTo hz.1,?_⟩
      rw [hmap]
      rintro ⟨w,hw,he⟩
      exact hz.2 ((hi he) ▸ hw)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := hT.surjOn hy.1
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      intro h
      exact hy.2 (hmap.symm ▸ mem_image_of_mem _ h)
  rw [←hA,←hB] at hbij
  have hEH (z : ℂ) (hz : z∈A.halfCut.exterior 1) : z∈H := hz.1
  have hpt (z : ℂ) (hz : z∈A.halfCut.exterior 1) :
      T (pt z)=pt (localCoord T z) := by
    rw [coverShift_localCoord (hEH z hz) n]
    exact coverShift_pt (hEH z hz) n
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,he⟩ := hbij.mapsTo (mem_image_of_mem _ hz)
    rw [hpt z hz] at he
    exact (OnePoint.coe_injective he) ▸ hw
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply hi
    change T (pt z)=T (pt w)
    rw [hpt z hz,hpt w hw,he]
  · intro w hw
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hbij.surjOn (mem_image_of_mem _ hw)
    rw [hpt z hz] at he
    exact ⟨z,hz,OnePoint.coe_injective he⟩

/-- The actual normalized hydro charts of the two slit histories are
related by a real Möbius chart on the closed half-plane. -/
theorem deck_transition_exists {A : Curve} {u : ℂ} (hu : u∈H)
    (ha : A.liftedStem u) (hopen : A.openTrace⊆half) (n : ℤ) :
    let B := A.map (coverShift n)
    ∃ a b c d : ℝ,0<a*d-b*c ∧
      EqOn (B.hydroChart ∘ mobiusSphere a b c d) (coverShift n ∘ A.hydroChart) (closure half) := by
  intro B
  obtain ⟨hb,hopen'⟩ := coverShift_liftedStem hu ha hopen n
  have hB0 : ∃ x : ℝ,B.start=realPt x := ⟨0,hb.2.1⟩
  have hf := finite_halfCut_hydro ⟨0,ha.2.1⟩ ha.2.2.1.1
  have hf' := finite_halfCut_hydro hB0 hb.2.2.1.1
  have hg' := finite_halfCut_mapOut hB0 hb.2.2.1.1
  have hEq := finite_halfCut_exterior hB0 hb.2.2.1.1
  have hK : InteractingSLE.IsHPHull (InteractingSLE.fillH (B.halfCut.track 1)) := by
    obtain ⟨hc,h0,him⟩ := finite_halfCut_properties hB0 hb.2.2.1.1
    exact Hydro.isHPHull_fillH_track hc.continuousOn h0.le
  have hgb : BijOn (B.halfCut.g 1) (B.halfCut.exterior 1) H := by
    rw [hEq]
    exact hg'.1.2
  have hgd : DifferentiableOn ℂ (B.halfCut.g 1) (B.halfCut.exterior 1) := by
    rw [hEq]
    exact hg'.1.1
  have hright := (Hydro.isHydro_unique hK hEq hf').2 _ hg'
  have hFB := (Hydro.isConformalBijection_localCoord hf'.1.1).2
  have hinv (z : ℂ) (hz : z∈B.halfCut.exterior 1) :
      localCoord B.hydroChart (B.halfCut.g 1 z)=z := by
    obtain ⟨w,hw,rfl⟩ := hFB.surjOn hz
    rw [hright w hw]
  have hT := coverShift_exterior hu ha hopen n
  have hTd : DifferentiableOn ℂ (localCoord (coverShift n)) (A.halfCut.exterior 1) := by
    intro z hz
    let t := fullTurn*(n:ℝ)
    have he : localCoord (coverShift n) =ᶠ[𝓝 z] fun w => w/(1-(t:ℂ)*w) :=
      (QuantumZipper.isOpen_H.eventually_mem hz.1).mono (fun w hw => coverShift_localCoord hw n)
    have hden : DifferentiableAt ℂ (fun w : ℂ => 1-(t:ℂ)*w) z := by fun_prop
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => w/(1-(t:ℂ)*w)) z :=
      differentiableAt_id.div hden
        (real_fractional_den_ne t hz.1)
    exact (hdiff.congr_of_eventuallyEq he).differentiableWithinAt
  have hfinite (z : ℂ) (hz : z∈A.halfCut.exterior 1) : coverShift n (pt z)≠pole := by
    rw [coverShift_pt hz.1 n]
    exact OnePoint.coe_ne_infty _
  exact hydro_transition_mobius hf hf' (coverShift_continuous n) hgd hgb hinv hTd hT hfinite

end IGBlueprint.Lib.N59_2
