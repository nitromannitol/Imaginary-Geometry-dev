import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1AbsoluteSlabKernel

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- A common everywhere Borel marked record of the continuous stopped ray. -/
def canonicalMarkedClock (V : Window) (s : ℝ) (t : ℝ≥0) (e : PlaneRay) : MarkedHistory :=
  let u := min (s+t) ((planeContinuous e).exitTime V)
  (u,(planeContinuous e).absolute u)

theorem measurable_canonicalMarkedClock (V : Window) (s : ℝ) (t : ℝ≥0) :
    Measurable (canonicalMarkedClock V s t) := by
  have h : Measurable (fun e : PlaneRay=>min (s+(t:ℝ)) ((planeContinuous e).exitTime V)) :=
    measurable_const.min (measurable_exitTime_version V)
  exact h.prodMk (measurable_absolute_cont measurable_planeContinuous (fun _=>planeContinuous_cont _) h)

theorem canonicalMarkedClock_eq (V : Window) (s : ℝ) (t : ℝ≥0) {e : PlaneRay}
    (he : e∈planeCont) :
    canonicalMarkedClock V s t e=(min (s+t) (e.exitTime V),e.absolute (min (s+t) (e.exitTime V))) := by
  simp [canonicalMarkedClock,planeContinuous,he]

theorem observed_canonicalMarkedClock_mono (V : Window) (s : ℝ) {u v : ℝ≥0} (huv : u≤v) :
    observed (canonicalMarkedClock V s u)≤observed (canonicalMarkedClock V s v) := by
  let f (z : MarkedHistory) : MarkedHistory :=
    (min (s+u) z.1,(planeContinuous z.2).absolute (min (s+u) z.1))
  have hcut : Measurable (fun z : MarkedHistory=>min (s+u) z.1) :=
    measurable_const.min measurable_fst
  have hf : Measurable f := hcut.prodMk (measurable_absolute_cont
    (measurable_planeContinuous.comp measurable_snd) (fun _=>planeContinuous_cont _) hcut)
  have he : canonicalMarkedClock V s u=f∘canonicalMarkedClock V s v := by
    funext e
    let a := planeContinuous e
    let t := min (s+v) (a.exitTime V)
    have ha : a∈planeCont := planeContinuous_cont e
    have hc : a.absolute t∈planeCont :=
      ⟨⟨ha.1.1.comp (continuous_const.min continuous_id),ha.1.2.comp (continuous_const.min continuous_id)⟩,
        ha.2.comp (continuous_const.min continuous_id)⟩
    have hmin : min (s+(u:ℝ)) t=min (s+(u:ℝ)) (a.exitTime V) := by
      dsimp [t]
      rw [←min_assoc (s+(u:ℝ)) (s+(v:ℝ)) (a.exitTime V),
        min_eq_left (add_le_add_right (NNReal.coe_le_coe.2 huv) s)]
    change (min (s+(u:ℝ)) (a.exitTime V),a.absolute (min (s+(u:ℝ)) (a.exitTime V)))=
      (min (s+(u:ℝ)) t,(planeContinuous (a.absolute t)).absolute (min (s+(u:ℝ)) t))
    rw [planeContinuous,if_pos hc,absolute_absolute,min_eq_right (min_le_right _ _),hmin]
  rw [he]
  exact hf.comp (Measurable.of_comap_le le_rfl) |>.comap_le

/-- Use the same record function on any absolute law. The original
conditional kernels and means apply to this canonical version. -/
theorem absolute_slab_canonical_kernel {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    {a b : ℝ} (hab : a<b) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict
      ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    IsProbabilityMeasure P ∧ P≪J ∧
    ∀ t : ℝ≥0,∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
      ∃ M : MarkedHistory→PlaneField,Measurable M ∧
        Given P (canonicalMarkedClock V s t ∘ Prod.fst) Prod.snd K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂P,(K (canonicalMarkedClock V s t x.1)).map (fun g=>g φ)=
          gaussianReal (M (canonicalMarkedClock V s t x.1) φ)
            (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
        ∀ᵐ x∂P,x.1.hasBanks p (min (s+t) (x.1.exitTime V)) ∧
          Represents (M (canonicalMarkedClock V s t x.1)) (x.1.outside (min (s+t) (x.1.exitTime V)))
            (x.1.mean p (min (s+t) (x.1.exitTime V))) := by
  intro P
  obtain ⟨hP,hPac,hK⟩ := absolute_slab_kernel hJ hs hCenter hab
  refine ⟨hP,hPac,?_⟩
  intro t
  obtain ⟨A,hA,hObs,K,hK,M,hM,hGiven,hChar,hRep⟩ := hK t
  have hEq : A=ᵐ[P] canonicalMarkedClock V s t∘Prod.fst := by
    filter_upwards [hObs,hPac.ae_le hJ.2.1] with x hx hg
    change A x=canonicalMarkedClock V s t x.1
    rw [canonicalMarkedClock_eq V s t (continuous_stopped_plane hg.1 hg.2.1)]
    exact hx
  refine ⟨K,hK,M,hM,RMk.given_congr hGiven hEq EventuallyEq.rfl,?_,?_⟩
  · intro φ
    filter_upwards [hEq,hChar φ] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]
  · filter_upwards [hEq,hRep] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]

end IGBlueprint.Lib.N22_1
