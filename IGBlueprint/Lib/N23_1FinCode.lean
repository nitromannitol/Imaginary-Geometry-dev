import IGBlueprint.Lib.N29_2Seq
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Plane rays with continuous coordinates are coded by a Polish path space.
Hence a random path whose law is absolutely continuous with respect to a
stopped whole-plane path is almost surely such a stopped path, for a ray in
any prescribed almost sure set, measurable or not. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib.N24_5

/-- On a standard Borel space almost every value of a map is attained on a
given almost sure set. -/
theorem ae_exists_preimage {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Y} (hF : AEMeasurable F P) {G : Ω → Prop} (hG : ∀ᵐ x ∂P, G x) :
    ∀ᵐ y ∂P.map F, ∃ x, G x ∧ F x = y := by
  obtain ⟨F',hF',he⟩ := hF
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hG.and he))
  rw [Measure.map_congr he]
  let π : Measure (Y × Ω) := P.map fun x => (F' x,x)
  have hm : Measurable fun x => (F' x,x) := hF'.prodMk measurable_id
  have : IsProbabilityMeasure π := inferInstance
  let S : Set (Y × Ω) := {z | z.2 ∉ N ∧ F' z.2 = z.1}
  have hS : MeasurableSet S := (measurable_snd hNm.compl).inter
    (measurableSet_eq_fun (hF'.comp measurable_snd) measurable_fst)
  have hπ : ∀ᵐ z ∂π, z ∈ S := by
    refine (ae_map_iff hm.aemeasurable hS).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact ⟨hx,rfl⟩
  rw [←π.disintegrate π.condKernel] at hπ
  have hfst : π.fst = P.map F' := by
    rw [Measure.fst,Measure.map_map measurable_fst hm]
    rfl
  rw [←hfst]
  filter_upwards [Measure.ae_ae_of_ae_compProd hπ] with y hy
  obtain ⟨x,hx1,hx2⟩ := hy.exists
  have hx := not_not.1 fun h => hx1 (hN h)
  exact ⟨x,hx.1,hx.2.trans hx2⟩

/-- The Polish path space of the three coordinates. -/
abbrev RayCode := C(ℝ,ℝ × ℝ × ℂ)

def decodeRay (c : RayCode) : PlaneRay := ⟨fun t => (c t).1,fun t => (c t).2.1,fun t => (c t).2.2⟩

theorem decodeRay_good (c : RayCode) : decodeRay c ∈ Good :=
  ⟨continuous_fst.comp c.continuous,continuous_snd.snd.comp c.continuous,continuous_snd.fst.comp c.continuous⟩

theorem measurable_decodeRay : Measurable decodeRay := by
  have hc (t : ℝ) : Measurable fun c : RayCode => c t := ContinuousMap.measurable_eval t
  refine N29_2Seq.measurable_planeRay_of (fun t => (hc t).fst) (fun t => (hc t).snd.fst)
    (fun t => (hc t).snd.snd) ?_ ?_
  · rw [show (fun c : RayCode => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)) =
      fun _ => true from funext fun c => decide_eq_true ⟨(decodeRay_good c).1,(decodeRay_good c).2.1⟩]
    exact measurable_const
  · rw [show (fun c : RayCode => decide (Continuous (decodeRay c).X)) = fun _ => true from
      funext fun c => decide_eq_true (decodeRay_good c).2.2]
    exact measurable_const

def encodeRay (e : PlaneRay) : RayCode :=
  if h : e ∈ Good then ⟨fun t => (e.U t,e.X t,e.η t),h.1.prodMk (h.2.2.prodMk h.2.1)⟩ else
    ContinuousMap.const ℝ (0,0,0)

theorem decode_encode {e : PlaneRay} (h : e ∈ Good) : decodeRay (encodeRay e) = e := by
  unfold encodeRay
  rw [dite_eq_left h]
  rfl

theorem measurable_encodeRay : Measurable encodeRay := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap encodeRay (borel RayCode) ≤ _
  rw [ContinuousMap.borel_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  rw [←BorelSpace.measurable_eq (α := ℝ × ℝ × ℂ)]
  refine Measurable.comap_le ?_
  have he : (fun f : RayCode => f t) ∘ encodeRay = fun e : PlaneRay =>
      if e ∈ Good then (e.U t,e.X t,e.η t) else (0,0,0) := by
    funext e
    by_cases h : e ∈ Good
    · simp only [Function.comp_apply,encodeRay,h,dite_true,ite_true]
      rfl
    · simp only [Function.comp_apply,encodeRay,h,dite_false,ite_false]
      rfl
  rw [he]
  exact Measurable.ite measurableSet_good
    ((measurable_rayU t).prodMk ((measurable_rayX t).prodMk (measurable_rayη t))) measurable_const

/-- A map into continuous paths is measurable when all its values are. -/
theorem measurable_path {α : Type} [MeasurableSpace α] {F : α → C(ℝ,ℂ)} (h : ∀ t, Measurable fun a => F a t) :
    Measurable F := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap F (borel C(ℝ,ℂ)) ≤ _
  rw [ContinuousMap.borel_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp,←BorelSpace.measurable_eq (α := ℂ)]
  exact Measurable.comap_le (h t)

/-- Events of continuous paths are read by the coordinate events of functions. -/
theorem exists_coordinate_event {A : Set C(ℝ,ℂ)} (hA : MeasurableSet A) :
    ∃ B : Set (ℝ → ℂ), MeasurableSet B ∧ ∀ f : C(ℝ,ℂ), (f : ℝ → ℂ) ∈ B ↔ f ∈ A := by
  have h : MeasurableSet[MeasurableSpace.comap (fun f : C(ℝ,ℂ) => (f : ℝ → ℂ)) MeasurableSpace.pi] A := by
    have hle : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ,ℂ)) ≤
        MeasurableSpace.comap (fun f : C(ℝ,ℂ) => (f : ℝ → ℂ)) MeasurableSpace.pi := by
      change borel C(ℝ,ℂ) ≤ _
      rw [ContinuousMap.borel_eq_iSup_comap_eval]
      refine iSup_le fun t => ?_
      rw [←BorelSpace.measurable_eq (α := ℂ),MeasurableSpace.pi,MeasurableSpace.comap_iSup]
      refine le_trans ?_ (le_iSup _ t)
      rw [MeasurableSpace.comap_comp]
      exact le_rfl
    exact hle A hA
  obtain ⟨B,hB,hBA⟩ := h
  exact ⟨B,hB,fun f => by rw [←hBA]; rfl⟩

/-- The stopped-ray map is measurable under any law carried by rays with
continuous coordinates. -/
theorem aemeasurable_exitRay {Q : Measure PlaneRay} (hQ : ∀ᵐ e ∂Q, e ∈ Good) (V : Window) :
    AEMeasurable (fun e : PlaneRay => e.exitRay V) Q := by
  refine ⟨fun e => if e ∈ Good then e.exitRay V else default,?_,hQ.mono fun e he => (ite_eq_left he).symm⟩
  refine measurable_of_restrict_of_restrict_compl measurableSet_good ?_ ?_
  · have h : Good.domRestrict (fun e : PlaneRay => if e ∈ Good then e.exitRay V else default) =
        fun e : Good => e.1.exitRay V := by
      funext e
      simp only [domRestrict_apply,ite_eq_left e.2]
    rw [h]
    exact N29_2Seq.measurable_exitRay V
  · have h : (Goodᶜ).domRestrict (fun e : PlaneRay => if e ∈ Good then e.exitRay V else default) =
        fun _ => default := by
      funext e
      simp only [domRestrict_apply,ite_eq_right e.2]
    rw [h]
    exact measurable_const

/-- If the law of a random continuous path is absolutely continuous with
respect to the law of a whole-plane path stopped at its exit, then almost
surely the path is the stopped path of a ray in any given almost sure set
of whole-plane rays. The set need not be measurable. -/
theorem ae_exists_stopped {Q : Measure PlaneRay} [IsProbabilityMeasure Q] (hQ : ∀ᵐ e ∂Q, e ∈ Good) (V : Window)
    {α : Type} [MeasurableSpace α] {J : Measure α} {Y : α → ℝ → ℂ} (hY : AEMeasurable Y J)
    (hYc : ∀ᵐ x ∂J, Continuous (Y x)) (hP : J.map Y ≪ Q.map fun e => (e.exitRay V).η)
    {G : PlaneRay → Prop} (hG : ∀ᵐ e ∂Q, G e) :
    ∀ᵐ x ∂J, ∃ e ∈ Good, G e ∧ (e.exitRay V).η = Y x := by
  let Q₁ := Q.map encodeRay
  have : IsProbabilityMeasure Q₁ := inferInstance
  have hQ₁ : Q₁.map decodeRay = Q := by
    rw [Measure.map_map measurable_decodeRay measurable_encodeRay]
    have h : decodeRay ∘ encodeRay =ᵐ[Q] id := hQ.mono fun e he => decode_encode he
    rw [Measure.map_congr h,Measure.map_id]
  have hηc (e : PlaneRay) (he : e ∈ Good) : Continuous (e.exitRay V).η :=
    he.2.1.comp (continuous_const.min continuous_id)
  let F : RayCode → C(ℝ,ℂ) := fun c => ⟨((decodeRay c).exitRay V).η,hηc _ (decodeRay_good c)⟩
  have hF : Measurable F := measurable_path fun t => by
    have h1 : Measurable fun c : RayCode => (⟨decodeRay c,decodeRay_good c⟩ : Good) :=
      measurable_decodeRay.subtype_mk
    exact (measurable_rayη t).comp ((N29_2Seq.measurable_exitRay V).comp h1)
  have hG₁ : ∀ᵐ c ∂Q₁, G (decodeRay c) := ae_of_ae_map measurable_decodeRay.aemeasurable (by rwa [hQ₁])
  have hpre := ae_exists_preimage hF.aemeasurable hG₁
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hpre)
  obtain ⟨B,hB,hBN⟩ := exists_coordinate_event hNm
  have hηm : AEMeasurable (fun e : PlaneRay => (e.exitRay V).η) Q :=
    (measurable_pi_iff.2 measurable_rayη).comp_aemeasurable (aemeasurable_exitRay hQ V)
  have hB0 : (Q.map fun e => (e.exitRay V).η) B = 0 := by
    rw [Measure.map_apply_of_aemeasurable hηm hB]
    rw [Measure.map_apply hF hNm] at hN0
    have hae : ∀ᵐ c ∂Q₁, F c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    have h2 : ∀ᵐ e ∂Q, F (encodeRay e) ∉ N := ae_of_ae_map measurable_encodeRay.aemeasurable hae
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2,hQ] with e he heg hm
    apply he
    rw [←hBN]
    change ((decodeRay (encodeRay e)).exitRay V).η ∈ B
    rw [decode_encode heg]
    exact hm
  have hJ : ∀ᵐ x ∂J, Y x ∉ B := ae_of_ae_map hY (measure_eq_zero_iff_ae_notMem.1 (hP hB0))
  filter_upwards [hJ,hYc] with x hx hc
  have hn : (⟨Y x,hc⟩ : C(ℝ,ℂ)) ∉ N := fun h => hx ((hBN ⟨Y x,hc⟩).2 h)
  obtain ⟨c,hcG,hcF⟩ := not_not.1 fun h => hn (hN h)
  exact ⟨decodeRay c,decodeRay_good c,hcG,congrArg (fun f : C(ℝ,ℂ) => (f : ℝ → ℂ)) hcF⟩

end IGBlueprint.Lib.N23_1Fin
