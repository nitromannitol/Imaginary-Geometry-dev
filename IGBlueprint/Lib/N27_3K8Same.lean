import IGBlueprint.Lib.N27_3K8Loc

/-!
# Node 27.3, piece K8: stopped rays of any background and of a large window

`code_ac`: the law of the field in `O` and one stopped ray, in any background, is dominated by the same law
for the zero boundary field of a window. `same_pair`: a fact which holds almost surely for the two rays of
the window holds, for almost every pair of rays of the background, for some pair of rays of the window with
the same stopped rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3K8

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin

variable {p : Seed} {Ω S : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure S} [IsProbabilityMeasure Λ] {b : Background} {W O : Window}

/-- The field in `O` seen from the seed gives the field in `O`. -/
theorem back_seen (hO : O ≤ b.U) (z : ℂ) (θ : ℝ) (h : Fld b.U) :
    moveField O (-z) (-(θ * p.σ)) (seen b p z θ O h) = restrictField O h := by
  refine N25_2.fld_ext fun φ => ?_
  have hle : around O z ≤ around b.U z := fun w hw => mem_around.2 (hO (mem_around.1 hw))
  unfold seen
  rw [moveField_apply maps_around, N2_3R.restrictField_apply hle, moveField_apply around_maps,
    N2_3R.restrictField_apply hO]
  have e1 : bk z around_maps (asTest (around b.U z) (bk (-z) maps_around φ)) = asTest b.U φ :=
    DFunLike.ext _ _ fun w => by
      rw [bk_apply, N4_7.asTest_apply hle, bk_apply, N4_7.asTest_apply hO]
      congr 1; ring
  have e2 : mass (asTest (around b.U z) (bk (-z) maps_around φ)) = mass φ := by
    rw [← mass_bk maps_around φ]
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply hle _ w)
  rw [e1, e2]; ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Λ] in
/-- **Domination of the local law of one ray.** -/
theorem code_ac (hp : p.good) (hb : b.fits p) (hW1 : Greenian W) (hW2 : W ≠ ⊤) (hW3 : IsConnected (points W))
    {z : ℂ} {θ : ℝ} {V : Window} {h : Ω → Fld b.U} {γ : Ω → Ray} {h' : S → Fld W} {γ' : S → Ray}
    (hh : Measurable h) (hh' : Measurable h')
    (hs : RaySample b p P z θ h γ) (hs' : RaySample (.proper W 0) p Λ z θ h' γ')
    (hO : Ob b z V O) (hO' : Ob (.proper W 0) z V O) {C : Ω → RayPath} {C' : S → RayPath}
    (hC : Measurable C) (hC' : Measurable C') (hCe : ∀ᵐ x ∂P, C x = rayCode (Ray.stop (around b.U z) V (γ x)))
    (hCe' : ∀ᵐ x ∂Λ, C' x = rayCode (Ray.stop (around W z) V (γ' x))) :
    P.map (fun x => (restrictField O (h x), C x)) ≪ Λ.map fun x => (restrictField O (h' x), C' x) := by
  have hm : Measurable fun x => (restrictField O (h x), C x) :=
    ((N25_2.measurable_restrictField hO.le).comp hh).prodMk hC
  have hm' : Measurable fun x => (restrictField O (h' x), C' x) :=
    ((N25_2.measurable_restrictField hO'.le).comp hh').prodMk hC'
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply hm hA]
  rw [Measure.map_apply hm' hA] at h0
  let R : Fld (around O z) → PlaneRay → Prop := fun g e =>
    (moveField O (-z) (-(θ * p.σ)) g, rayCode e) ∉ A
  have hR : MeasurableSet {q : Fld (around O z) × PlaneRay | R q.1 q.2} :=
    (((measurable_moveField maps_around).comp measurable_fst).prodMk
      (measurable_rayCode.comp measurable_snd)) hA.compl
  have h1 : RefAe p V (around O z) R := by
    refine lower_proper hp hW1 hW2 (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hW3 hs' hO' hR ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hCe'] with x x1 x2
    have x3 := back_seen (p := p) (b := .proper W 0) hO'.le z θ (h' x)
    intro hx
    refine x1 ?_
    show (restrictField O (h' x), C' x) ∈ A
    exact (congrArg (fun y => y ∈ A) (Prod.ext x3 x2.symm :
      (_, rayCode (Ray.stop (around W z) V (γ' x))) = (_, C' x))).mp hx
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [upper hp hb hs hO h1, hCe] with x x1 x2 hx
  refine x1 ?_
  rw [back_seen hO.le, ← x2]; exact hx

/-- **The same stopped rays in a large window.** -/
theorem same_pair [StandardBorelSpace S] [Nonempty S] (hp : p.good) (hW1 : Greenian W) (hW2 : W ≠ ⊤)
    (hW3 : IsConnected (points W)) {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {V : Fin 2 → Window}
    {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray} {h' : S → Fld W} {γ' : S → Fin 2 → Ray}
    (hf : RayFamily b p P z θ h γ) (hh' : Measurable h') (hf' : RayFamily (.proper W 0) p Λ z θ h' γ')
    (hO : ∀ i, Ob b (z i) (V i) O) (hO' : ∀ i, Ob (.proper W 0) (z i) (V i) O)
    {q : S → Prop} (hq : ∀ᵐ s ∂Λ, q s) :
    ∀ᵐ x ∂P, ∃ s, q s ∧ ∀ i, Ray.stop (around W (z i)) (V i) (γ' s i) =
      Ray.stop (around b.U (z i)) (V i) (γ x i) := by
  obtain ⟨hh, hhe⟩ : Measurable (hf.2.2.1.1.mk h) ∧ h =ᵐ[P] hf.2.2.1.1.mk h :=
    ⟨hf.2.2.1.1.measurable_mk, hf.2.2.1.1.ae_eq_mk⟩
  have hg := family_congr hf hhe
  have key : ∀ {T : Type} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q] {a : Background}
      {f : T → Fld a.U} {δ : T → Fin 2 → Ray}, RayFamily a p Q z θ f δ → (∀ i, Ob a (z i) (V i) O) →
      (∀ᵐ x ∂Q, ∀ i, Ray.stop (around a.U (z i)) (V i) (δ x i) ∈ Good) ∧ ∃ C : Fin 2 → T → RayPath,
        (∀ i, Measurable (C i)) ∧ ∀ i, ∀ᵐ x ∂Q, C i x = rayCode (Ray.stop (around a.U (z i)) (V i) (δ x i)) := by
    intro T _ Q _ a f δ hfa hOa
    have hrg := ae_all_iff.1 (ae_rg h21 h22 hp hfa)
    refine ⟨ae_all_iff.2 fun i => (hrg i).mono fun x hx =>
      (hx.adm_stop (hOa i).zero (hOa i).exit.2.2).good, ?_⟩
    choose F hF hFe using fun i => aemeasurable_stop (hrg i) (hOa i).zero (hOa i).exit.2.2
    have hδ := fun i => (hfa.2.2.2.1 i).2.1
    refine ⟨fun i x => rayCode (F i ((hδ i).mk _ x)), fun i =>
      measurable_rayCode.comp ((hF i).comp (hδ i).measurable_mk), fun i => ?_⟩
    filter_upwards [hFe i, (hδ i).ae_eq_mk] with x x1 x2
    rw [x1, x2]
  obtain ⟨g1, C, hC, hCe⟩ := key hg hO
  obtain ⟨g1', C', hC', hCe'⟩ := key hf' hO'
  have hOU := (hO 0).le
  have hOW : O ≤ W := (hO' 0).le
  have h1 := pair_ac ((N25_2.measurable_restrictField hOU).comp hh) hC (two_ci hp hh hg hO hC hCe)
    ((N25_2.measurable_restrictField hOW).comp hh') hC' (two_ci hp hh' hf' hO' hC' hCe')
    fun i => code_ac hp hg.1 hW1 hW2 hW3 hh hh' (hg.2.2.2.1 i) (hf'.2.2.2.1 i) (hO i) (hO' i) (hC i)
      (hC' i) (hCe i) (hCe' i)
  have h2 : P.map (fun x => (C 0 x, C 1 x)) ≪ Λ.map fun s => (C' 0 s, C' 1 s) := by
    have h3 := h1.map (f := Prod.snd) measurable_snd
    rwa [Measure.map_map measurable_snd (((N25_2.measurable_restrictField hOU).comp hh).prodMk
      ((hC 0).prodMk (hC 1))), Measure.map_map measurable_snd
      (((N25_2.measurable_restrictField hOW).comp hh').prodMk ((hC' 0).prodMk (hC' 1)))] at h3
  have h4 := exists_same ((hC 0).prodMk (hC 1)).aemeasurable ((hC' 0).prodMk (hC' 1)) h2
    (q := fun s => q s ∧ (∀ i, Ray.stop (around W (z i)) (V i) (γ' s i) ∈ Good) ∧
      ∀ i, C' i s = rayCode (Ray.stop (around W (z i)) (V i) (γ' s i)))
    (hq.and (g1'.and (ae_all_iff.2 hCe')))
  filter_upwards [h4, g1, ae_all_iff.2 hCe] with x ⟨s, ⟨y1, y2, y3⟩, y4⟩ x1 x2
  refine ⟨s, y1, fun i => ?_⟩
  have h5 : C' i s = C i x := by
    fin_cases i
    · exact congrArg Prod.fst y4
    · exact congrArg Prod.snd y4
  rw [y3, x2] at h5
  rw [← rayDecode_rayCode (y2 i), h5, rayDecode_rayCode (x1 i)]

end IGBlueprint.Lib.N27_3K8
