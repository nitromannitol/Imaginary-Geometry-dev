import IGBlueprint.Lib.N37_4FinTipGau
import IGBlueprint.Lib.N37_4FinTipHar

/-!
# Node 37.4: the law of the field given a stopped part

`tip_char`: under the conditional law given the stopped part, each test of the field in the face is normal, with the variance of the face
without the stopped part. `tip_mean`: there is a harmonic mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive encR decR)
open InteractingSLE.GFF (testIncl coe_testIncl)
open LQGMetric (distGen)

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)} {D₀ : Window → SlitFace}
  {G : (C : Window) → Fld C → Response}

theorem stdAe_restrict {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (h : StdAe P) (E : Set Ω) : StdAe (P.restrict E) := by
  obtain ⟨S, i1, i2, c, d, hc, hd, hdc⟩ := h
  exact ⟨S, i1, i2, c, d, hc, hd, ae_restrict_of_ae hdc⟩

theorem stdAe_std {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) : StdAe P :=
  ⟨Ω, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- The window off the ray at any time is the complement. -/
theorem wn_points (h : Fib p U a J) {q : Ray} (hq : N25_1Fin.Rg p U q) {T : ℝ} (hT : T ∈ Alive U q) :
    points (Wn U a q T) = points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut T).pointsSeen U 0 q) := by
  have h1 : IsClosed ((RayCut.cut T).pointsSeen U 0 q) :=
    (N30_2FinE.seen_compact (U := U) (w := 0) (c := .cut T) (by rw [N25_6Fin.around_zero]; exact hq)
      (show Ray.live (around U 0) _ _ by rw [N25_6Fin.around_zero]; exact hT) (by simp)).isClosed
  have h2 : IsOpen (points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut T).pointsSeen U 0 q)) := by
    rw [← sdiff_sdiff]; exact h.opn.sdiff h1
  exact h2.interior_eq

section Fibre

variable (h : Fib p U a J) (F : Fibre p U a D₀ J G) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) (hC : Face U a C)
  (h0 : J {y | Enters U y.1 C} ≠ 0) (hS : S.Valid)
include h F hr hC hS

/-- The event of the stop is known from the record, and the record is read from the stopped part and the other faces. -/
theorem ft_facts : Known J (observed (Ft U C S)) {y | Ev U C S y.1} ∧
    (∃ g : Curve × ((V : Oth U a C) → Fld V.1) → Bool × ℝ × N28_2Fin.RayStd, Measurable g ∧ ∀ᵐ y ∂J, y ∈ {y : MaxPair U | Ev U C S y.1} →
      Ft U C S y = g (tipPart S (zOf G C y), wOt U a C y)) ∧
    ∃ f : Bool × ℝ × N28_2Fin.RayStd → Curve, Measurable f ∧ ∀ᵐ y ∂J, y ∈ {y : MaxPair U | Ev U C S y.1} → tipPart S (zOf G C y) = f (Ft U C S y) := by
  have := F.prob
  have hD := F.dec
  obtain ⟨i, hok⟩ := ae_tok h F
  have hF := aem_ft (C := C) h.good hS
  have hZ := measurable_zOf F hr hC
  have hW := measurable_wOt (C := C) hr
  have hτ : Measurable fun y : MaxPair U => tipPart S (zOf G C y) := (measurable_tipPart hS).comp hZ
  have hnull := null_ev (C := C) h.good hS
  have hbool : ∀ y : MaxPair U, Ev U C S y.1 ↔ (Ft U C S y).1 = true := fun y => by
    by_cases hy : Ev U C S y.1
    · rw [Ft_ev hy]; simp [hy]
    · unfold Ft; rw [ite_eq_right hy]; simp [hy]
  refine ⟨known_iff.2 ⟨Prod.fst ⁻¹' {true}, measurable_fst (measurableSet_singleton _), ae_of_all _ fun y => hbool y⟩, ?_, ?_⟩
  · have : Countable (Oth U a C) := by
      have := (faces_countable U a).to_subtype
      exact Function.Injective.countable (f := fun V : Oth U a C => (⟨V.1, V.2.1⟩ : {C : Window | Face U a C})) fun V W h => Subtype.ext (Subtype.mk.inj h)
    obtain ⟨E', hE', he⟩ := hnull
    have hfin : IsFiniteMeasure (J.restrict E') := inferInstance
    obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (P := J.restrict E') (stdAe_restrict h.std E') (F := fun y => (tipPart S (zOf G C y), wOt U a C y))
      (hτ.prodMk hW).aemeasurable (hF.mono_measure Measure.restrict_le_self) (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
      (E := {y | TOk p U a D₀ G i y ∧ Ev U C S y.1}) (by
        rw [ae_restrict_iff' hE']
        filter_upwards [hok, he] with y h1 h2 h3
        exact ⟨h1, (Iff.of_eq h2).2 h3⟩) (by
        rintro y ⟨k1, k2⟩ y' ⟨k1', k2'⟩ hyy
        exact k1.ft_inj hD hC h.opn hS k1' k2 k2' (congrArg Prod.fst hyy) (congrArg Prod.snd hyy))
    refine ⟨g, hg, ?_⟩
    filter_upwards [(ae_restrict_iff' hE').1 hge, he] with y h1 h2 h3
    exact h1 ((Iff.of_eq h2).1 h3)
  · refine (factor_on h.std hF hτ.aemeasurable hnull hok ?_).2
    intro y hy y' hy' hyy hE
    have hE' : Ev U C S y'.1 := (hbool y').2 (hyy ▸ (hbool y).1 hE)
    refine ⟨hE', ?_⟩
    rw [hy.tip_eq hC hS hE, hy'.tip_eq hC hS hE']
    have hT := Tt_hit hy.gd.fine hS hE
    have hE1 := hE
    rw [Ft_ev hE, Ft_ev hE'] at hyy
    have e1 : Tt U C S y.1 = Tt U C S y'.1 := congrArg (fun z => z.2.1) hyy
    have e2 := congrArg (fun z => z.2.2) hyy
    simp only [← e1] at e2
    have hA := agree_of_sample hy.gd.fine hy'.gd.fine hT.1.1 (hy.gd.code hy'.gd e2)
    rw [← e1]
    exact (hA.bt hy.gd.fine hy'.gd.fine hT.1 le_rfl).symm

/-- **Each test is normal given the stopped part.** -/
theorem tip_char {K : Curve → Measure (Reply C)} (hK : Given (tipLaw S (J.map (zOf G C))) (tipPart S) id K) (φ : Test C) :
    ∀ᵐ y ∂J, Ev U C S y.1 → ∃ m : ℝ, ∀ t : ℝ, ∫ x : Reply C, cis (t * x.2 φ) ∂K (tipPart S (zOf G C y)) =
      charGaussian (t * m) (t ^ 2 * greenCov (points (Rm C (tipPart S (zOf G C y)))) φ φ) := by
  have := F.prob
  have hD := F.dec
  obtain ⟨i, hok⟩ := ae_tok h F
  obtain ⟨k1, k2, k3⟩ := ft_facts h F hr hC hS
  have hN := h.nor_tip (C := C) hS (testIncl C U φ)
  have he : (fun y : MaxPair U => y.2 (testIncl C U φ)) = fun y => (zOf G C y).2 φ := funext fun y => (part_apply hC.le y.2 φ).symm
  rw [he] at hN
  have : Nonempty (Reply C) := ⟨(default, 0)⟩
  have h1 := drop_char (measurable_zOf F hr hC).aemeasurable (measurable_wOt (C := C) hr).aemeasurable (indep_zw F hr hC) (measurable_rs (C := C) hS)
    (measurable_wo F) (measurable_tipPart hS) hK (aem_ft (C := C) h.good hS) (E := {y | Ev U C S y.1}) (hok.mono fun y hy => hy.ev_iff hD hC hS) k1 k2 k3
    (ψ := fun x : Reply C => x.2 φ) ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd) hN
  filter_upwards [h1, hok] with y h2 hy hE
  obtain ⟨m, hm⟩ := h2 hE
  refine ⟨m, fun t => ?_⟩
  rw [hm t]
  have hT := Tt_hit hy.gd.fine hS hE
  rw [green_tip hy.gd.fine h.org h.opn hC hT.1 (wn_points h hy.rg hT.1.1) φ, hy.tip_eq hC hS hE]

include h0 in
/-- **From the samples to the stopped parts.** -/
theorem tip_transfer {R : Curve → Prop} (h1 : ∀ᵐ y ∂J, Ev U C S y.1 → R (tipPart S (zOf G C y))) :
    ∀ᵐ c ∂(tipLaw S (arrival C J)).map (tipPart S), R c := by
  have := F.prob
  have hlaw : arrival C J = J.map (zOf G C) := F.law hr hC h0
  have hZ := measurable_zOf F hr hC
  have hτ := measurable_tipPart (C := C) hS
  rw [hlaw]
  obtain ⟨i, hok⟩ := ae_tok h F
  obtain ⟨E', hE', he⟩ := null_ev (C := C) h.good hS
  have k1 : ∀ᵐ y ∂J.restrict E', R (tipPart S (zOf G C y)) := by
    rw [ae_restrict_iff' hE']
    filter_upwards [h1, he] with y k1 k2 k3 using k1 ((Iff.of_eq k2).2 k3)
  have k2 := ae_map_of_ae' (P := J.restrict E') (hτ.comp hZ) (stdAe_restrict h.std E') (stdAe_std _) (p := R) k1
  refine Measure.AbsolutelyContinuous.ae_le (Measure.AbsolutelyContinuous.mk fun B hB h3 => ?_) k2
  rw [Measure.map_apply (hτ.comp hZ) hB, Measure.restrict_apply ((hτ.comp hZ) hB)] at h3
  have h4 : (((tipPart S) ∘ zOf G C) ⁻¹' B ∩ E' : Set (MaxPair U)) =ᵐ[J] (zOf G C ⁻¹' (tipPart S ⁻¹' B ∩ Rs S C) ∩ wOt U a C ⁻¹' Wo U a C D₀ G : Set (MaxPair U)) := by
    filter_upwards [hok, he] with y k3 k4
    have k5 : y ∈ E' ↔ zOf G C y ∈ Rs S C ∧ wOt U a C y ∈ Wo U a C D₀ G := (Iff.of_eq k4).symm.trans (k3.ev_iff F.dec hC hS)
    refine propext ?_
    show (tipPart S (zOf G C y) ∈ B ∧ y ∈ E') ↔ (tipPart S (zOf G C y) ∈ B ∧ zOf G C y ∈ Rs S C) ∧ wOt U a C y ∈ Wo U a C D₀ G
    rw [k5, and_assoc]
  rw [measure_congr h4, (indep_zw F hr hC).measure_inter_preimage_eq_mul _ _ ((hτ hB).inter (measurable_rs hS)) (measurable_wo F)] at h3
  have h5 : J (wOt U a C ⁻¹' Wo U a C D₀ G) ≠ 0 := by
    have : (wOt U a C ⁻¹' Wo U a C D₀ G : Set (MaxPair U)) =ᵐ[J] {y | Enters U y.1 C} := by
      filter_upwards [hok] with y hy using propext (hy.ent_iff F.dec hC).symm
    rw [measure_congr this]; exact h0
  rw [Measure.map_apply hτ hB]
  unfold tipLaw
  rw [Measure.restrict_apply (hτ hB)]
  show J.map (zOf G C) (tipPart S ⁻¹' B ∩ Rs S C) = 0
  rw [Measure.map_apply hZ ((hτ hB).inter (measurable_rs hS))]
  exact (mul_eq_zero.1 h3).resolve_right h5

include h0 in
/-- **The mean of the field given the stopped part.** -/
theorem tip_mean {M₀ : Fld C} (hM₀ : MeanIn C J M₀) {K : Curve → Measure (Reply C)} (hK : Given (tipLaw S (arrival C J)) (tipPart S) id K) :
    ∀ᵐ c ∂(tipLaw S (arrival C J)).map (tipPart S), ∃ M : Fld C, Gau (Rm C c) (K c) (Prod.snd : Reply C → Fld C) M ∧ HarmonicDist M (points (Rm C c)) := by
  have := F.prob
  have hCadm : LQGMetric.ZBAdmissible C := InteractingSLE.GFF.zbAdmissible_mono hC.le h.adm
  have hlaw : arrival C J = J.map (zOf G C) := F.law hr hC h0
  have hprob := F.prob_arrival hr hC h0
  have hZ := measurable_zOf F hr hC
  have hW := measurable_wOt (C := C) hr
  have hτ := measurable_tipPart (C := C) hS
  rw [hlaw] at hK ⊢
  obtain ⟨i, hok⟩ := ae_tok h F
  -- all tests
  have h1 : ∀ᵐ y ∂J, Ev U C S y.1 → ∀ j, ∃ m : ℝ, ∀ t : ℝ, ∫ x : Reply C, cis (t * x.2 (distGen C j)) ∂K (tipPart S (zOf G C y)) =
      charGaussian (t * m) (t ^ 2 * greenCov (points (Rm C (tipPart S (zOf G C y)))) (distGen C j) (distGen C j)) := by
    filter_upwards [ae_all_iff.2 fun j => tip_char h F hr hC hS hK (distGen C j)] with y hy hE j using hy j hE
  have h2 : ∀ᵐ c ∂(tipLaw S (J.map (zOf G C))).map (tipPart S), ∀ j, ∃ m : ℝ, ∀ t : ℝ, ∫ x : Reply C, cis (t * x.2 (distGen C j)) ∂K c =
      charGaussian (t * m) (t ^ 2 * greenCov (points (Rm C c)) (distGen C j) (distGen C j)) := hlaw ▸ tip_transfer h F hr hC h0 hS h1
  -- the harmonic mean
  have hG₀ : Gau C (J.map (zOf G C)) (Prod.snd : Reply C → Fld C) M₀ := by
    have hp : IsProbabilityMeasure (J.map (zOf G C)) := hlaw ▸ hprob
    have k1 : (J.map (zOf G C)).map Prod.snd = gffLaw C (hvalue M₀) := by
      rw [Measure.map_map measurable_snd hZ]; exact hM₀.2
    have k2 := (green_of_mean hCadm hM₀.1 k1).2.2
    intro φ
    obtain ⟨x, hx⟩ := (k2 φ).exists
    rw [condExp_bot] at hx
    exact hx
  have hp : IsProbabilityMeasure (J.map (zOf G C)) := hlaw ▸ hprob
  have : Nonempty (Reply C) := ⟨(default, 0)⟩
  have h3 := harm_of_fib hCadm measurable_snd hG₀ hM₀.1 (E := {x | x.1.reaches S ∧ atFreeTip C (tipPart S x)}) (F := tipPart S) hK
    (A := fun c => Rm C c) fun c => rm_le C c
  filter_upwards [h2, h3, hK.2.2.2.1] with c h4 h5 h6
  have hq : IsProbabilityMeasure ((K c).map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  obtain ⟨M, hM⟩ := exists_mean_dist (μ := (K c).map Prod.snd) hCadm (rm_le C c) fun j => by
    obtain ⟨m, hm⟩ := h4 j
    refine ⟨m, fun t => ?_⟩
    rw [← hm t]
    exact integral_map (f := fun T : Fld C => cis (t * T (distGen C j))) measurable_snd.aemeasurable
      (N30_5Fin.continuous_cisR.measurable.comp ((LQGMetric.measurable_distOn_apply _).const_mul t)).aestronglyMeasurable
  have hM' : Gau (Rm C c) (K c) (Prod.snd : Reply C → Fld C) M := fun φ => by
    rw [← hM φ]
    exact (integral_map (f := fun T : Fld C => cis (T φ)) measurable_snd.aemeasurable
      (N25_6Fin.measurable_cis_apply φ).aestronglyMeasurable).symm
  exact ⟨M, hM', h5 M hM'⟩

end Fibre

end IGBlueprint.Lib.N37_4Fin
