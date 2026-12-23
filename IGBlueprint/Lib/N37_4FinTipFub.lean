import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N40_4FinTlt

/-!
# Node 37.4: almost sure properties in the fibres of the stopped part

`tip_fibre`: there is one value `w₀` of the fields in the other faces such that, for almost every stopped part `c`, almost every reply under the
law given `c` comes from a good sample with this value. `fib_same`: all these samples have the same ray up to the stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)} {D₀ : Window → SlitFace}
  {G : (C : Window) → Fld C → Response} {f : ℚ → Ray → ℤ}

/-- **The samples behind a reply.** -/
structure Src (p : Seed) (U C : Window) (a : Ray) (S : PrefixStop) (D₀ : Window → SlitFace) (G : (C : Window) → Fld C → Response) (f : ℚ → Ray → ℤ)
    (w₀ : (V : Oth U a C) → Fld V.1) (c : Curve) (x : Reply C) (y : MaxPair U) : Prop where
  ok : TOk p U a D₀ G f y
  ev : Ev U C S y.1
  rep : zOf G C y = x
  oth : wOt U a C y = w₀
  tip : tipPart S x = c

/-- **Almost sure properties in the fibres of the stopped part.** -/
theorem tip_fibre (h : Fib p U a J) (F : Fibre p U a D₀ J G) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) (hS : S.Valid) {R : MaxPair U → Prop} (hR : ∀ᵐ y ∂J, R y) {K : Curve → Measure (Reply C)}
    (hK : Given (tipLaw S (arrival C J)) (tipPart S) id K) (hf : ∀ᵐ y ∂J, TOk p U a D₀ G f y) :
    ∃ w₀, ∀ᵐ c ∂(tipLaw S (arrival C J)).map (tipPart S), ∀ᵐ x ∂K c, ∃ y, Src p U C a S D₀ G f w₀ c x y ∧ R y := by
  have := F.prob
  have hlaw : arrival C J = J.map (zOf G C) := F.law hr hC h0
  have hZ := measurable_zOf F hr hC
  have hW := measurable_wOt (C := C) hr
  have hτ := measurable_tipPart (C := C) hS
  have : Countable (Oth U a C) := by
    have := (faces_countable U a).to_subtype
    exact Function.Injective.countable (f := fun V : Oth U a C => (⟨V.1, V.2.1⟩ : {C : Window | Face U a C})) fun V W h => Subtype.ext (Subtype.mk.inj h)
  have p1 : IsProbabilityMeasure (J.map (zOf G C)) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (J.map (wOt U a C)) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  -- the pairs which come from a good sample
  have h1 : ∀ᵐ q ∂J.map fun y => (wOt U a C y, zOf G C y), ∃ y, (TOk p U a D₀ G f y ∧ R y) ∧ (wOt U a C y, zOf G C y) = q := by
    refine N22_1Fin.ae_map_of_ae' (hW.prodMk hZ) h.std (stdAe_std _) ?_
    filter_upwards [hf, hR] with y k1 k2 using ⟨y, ⟨k1, k2⟩, rfl⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable).1 (indep_zw F hr hC).symm] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  -- a good value of the other fields
  have h3 : (J.map (wOt U a C)) (Wo U a C D₀ G) ≠ 0 := by
    rw [Measure.map_apply hW (measurable_wo F)]
    have : (wOt U a C ⁻¹' Wo U a C D₀ G : Set (MaxPair U)) =ᵐ[J] {y | Enters U y.1 C} := by
      filter_upwards [hf] with y hy using propext (hy.ent_iff F.dec hC).symm
    rw [measure_congr this]; exact h0
  obtain ⟨w₀, hw₀, hw⟩ : ∃ w₀, (∀ᵐ x ∂J.map (zOf G C), ∃ y, (TOk p U a D₀ G f y ∧ R y) ∧ (wOt U a C y, zOf G C y) = (w₀, x)) ∧ w₀ ∈ Wo U a C D₀ G := by
    by_contra hn
    push Not at hn
    exact h3 (measure_eq_zero_iff_ae_notMem.2 (h2.mono fun w hw => hn w hw))
  refine ⟨w₀, ?_⟩
  -- the law of the stopped replies
  have h4 : ∀ᵐ x ∂tipLaw S (arrival C J), ∃ y, Src p U C a S D₀ G f w₀ (tipPart S x) x y ∧ R y := by
    unfold tipLaw
    rw [hlaw]
    refine (ae_restrict_iff' (measurable_rs hS)).2 ?_
    filter_upwards [hw₀] with x ⟨y, ⟨k1, k2⟩, k3⟩ hx
    have e1 : wOt U a C y = w₀ := congrArg Prod.fst k3
    have e2 : zOf G C y = x := congrArg Prod.snd k3
    exact ⟨y, ⟨k1, (k1.ev_iff F.dec hC hS).2 ⟨by rw [e2]; exact hx, by rw [e1]; exact hw⟩, e2, e1, rfl⟩, k2⟩
  have hfin : IsFiniteMeasure (tipLaw S (arrival C J)) := by unfold tipLaw; rw [hlaw]; infer_instance
  have : Nonempty (Reply C) := ⟨(default, 0)⟩
  refine (N40_4Fin.trans_ae hK (stdAe_std _) (stdAe_std _) (q := fun c x => tipPart S x = c ∧ ∃ y, Src p U C a S D₀ G f w₀ (tipPart S x) x y ∧ R y)
    (h4.mono fun x hx => ⟨rfl, hx⟩)).mono fun c hc => hc.mono fun x ⟨k1, y, k2, k3⟩ => ⟨y, ?_, k3⟩
  exact ⟨k2.ok, k2.ev, k2.rep, k2.oth, k1⟩

namespace Src

variable {w₀ : (V : Oth U a C) → Fld V.1} {c : Curve} {x x' : Reply C} {y y' : MaxPair U}

theorem hit (h : Src p U C a S D₀ G f w₀ c x y) (hS : S.Valid) : THit U C S y.1 (Tt U C S y.1) := Tt_hit h.ok.gd.fine hS h.ev

theorem bt (h : Src p U C a S D₀ G f w₀ c x y) (hC : Face U a C) (hS : S.Valid) : Bt U C y.1 (Tt U C S y.1) = c := by
  rw [← h.ok.tip_eq hC hS h.ev, h.rep, h.tip]

theorem fld (h : Src p U C a S D₀ G f w₀ c x y) : restrictField C y.2 = x.2 := congrArg Prod.snd h.rep

theorem part (h : Src p U C a S D₀ G f w₀ c x y) (hC : Face U a C) (hS : S.Valid) : resp U y.1 C = x.1 := by
  rw [h.ok.read C hC ⟨_, (h.hit hS).1⟩]; exact congrArg Prod.fst h.rep

/-- **The samples of one stopped part have the same ray up to the stop.** -/
theorem same (h : Src p U C a S D₀ G f w₀ c x y) (h' : Src p U C a S D₀ G f w₀ c x' y') (hD : SlitFace.decomposition p U a D₀) (hC : Face U a C)
    (hopn : IsOpen (points U \ Ray.rangeAt U 0 a)) (hS : S.Valid) :
    Tt U C S y'.1 = Tt U C S y.1 ∧ (RayCut.cut (Tt U C S y.1)).sample y.1 = (RayCut.cut (Tt U C S y.1)).sample y'.1 := by
  have h1 := h.ok.ft_inj hD hC hopn hS h'.ok h.ev h'.ev (by rw [h.rep, h'.rep, h.tip, h'.tip]) (by rw [h.oth, h'.oth])
  rw [Ft_ev h.ev, Ft_ev h'.ev] at h1
  have e1 : Tt U C S y.1 = Tt U C S y'.1 := congrArg (fun z => z.2.1) h1
  have e2 := congrArg (fun z => z.2.2) h1
  simp only [← e1] at e2
  exact ⟨e1.symm, h.ok.gd.code h'.ok.gd e2⟩

end Src

end IGBlueprint.Lib.N37_4Fin
