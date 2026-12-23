import IGBlueprint.Lib.N77_5FinPrdSlwUni

/-!
# 77.5, `SecondLaw`: the path between the tips is the middle piece of the chord,

`mid_eq`: the middle of `X` is the image of the piece of the chord between its two tips.

-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch Cl exists_cl Rd exists_rd outS once Nice ord_lifts Chord)
open IGBlueprint.Lib.N77_5FinFst.Len (Lift lift_of exists_cht exists_clk ChT Clk arc inv inv_spec inv_cont inv_left ex cpt_room)

local notation "I" => unitInterval

variable {Y X : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t a b : ℝ}

/-- A piece of the curve below a piece of the line. -/
theorem clk_part {β : Passage} {φ ψ : ℝ → ℝ} (C : Clk X β φ ψ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    X.part (φ x) (φ y) = Curve.ofFun fun u => ex β (x + (y - x) * u) := by
  have hJ : ∀ u ∈ Icc 0 (y - x), x + u ∈ I := fun u hu => ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩
  refine (N11_1FinFin.upTo_clock (F := fun u => ex β (x + u)) (G := fun u => X.run (φ x + u)) (φ := fun u => φ (x + u) - φ x)
    (sub_nonneg.2 hxy) (by simp) (by simp) ?_ ?_ ?_ fun u hu => ?_).symm
  · intro u hu v hv huv
    exact sub_le_sub_right (C.mono.monotoneOn (hJ u hu) (hJ v hv) (by linarith)) _
  · exact (C.cφ.comp (by fun_prop) hJ).sub continuousOn_const
  · exact ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  · simp only [add_sub_cancel]
    exact (C.run _ (hJ u hu)).symm

/-- A point of the lift off the second path is visited once. -/
theorem visit_one (hX : Nice X Y) {r : ℝ} (ho : ∀ x, Complex.exp ((relativeLift (heldLift Y) X).pos r) ≠ Complex.exp ((heldLift Y).pos x))
    {x : ℝ} (hx : x ∈ I) (e : X.run x = pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))) :
    X.firstTime {pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))} = x := by
  obtain ⟨⟨c, κ, R⟩, -⟩ := rays hX
  have hc := core_of_ordered (ord_lifts hX.ord)
  have h1 := R.single (s := c.symm r) (by rw [c.apply_symm_apply]; exact fun _ => once hc ho)
  rw [c.apply_symm_apply] at h1
  have h2 : x = κ (c.symm r) := by
    have : x ∈ X.times (pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))) := ⟨hx, e⟩
    rwa [h1] at this
  have h3 : {u ∈ I | X.run u ∈ ({pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))} : Set Sph)} = {κ (c.symm r)} := h1
  unfold Curve.firstTime
  rw [h3, csInf_pair, ← h2]
  exact inf_eq_right.2 hx.2

/-- **The middle path.** -/
theorem mid_eq (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b) :
    mid (retainedPair X s t).1 (outS (retainedPair X s t)) X = ((ch Y (L i) X).part a b).map (lensMap (L i)) := by
  have hv := (hF.inc i).1.1
  have ho := ord_lifts hX.ord
  have hc := core_of_ordered ho
  have hl := lift_of hF hX.ord
  obtain ⟨p, q, S⟩ := N77_5Second.exists_span hv hl.ord.triple.hb (hl.ord.crosses i).1
  obtain ⟨χ, H⟩ := exists_cht hF hl S
  obtain ⟨φ, ψ, C⟩ := exists_clk ho.2.1
  obtain ⟨σ, hσ, rfl⟩ := H.surj a (Ioo_subset_Icc_self T.one.1)
  obtain ⟨τ, hτ, rfl⟩ := H.surj b (Ioo_subset_Icc_self T.two.1)
  have hστ : σ < τ := (H.mono.lt_iff_lt hσ hτ).1 T.lt
  have sub : Icc p q ⊆ I := Icc_subset_Icc S.s0.1 S.t1.2
  have hroom : ∀ u ∈ Icc p q, pt (lineArc (relativeLift (heldLift Y) X).pos u) ∈ closure (L i).room := fun u hu =>
    N77_5Second.span_room hl.ord.triple.hb S (hl.ord.crosses i) hu
  have see : ∀ u ∈ Icc p q, lensMap (L i) ((ch Y (L i) X).run (χ u)) = ex (relativeLift (heldLift Y) X) u := fun u hu => by
    rw [H.run u hu]
    show expPacked ((L i).chart _) = _
    rw [(inv_spec hv (hroom u hu)).2]
  have tip : ∀ u ∈ Icc p q, χ u ∈ Ioo (0 : ℝ) 1 → (ch Y (L i) X).run (χ u) ∈ half → X.firstTime {lensMap (L i) ((ch Y (L i) X).run (χ u))} = φ u := by
    intro u hu h1 h2
    obtain ⟨θ, C'⟩ := exists_cl hc (hF.inc i).1
    have e := (C'.half (Lin.lift_ok hc (hF.inc i).1) (Ioo_subset_Icc_self h1) h2).2
    have h3 := off_line hc (hF.inc i).1 (cl_dom C' hv h1 h2)
    rw [show lensMap (L i) ((ch Y (L i) X).run (χ u)) = _ from e]
    refine visit_one hX h3 (C.mφ (sub hu)) ?_
    rw [C.run u (sub hu), ← see u hu]
    exact e
  have e1 := tip σ hσ T.one.1 T.one.2.1
  have e2 := tip τ hτ T.two.1 T.two.2.1
  rw [show lensMap (L i) _ = _ from T.one.2.2] at e1
  rw [show lensMap (L i) _ = _ from T.two.2.2] at e2
  show X.part (X.firstTime _) (X.firstTime _) = _
  rw [e1, e2, clk_part C (sub hσ) (sub hτ) hστ.le, H.part σ hσ τ hτ hστ.le]
  have hin : ∀ u ∈ I, σ + (τ - σ) * u ∈ Icc p q := fun u hu => by
    constructor <;> nlinarith [hu.1, hu.2, hσ.1, hτ.2]
  have hAu : ContinuousOn (fun u => pt (lineArc (relativeLift (heldLift Y) X).pos (σ + (τ - σ) * u))) I :=
    ((arc_cont hc.lg).mono sub).comp (by fun_prop) hin
  have hBu : ContinuousOn (fun u => inv (L i) (pt (lineArc (relativeLift (heldLift Y) X).pos (σ + (τ - σ) * u)))) I :=
    (inv_cont hv).comp hAu fun u hu => hroom _ (hin u hu)
  rw [arc, N62_7Fin.map_ofFun hAu hBu, N62_7Fin.map_ofFun hBu ((lens_cont' hF hX i).comp hBu fun u hu => (inv_spec hv (hroom _ (hin u hu))).1)]
  refine N1_2.ofFun_congr fun u hu => ?_
  show _ = expPacked ((L i).chart _)
  rw [(inv_spec hv (hroom _ (hin u hu))).2]

end IGBlueprint.Lib.N77_5FinPrd.Slw
