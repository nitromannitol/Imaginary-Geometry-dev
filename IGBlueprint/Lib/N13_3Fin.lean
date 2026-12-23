import IGBlueprint.Lib.N13_1Fin
import IGBlueprint.Lib.N13_2Fin
import IGBlueprint.Lib.Stm13_3
import IGBlueprint.Bridges
import IGBlueprint.Lib.N13_3FinCon
import IGBlueprint.Lib.N9_4Fin
import IGBlueprint.S07

/-!
# Node 13.3: the conditional law of a path under a competing pair of conditional laws

`n13_3`: the frozen statement of node 13.3, without hypotheses. The exchange of the path with a second path drawn given
the shields and the end segments, weighted by the share of the two densities, is symmetric for the law `Q` of the
profile. By continuity and by the support of the end segments under `Q` this holds at every pair of end segments. A law
with the two given conditional laws is then compared with the reference law: its weight takes the same value at the two
paths, hence is constant at every pair of end segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory BoundedContinuousFunction

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin

section Input

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k n : ℝ} {p : Profile} {T : Sys Curve Shields StubPair}

/-- The kernel of the shields is the kernel of the walks, seen through their shields. -/
theorem ks_eq (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) :
    T.ks x = (wk k p x).map shields := by rw [hT.ks x hx, wk_shields hp hk hx]

/-- The hypotheses of the node, in terms of the system. -/
theorem red_given (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {ν : Measure Curve}
    {J : Measure (Curve × Shields)} [IsProbabilityMeasure J] (hx : J.map Prod.fst = ν) (hm : ∀ᵐ x ∂ν, Middle x)
    (hK : Given J Prod.fst Prod.snd (fun x => (p.K k x).map shields)) (hH : Given J Prod.snd Prod.fst (p.redraw k)) :
    Red k T ν := by
  have := hT.ok.ps
  have : IsProbabilityMeasure ν := by
    rw [← hx]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e : J = ν ⊗ₘ T.ks := Measure.ext_of_lintegral _ fun Λ hΛ => by
    rw [← (joint_lint hx hK (Λ := Λ) hΛ.aemeasurable).2, Measure.lintegral_compProd hΛ]
    refine lintegral_congr_ae (hm.mono fun x hx => ?_)
    show ∫⁻ s, Λ (x, s) ∂(p.K k x).map shields = ∫⁻ s, Λ (x, s) ∂T.ks x
    rw [ks_eq hT hk hp hx, K_eq hw]
  intro Λ hΛ
  rw [← e]
  have h1 := (N8_1Fin.given_lint hH (Λ := fun z : Shields × Curve => Λ (z.2, z.1)) hΛ.aemeasurable).2.2
  refine h1.symm.trans (lintegral_congr fun w => ?_)
  show ∫⁻ y, Λ (y, w.2) ∂p.redraw k w.2 = _
  rw [redraw_eq hw]

/-- The same for a balanced law. -/
theorem red_bal (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) {Q : Measure Curve} [IsProbabilityMeasure Q]
    (hm : ∀ᵐ x ∂Q, Middle x) (hb : Bal k p Q) : Red k T Q := by
  have := hT.ok.ps
  have hG : ∀ᵐ w ∂Q ⊗ₘ T.ks, w ∈ GP := by
    have := Sys.ae_Gd hT.ok (μ := Q) (by rw [hT.hX]; exact hm)
    rwa [hT.hG] at this
  obtain ⟨L, hL, l1, l2, lG⟩ := exists_first hk (fam hk) hp hm
  have eL : L.map msh = Q ⊗ₘ T.ks := Measure.ext_of_lintegral _ fun Λ hΛ => by
    have mm' : Measurable msh := measurable_msh
    rw [lintegral_map hΛ mm', ← (joint_lint l1 l2 (Λ := fun z => Λ (msh z)) (hΛ.comp mm').aemeasurable).2,
      Measure.lintegral_compProd hΛ]
    refine lintegral_congr_ae (hm.mono fun x hx => ?_)
    have hx' : Measurable fun s => Λ (x, s) := hΛ.comp measurable_prodMk_left
    show ∫⁻ W, Λ (x, shields W) ∂wk k p x = ∫⁻ s, Λ (x, s) ∂T.ks x
    rw [ks_eq hT hk hp hx, lintegral_map hx' measurable_shields]
  obtain ⟨J, hJ, j1, j2⟩ := exists_joint (K := fun w : Curve × Shields => rd k w.2) (rd_aem hk hG)
    (hG.mono fun w h => rd_prob hk h)
  let sh : (Curve × Shields) × Curve → Curve × Shields := fun z => (z.2, z.1.2)
  have msh' : Measurable sh := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have pJ : IsProbabilityMeasure (J.map sh) := (Measure.isProbabilityMeasure_map_iff msh'.aemeasurable).2 hJ
  have e : Q ⊗ₘ T.ks = J.map sh := Measure.ext_of_integral_mul_boundedContinuousFunction fun F h => by
    have mF := F.continuous.measurable
    have mh := h.continuous.measurable
    obtain ⟨i1, i2⟩ := joint_int j1 j2 (Λ := fun z => F z.2 * h z.1.2)
      ((mF.comp measurable_snd).mul (mh.comp (measurable_snd.comp measurable_fst))).aemeasurable (C := ‖F‖ * ‖h‖)
      (.of_forall fun z => by
        rw [abs_mul]; exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _))
    have i3 : ∀ w : Curve × Shields, ∫ y, F y * h w.2 ∂rd k w.2 = ρI k F w.2 * h w.2 := fun w => by
      rw [integral_mul_const]; rfl
    simp only [i3] at i1 i2
    have mFh : Measurable fun w : Curve × Shields => F w.1 * h w.2 :=
      (mF.comp measurable_fst).mul (mh.comp measurable_snd)
    rw [integral_map msh'.aemeasurable mFh.aestronglyMeasurable]
    show _ = ∫ z, F z.2 * h z.1.2 ∂J
    rw [← i2, ← eL]
    rw [← eL] at i1
    have mm' : Measurable msh := measurable_msh
    rw [integral_map mm'.aemeasurable mFh.aestronglyMeasurable,
      integral_map mm'.aemeasurable i1.aestronglyMeasurable]
    obtain ⟨⟨-, a1⟩, -, a2⟩ := bal_sides hk l1 l2 lG F h
    exact a1.symm.trans ((hb F h).trans a2)
  intro Λ hΛ
  have h1 := (joint_lint j1 j2 (Λ := fun z => Λ (z.2, z.1.2)) (hΛ.comp msh').aemeasurable).2
  rw [h1]
  conv_lhs => rw [e]
  exact lintegral_map hΛ msh'

end Input

/-- **Node 13.3.** -/
theorem n13_3 : IGBlueprint.Lib.Stm.n13_3 := by
  intro k hk p hp hw n hn ν J hj hx hm hK hH
  have hn0 : 0 < n := hn.1
  have hν : IsProbabilityMeasure ν := by
    rw [← hx]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hj
  obtain ⟨T, hT⟩ := exists_sys hk hp hw hn0
  have O := ok IGBlueprint.n7_4 hk (hTop hk) hp hw
  have hQ := (Q_facts hk hp O.fin).1
  have hQm := Q_mid hk hp hw O.fin
  have bQ := bal_of_red hT hk hp hw hn0 hQm (red_bal hT hk hp hQm O.bal)
  obtain ⟨q1, q2⟩ := wd_of_cond hT hk hp hw hQm (Lib.N13_1Fin.n13_1_of IGBlueprint.n7_4 k hk p hp hw n hn whole good_none).1
  have hs : ∀ x ∈ T.X₀, Sym ((Sg T.ks T.kg (T.kb x)).withDensity T.θ) := fun x hx => by
    rw [hT.hX] at hx
    exact ext_all hT hk hp hw hn0 hQm
      (fun y hy ε hε => (Lib.N13_2Fin.n13_2_of IGBlueprint.n7_4 k hk p hp hw n hn _ (adm_none hy hn0).2.1).2.2 ε hε)
      (fun Φ hΦ C hC hb => Sys.Q_step hT.ok (by rw [hT.hX]; exact hQm) bQ q1 q2 hΦ hC hb) hx
  obtain ⟨m1, m2⟩ := Sys.main hT.ok (ν := ν) (by rw [hT.hX]; exact hm)
    (bal_of_red hT hk hp hw hn0 hm (red_given hT hk hp hw hx hm hK hH)) hs
  exact cond_of_wd hT hk hp hw hn0 hm m1 m2

end IGBlueprint.Lib.N13_3Fin
