import IGBlueprint.Lib.N13_3FinInst

/-!
# Node 13.3: the exchange is continuous in the end segments

`StC`: functions of two paths with common shields and common end segments which are continuous when the end segments
converge as well. `sig_lim`: the integral of such a function under the law of the exchange, started from the reference
law, is a continuous function of the end segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem co_seq {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {J : Set X}
    (h : ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ J) → a ∈ J → Tendsto x atTop (𝓝 a) →
      Tendsto (fun n => f (x n)) atTop (𝓝 (f a))) : ContinuousOn f J :=
  continuousOn_iff_continuous_domRestrict.2 (continuous_iff_seqContinuous.2 fun u a hu =>
    h (fun n => u n) a (fun n => (u n).2) a.2 ((continuous_subtype_val.tendsto a).comp hu))

theorem int_bd {Y : Type} [MeasurableSpace Y] {μ : Measure Y} (hμ : IsProbabilityMeasure μ) {f : Y → ℝ} {C : ℝ}
    (h : ∀ y, |f y| ≤ C) : |∫ y, f y ∂μ| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C) (.of_forall h)
  rw [probReal_univ, mul_one] at h1
  exact h1

variable {k n : ℝ} {p : Profile} {T : Sys Curve Shields StubPair}

/-- Two paths with the same shields and the same end segments. -/
def Wd (n : ℝ) : Set ((Curve × Shields) × Curve) :=
  {z | z.1 ∈ GP ∧ (z.2, z.1.2) ∈ GP ∧ takeStubs n z.2 = takeStubs n z.1.1}

/-- Continuity when the end segments converge as well. -/
def StC (n : ℝ) (Ψ : (Curve × Shields) × Curve → ℝ) : Prop :=
  ∀ (z : ℕ → (Curve × Shields) × Curve) (w : (Curve × Shields) × Curve), (∀ i, z i ∈ Wd n) → w ∈ Wd n →
    Tendsto z atTop (𝓝 w) → Tendsto (fun i => takeStubs n (z i).1.1) atTop (𝓝 (takeStubs n w.1.1)) →
    Tendsto (fun i => Ψ (z i)) atTop (𝓝 (Ψ w))

/-- The mean over the second path. -/
def F3 (T : Sys Curve Shields StubPair) (Ψ : (Curve × Shields) × Curve → ℝ) (w : Curve × Shields) : ℝ :=
  ∫ y, Ψ (w, y) ∂T.kg w

/-- The mean over the shields and the second path. -/
def F2 (T : Sys Curve Shields StubPair) (Ψ : (Curve × Shields) × Curve → ℝ) (x : Curve) : ℝ :=
  ∫ s, F3 T Ψ (x, s) ∂T.ks x

variable (hT : Spec k n p T) {Ψ : (Curve × Shields) × Curve → ℝ} {C : ℝ}
include hT

theorem F3_bd (hC : ∀ z, |Ψ z| ≤ C) (w : Curve × Shields) : |F3 T Ψ w| ≤ C := by
  have := hT.ok.pg
  exact int_bd inferInstance fun y => hC _

theorem F2_bd (hC : ∀ z, |Ψ z| ≤ C) (x : Curve) : |F2 T Ψ x| ≤ C := by
  have := hT.ok.ps
  exact int_bd inferInstance fun y => F3_bd hT hC _

theorem mF3 (hm : Measurable Ψ) : Measurable (F3 T Ψ) := by
  have := hT.ok.pg
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := T.kg)).measurable

theorem mF2 (hm : Measurable Ψ) : Measurable (F2 T Ψ) := by
  have := hT.ok.ps
  exact ((mF3 hT hm).stronglyMeasurable.integral_kernel_prod_right' (κ := T.ks)).measurable

theorem F3_lim (hk : ordinary k) (hn : 0 < n) (hC : ∀ z, |Ψ z| ≤ C)
    (hΨ : StC n Ψ) {z : ℕ → Curve × Shields} {w : Curve × Shields} (hz : ∀ i, z i ∈ GP) (hw' : w ∈ GP)
    (hl : Tendsto z atTop (𝓝 w)) (hs : Tendsto (fun i => takeStubs n (z i).1) atTop (𝓝 (takeStubs n w.1))) :
    Tendsto (fun i => F3 T Ψ (z i)) atTop (𝓝 (F3 T Ψ w)) := by
  have := hT.ok.pg
  let G : Set ((StubPair × (Curve × Shields)) × Curve) :=
    {v | (v.1.2, v.2) ∈ Wd n ∧ takeStubs n v.1.2.1 = v.1.1}
  have m1 : Measurable fun v : (StubPair × (Curve × Shields)) × Curve => v.1.2 := measurable_snd.comp measurable_fst
  have mG : MeasurableSet G := by
    refine ((m1 measurableSet_gp).inter (((measurable_snd.prodMk (measurable_snd.comp m1)) measurableSet_gp).inter
      (measurableSet_eq_fun ((measurable_stubs n).comp measurable_snd)
        ((measurable_stubs n).comp (measurable_fst.comp m1))))).inter
      (measurableSet_eq_fun ((measurable_stubs n).comp (measurable_fst.comp m1)) (measurable_fst.comp measurable_fst))
  have ae : ∀ w ∈ GP, ∀ᵐ y ∂T.kg w, ((takeStubs n w.1, w), y) ∈ G := fun w h => by
    have h1 := hT.ok.hg w (hT.hG ▸ h)
    rw [hT.hG, hT.he] at h1
    exact h1.mono fun y hy => ⟨⟨h, hy.1, hy.2⟩, rfl⟩
  refine joint_lim (F := fun v => Ψ (v.1.2, v.2)) (hs.prodMk_nhds hl) (fun i => inferInstance) inferInstance
    (fun g hg => ?_) (fun i => ae _ (hz i)) (ae w hw') mG ?_ (fun v _ => hC _)
  · rw [hT.kg w hw']
    simp only [fun i => hT.kg (z i) (hz i)]
    exact base_lim hk (good_gp hw') (fun i => good_gp (hz i)) (appr hl) (fun i => gp_middle (hz i)) (gp_middle hw')
      (fun i => gp_sub (hz i)) (gp_sub hw') ((continuous_fst.tendsto _).comp hl) (fun i => (adm_gp (hz i) hn).2.1)
      (adm_gp hw' hn).2.1 hs hg
  · refine co_seq fun v a hv ha hva => ?_
    refine hΨ _ _ (fun i => (hv i).1) ha.1 (((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto a |>.comp hva) ?_
    show Tendsto (fun i => takeStubs n (v i).1.2.1) atTop (𝓝 (takeStubs n a.1.2.1))
    rw [ha.2]
    simp only [fun i => (hv i).2]
    exact ((continuous_fst.comp continuous_fst).tendsto a).comp hva

theorem F2_eq (hk : ordinary k) (hp : p.valid) (hC : ∀ z, |Ψ z| ≤ C) (hm : Measurable Ψ) {x : Curve} (hx : Middle x) :
    F2 T Ψ x = ∫ l, ∫ r, F3 T Ψ (x, (l, r)) ∂shieldLaw k .right (p.wall .right) x ∂shieldLaw k .left (p.wall .left) x := by
  have := (shl_facts hk (hp.1 .left) .left hx).1
  have := (shl_facts hk (hp.1 .right) .right hx).1
  unfold F2
  rw [hT.ks x hx]
  exact integral_prod _ (Integrable.of_bound ((mF3 hT hm).comp measurable_prodMk_left).aestronglyMeasurable C
    (.of_forall fun s => F3_bd hT hC _))

theorem F2_lim (hk : ordinary k) (hp : p.valid) (hn : 0 < n) (hC : ∀ z, |Ψ z| ≤ C)
    (hm : Measurable Ψ) (hΨ : StC n Ψ) {x : ℕ → Curve} {a : Curve} (hx : ∀ i, Middle (x i)) (ha : Middle a)
    (hl : Tendsto x atTop (𝓝 a)) (hs : Tendsto (fun i => takeStubs n (x i)) atTop (𝓝 (takeStubs n a))) :
    Tendsto (fun i => F2 T Ψ (x i)) atTop (𝓝 (F2 T Ψ a)) := by
  have P := fun (s : Side) (x : Curve) (hx : Middle x) => shl_facts hk (hp.1 s) s hx
  rw [F2_eq hT hk hp hC hm ha]
  simp only [fun i => F2_eq hT hk hp hC hm (hx i)]
  -- the outer integral
  let J : Set ((StubPair × Curve) × Curve) := {v | v.1 ∈ D1 n ∧ (v.1.2, v.2) ∈ GS .left}
  have mJ : MeasurableSet J := (measurable_fst measurableSet_d1).inter
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd) (measurableSet_gs .left))
  have inner : ContinuousOn (fun v : (StubPair × Curve) × Curve =>
      ∫ r, F3 T Ψ (v.1.2, (v.2, r)) ∂shieldLaw k .right (p.wall .right) v.1.2) J := by
    refine co_seq fun v b hv hb hvb => ?_
    let G : Set (((StubPair × Curve) × Curve) × Curve) := {v | v.1 ∈ J ∧ (v.1.1.2, v.2) ∈ GS .right}
    have mG : MeasurableSet G := (measurable_fst mJ).inter
      (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd) (measurableSet_gs .right))
    have mb : ∀ {v : (StubPair × Curve) × Curve}, v ∈ J → Middle v.1.2 := fun h => h.1.1
    refine joint_lim (F := fun u : ((StubPair × Curve) × Curve) × Curve => F3 T Ψ (u.1.1.2, (u.1.2, u.2))) (G := G) hvb
      (fun i => (P _ _ (mb (hv i))).1) (P _ _ (mb hb)).1 (fun g hg => ?_)
      (fun i => (P _ _ (mb (hv i))).2.mono fun r hr => ⟨hv i, hr⟩) ((P _ _ (mb hb)).2.mono fun r hr => ⟨hb, hr⟩) mG ?_
      (fun u _ => F3_bd hT hC _)
    · exact shl_lim hk hp .right (fun i => mb (hv i)) (mb hb) (((continuous_snd.comp continuous_fst).tendsto b).comp hvb) hg
    · refine co_seq fun u c hu hc huc => ?_
      have c1 : Continuous fun u : ((StubPair × Curve) × Curve) × Curve => (u.1.1.2, (u.1.2, u.2)) := by fun_prop
      refine F3_lim hT hk hn hC hΨ (fun i => ⟨(hu i).1.2, (hu i).2⟩) ⟨hc.1.2, hc.2⟩ ((c1.tendsto c).comp huc) ?_
      show Tendsto (fun i => takeStubs n (u i).1.1.2) atTop (𝓝 (takeStubs n c.1.1.2))
      rw [hc.1.1.2]
      simp only [fun i => (hu i).1.1.2]
      exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).tendsto c).comp huc
  refine joint_lim (F := fun v : (StubPair × Curve) × Curve =>
    ∫ r, F3 T Ψ (v.1.2, (v.2, r)) ∂shieldLaw k .right (p.wall .right) v.1.2) (G := J) (hs.prodMk_nhds hl)
    (fun i => (P _ _ (hx i)).1) (P _ _ ha).1 (fun g hg => shl_lim hk hp .left hx ha hl hg)
    (fun i => (P _ _ (hx i)).2.mono fun l hl => ⟨⟨hx i, rfl⟩, hl⟩) ((P _ _ ha).2.mono fun l hl => ⟨⟨ha, rfl⟩, hl⟩) mJ
    inner (fun v hv => int_bd (P _ _ hv.1.1).1 fun r => F3_bd hT hC _)

/-- **The mean of the exchange is continuous in the end segments.** -/
theorem sig_lim (hk : ordinary k) (hp : p.valid) (hn : 0 < n) (hC : ∀ z, |Ψ z| ≤ C)
    (hm : Measurable Ψ) (hΨ : StC n Ψ) {x : ℕ → Curve} {a : Curve} (hx : ∀ i, Middle (x i)) (ha : Middle a)
    (hs : Tendsto (fun i => takeStubs n (x i)) atTop (𝓝 (takeStubs n a))) :
    Tendsto (fun i => ∫ z, Ψ z ∂Sg T.ks T.kg (T.kb (x i))) atTop (𝓝 (∫ z, Ψ z ∂Sg T.ks T.kg (T.kb a))) := by
  have := hT.ok.pb
  have := hT.ok.ps
  have := hT.ok.pg
  have e : ∀ x, ∫ z, Ψ z ∂Sg T.ks T.kg (T.kb x) = ∫ y, F2 T Ψ y ∂T.kb x := fun x => by
    unfold Sg
    rw [Measure.integral_compProd (Integrable.of_bound hm.aestronglyMeasurable C (.of_forall hC))]
    exact Measure.integral_compProd (f := F3 T Ψ) (Integrable.of_bound (mF3 hT hm).aestronglyMeasurable C
      (.of_forall (F3_bd hT hC)))
  simp only [e]
  have ae : ∀ x, Middle x → ∀ᵐ y ∂T.kb x, (takeStubs n x, y) ∈ D1 n := fun x hx => by
    have h1 := hT.ok.hb x (hT.hX ▸ hx)
    rw [hT.hX, hT.he] at h1
    exact h1.mono fun y hy => ⟨hy.1, hy.2⟩
  refine joint_lim (F := fun v : StubPair × Curve => F2 T Ψ v.2) hs (fun i => inferInstance) inferInstance
    (fun g hg => ?_) (fun i => ae _ (hx i)) (ae a ha) measurableSet_d1 ?_ (fun v _ => F2_bd hT hC _)
  · rw [hT.kb a ha]
    simp only [fun i => hT.kb (x i) (hx i)]
    exact base_lim hk good_none (fun _ => good_none) (approaches_self whole) (y := fun _ => a) (fun _ => ha) ha
      (fun _ => ha.2.2) ha.2.2 tendsto_const_nhds (fun i => (adm_none (hx i) hn).2.1) (adm_none ha hn).2.1 hs hg
  · refine co_seq fun v b hv hb hvb => ?_
    refine F2_lim hT hk hp hn hC hm hΨ (fun i => (hv i).1) hb.1 ((continuous_snd.tendsto b).comp hvb) ?_
    rw [hb.2]
    simp only [fun i => (hv i).2]
    exact (continuous_fst.tendsto b).comp hvb

end IGBlueprint.Lib.N13_3Fin
