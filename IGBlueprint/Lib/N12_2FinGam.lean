import IGBlueprint.Lib.N12_2FinDom

/-!
# Node 12.2: the symmetric reference

`BalStep`: a step law with input law `p.Q k` which is symmetric with the whole walks. `Gam`: its records on one copy;
`gam_eq`: the law of the records, `gam_turn`: exchange of the two middles; `q_dens`: the comparison law has a density which is a function
of the first record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- **The reference step is symmetric**, with the whole walks. -/
def BalStep (k : ℝ) (p : Profile) : Prop := ∃ Λ : Measure Update, p.stepLaw k (p.Q k) Λ ∧ Λ.map Update.swap = Λ

/-! ### Exchange of the middles -/

theorem turn_turn {A : Scheme} (C : Copy A) : turn (turn C) = C := rfl

theorem compat_turn {S : Sys k p} {C : Copy S.A} (h : C.compatible) : (turn C).compatible := fun e => by
  obtain ⟨h1, h2, h3⟩ := h e
  refine ⟨h2, h1, ?_⟩
  have := ((S.av e).2.2 _ _ _ _ _).1 h3
  show (S.A e).fits (C.j e) (C.h e) (C.i e) (C.y e - min (C.y e) (C.x e)) (C.x e - min (C.y e) (C.x e))
  rwa [min_comm]

theorem height_turn {A : Scheme} (C : Copy A) (L D : ℝ) (e : End) : (turn C).shieldHeight L D e = C.shieldHeight L D e := max_comm _ _

theorem wCut_turn {A : Scheme} (C : Copy A) (L D : ℝ) : (turn C).wCut p L D = C.wCut p L D := by
  funext s i e
  show (let d := (turn C).shieldHeight L D e; if e.activePart (p.wall s) i then (C.edges e s).gate e d else extendedLevel e d) = _
  rw [height_turn]; rfl

theorem wTest_turn {A : Scheme} (C : Copy A) (L D : ℝ) : (turn C).wTest p L D = C.wTest p L D := by
  unfold Copy.wTest
  simp only [height_turn]; rfl

theorem fit_turn (S : Sys k p) (D : ℝ) (C : Copy S.A) (u : Update) : u.swap ∈ S.fit D (turn C) ↔ u ∈ S.fit D C := by
  have h : u.swap ∈ S.fit D (turn C) ↔ u.new ∈ C.mTest S.L D true false ∧ u.draws ∈ (turn C).wTest p S.L D ∧
    u.old ∈ C.mTest S.L D false false := Iff.rfl
  rw [h, wTest_turn]
  exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩

theorem obs_turn (S : Sys k p) (D : ℝ) (C : Copy S.A) (u : Update) : S.obs D (turn C) u.swap = (S.obs D C u).swap := by
  show (C.middle S.L D true u.new, u.draws.record ((turn C).wCut p S.L D), C.middle S.L D false u.old) = _
  rw [wCut_turn]; rfl

/-! ### The records of the symmetric law -/

/-- The law of the three records, with the mass of the ends. -/
def Gam (S : Sys k p) (D : ℝ) (C : Copy S.A) : Measure Update := (joint (cQ S D C) (S.F C D).reference).withDensity (S.den D C)

theorem swap_law {Λ : Measure Update} (h : Λ.map Update.swap = Λ) {F F' : Set Update} {o o' : Update → Update} (mF : MeasurableSet F')
    (mo : Measurable o) (mo' : Measurable o') (h1 : ∀ u, u.swap ∈ F' ↔ u ∈ F) (h2 : ∀ u, o' u.swap = (o u).swap) :
    ((Λ.restrict F).map o).map Update.swap = (Λ.restrict F').map o' := by
  have e1 : Update.swap ⁻¹' F' = F := Set.ext h1
  have e2 : o' ∘ Update.swap = Update.swap ∘ o := funext h2
  rw [Measure.map_map measurable_swapU mo, ← e2, ← e1, ← Measure.map_map mo' measurable_swapU,
    ← Measure.restrict_map measurable_swapU mF, h]

section One

variable (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)
  (hk : ordinary k) (hp : p.valid) (hw : p.one = none)
include hC hD hk hp hw

/-- **The law of the records.** -/
theorem gam_eq {Λ : Measure Update} {R : Measure Chain} (hR : ChainOf k p Λ R) (hΛ : Λ.map Update.old = p.Q k) :
    Gam S D C = (Λ.restrict (S.fit D C)).map (S.obs D C) := by
  have hQ := prob_Q hk hp hw
  have hF := ff S hC hD
  obtain ⟨i1, e1, -⟩ := rho_good S hC hD hQ
  have mo := meas_obs S C D
  have mf : MeasurableSet (S.fit D C) := (ms S hC hD _ _).prod (os S hC hD)
  have mm := meas_middle S C D false
  have md := meas_den S hC hD hQ
  refine Measure.ext fun G hG => ?_
  have mm2 : Measurable fun x : Curve => (C.middle S.L D false x, x) := mm.prodMk measurable_id
  -- the mass as an integral over the first middle
  set g : Curve × Curve → ℝ≥0∞ := fun q => ∫⁻ z, G.indicator 1 (q.1, z) *
    (S.F C D).outer q.1 (C.missing S.L D false q.2) z univ ∂(S.F C D).reference q.1 with hg
  have m1 : Measurable fun q : (Curve × Curve) × Output => G.indicator (1 : Update → ℝ≥0∞) (q.1.1, q.2) *
      (S.F C D).outer q.1.1 (C.missing S.L D false q.1.2) q.2 univ :=
    ((measurable_one.indicator hG).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (((oK _ hF).measurable_coe .univ).comp ((measurable_fst.comp measurable_fst).prodMk
        (((meas_missing S C D false).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  have mg : Measurable g := by
    have := m1.lintegral_kernel_prod_right' (κ := (rK _ hF).comap (Prod.fst : Curve × Curve → Curve) measurable_fst)
    simpa only [Kernel.comap_apply, rK_eq] using this
  have h4 := chain_int S hC hD hk hp hw hR.1 (E := {y | y.1 ∈ C.mTest S.L D false false}) (measurable_fst (ms S hC hD _ _)) (fun y hy => hy)
    (f := fun q => G.indicator 1 (C.middle S.L D false q.1.1, q.2.1))
    ((measurable_one.indicator hG).comp ((mm.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))
  simp only [lintegral_const] at h4
  have hold : R.map (fun X : Chain => X.old 0) = p.Q k := by
    rw [← hΛ, ← hR.2.2, AEMeasurable.map_map_of_aemeasurable (show Measurable Update.old from measurable_fst).aemeasurable hR.2.1]; rfl
  have a1 : (Λ.restrict (S.fit D C)).map (S.obs D C) G = ∫⁻ x in C.mTest S.L D false false, g (C.middle S.L D false x, x) ∂p.Q k := by
    rw [Measure.map_apply mo hG, Measure.restrict_apply (mo hG), ← hR.2.2, Measure.map_apply_of_aemeasurable hR.2.1 ((mo hG).inter mf),
      ← hold, setLIntegral_map (f := fun x => g (C.middle S.L D false x, x)) (ms S hC hD _ _) (mg.comp mm2) (measurable_old 0)]
    refine Eq.trans ?_ h4
    have mE : MeasurableSet ((fun X : Chain => X.past 0) ⁻¹' {y : Pst | y.1 ∈ C.mTest S.L D false false}) :=
      measurable_past 0 (measurable_fst (ms S hC hD _ _))
    rw [← lintegral_indicator mE, ← lintegral_indicator_one₀ (hR.2.1.nullMeasurableSet_preimage ((mo hG).inter mf))]
    refine lintegral_congr fun X => ?_
    by_cases a0 : X.old 0 ∈ C.mTest S.L D false false
    · rw [indicator_of_mem (show X ∈ (fun X : Chain => X.past 0) ⁻¹' {y : Pst | y.1 ∈ C.mTest S.L D false false} from a0)]
      by_cases a : ((X 0).walks p k, X.old 1) ∈ C.wTest p S.L D ×ˢ C.mTest S.L D true false
      · rw [indicator_of_mem a]
        by_cases b : S.obs D C (Sys.upd k p X) ∈ G
        · rw [indicator_of_mem (show X ∈ Sys.upd k p ⁻¹' (S.obs D C ⁻¹' G ∩ S.fit D C) from ⟨b, a0, a⟩)]
          exact Eq.symm (indicator_of_mem (s := G) b (1 : Update → ℝ≥0∞))
        · rw [indicator_of_notMem (show X ∉ Sys.upd k p ⁻¹' (S.obs D C ⁻¹' G ∩ S.fit D C) from fun h => b h.1)]
          exact Eq.symm (indicator_of_notMem (s := G) b (1 : Update → ℝ≥0∞))
      · rw [indicator_of_notMem a, indicator_of_notMem (show X ∉ Sys.upd k p ⁻¹' (S.obs D C ⁻¹' G ∩ S.fit D C) from fun h => a h.2.2)]
    · rw [indicator_of_notMem (show X ∉ (fun X : Chain => X.past 0) ⁻¹' {y : Pst | y.1 ∈ C.mTest S.L D false false} from a0),
        indicator_of_notMem (show X ∉ Sys.upd k p ⁻¹' (S.obs D C ⁻¹' G ∩ S.fit D C) from fun h => a0 h.2.1)]
  have : IsFiniteMeasure (cQ S D C) := by unfold cQ; infer_instance
  have a2 : ∫⁻ x in C.mTest S.L D false false, g (C.middle S.L D false x, x) ∂p.Q k = ∫⁻ X, ∫⁻ x, g (X, x) ∂S.rho D C X ∂cQ S D C := by
    rw [← Measure.lintegral_compProd mg, e1, lintegral_map mg mm2]
  rw [a1, a2]
  unfold Gam
  rw [withDensity_apply _ hG, ← lintegral_indicator hG]
  refine (lint_ref' hF (md.indicator hG)).trans (lintegral_congr fun X => ?_)
  have hsf : SFinite ((S.F C D).reference X) := by rw [← rK_eq hF]; infer_instance
  show _ = ∫⁻ x, ∫⁻ z, G.indicator 1 (X, z) * (S.F C D).outer X (C.missing S.L D false x) z univ ∂(S.F C D).reference X ∂S.rho D C X
  have m2 : Measurable fun q : Curve × Output => G.indicator (1 : Update → ℝ≥0∞) (X, q.2) *
      (S.F C D).outer X (C.missing S.L D false q.1) q.2 univ := m1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : (X, z) ∈ G
  · simp only [indicator_of_mem hz, Pi.one_apply, one_mul]; rfl
  · simp only [indicator_of_notMem hz, zero_mul, lintegral_zero]

/-- **The exchange of the middles.** -/
theorem gam_turn (hB : BalStep k p) : (Gam S D C).map Update.swap = Gam S D (turn C) := by
  obtain ⟨Λ, h1, h2⟩ := hB
  have h3 : Λ.map Update.old = p.Q k := h1.2.1
  have h4 : Λ.map Update.new = p.Q k := by
    conv_rhs => rw [← h3, ← h2]
    rw [Measure.map_map (show Measurable Update.old from measurable_fst) measurable_swapU]; rfl
  obtain ⟨R, hR⟩ := chainStep hk hp hw _ Λ h1 h4
  have mf' : MeasurableSet (S.fit D (turn C)) := (ms S (compat_turn hC) hD _ _).prod (os S (compat_turn hC) hD)
  rw [gam_eq S hC hD hk hp hw hR h3, gam_eq S (compat_turn hC) hD hk hp hw hR h3]
  exact swap_law h2 mf' (meas_obs S C D) (meas_obs S (turn C) D) (fit_turn S D C) (obs_turn S D C)

end One

end IGBlueprint.Lib.N12_2Fin
