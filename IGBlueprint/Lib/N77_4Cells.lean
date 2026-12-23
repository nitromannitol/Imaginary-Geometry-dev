import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.S73ChangesData

/-!
# 77.4, both halves: two paths, cells, and why every cell has positive mass

`Cells` is a family of events `x.1 ∈ U i`, `x.2 ∈ V k` for a pair of random curves, with model arcs `m1 i`,
`m2 k` and model laws `M1 i`, `M2 k`. `open_cells`: with conditional full support (`Good`) and the four
topological facts plus the connectedness of the allowed pairs (`Topo`), every allowed cell has positive mass
and every variable recovered from each path alone is constant (IG.tex 35143-35200). The argument is c5's
(`tasks/77.4/Root.lean`: `disintegrate`, `reaches`, `step_first`, `step_second`), stated over abstract cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_4Cells

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.CurveMeas.sph_borel

/-- The curve `A` is in the support of `μ`; the body of `supportAt`. -/
def FullAt (μ : Measure Curve) (A : Curve) : Prop := ∀ ε > 0, Positive μ {B | A.fd B < ε}

/-- Two families of chart discs, one for each path, and the pairs `(i,k)` which may be used together. -/
structure Cells where
  ι : Type
  κ : Type
  cr : (Curve × Curve) → Prop
  pair : ι → κ → Prop
  U : ι → Set Curve
  V : κ → Set Curve
  m1 : ι → Curve
  m2 : κ → Curve
  M1 : ι → Measure Curve
  M2 : κ → Measure Curve

def Cells.cell (D : Cells) (i : D.ι) (k : D.κ) : Set (Curve × Curve) := {x | x.1 ∈ D.U i ∧ x.2 ∈ D.V k}

/-- One member changes, the other stays. -/
def Cells.Step (D : Cells) (a b : D.ι × D.κ) : Prop :=
  D.pair a.1 a.2 ∧ D.pair b.1 b.2 ∧ (a.1 = b.1 ∨ a.2 = b.2)

/-- The probability: full support of the conditional laws, and the product test on a positive cell. -/
structure Cells.Good (D : Cells) (P : Measure (Curve × Curve)) : Prop where
  k1 : Conditional P Prod.snd Prod.fst (fun Y K => ∀ X, D.cr (X,Y) → FullAt K X)
  k2 : Conditional P Prod.fst Prod.snd (fun X K => ∀ Y, D.cr (X,Y) → FullAt K Y)
  eq : ∀ i k, D.pair i k → IsFiniteMeasure (D.M1 i) ∧ IsFiniteMeasure (D.M2 k) ∧
    (Positive P (D.cell i k) → Equivalent (P.restrict (D.cell i k)) ((D.M1 i).prod (D.M2 k)))

/-- The topology. -/
structure Cells.Topo (D : Cells) : Prop where
  near1 : ∀ i k, D.pair i k → ∃ ε > 0, ∀ X Y : Curve, D.cr (X,Y) → (D.m1 i).fd X < ε → X ∈ D.U i
  near2 : ∀ i k, D.pair i k → ∃ ε > 0, ∀ X Y : Curve, D.cr (X,Y) → (D.m2 k).fd Y < ε → Y ∈ D.V k
  cross1 : ∀ i k, D.pair i k → ∀ X Y : Curve, X ∈ D.U i → D.cr (X,Y) → D.cr (X, D.m2 k)
  cross2 : ∀ i k, D.pair i k → ∀ X Y : Curve, Y ∈ D.V k → D.cr (X,Y) → D.cr (D.m1 i, Y)
  deformation : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, D.cr (X,Y) → 0 < level X Y →
      ∃ X', D.cr (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → D.cr (X'',Y) →
        ∃ Y', D.cr (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → D.cr (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set (D.ι × D.κ), C.Countable ∧ (∀ k ∈ C, D.pair k.1 k.2) ∧
      ∀ X Y, D.cr (X,Y) → level X Y = 0 → ∃ k ∈ C, X ∈ D.U k.1 ∧ D.cr (X, D.m2 k.2)
  connected : ∀ a b : D.ι × D.κ, D.pair a.1 a.2 → D.pair b.1 b.2 → Relation.ReflTransGen D.Step a b

/-- The topology, with `cross1` asked only of first paths in a set `img i` which carries the model law. -/
structure Cells.TopoImg (D : Cells) (img : D.ι → Curve → Prop) : Prop where
  near1 : ∀ i k, D.pair i k → ∃ ε > 0, ∀ X Y : Curve, D.cr (X,Y) → (D.m1 i).fd X < ε → X ∈ D.U i
  near2 : ∀ i k, D.pair i k → ∃ ε > 0, ∀ X Y : Curve, D.cr (X,Y) → (D.m2 k).fd Y < ε → Y ∈ D.V k
  cross1 : ∀ i k, D.pair i k → ∀ X Y : Curve, X ∈ D.U i → img i X → D.cr (X,Y) → D.cr (X, D.m2 k)
  cross2 : ∀ i k, D.pair i k → ∀ X Y : Curve, Y ∈ D.V k → D.cr (X,Y) → D.cr (D.m1 i, Y)
  deformation : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, D.cr (X,Y) → 0 < level X Y →
      ∃ X', D.cr (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → D.cr (X'',Y) →
        ∃ Y', D.cr (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → D.cr (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set (D.ι × D.κ), C.Countable ∧ (∀ k ∈ C, D.pair k.1 k.2) ∧
      ∀ X Y, D.cr (X,Y) → level X Y = 0 → ∃ k ∈ C, X ∈ D.U k.1 ∧ D.cr (X, D.m2 k.2)
  connected : ∀ a b : D.ι × D.κ, D.pair a.1 a.2 → D.pair b.1 b.2 → Relation.ReflTransGen D.Step a b

/-- What holds almost everywhere for the model law holds on every positive cell. -/
theorem ae_img (P : Measure (Curve × Curve)) (D : Cells) (hD : D.Good P) {i : D.ι} {k : D.κ} (hk : D.pair i k)
    (hpos : Positive P (D.cell i k)) {img : Curve → Prop} (himg : ∀ᵐ m ∂D.M1 i, img m) :
    ∀ᵐ x ∂P, x ∈ D.cell i k → img x.1 := by
  obtain ⟨_, _, h3⟩ := hD.eq i k hk
  have h0 : ((D.M1 i).prod (D.M2 k)) ({m | ¬ img m} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, ae_iff.1 himg, zero_mul]
  have h4 := (h3 hpos).1 h0
  rw [ae_iff]
  refine le_antisymm ((measure_mono ?_).trans ((Measure.le_restrict_apply (D.cell i k) _).trans h4.le)) zero_le
  intro x hx
  simp only [mem_setOf_eq, Classical.not_imp] at hx
  exact ⟨⟨hx.2, mem_univ _⟩, hx.1⟩

theorem disintegrate (P : Measure (Curve × Curve)) [IsFiniteMeasure P] (F G : (Curve × Curve) → Curve)
    (hF : Measurable F) (hG : Measurable G) (K : Curve → Measure Curve) (h : Given P F G K) :
    ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun w => (F w, G w)) = (P.map F) ⊗ₘ κ := by
  classical
  obtain ⟨_, _, hKm, hKp, hrect⟩ := h
  set K1 := hKm.mk K with hK1
  have hE : MeasurableSet {x : Curve | K1 x univ = 1} :=
    (Measure.measurable_coe .univ).comp hKm.measurable_mk (measurableSet_singleton 1)
  let κ : Kernel Curve Curve := ⟨fun x => if K1 x univ = 1 then K1 x else Measure.dirac default,
    Measurable.ite hE hKm.measurable_mk measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    by_cases h1 : K1 x univ = 1
    · have : κ x = K1 x := if_pos h1
      rw [this]; exact ⟨h1⟩
    · have : κ x = Measure.dirac default := if_neg h1
      rw [this]; infer_instance⟩
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hKm.ae_eq_mk, hKp] with x h1 h2
    have h3 : K1 x univ = 1 := by
      rw [show K1 x = K x from h1.symm]; exact h2.measure_univ
    show (if K1 x univ = 1 then K1 x else Measure.dirac default) = K x
    rw [if_pos h3]; exact h1.symm
  refine ⟨κ, hκ, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB]
  show P {w | F w ∈ A ∧ G w ∈ B} = ∫⁻ x in A, κ x B ∂P.map F
  rw [hrect A B hA hB, setLIntegral_map hA (κ.measurable_coe hB) hF]
  refine setLIntegral_congr_fun_ae (hF hA) ?_
  filter_upwards [ae_of_ae_map hF.aemeasurable hae] with w hw _
  rw [hw]

theorem model_mass (μ : Measure Curve) (A : Curve) (h : FullAt μ A) {ε : ℝ} (hε : 0 < ε) :
    0 < μ (Metric.ball A ε) := by
  obtain ⟨T, _, hT, h0⟩ := h ε hε
  refine h0.trans_le (measure_mono fun X hX => ?_)
  rw [Metric.mem_ball, dist_comm]
  exact hT hX

theorem univ_ne (μ : Measure Curve) (A : Curve) (h : FullAt μ A) : μ ≠ 0 := by
  intro h0
  have := model_mass μ A h one_pos
  rw [h0] at this
  simp at this

/-- A positive cell gives mass to first paths near the first model, and to second paths near the second. -/
theorem full_set (P : Measure (Curve × Curve)) (cr : (Curve × Curve) → Prop) (hx : ∀ᵐ x ∂P, cr x) :
    ∃ G : Set (Curve × Curve), MeasurableSet G ∧ (∀ x ∈ G, cr x) ∧ ∀ᵐ x ∂P, x ∈ G := by
  refine ⟨(toMeasurable P {x | ¬ cr x})ᶜ, (measurableSet_toMeasurable _ _).compl, fun x h => ?_, ?_⟩
  · by_contra h0
    exact h (subset_toMeasurable _ _ h0)
  · rw [ae_iff]
    have : {x : (Curve × Curve) | ¬x ∈ (toMeasurable P {x | ¬ cr x})ᶜ}
        = toMeasurable P {x | ¬ cr x} := by
      ext x; simp
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hx

/-- A common event of positive mass reaches some cell (c5's `reaches`, over abstract cells). -/
theorem reaches (P : Measure (Curve × Curve)) (D : Cells) (hP : IsProbabilityMeasure P) (hx : ∀ᵐ x ∂P, D.cr x)
    (hD : D.Good P) {img : D.ι → Curve → Prop} (htop : D.TopoImg img)
    (himg : ∀ i k, D.pair i k → ∀ᵐ m ∂D.M1 i, img i m)
    (f g : Curve → ℝ) (hf : Measurable f) (hg : Measurable g) (hfg : ∀ᵐ x ∂P, f x.1 = g x.2)
    (S : Set ℝ) (hS : MeasurableSet S) (hpos : 0 < P {x | f x.1 ∈ S}) :
    ∃ k : D.ι × D.κ, D.pair k.1 k.2 ∧ Positive P ({x | f x.1 ∈ S} ∩ D.cell k.1 k.2) := by
  classical
  obtain ⟨level, hlow, C, hC, hCm, hfit⟩ := htop.deformation
  obtain ⟨K1, hK1, hK1s⟩ := hD.k1
  obtain ⟨κ1, _, hae1, hdis1⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K1 hK1
  obtain ⟨K2, hK2, hK2s⟩ := hD.k2
  obtain ⟨κ2, _, hae2, hdis2⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K2 hK2
  have hdis2' : P = (P.map Prod.fst) ⊗ₘ κ2 := by
    rw [← hdis2]; exact Measure.map_id.symm
  have R1 : ∀ W : Set (Curve × Curve), MeasurableSet W → (∀ᵐ x ∂P, x ∈ W) →
      ∀ᵐ Y ∂P.map Prod.snd, ∀ᵐ X ∂κ1 Y, (X, Y) ∈ W := by
    intro W hW h
    have hsw : MeasurableSet (Prod.swap ⁻¹' W : Set (Curve × Curve)) := measurable_swap hW
    have : ∀ᵐ z ∂(P.map Prod.snd) ⊗ₘ κ1, z ∈ Prod.swap ⁻¹' W := by
      rw [← hdis1]
      refine (ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hsw).2 ?_
      filter_upwards [h] with x hx using hx
    exact (Measure.ae_compProd_iff hsw).1 this
  have R2 : ∀ W : Set (Curve × Curve), MeasurableSet W → (∀ᵐ x ∂P, x ∈ W) →
      ∀ᵐ X ∂P.map Prod.fst, ∀ᵐ Y ∂κ2 X, (X, Y) ∈ W := by
    intro W hW h
    rw [hdis2'] at h
    exact (Measure.ae_compProd_iff hW).1 h
  have s1 : ∀ᵐ Y ∂P.map Prod.snd, ∀ X, D.cr (X,Y) → FullAt (κ1 Y) X := by
    filter_upwards [hae1, hK1s] with Y h1 h2 X hX
    rw [h1]; exact h2 X hX
  have s2 : ∀ᵐ X ∂P.map Prod.fst, ∀ Y, D.cr (X,Y) → FullAt (κ2 X) Y := by
    filter_upwards [hae2, hK2s] with X h1 h2 Y hY
    rw [h1]; exact h2 Y hY
  have pick : ∀ (μ : Measure Curve) (A : Curve), FullAt μ A → ∀ ε > 0, ∀ Q : Curve → Prop,
      (∀ᵐ B ∂μ, Q B) → ∃ B, A.fd B < ε ∧ Q B := by
    intro μ A h ε hε Q hQ
    by_contra h0
    push Not at h0
    refine (model_mass μ A h hε).ne' (measure_mono_null (fun B hB => ?_) (ae_iff.1 hQ))
    rw [Metric.mem_ball, dist_comm] at hB
    exact h0 B hB
  have transfer : ∀ (F : (Curve × Curve) → Curve), Measurable F → ∀ Q : Curve → Prop,
      (∀ᵐ A ∂P.map F, Q A) → ∃ H : Set Curve, MeasurableSet H ∧ (∀ A ∈ H, Q A) ∧ ∀ᵐ x ∂P, F x ∈ H := by
    intro F hF Q hQ
    refine ⟨(toMeasurable (P.map F) {A | ¬ Q A})ᶜ, (measurableSet_toMeasurable _ _).compl, fun A h => ?_, ?_⟩
    · by_contra h0
      exact h (subset_toMeasurable _ _ h0)
    · refine ae_of_ae_map hF.aemeasurable (compl_mem_ae_iff.2 ?_)
      rw [measure_toMeasurable]; exact ae_iff.1 hQ
  obtain ⟨G0, hG0, hG0c, hG0ae⟩ := full_set P D.cr hx
  set G : Set (Curve × Curve) := G0 ∩ {x | f x.1 = g x.2} with hGdef
  have hG : MeasurableSet G :=
    hG0.inter (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd))
  have hGae : ∀ᵐ x ∂P, x ∈ G := by
    filter_upwards [hG0ae, hfg] with x h1 h2 using ⟨h1, h2⟩
  set E : Set (Curve × Curve) := G ∩ {x | f x.1 ∈ S} with hEdef
  have hE : P E ≠ 0 := by
    have : P E = P {x | f x.1 ∈ S} := by
      refine measure_congr ?_
      filter_upwards [hGae] with x h
      exact propext ⟨fun a => a.2, fun a => ⟨h, a⟩⟩
    rw [this]; exact hpos.ne'
  set L : ℕ → Set (Curve × Curve) := fun n => E ∩ {x | level x.1 x.2 = n} with hLdef
  have hex : ∃ n, P (L n) ≠ 0 := by
    by_contra h
    push Not at h
    refine hE (measure_mono_null (fun x hx => ?_) (measure_iUnion_null h))
    exact mem_iUnion.2 ⟨level x.1 x.2, hx, rfl⟩
  have hm : Nat.find hex = 0 := by
    by_contra hm0
    set m := Nat.find hex with hmdef
    have hlt : P (E ∩ {x | level x.1 x.2 < m}) = 0 := by
      have h : ∀ n : Fin m, P (L n) = 0 := fun n => by
        by_contra h
        exact Nat.find_min hex n.2 h
      refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h)
      exact mem_iUnion.2 ⟨⟨level x.1 x.2, hx.2⟩, hx.1, rfl⟩
    set T := toMeasurable P (E ∩ {x | level x.1 x.2 < m}) with hTdef
    have hT : MeasurableSet T := measurableSet_toMeasurable _ _
    have hTae : ∀ᵐ x ∂P, x ∈ Tᶜ := compl_mem_ae_iff.2 (by rw [measure_toMeasurable]; exact hlt)
    obtain ⟨H, hH, hHQ, hHae⟩ := transfer Prod.fst measurable_fst
      (fun X => (∀ Y, D.cr (X,Y) → FullAt (κ2 X) Y) ∧ ∀ᵐ Y ∂κ2 X, (X,Y) ∈ G ∧ (X,Y) ∈ Tᶜ)
      (by filter_upwards [s2, R2 G hG hGae, R2 _ hT.compl hTae] with X a b c using ⟨a, b.and c⟩)
    have h3 := ae_of_ae_map measurable_snd.aemeasurable
      (R1 (G ∩ Prod.fst ⁻¹' H) (hG.inter (measurable_fst hH))
        (by filter_upwards [hGae, hHae] with x a b using ⟨a, b⟩))
    have hnull : ∀ᵐ x ∂P, x ∉ L m := by
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable s1, h3] with x h1 h3 hxL
      obtain ⟨⟨hxG, hxS⟩, hlev⟩ := hxL
      have hlev' : level x.1 x.2 = m := hlev
      obtain ⟨X', hX', δ, hδ, hl⟩ := hlow x.1 x.2 (hG0c _ hxG.1) (by rw [hlev']; omega)
      obtain ⟨X'', hd, hG'', hH''⟩ := pick _ _ (h1 X' hX') δ hδ _ h3
      obtain ⟨hQs, hQ⟩ := hHQ X'' hH''
      obtain ⟨Y', hY', η, hη, hl2⟩ := hl X'' hd (hG0c _ hG''.1)
      obtain ⟨Y'', hd2, hgG, hnT⟩ := pick _ _ (hQs Y' hY') η hη _ hQ
      refine hnT (subset_toMeasurable _ _ ⟨⟨hgG, ?_⟩, ?_⟩)
      · have a : f X'' = g x.2 := hG''.2
        have b : f x.1 = g x.2 := hxG.2
        show f X'' ∈ S
        rw [a, ← b]; exact hxS
      · show level X'' Y'' < m
        rw [← hlev']
        exact hl2 Y'' hd2 (hG0c _ hgG.1)
    exact Nat.find_spec hex (measure_eq_zero_iff_ae_notMem.2 hnull)
  have h0 : P (L 0) ≠ 0 := hm ▸ Nat.find_spec hex
  have hcell : ∃ k ∈ C, P (L 0 ∩ {x | x.1 ∈ D.U k.1 ∧ D.cr (x.1, D.m2 k.2)}) ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (measure_mono_null (fun x hxL => ?_) ((measure_biUnion_null_iff hC).2 h))
    obtain ⟨k, hk, hkx⟩ := hfit x.1 x.2 (hG0c _ hxL.1.1.1) hxL.2
    exact mem_biUnion hk ⟨hxL, hkx⟩
  obtain ⟨k, hk, hkpos⟩ := hcell
  have hmk := hCm k hk
  obtain ⟨ε, hε, hn1⟩ := htop.near1 k.1 k.2 hmk
  obtain ⟨δ, hδ, hn2⟩ := htop.near2 k.1 k.2 hmk
  set T : Set (Curve × Curve) := E ∩ (Metric.ball (D.m1 k.1) ε ×ˢ Metric.ball (D.m2 k.2) δ) with hTdef
  have hT : MeasurableSet T :=
    (hG.inter ((hf.comp measurable_fst) hS)).inter
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨k, hmk, T, hT, ?_, pos_iff_ne_zero.2 fun hT0 => hkpos ?_⟩
  · rintro ⟨X, Y⟩ ⟨⟨hxG, hxS⟩, h1, h2⟩
    rw [Metric.mem_ball, dist_comm] at h1 h2
    exact ⟨hxS, hn1 X Y (hG0c _ hxG.1) h1, hn2 X Y (hG0c _ hxG.1) h2⟩
  have hTae : ∀ᵐ x ∂P, x ∈ Tᶜ := compl_mem_ae_iff.2 hT0
  obtain ⟨H, hH, hHQ, hHae⟩ := transfer Prod.snd measurable_snd
    (fun Y => (∀ X, D.cr (X,Y) → FullAt (κ1 Y) X) ∧ ∀ᵐ X ∂κ1 Y, (X,Y) ∈ G ∧ (X,Y) ∈ Tᶜ)
    (by filter_upwards [s1, R1 G hG hGae, R1 _ hT.compl hTae] with Y a b c using ⟨a, b.and c⟩)
  have h3 := ae_of_ae_map measurable_fst.aemeasurable
    (R2 (G ∩ Prod.snd ⁻¹' H) (hG.inter (measurable_snd hH))
      (by filter_upwards [hGae, hHae] with x a b using ⟨a, b⟩))
  have hnull : ∀ᵐ x ∂P, x ∉ L 0 ∩ {x | x.1 ∈ D.U k.1 ∧ D.cr (x.1, D.m2 k.2)} := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable s2, h3] with x h2 h3 hxL
    obtain ⟨⟨⟨hxG, hxS⟩, _⟩, hland, hcr⟩ := hxL
    obtain ⟨Y'', hd, hG'', hH''⟩ := pick _ _ (h2 _ hcr) δ hδ _ h3
    obtain ⟨hQs, hQ⟩ := hHQ Y'' hH''
    have hY := hn2 x.1 Y'' (hG0c _ hG''.1) hd
    have hc := htop.cross2 k.1 k.2 hmk x.1 Y'' hY (hG0c _ hG''.1)
    obtain ⟨X'', hd2, hgG, hnT⟩ := pick _ _ (hQs _ hc) ε hε _ hQ
    refine hnT ⟨⟨hgG, ?_⟩, ?_, ?_⟩
    · have a : f X'' = g Y'' := hgG.2
      have b : f x.1 = g Y'' := hG''.2
      show f X'' ∈ S
      rw [a, ← b]; exact hxS
    · show X'' ∈ Metric.ball (D.m1 k.1) ε
      rw [Metric.mem_ball, dist_comm]; exact hd2
    · show Y'' ∈ Metric.ball (D.m2 k.2) δ
      rw [Metric.mem_ball, dist_comm]; exact hd
  exact measure_eq_zero_iff_ae_notMem.2 hnull

/-- A positive cell gives mass to first paths near the first model, and to second paths near the second.
No full support of the reference laws is used: `cross` and the conditional laws give it. -/
theorem marginal_pos (P : Measure (Curve × Curve)) [IsProbabilityMeasure P] (D : Cells) (hx : ∀ᵐ x ∂P, D.cr x)
    (hD : D.Good P) {img : D.ι → Curve → Prop} (htop : D.TopoImg img)
    (himg : ∀ i k, D.pair i k → ∀ᵐ m ∂D.M1 i, img i m) (i : D.ι) (k : D.κ) (hk : D.pair i k) (hpos : Positive P (D.cell i k))
    {ε : ℝ} (hε : 0 < ε) :
    0 < P {x | x.1 ∈ Metric.ball (D.m1 i) ε ∧ img i x.1} ∧ 0 < P (univ ×ˢ Metric.ball (D.m2 k) ε) := by
  have himgae := ae_img P D hD hk hpos (himg i k hk)
  obtain ⟨W, hW, hsub, hW0⟩ := hpos
  constructor
  · obtain ⟨K, hK, hKs⟩ := hD.k1
    obtain ⟨κ, _, hae, hdis⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K hK
    obtain ⟨ε0, hε0, hn1⟩ := htop.near1 i k hk
    have hm : MeasurableSet (Metric.ball (D.m1 i) (min ε ε0)) := Metric.isOpen_ball.measurableSet
    set E : Set Curve := {y | 0 < κ y (Metric.ball (D.m1 i) (min ε ε0))} with hE
    set F : Set Curve := {y | 0 < κ y ((fun X => (X, y)) ⁻¹' W)} with hF
    have hFm : MeasurableSet F :=
      measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left (measurable_swap hW))
    have h1 : ∀ᵐ x ∂P, x ∈ W → x.2 ∈ E := by
      filter_upwards [hx, ae_of_ae_map measurable_snd.aemeasurable (hae.and hKs)] with x a b hxW
      have hc := htop.cross2 i k hk x.1 x.2 (hsub hxW).2 a
      show 0 < κ x.2 (Metric.ball (D.m1 i) (min ε ε0))
      rw [b.1]; exact model_mass _ _ (b.2 _ hc) (lt_min hε hε0)
    have h1' : ∀ᵐ x ∂P, x ∈ W → x.2 ∈ F := by
      set N : Set (Curve × Curve) := (Prod.swap ⁻¹' W) ∩ (Fᶜ ×ˢ univ) with hN
      have hNm : MeasurableSet N := (measurable_swap hW).inter (hFm.compl.prod MeasurableSet.univ)
      have h0 : (P.map Prod.snd ⊗ₘ κ) N = 0 := by
        rw [Measure.compProd_apply hNm]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ F
        · have : Prod.mk y ⁻¹' N = ∅ := by
            ext X; simp [hN, hy]
          simp [this]
        · have h : κ y ((fun X => (X, y)) ⁻¹' W) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hy)
          exact measure_mono_null (fun X hX => hX.1) h
      rw [← hdis, Measure.map_apply (measurable_snd.prodMk measurable_fst) hNm] at h0
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx0 hxW
      by_contra hc
      exact hx0 ⟨hxW, hc, mem_univ _⟩
    have h2 : 0 < (P.map Prod.snd) (E ∩ F) := by
      have hEm : MeasurableSet E := measurableSet_lt measurable_const (κ.measurable_coe hm)
      rw [Measure.map_apply measurable_snd (hEm.inter hFm)]
      refine hW0.trans_le (measure_mono_ae ?_)
      filter_upwards [h1, h1'] with x a b hxW
      exact ⟨a hxW, b hxW⟩
    have h3 : 0 < P (Metric.ball (D.m1 i) (min ε ε0) ×ˢ F) := by
      have e : P (Metric.ball (D.m1 i) (min ε ε0) ×ˢ F)
          = (P.map Prod.snd ⊗ₘ κ) (F ×ˢ Metric.ball (D.m1 i) (min ε ε0)) := by
        rw [← hdis, Measure.map_apply (measurable_snd.prodMk measurable_fst) (hFm.prod hm)]
        congr 1
        ext x; exact and_comm
      rw [e, Measure.compProd_apply_prod hFm hm, setLIntegral_pos_iff (κ.measurable_coe hm)]
      exact h2.trans_le (measure_mono fun y hy => ⟨(show 0 < κ y _ from hy.1).ne', hy.2⟩)
    refine h3.trans_le (measure_mono_ae ?_)
    filter_upwards [hx, himgae] with x a b hxb
    obtain ⟨hb, hFx⟩ := hxb
    have hb' := Metric.mem_ball.1 hb
    have hU : x.1 ∈ D.U i := hn1 x.1 x.2 a (by
      rw [dist_comm] at hb'
      exact hb'.trans_le (min_le_right _ _))
    have hV : x.2 ∈ D.V k := by
      obtain ⟨X, hX⟩ := nonempty_of_measure_ne_zero (show 0 < κ x.2 _ from hFx).ne'
      exact (hsub hX).2
    exact ⟨Metric.mem_ball.2 (hb'.trans_le (min_le_left _ _)), b ⟨hU, hV⟩⟩
  · obtain ⟨K, hK, hKs⟩ := hD.k2
    obtain ⟨κ, _, hae, hdis⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K hK
    have hm : MeasurableSet (Metric.ball (D.m2 k) ε) := Metric.isOpen_ball.measurableSet
    set E : Set Curve := {y | 0 < κ y (Metric.ball (D.m2 k) ε)} with hE
    have hEm : MeasurableSet E := measurableSet_lt measurable_const (κ.measurable_coe hm)
    have h1 : ∀ᵐ x ∂P, x ∈ W → x.1 ∈ E := by
      filter_upwards [hx, ae_of_ae_map measurable_fst.aemeasurable (hae.and hKs), himgae] with x a b c hxW
      have hc := htop.cross1 i k hk x.1 x.2 (hsub hxW).1 (c (hsub hxW)) a
      show 0 < κ x.1 (Metric.ball (D.m2 k) ε)
      rw [b.1]; exact model_mass _ _ (b.2 _ hc) hε
    have h2 : 0 < (P.map Prod.fst) E := by
      rw [Measure.map_apply measurable_fst hEm]
      exact hW0.trans_le (measure_mono_ae h1)
    have h3 : P (univ ×ˢ Metric.ball (D.m2 k) ε) = (P.map Prod.fst ⊗ₘ κ) (univ ×ˢ Metric.ball (D.m2 k) ε) := by
      rw [← hdis, Measure.map_apply (measurable_fst.prodMk measurable_snd) (MeasurableSet.univ.prod hm)]
      rfl
    rw [h3, Measure.compProd_apply_prod MeasurableSet.univ hm, setLIntegral_univ,
      lintegral_pos_iff_support (κ.measurable_coe hm)]
    exact h2.trans_le (measure_mono fun y hy => (show 0 < κ y _ from hy).ne')

theorem step_first (P : Measure (Curve × Curve)) [IsProbabilityMeasure P] (D : Cells) (hx : ∀ᵐ x ∂P, D.cr x)
    (hD : D.Good P) {img : D.ι → Curve → Prop} (htop : D.TopoImg img)
    (himg : ∀ i k, D.pair i k → ∀ᵐ m ∂D.M1 i, img i m) (i : D.ι) (k k' : D.κ) (h : D.pair i k) (h' : D.pair i k')
    (hpos : Positive P (D.cell i k)) : Positive P (D.cell i k') := by
  obtain ⟨ε, hε, hn1⟩ := htop.near1 i k' h'
  obtain ⟨δ, hδ, hn2⟩ := htop.near2 i k' h'
  have hT := (marginal_pos P D hx hD htop himg i k h hpos hε).1
  obtain ⟨K, hK, hKs⟩ := hD.k2
  obtain ⟨κ, hκ, hae, hdis⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K hK
  have hdis' : P = (P.map Prod.fst) ⊗ₘ κ := by
    rw [← hdis]
    exact Measure.map_id.symm
  obtain ⟨G, hG, hGc, hGae⟩ := full_set P D.cr hx
  have hG2 : ∀ᵐ X ∂P.map Prod.fst, ∀ᵐ Y ∂κ X, (X, Y) ∈ G := by
    rw [hdis'] at hGae
    exact (Measure.ae_compProd_iff hG).1 hGae
  have hmass : ∀ᵐ X ∂P.map Prod.fst, X ∈ Metric.ball (D.m1 i) ε → img i X → 0 < κ X (Metric.ball (D.m2 k') δ) := by
    filter_upwards [hG2, hae, hKs] with X h1 h2 h3 hX hXimg
    obtain ⟨Y, hY⟩ := h1.exists
    have hXY := hGc _ hY
    have hl : X ∈ D.U i := hn1 X Y hXY (by
      rw [Metric.mem_ball, dist_comm] at hX
      exact hX)
    have hc := htop.cross1 i k' h' X Y hl hXimg hXY
    rw [h2]
    exact model_mass _ _ (h3 _ hc) hδ
  set H := G ∩ (Metric.ball (D.m1 i) ε ×ˢ Metric.ball (D.m2 k') δ) with hH
  have hHm : MeasurableSet H :=
    hG.inter (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨H, hHm, ?_, ?_⟩
  · rintro ⟨X, Y⟩ ⟨h1, h2, h3⟩
    have hXY := hGc _ h1
    rw [Metric.mem_ball, dist_comm] at h2 h3
    exact ⟨hn1 X Y hXY h2, hn2 X Y hXY h3⟩
  · have h1 : P H = P (Metric.ball (D.m1 i) ε ×ˢ Metric.ball (D.m2 k') δ) := by
      refine measure_congr ?_
      filter_upwards [hGae] with x hxG
      exact propext ⟨fun a => a.2, fun a => ⟨hxG, a⟩⟩
    rw [h1, hdis', Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet]
    rw [setLIntegral_pos_iff (κ.measurable_coe Metric.isOpen_ball.measurableSet)]
    refine hT.trans_le ((measure_mono_ae ?_).trans (Measure.le_map_apply measurable_fst.aemeasurable _))
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hmass] with x hX hxb
    exact ⟨(hX hxb.1 hxb.2).ne', hxb.1⟩

theorem step_second (P : Measure (Curve × Curve)) [IsProbabilityMeasure P] (D : Cells) (hx : ∀ᵐ x ∂P, D.cr x)
    (hD : D.Good P) {img : D.ι → Curve → Prop} (htop : D.TopoImg img)
    (himg : ∀ i k, D.pair i k → ∀ᵐ m ∂D.M1 i, img i m) (i i' : D.ι) (k : D.κ) (h : D.pair i k) (h' : D.pair i' k)
    (hpos : Positive P (D.cell i k)) : Positive P (D.cell i' k) := by
  obtain ⟨ε, hε, hn1⟩ := htop.near1 i' k h'
  obtain ⟨δ, hδ, hn2⟩ := htop.near2 i' k h'
  have hT := (marginal_pos P D hx hD htop himg i k h hpos hδ).2
  obtain ⟨K, hK, hKs⟩ := hD.k1
  obtain ⟨κ, hκ, hae, hdis⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K hK
  obtain ⟨G, hG, hGc, hGae⟩ := full_set P D.cr hx
  have hsw : MeasurableSet (Prod.swap ⁻¹' G : Set (Curve × Curve)) := measurable_swap hG
  have hG2 : ∀ᵐ Y ∂P.map Prod.snd, ∀ᵐ X ∂κ Y, (X, Y) ∈ G := by
    have : ∀ᵐ z ∂(P.map Prod.snd) ⊗ₘ κ, z ∈ Prod.swap ⁻¹' G := by
      rw [← hdis]
      refine (ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hsw).2 ?_
      filter_upwards [hGae] with x hx using hx
    exact (Measure.ae_compProd_iff hsw).1 this
  have hmass : ∀ᵐ Y ∂P.map Prod.snd, Y ∈ Metric.ball (D.m2 k) δ → 0 < κ Y (Metric.ball (D.m1 i') ε) := by
    filter_upwards [hG2, hae, hKs] with Y h1 h2 h3 hY
    obtain ⟨X, hX⟩ := h1.exists
    have hXY := hGc _ hX
    have hl : Y ∈ D.V k := hn2 X Y hXY (by
      rw [Metric.mem_ball, dist_comm] at hY
      exact hY)
    have hc := htop.cross2 i' k h' X Y hl hXY
    rw [h2]
    exact model_mass _ _ (h3 _ hc) hε
  set H := G ∩ (Metric.ball (D.m1 i') ε ×ˢ Metric.ball (D.m2 k) δ) with hH
  have hHm : MeasurableSet H :=
    hG.inter (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨H, hHm, ?_, ?_⟩
  · rintro ⟨X, Y⟩ ⟨h1, h2, h3⟩
    have hXY := hGc _ h1
    rw [Metric.mem_ball, dist_comm] at h2 h3
    exact ⟨hn1 X Y hXY h2, hn2 X Y hXY h3⟩
  · have h1 : P H = (P.map Prod.snd ⊗ₘ κ) (Metric.ball (D.m2 k) δ ×ˢ Metric.ball (D.m1 i') ε) := by
      rw [← hdis, Measure.map_apply (measurable_snd.prodMk measurable_fst)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
      refine measure_congr ?_
      filter_upwards [hGae] with x hxG
      exact propext ⟨fun a => ⟨a.2.2, a.2.1⟩, fun a => ⟨hxG, a.2, a.1⟩⟩
    rw [h1, Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet]
    have hA : 0 < (P.map Prod.snd) (Metric.ball (D.m2 k) δ) := by
      rw [Measure.map_apply measurable_snd Metric.isOpen_ball.measurableSet, ← univ_prod]
      exact hT
    rw [setLIntegral_pos_iff (κ.measurable_coe Metric.isOpen_ball.measurableSet)]
    refine hA.trans_le (measure_mono_ae ?_)
    filter_upwards [hmass] with Y hY hYb
    exact ⟨(hY hYb).ne', hYb⟩

/-- Every cell is positive and a common variable is one constant. Both halves of the lemma. -/
theorem open_cells_img (P : Measure (Curve × Curve)) (D : Cells) (hP : IsProbabilityMeasure P) (hx : ∀ᵐ x ∂P, D.cr x)
    (hD : D.Good P) {img : D.ι → Curve → Prop} (htop : D.TopoImg img)
    (himg : ∀ i k, D.pair i k → ∀ᵐ m ∂D.M1 i, img i m) :
    (∀ F : Curve × Curve → ℝ, (Recovers P Prod.fst F ∧ Recovers P Prod.snd F ∧ ∃ M, ∀ᵐ x ∂P, |F x| ≤ M) → ∃ c, ∀ᵐ x ∂P, F x = c) ∧ ∀ i k, D.pair i k → Positive P (D.cell i k) := by
  have hstep : ∀ a b, D.Step a b → Positive P (D.cell a.1 a.2) → Positive P (D.cell b.1 b.2) := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ ⟨h, h', e | e⟩ hpos
    · obtain rfl : i = i' := e
      exact step_first P D hx hD htop himg i k k' h h' hpos
    · obtain rfl : k = k' := e
      exact step_second P D hx hD htop himg i i' k h h' hpos
  have hchain : ∀ a b, Relation.ReflTransGen D.Step a b → Positive P (D.cell a.1 a.2) →
      Positive P (D.cell b.1 b.2) := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ h ih => exact fun z => hstep _ _ h (ih z)
  have hall : ∀ a : D.ι × D.κ, D.pair a.1 a.2 → Positive P (D.cell a.1 a.2) := by
    intro a ha
    have h0 : 0 < P {x : (Curve × Curve) | (fun _ : Curve => (0 : ℝ)) x.1 ∈ (univ : Set ℝ)} := by simp
    obtain ⟨k0, hk0, W, hW, hsub, h1⟩ := reaches P D hP hx hD htop himg (fun _ => 0) (fun _ => 0)
      measurable_const measurable_const (ae_of_all _ fun _ => rfl) univ .univ h0
    exact hchain k0 a (htop.connected k0 a hk0 ha) ⟨W, hW, fun x hxW => (hsub hxW).2, h1⟩
  refine ⟨fun F hF => ?_, fun i k h => hall (i, k) h⟩
  obtain ⟨⟨_, f, hf, hfF⟩, ⟨_, g, hg, hgF⟩, _⟩ := hF
  have hfg : ∀ᵐ x ∂P, f x.1 = g x.2 := by
    filter_upwards [hfF, hgF] with x a b
    exact a.trans b.symm
  have hcell : ∀ a : D.ι × D.κ, D.pair a.1 a.2 → ∃ c, (∀ᵐ x ∂P.restrict (D.cell a.1 a.2), f x.1 = c) ∧
      (∀ᵐ z ∂D.M1 a.1, f z = c) ∧ (∀ᵐ z ∂D.M2 a.2, g z = c) ∧ D.M1 a.1 ≠ 0 ∧ D.M2 a.2 ≠ 0 := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hD.eq a.1 a.2 ha
    have hpos := hall a ha
    have h := h3 hpos
    have h0 : P.restrict (D.cell a.1 a.2) ≠ 0 := by
      obtain ⟨W, hW, hsub, hW0⟩ := hpos
      intro h0
      have : (P.restrict (D.cell a.1 a.2)) W = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply hW, inter_eq_left.2 hsub] at this
      exact hW0.ne' this
    have hne : (D.M1 a.1).prod (D.M2 a.2) ≠ 0 := by
      intro h4
      refine h0 (Measure.measure_univ_eq_zero.1 (h.1 ?_))
      rw [h4]; rfl
    have hM1 : D.M1 a.1 ≠ 0 := fun h4 => hne (by rw [h4, Measure.zero_prod])
    have hM2 : D.M2 a.2 ≠ 0 := fun h4 => hne (by rw [h4, Measure.prod_zero])
    have : (ae (D.M1 a.1)).NeBot := ae_neBot.2 hM1
    have : (ae (D.M2 a.2)).NeBot := ae_neBot.2 hM2
    have hfg' : ∀ᵐ x ∂(D.M1 a.1).prod (D.M2 a.2), f x.1 = g x.2 := h.2.ae_le (ae_restrict_of_ae hfg)
    have h6 : ∀ᵐ y ∂D.M1 a.1, ∀ᵐ z ∂D.M2 a.2, f y = g z := Measure.ae_ae_of_ae_prod hfg'
    obtain ⟨a0, ha0⟩ := h6.exists
    have hf0 : ∀ᵐ y ∂D.M1 a.1, f y = f a0 := by
      filter_upwards [h6] with y hy
      obtain ⟨b, hb1, hb2⟩ := (hy.and ha0).exists
      exact hb1.trans hb2.symm
    have hg0 : ∀ᵐ z ∂D.M2 a.2, g z = f a0 := by
      filter_upwards [ha0] with z hz using hz.symm
    refine ⟨f a0, ?_, hf0, hg0, hM1, hM2⟩
    have h7 : ∀ᵐ x ∂(D.M1 a.1).prod (D.M2 a.2), f x.1 = f a0 := Measure.quasiMeasurePreserving_fst.ae hf0
    exact h.1.ae_le h7
  have h0 : 0 < P {x : (Curve × Curve) | f x.1 ∈ (univ : Set ℝ)} := by simp
  obtain ⟨k0, hk0, _⟩ := reaches P D hP hx hD htop himg f g hf hg hfg univ .univ h0
  choose! c hc using hcell
  have hadj : ∀ a b, D.Step a b → c a = c b := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ ⟨h, h', e | e⟩
    · obtain rfl : i = i' := e
      have : (ae (D.M1 i)).NeBot := ae_neBot.2 (hc (i, k) h).2.2.2.1
      obtain ⟨y, u, v⟩ := ((hc (i, k) h).2.1.and (hc (i, k') h').2.1).exists
      exact u.symm.trans v
    · obtain rfl : k = k' := e
      have : (ae (D.M2 k)).NeBot := ae_neBot.2 (hc (i, k) h).2.2.2.2
      obtain ⟨z, u, v⟩ := ((hc (i, k) h).2.2.1.and (hc (i', k) h').2.2.1).exists
      exact u.symm.trans v
  have hsame : ∀ a b, Relation.ReflTransGen D.Step a b → c a = c b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hadj _ _ h)
  refine ⟨c k0, ?_⟩
  have key : ∀ᵐ x ∂P, f x.1 = c k0 := by
    rw [ae_iff]
    by_contra hne
    obtain ⟨k, hk, W, hW, hsub, h1⟩ := reaches P D hP hx hD htop himg f g hf hg hfg {c k0}ᶜ
      (measurableSet_singleton _).compl (pos_iff_ne_zero.2 hne)
    have h2 : c k0 = c k := hsame _ _ (htop.connected k0 k hk0 hk)
    have h3 := (hc k hk).1
    rw [← h2, ae_iff] at h3
    have h4 : P W ≤ (P.restrict (D.cell k.1 k.2)) W := by
      have := Measure.le_restrict_apply (μ := P) (D.cell k.1 k.2) W
      rwa [inter_eq_left.2 fun x hxW => (hsub hxW).2] at this
    have h5 : (P.restrict (D.cell k.1 k.2)) W = 0 :=
      le_antisymm ((measure_mono fun x hxW => (hsub hxW).1).trans h3.le) zero_le
    exact h1.ne' (le_antisymm (h4.trans h5.le) zero_le)
  filter_upwards [key, hfF] with x a b
  exact b.symm.trans a


theorem open_cells (P : Measure (Curve × Curve)) (D : Cells) (hP : IsProbabilityMeasure P) (hx : ∀ᵐ x ∂P, D.cr x)
    (hD : D.Good P) (htop : D.Topo) :
    (∀ F : Curve × Curve → ℝ, (Recovers P Prod.fst F ∧ Recovers P Prod.snd F ∧ ∃ M, ∀ᵐ x ∂P, |F x| ≤ M) → ∃ c, ∀ᵐ x ∂P, F x = c) ∧ ∀ i k, D.pair i k → Positive P (D.cell i k) :=
  open_cells_img P D hP hx hD (img := fun _ _ => True)
    ⟨htop.near1, htop.near2, fun i k h X Y hX _ hXY => htop.cross1 i k h X Y hX hXY, htop.cross2,
      htop.deformation, htop.connected⟩ (fun _ _ _ => ae_of_all _ fun _ => trivial)


/-! ## c5's narrowing of one ribbon (copied from T/77.4/Root.lean; it should move to Lib) -/

end IGBlueprint.Lib.N77_4Cells
