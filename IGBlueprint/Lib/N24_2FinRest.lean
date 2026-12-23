import IGBlueprint.Lib.N24_2FinPull
import IGBlueprint.Lib.N21_2FinBase

/-!
# Node 24.2: the survival property restarts

`core_rest`: given the stopped path at the rational time `s`, the conditional law of the rest and of
the recharted field has the survival property for the word at `s`, relative to the disk kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin

section Kernels

variable {Ω X Y Z C C' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace C']

/-- The image of a kernel under a map which depends on the base. -/
def tk (K : Kernel X C) {T : X × C → C'} (_ : Measurable T) : Kernel X C' := (Kernel.id ×ₖ K).map T

instance (K : Kernel X C) [IsMarkovKernel K] {T : X × C → C'} (hT : Measurable T) :
    IsMarkovKernel (tk K hT) := Kernel.IsMarkovKernel.map _ hT

theorem tk_apply (K : Kernel X C) [IsMarkovKernel K] {T : X × C → C'} (hT : Measurable T) (x : X) :
    tk K hT x = (K x).map fun c => T (x, c) := by
  unfold tk
  rw [Kernel.map_apply _ hT, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hT measurable_prodMk_left]
  rfl

theorem GivenL_to_map {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → Y} (hR : Measurable R) {F : Y → X}
    {G : Y → C} {K : Kernel X C} [IsMarkovKernel K] (hF : Measurable F) (hG : Measurable G)
    (h : GivenL P (fun ω => F (R ω)) (fun ω => G (R ω)) K) : GivenL (P.map R) F G K := by
  refine givenL_of_map_eq hF.aemeasurable hG.aemeasurable ?_
  have h1 := h.map_eq
  rw [Measure.map_map (hF.prodMk hG) hR, Measure.map_map hF hR]
  exact h1

theorem compProd_map_snd {ν : Measure Z} [IsFiniteMeasure ν] (η : Kernel Z Y) [IsMarkovKernel η]
    {F : Y → X} (hF : Measurable F) :
    (ν ⊗ₘ η).map (fun q => (q.1, F q.2)) = ν ⊗ₘ (η.map F) := by
  have := Kernel.IsMarkovKernel.map η hF
  have hm : Measurable fun q : Z × Y => (q.1, F q.2) := measurable_fst.prodMk (hF.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, Measure.lintegral_compProd (f := fun q : Z × Y => f (q.1, F q.2)) (hf.comp hm),
    Measure.lintegral_compProd hf]
  refine lintegral_congr fun z => ?_
  rw [Kernel.map_apply _ hF, lintegral_map (f := fun b => f (z, b)) (hf.comp measurable_prodMk_left) hF]

end Kernels

/-! ### The restart map -/

/-- The rest and the recharted field at `s`, on the continuous version of the path. -/
def Rm (α σ b : ℝ) (s : ℝ≥0) (x : DiskPair) : DiskPair :=
  ((radC x.1).rest s, (radC x.1).rechart α σ b s x.2)

theorem measurable_rechart' (α σ b : ℝ) (s : ℝ≥0) {Y : Type} [MeasurableSpace Y] {f : Y → Radial}
    {k : Y → DiskField} (hf : Measurable f) (hk : Measurable k) :
    Measurable fun y => (radC (f y)).rechart α σ b s (k y) := by
  exact (measurable_rechart α σ b).comp
    (g := fun y : DiskField × (ℝ≥0 × Radial) => (radC y.2.2).rechart α σ b y.2.1 y.1)
    (f := fun y : Y => (k y, (s, f y))) (hk.prodMk (measurable_const.prodMk hf))

theorem measurable_rest' (s : ℝ≥0) : Measurable fun r : Radial => (radC r).rest s := by
  exact measurable_radC_rest.comp (g := fun y : ℝ≥0 × Radial => (radC y.2).rest y.1)
    (f := fun r : Radial => (s, r)) (measurable_const.prodMk measurable_id)

theorem measurable_Rm (α σ b : ℝ) (s : ℝ≥0) : Measurable (Rm α σ b s) := by
  have h1 : Measurable fun x : DiskPair => (radC x.1).rest s := (measurable_rest' s).comp measurable_fst
  exact h1.prodMk (measurable_rechart' α σ b s measurable_fst measurable_snd)

theorem Rm_eq (α σ b : ℝ) (s : ℝ≥0) {x : DiskPair} (h : x.1 ∈ N21_3.Cset) :
    Rm α σ b s x = (x.1.rest s, x.1.rechart α σ b s x.2) := by unfold Rm; rw [radC_of_mem h]

/-- The rechart read on the code of the stopped path. -/
def Tm (α σ b : ℝ) (s : ℝ≥0) (x : (RadialCode × RadialCode) × DiskField) : DiskField :=
  (radC (decodeRadial x.1.1)).rechart α σ b s x.2

theorem measurable_Tm (α σ b : ℝ) (s : ℝ≥0) : Measurable (Tm α σ b s) :=
  measurable_rechart' α σ b s (measurable_decodeRadial.comp measurable_fst.fst) measurable_snd

theorem rechart_congr {r r' : Radial} {s : ℝ≥0} (h : r.inv s = r'.inv s) (α σ b : ℝ) (k : DiskField) :
    r.rechart α σ b s k = r'.rechart α σ b s k := by unfold Radial.rechart; rw [h]

theorem Tm_eq (α σ b : ℝ) (s : ℝ≥0) {r : Radial} (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (p : RadialCode)
    (k : DiskField) : Tm α σ b s ((cod s r, p), k) = r.rechart α σ b s k := by
  unfold Tm
  rw [radC_of_mem (decode_cset _), decode_cod h hl]
  exact rechart_congr (inv_stp le_rfl r) α σ b k

/-- The code at `s` and the code of the rest at `t`. -/
def pr (s t : ℝ≥0) (r : Radial) : RadialCode × RadialCode := (cod s r, cod t ((radC r).rest s))

theorem measurable_pr (s t : ℝ≥0) : Measurable (pr s t) :=
  (measurable_cod s).prodMk ((measurable_cod t).comp (measurable_rest' s))

theorem pr_eq (s t : ℝ≥0) {r : Radial} (h : r ∈ N21_3.Cset) : pr s t r = (cod s r, cod t (r.rest s)) := by
  unfold pr; rw [radC_of_mem h]

/-- The pair of codes read on the code at `s + t`. -/
def spl (s t : ℝ≥0) (c : RadialCode) : RadialCode × RadialCode := pr s t (decodeRadial c)

theorem spl_cod (s t : ℝ≥0) {r : Radial} (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) :
    spl s t (cod (s + t) r) = pr s t r := by
  have h1 := stp_cset (s + t) h
  unfold spl
  rw [decode_cod h hl, pr_eq s t h1, pr_eq s t h, cod_eq h1 rfl, cod_eq h hl,
    cod_eq (rest_mem_Cset h1 s) (rest_life rfl s), cod_eq (rest_mem_Cset h s) (rest_life hl s)]
  have e1 : ∀ u : ℝ≥0, min (s + t) (min s u) = min s u := fun u =>
    min_eq_right ((min_le_left _ _).trans le_self_add)
  have e2 : ∀ u : ℝ≥0, min (s + t) (s + min t u) = s + min t u := fun u =>
    min_eq_right (add_le_add_right (min_le_left _ _) s)
  refine Prod.ext (congrArg encodeRadial ?_) (congrArg encodeRadial ?_)
  · unfold stp; simp only [e1]
  · unfold stp Radial.rest; simp only [e2]

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord} {P Q : Measure DiskPair}

theorem ae_good_pair (hP : P.map Prod.fst = radial q (b/Real.sqrt q) a)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r) :
    ∀ᵐ x ∂P, Gp q (b/Real.sqrt q) a x.1 := by
  rw [← hP] at hg
  exact ae_of_ae_map measurable_fst.aemeasurable hg

/-- The recharted field given both codes. -/
theorem givenL_rechart [IsProbabilityMeasure Q] (hg : ∀ᵐ x ∂Q, Gp q (b/Real.sqrt q) a x.1)
    (α σ : ℝ) (s t : ℝ≥0) {ν : Kernel RadialCode DiskField} [IsMarkovKernel ν]
    (hν : GivenL Q (fun x => cod (s + t) x.1) Prod.snd ν) :
    GivenL Q (fun x => pr s t x.1) (fun x => (Rm α σ b s x).2)
      (tk (ν.comap (glue s) (measurable_glue s)) (measurable_Tm α σ b s)) := by
  have h1 := hν.coarsen (K' := ν.comap (glue s) (measurable_glue s)) (g := spl s t)
    ((measurable_pr s t).comp measurable_decodeRadial) (by
      filter_upwards [hg] with x hx
      rw [Kernel.comap_apply, spl_cod s t hx.cset hx.life, pr_eq s t hx.cset, glue_cod hx.cset hx.life])
  have h2 := h1.congr (F' := fun x => pr s t x.1) (G' := Prod.snd) (by
      filter_upwards [hg] with x hx
      exact spl_cod s t hx.cset hx.life) (ae_eq_refl _)
  refine (h2.output (T := Tm α σ b s) (measurable_Tm α σ b s) (ae_of_all _ fun x => (tk_apply _ _ _).symm)).congr
    (ae_eq_refl _) ?_
  filter_upwards [hg] with x hx
  rw [Rm_eq α σ b s hx.cset, pr_eq s t hx.cset]
  exact Tm_eq α σ b s hx.cset hx.life _ _

/-- The recharted field on the fibres of the code at `s`. -/
theorem fibre_field [IsProbabilityMeasure Q] (hg : ∀ᵐ x ∂Q, Gp q (b/Real.sqrt q) a x.1)
    (α σ : ℝ) (s t : ℝ≥0) {ν : Kernel RadialCode DiskField} [IsMarkovKernel ν]
    (hν : GivenL Q (fun x => cod (s + t) x.1) Prod.snd ν) {κ : Kernel RadialCode DiskPair}
    [IsMarkovKernel κ] (hκ : GivenL Q (fun x => cod s x.1) (Rm α σ b s) κ) :
    ∀ᵐ z ∂Q.map (fun x => cod s x.1), GivenL (κ z) (fun y => cod t y.1) Prod.snd
      (Kernel.sectR (tk (ν.comap (glue s) (measurable_glue s)) (measurable_Tm α σ b s)) z) := by
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hm : Measurable fun x : DiskPair => (cod s x.1, Rm α σ b s x) :=
    (measurable_cod1 s).prodMk (measurable_Rm α σ b s)
  refine fibers_of_givenL (measurable_cod1 t) measurable_snd ?_
  rw [← hκ.map_eq]
  exact GivenL_to_map hm (F := fun q => (q.1, cod t q.2.1)) (G := fun q => q.2.2)
    (measurable_fst.prodMk ((measurable_cod t).comp measurable_snd.fst)) measurable_snd.snd
    (givenL_rechart hg α σ s t hν)

end IGBlueprint.Lib.N24_2Fin
