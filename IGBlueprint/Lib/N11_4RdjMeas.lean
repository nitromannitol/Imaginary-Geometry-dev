import IGBlueprint.Lib.N11_4RdjNear
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Node 11.4, `JoinPart`: two facts on measures

`exists_sep`: a condition on `x` which is seen in `f x` on the set `S` is a Borel condition on `f x` there.
`three`: a path split into `(a, b)`, and `b` read again as a pair: the law of the three pieces as a product of kernels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4Rdj

section sep

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

theorem exists_sep {f : X → Y} (hf : Measurable f) {E S : Set X} (mE : MeasurableSet E) (mS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ x' ∈ E, f x = f x' → x ∈ E) :
    ∃ Ch : Set Y, MeasurableSet Ch ∧ (∀ x ∈ E, f x ∈ Ch) ∧ ∀ x ∈ S, f x ∈ Ch → x ∈ E := by
  letI := upgradeStandardBorel Y
  have a1 : AnalyticSet (f '' E) := mE.analyticSet_image hf
  have a2 : AnalyticSet (f '' (S \ E)) := (mS.diff mE).analyticSet_image hf
  obtain ⟨U, h1, h2, mU⟩ := a1.measurablySeparable a2 (by
    rw [disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨x, hx, e⟩
    exact hx.2 (h x hx.1 x' hx' e))
  refine ⟨U, mU, fun x hx => h1 ⟨x, hx, rfl⟩, fun x hx hU => ?_⟩
  by_contra hn
  exact disjoint_left.1 h2 ⟨x, ⟨hx, hn⟩, rfl⟩ hU

end sep

section three

variable {Ω X Y M C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- The second reading, as a kernel with its disintegration. -/
theorem exists_second (L : Kernel X Y) [IsFiniteKernel L] {S : Set (X × Y)} (mS : MeasurableSet S)
    {G : X × Y → M × C} (mG : Measurable G) :
    ∃ (md : Kernel X M) (l : Kernel (X × M) C), IsFiniteKernel md ∧ IsFiniteKernel l ∧
      (∀ u, md u = ((L u).restrict {c | (u, c) ∈ S}).map fun c => (G (u, c)).1) ∧
      ∀ u, ((L u).restrict {c | (u, c) ∈ S}).map (fun c => G (u, c)) = md u ⊗ₘ l.comap (Prod.mk u) measurable_prodMk_left := by
  set κ : Kernel X (M × C) := ((Kernel.deterministic id measurable_id ×ₖ L).restrict mS).map G with hκ
  have κ_apply : ∀ u, κ u = ((L u).restrict {c | (u, c) ∈ S}).map (fun c => G (u, c)) := by
    intro u
    rw [hκ, Kernel.map_apply _ mG, Kernel.restrict_apply, Kernel.prod_apply,
      Kernel.deterministic_apply, id_eq, Measure.dirac_prod,
      Measure.restrict_map measurable_prodMk_left mS, Measure.map_map mG measurable_prodMk_left]
    rfl
  have : IsFiniteKernel κ := by rw [hκ]; exact Kernel.IsFiniteKernel.map _ _
  refine ⟨κ.fst, κ.condKernel, inferInstance, inferInstance, fun u => ?_, fun u => ?_⟩
  · have mGu : Measurable fun c => G (u, c) := mG.comp measurable_prodMk_left
    rw [Kernel.fst_apply, κ_apply, Measure.map_map measurable_fst mGu]
    rfl
  · rw [← κ_apply]
    conv_lhs => rw [← κ.disintegrate κ.condKernel]
    exact Kernel.compProd_apply_eq_compProd_sectR _ _ _

/-- The three pieces together, the last one restricted. -/
theorem three (μ : Measure Ω) [IsFiniteMeasure μ] {a : Ω → X} {b : Ω → Y} (ma : Measurable a) (mb : Measurable b)
    (L : Kernel X Y) [IsFiniteKernel L] (hsplit : μ.map (fun x => (a x, b x)) = μ.map a ⊗ₘ L)
    {S : Set (X × Y)} (mS : MeasurableSet S) {G : X × Y → M × C} (mG : Measurable G) {T : Set C} (mT : MeasurableSet T)
    (md : Kernel X M) (l : Kernel (X × M) C) [IsFiniteKernel md] [IsFiniteKernel l]
    (h2 : ∀ u, ((L u).restrict {c | (u, c) ∈ S}).map (fun c => G (u, c)) =
      md u ⊗ₘ l.comap (Prod.mk u) measurable_prodMk_left) :
    (μ.map a ⊗ₘ md) ⊗ₘ l.restrict mT =
      (μ.restrict {x | (a x, b x) ∈ S ∧ (G (a x, b x)).2 ∈ T}).map
        fun x => ((a x, (G (a x, b x)).1), (G (a x, b x)).2) := by
  have mab : Measurable fun x => (a x, b x) := ma.prodMk mb
  have mGab : Measurable fun x => G (a x, b x) := mG.comp mab
  have mQ : MeasurableSet {q : X × Y | q ∈ S ∧ (G q).2 ∈ T} := mS.inter ((measurable_snd.comp mG) mT)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m0 : Measurable fun x => ((a x, (G (a x, b x)).1), (G (a x, b x)).2) :=
    (ma.prodMk (measurable_fst.comp mGab)).prodMk (measurable_snd.comp mGab)
  rw [lintegral_map hf m0]
  have m1 : Measurable fun q : X × Y => ((q.1, (G q).1), (G q).2) :=
    (measurable_fst.prodMk (measurable_fst.comp mG)).prodMk (measurable_snd.comp mG)
  have e1 : ∫⁻ x in {x | (a x, b x) ∈ S ∧ (G (a x, b x)).2 ∈ T}, f ((a x, (G (a x, b x)).1), (G (a x, b x)).2) ∂μ =
      ∫⁻ u, ∫⁻ c, {q : X × Y | q ∈ S ∧ (G q).2 ∈ T}.indicator (fun q => f ((q.1, (G q).1), (G q).2)) (u, c) ∂L u ∂μ.map a := by
    have mi : Measurable ({q : X × Y | q ∈ S ∧ (G q).2 ∈ T}.indicator fun q => f ((q.1, (G q).1), (G q).2)) :=
      (hf.comp m1).indicator mQ
    have mQ' : MeasurableSet {x | (a x, b x) ∈ S ∧ (G (a x, b x)).2 ∈ T} := mab mQ
    rw [← Measure.lintegral_compProd mi, ← hsplit, lintegral_map mi mab, ← lintegral_indicator mQ']
    rfl
  rw [e1, Measure.lintegral_compProd hf]
  have m2 : Measurable fun q : X × M => ∫⁻ c, f (q, c) ∂(l.restrict mT) q := hf.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd m2]
  refine lintegral_congr fun u => ?_
  have m3 : Measurable fun q : M × C => T.indicator (fun c => f ((u, q.1), c)) q.2 := by
    have : (fun q : M × C => T.indicator (fun c => f ((u, q.1), c)) q.2) =
        (Prod.snd ⁻¹' T).indicator fun q : M × C => f ((u, q.1), q.2) := rfl
    rw [this]
    exact (hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).indicator (measurable_snd mT)
  have e2 : ∫⁻ m, ∫⁻ c, f ((u, m), c) ∂(l.restrict mT) (u, m) ∂md u =
      ∫⁻ q, T.indicator (fun c => f ((u, q.1), c)) q.2 ∂(md u ⊗ₘ l.comap (Prod.mk u) measurable_prodMk_left) := by
    rw [Measure.lintegral_compProd m3]
    refine lintegral_congr fun m => ?_
    rw [Kernel.restrict_apply, ← lintegral_indicator mT]
    rfl
  have mGu : Measurable fun c => G (u, c) := mG.comp measurable_prodMk_left
  have mSu : MeasurableSet {c | (u, c) ∈ S} := measurable_prodMk_left mS
  rw [e2, ← h2 u, lintegral_map m3 mGu, ← lintegral_indicator mSu]
  refine lintegral_congr fun c => ?_
  by_cases h : (u, c) ∈ S
  · rw [indicator_of_mem (show c ∈ {c | (u, c) ∈ S} from h)]
    by_cases h' : (G (u, c)).2 ∈ T
    · rw [indicator_of_mem h', indicator_of_mem (show (u, c) ∈ {q : X × Y | q ∈ S ∧ (G q).2 ∈ T} from ⟨h, h'⟩)]
    · rw [indicator_of_notMem h', indicator_of_notMem fun k => h' k.2]
  · rw [indicator_of_notMem (show c ∉ {c | (u, c) ∈ S} from h), indicator_of_notMem fun k => h k.1]

omit [StandardBorelSpace X] [StandardBorelSpace M] [StandardBorelSpace C] [Nonempty C] in
/-- A measurable condition on the first two pieces, asked for almost every pair in turn. -/
theorem two_ae (μ : Measure Ω) [IsFiniteMeasure μ] {a : Ω → X} {b : Ω → Y} (ma : Measurable a) (mb : Measurable b)
    (L : Kernel X Y) [IsFiniteKernel L] (hsplit : μ.map (fun x => (a x, b x)) = μ.map a ⊗ₘ L)
    {S : Set (X × Y)} (mS : MeasurableSet S) {G : X × Y → M × C} (mG : Measurable G) (md : Kernel X M)
    (h1 : ∀ u, md u = ((L u).restrict {c | (u, c) ∈ S}).map fun c => (G (u, c)).1) {P : Set (X × M)} (mP : MeasurableSet P)
    (h : ∀ᵐ x ∂μ, (a x, b x) ∈ S → (a x, (G (a x, b x)).1) ∈ P) :
    ∀ᵐ u ∂μ.map a, ∀ᵐ m ∂md u, (u, m) ∈ P := by
  have mab : Measurable fun x => (a x, b x) := ma.prodMk mb
  have mg : Measurable fun q : X × Y => (q.1, (G q).1) := measurable_fst.prodMk (measurable_fst.comp mG)
  have mQ : MeasurableSet {q : X × Y | q ∈ S → (q.1, (G q).1) ∈ P} := by
    have e : {q : X × Y | q ∈ S → (q.1, (G q).1) ∈ P} = Sᶜ ∪ (fun q : X × Y => (q.1, (G q).1)) ⁻¹' P := by
      ext q; exact imp_iff_not_or
    rw [e]; exact mS.compl.union (mg mP)
  have h2 : ∀ᵐ q ∂μ.map a ⊗ₘ L, q ∈ S → (q.1, (G q).1) ∈ P := by
    rw [← hsplit]
    exact (ae_map_iff mab.aemeasurable mQ).2 h
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with u hu
  have mGu : Measurable fun c => (G (u, c)).1 := measurable_fst.comp (mG.comp measurable_prodMk_left)
  have mPu : MeasurableSet {m | (u, m) ∈ P} := measurable_prodMk_left mP
  have mSu : MeasurableSet {c | (u, c) ∈ S} := measurable_prodMk_left mS
  rw [h1 u]
  refine (ae_map_iff mGu.aemeasurable mPu).2 ?_
  exact (ae_restrict_iff' mSu).2 hu

omit [StandardBorelSpace X] in
/-- The second piece read through a map. -/
theorem split_map {Y' : Type} [MeasurableSpace Y'] (μ : Measure X) [IsFiniteMeasure μ] (L : Kernel X Y) [IsFiniteKernel L]
    {ι : Y → Y'} (mι : Measurable ι) : (μ ⊗ₘ L).map (fun q => (q.1, ι q.2)) = μ ⊗ₘ L.map ι := by
  have m1 : Measurable fun q : X × Y => (q.1, ι q.2) := measurable_fst.prodMk (mι.comp measurable_snd)
  have : IsFiniteKernel (L.map ι) := Kernel.IsFiniteKernel.map _ _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m2 : Measurable fun q : X × Y => f (q.1, ι q.2) := hf.comp m1
  rw [lintegral_map hf m1, Measure.lintegral_compProd m2, Measure.lintegral_compProd hf]
  refine lintegral_congr fun u => ?_
  have m3 : Measurable fun y => f (u, y) := hf.comp measurable_prodMk_left
  rw [Kernel.map_apply _ mι, lintegral_map m3 mι]

end three

end IGBlueprint.Lib.N11_4Rdj

end
