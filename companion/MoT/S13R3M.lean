import MoT.S13R3L
import MoT.S12E2
import MoT.S13R3E

/-!
# 12.E3, part M: the code of the two chains determines a configuration; assembly

No measurability of the removability is needed: `UU W₀` is the set of the points of a Borel set `W₀` of codes which no other point of `W₀` with the same
chains has. It is coanalytic, and contains the removable ones by rigidity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc MoT.S12E1

attribute [local instance] std_field std_curve std_cod

variable {γ : ℝ} {R : Measure ℂ → HField} {x y : Weld}

/-- The codes of two chains. -/
abbrev Two : Type := RawChain HField × RawChain HField
def two (γ : ℝ) (s : Chain (Bead γ) × Chain (Bead γ)) : Two := (code γ .left s.1, code γ .left s.2)

theorem meas_two : Measurable (two γ) := (measurable_code.comp measurable_fst).prodMk (measurable_code.comp measurable_snd)

theorem std_two : StandardBorelSpace Two := by
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  have : StandardBorelSpace (RawChain HField) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod
theorem sep_std (X : Type) [MeasurableSpace X] [StandardBorelSpace X] : MeasurableSpace.CountablySeparated X := inferInstance
theorem sep_two : MeasurableSpace.CountablySeparated Two := @sep_std Two _ std_two
attribute [local instance] std_two sep_two

theorem sides_of_two (hx : Weldable γ R x) (hy : Weldable γ R y) (h : two γ (x.sides γ) = two γ (y.sides γ)) : x.sides γ = y.sides γ := by
  obtain ⟨h1, h2⟩ := sides_code hx .left
  obtain ⟨h3, h4⟩ := sides_code hy .left
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  refine Prod.ext ?_ ?_
  · rw [← h1, ← h3, e1]
  · rw [← h2, ← h4, e2]

/-- **A normalized removable configuration is determined by the codes of its chains.** -/
theorem eq_of_two (hγ : γ ∈ Ioo 0 2) (hx : Weldable γ R x) (hn : x.normalized) (hr : LocRemHomeo H x.c.finiteTrace) (hy : Weldable γ R y)
    (hn' : y.normalized) (h : two γ (y.sides γ) = two γ (x.sides γ)) : y = x := by
  have key : ∀ y : Weld, Weldable γ R y → y.normalized → x.sides γ = y.sides γ → y = x.dilate γ 1 := fun y hy hn' hs => by
    obtain ⟨a, ⟨ha, e⟩, -⟩ := S12E2.rigid hγ R x y hx hy hr hs
    have h1 : a = 1 := Weld.normalized_dilate hx hn ha (e ▸ hn')
    rw [e, h1]
  exact (key y hy hn' (sides_of_two hx hy h.symm)).trans (key x hx hn rfl).symm

/-- The codes of the chains are a Borel function on the codes with a simple chord. -/
theorem meas_sides : Measurable fun z : GD => two γ ((wd z.1).sides γ) := by
  let G : Set (Fin 1 → Curve) := {c | c 0 ∈ GC}
  have hG : MeasurableSet G := (measurable_pi_apply 0) meas_GC
  have hgood : ∀ c ∈ G, ∀ i, S13C0.GoodWalls (walls i c) := fun c hc i => S13C0.goodWalls_chord (c := c) hc.1 (fun t => S13C1.outwards hc t) i
  have h1 := fun i => S13C2.measurable_sector γ hG hgood i
  have h2 : Measurable fun z : GD => (wd z.1).raw := by
    refine measurable_pi_iff.2 fun n => ?_
    show Measurable fun z : GD => if n = 0 then some ((0 : ℝ), ((wd z.1).h, fun _ : Fin 1 => (wd z.1).c)) else none
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      have h3 : Measurable fun z : GD => fun _ : Fin 1 => (wd z.1).c := measurable_pi_iff.2 fun _ => meas_c'
      exact measurable_some.comp (measurable_const.prodMk (meas_h.prodMk h3))
    · simp only [hn, ite_false]; exact measurable_const
  have h4 : ∀ z : GD, S13C0.Labelled (wd z.1).raw ∧ ∀ j l h c, (wd z.1).raw j = some (l, h, c) → c ∈ G := fun z => by
    refine ⟨S13C0.labelled_single _, fun j l h c e => ?_⟩
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact z.2
  have h5 : Measurable fun z : GD => (⟨(wd z.1).raw, h4 z⟩ :
      {r : RawChain (Dec hWin 1) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G}) := h2.subtype_mk
  exact meas_two.comp (((h1 0).comp h5).prodMk ((h1 1).comp h5))

theorem exists_code_map (γ : ℝ) : ∃ T : Cod → Two, Measurable T ∧ ∀ z : Cod, z.1.2 ∈ GC → T z = two γ ((wd z).sides γ) := by
  have : Nonempty Two := ⟨(fun _ => none, fun _ => none)⟩
  obtain ⟨T, hT, e⟩ := (MeasurableEmbedding.subtype_coe meas_GD).exists_measurable_extend (meas_sides (γ := γ)) fun _ => this
  exact ⟨T, hT, fun z hz => congrFun e ⟨z, hz⟩⟩

/-- The points of `W₀` which are determined in `W₀` by the value of `T`. -/
def UU (T : Cod → Two) (W₀ : Set Cod) : Set Cod := W₀ ∩ {z | ∀ z', z' ∈ W₀ → T z' = T z → z' = z}

theorem um_UU {T : Cod → Two} (hT : Measurable T) {W₀ : Set Cod} (h : MeasurableSet W₀) : UMeasurableSet (UU T W₀) := by
  refine (UMeasurableSet.of_measurableSet h).inter ?_
  have h1 : MeasurableSet {q : Cod × Cod | q.2 ∈ W₀ → T q.2 = T q.1 → q.2 = q.1} :=
    (measurable_snd h).imp ((measurableSet_eq_fun (hT.comp measurable_snd) (hT.comp measurable_fst)).imp (measurableSet_eq_fun measurable_snd measurable_fst))
  exact UMeasurableSet.setOf_forall h1

/-- A universally measurable set contains a Borel set which misses only a null set. -/
theorem inner_borel {S : Set Cod} (h : UMeasurableSet S) (ν : Measure Cod) [IsFiniteMeasure ν] :
    ∃ A ⊆ S, MeasurableSet A ∧ ∀ᵐ z ∂ν, z ∈ S → z ∈ A := by
  obtain ⟨A, h1, h2, h3⟩ := (h ν inferInstance).exists_measurable_subset_ae_eq
  exact ⟨A, h1, h2, h3.mem_iff.mono fun z hz => hz.2⟩

theorem mem_WW (hx : Weldable γ R x) (hn : x.normalized) : cod x.data ∈ WW γ R := by
  have e := wd_cod hx
  exact ⟨by rw [e]; exact hx, by rw [e]; exact hn, by rw [e]⟩

/-- **12.E3** in the form of part M. -/
theorem inverse_aux (hγ : γ ∈ Ioo 0 2) (hR : Measurable R) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Weld) (h1 : AEMeasurable (fun ω => (X ω).data) P) (h2 : AEMeasurable (fun ω => (X ω).sides γ) P)
    (h3 : ∀ᵐ ω ∂P, Weldable γ R (X ω) ∧ (X ω).normalized ∧ LocRemHomeo H (X ω).c.finiteTrace) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → (HField × Curve) × Measure ℝ × Measure ℂ,
      Measurable f ∧ (∀ᵐ ω ∂P, f ((X ω).sides γ) = (X ω).data) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Weld),
        AEMeasurable (fun ω => (Y ω).data) P' →
        HasLawOn P' (fun ω => (Y ω).sides γ) (P.map fun ω => (X ω).sides γ) →
        (∀ᵐ ω ∂P', Weldable γ R (Y ω) ∧ (Y ω).normalized) →
        ∀ᵐ ω ∂P', f ((Y ω).sides γ) = (Y ω).data := by
  obtain ⟨T, hT, hTe⟩ := exists_code_map γ
  have hW := um_WW (γ := γ) hR
  -- the code of the chains of a configuration
  have hTx : ∀ {x : Weld}, Weldable γ R x → T (cod x.data) = two γ (x.sides γ) := fun {x} hx => by
    have e := wd_cod hx
    rw [hTe _ (show (cod x.data).1.2 ∈ GC from ⟨hx.simple, hx.chord⟩), e]
  have hWT : ∀ {z}, z ∈ WW γ R → T z = two γ ((wd z).sides γ) := fun hz => hTe _ ⟨hz.1.simple, hz.1.chord⟩
  -- a removable configuration is determined in every set of configurations
  have hdet : ∀ {W₀ : Set Cod}, W₀ ⊆ WW γ R → ∀ {x : Weld}, Weldable γ R x → x.normalized → LocRemHomeo H x.c.finiteTrace →
      cod x.data ∈ W₀ → cod x.data ∈ UU T W₀ := fun {W₀} h0 {x} hx hn hr hm => by
    refine ⟨hm, fun z' hz' e => ?_⟩
    have hz := h0 hz'
    rw [hWT hz, hTx hx] at e
    rw [← hz.2.2, eq_of_two hγ hx hn hr hz.1 hz.2.1 e]
  have hZ : AEMeasurable (fun ω => cod (X ω).data) P := meas_cod.comp_aemeasurable h1
  set ν := P.map fun ω => cod (X ω).data
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  -- the Borel sets for the law of `X` and one more law
  have step : ∀ (ν' : Measure Cod) [IsFiniteMeasure ν'], ν ≪ ν' → ∃ W₀ ⊆ WW γ R, MeasurableSet W₀ ∧ (∀ᵐ z ∂ν', z ∈ WW γ R → z ∈ W₀) ∧
      ∀ S : Set Cod, UMeasurableSet S → (∀ᵐ ω ∂P, cod (X ω).data ∈ S) → ∃ A ⊆ UU T W₀ ∩ S, MeasurableSet A ∧ ∀ᵐ ω ∂P, cod (X ω).data ∈ A := by
    intro ν' _ hac
    obtain ⟨W₀, k1, k2, k3⟩ := inner_borel hW ν'
    refine ⟨W₀, k1, k2, k3, fun S hS hXS => ?_⟩
    obtain ⟨A, a1, a2, a3⟩ := inner_borel ((um_UU hT k2).inter hS) ν
    refine ⟨A, a1, a2, ?_⟩
    filter_upwards [ae_of_ae_map hZ a3, ae_of_ae_map hZ (hac.ae_le k3), h3, hXS] with ω b1 b2 b3 b4
    exact b1 ⟨hdet k1 b3.1 b3.2.1 b3.2.2 (b2 (mem_WW b3.1 b3.2.1)), b4⟩
  obtain ⟨W₀, k1, k2, -, k4⟩ := step ν Measure.AbsolutelyContinuous.rfl
  obtain ⟨A, a1, a2, a3⟩ := k4 univ UMeasurableSet.univ (ae_of_all _ fun _ => mem_univ _)
  have hAinj : InjOn T A := fun z hz z' hz' e => (a1 hz').1.2 z (a1 hz).1.1 e
  have : StandardBorelSpace A := a2.standardBorel
  have hemb : MeasurableEmbedding fun z : A => T z := (hT.comp measurable_subtype_coe).measurableEmbedding fun z z' e => Subtype.ext (hAinj z.2 z'.2 e)
  obtain ⟨g, hg, hge⟩ := hemb.exists_measurable_extend measurable_subtype_coe fun _ => (⟨cod ((0, default), 0, 0)⟩ : Nonempty Cod)
  have hgT : ∀ z ∈ A, g (T z) = z := fun z hz => congrFun hge ⟨z, hz⟩
  refine ⟨fun s => (wd (g (two γ s))).data, meas_wd.comp (hg.comp meas_two), ?_, ?_⟩
  · filter_upwards [a3, h3] with ω b1 b2
    show (wd (g (two γ ((X ω).sides γ)))).data = _
    rw [← hTx b2.1, hgT _ b1, wd_cod b2.1]
  · intro Ω' _ P' _ Y y1 y2 y3
    have hZ' : AEMeasurable (fun ω => cod (Y ω).data) P' := meas_cod.comp_aemeasurable y1
    set ν' := P'.map fun ω => cod (Y ω).data
    have : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff hZ').2 inferInstance
    obtain ⟨W₁, l1, l2, l3, l4⟩ := step (ν + ν') (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    obtain ⟨A', a1', a2', a3'⟩ := l4 A (UMeasurableSet.of_measurableSet a2) a3
    have hK : MeasurableSet (T '' A') := a2'.image_of_measurable_injOn hT (hAinj.mono fun z hz => (a1' hz).2)
    have hK' : MeasurableSet {s | two γ s ∈ T '' A'} := meas_two hK
    have m1 : ∀ᵐ s ∂(P.map fun ω => (X ω).sides γ), two γ s ∈ T '' A' := by
      refine (ae_map_iff h2 hK').2 ?_
      filter_upwards [a3', h3] with ω b1 b2
      rw [← hTx b2.1]; exact mem_image_of_mem _ b1
    rw [← y2.2] at m1
    have m2 : ∀ᵐ z ∂ν', z ∈ WW γ R → z ∈ W₁ := (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_le l3
    filter_upwards [ae_of_ae_map y2.1 m1, ae_of_ae_map hZ' m2, y3] with ω b1 b2 b3
    obtain ⟨z, hz, e⟩ := b1
    have h5 : cod (Y ω).data = z := (a1' hz).1.2 _ (b2 (mem_WW b3.1 b3.2)) ((hTx b3.1).trans e.symm)
    show (wd (g (two γ ((Y ω).sides γ)))).data = _
    rw [← e, hgT z (a1' hz).2, ← h5, wd_cod b3.1]

end MoT.S13R3
