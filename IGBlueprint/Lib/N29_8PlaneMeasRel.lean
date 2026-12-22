import IGBlueprint.Lib.N29_8PlaneRel

/-!
# Node 29.8, from the plane to the fibres: the relation of the codes is Borel

`meas_ex`: the projection of a closed set along a σ-compact space is Borel. With it each condition of `ChartOK`,
`ArgOK`, `LineOK` and `PathOK` is a Borel condition on the code and the two rays (`meas_rel`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin

/-- **The projection of a closed set along a σ-compact space is Borel.** -/
theorem meas_ex {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {S : Set (X × Y)} (hS : IsClosed S) : Measurable fun x => ∃ y, (x, y) ∈ S := by
  refine measurableSet_setOfPred.1 ?_
  have e : {x | ∃ y, (x, y) ∈ S} = ⋃ n, Prod.fst ''
      ((fun q : X × compactCovering Y n => (q.1, (q.2 : Y))) ⁻¹' S) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact ⟨n, (x, ⟨y, hn⟩), hy, rfl⟩
    · rintro ⟨n, ⟨x', y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  have : CompactSpace (compactCovering Y n) := isCompact_iff_compactSpace.1 (isCompact_compactCovering Y n)
  exact isClosedMap_fst_of_compactSpace _ (hS.preimage (by fun_prop))

instance : BorelSpace Sph := ⟨rfl⟩

theorem polish_cd : PolishSpace Cd := inferInstance
instance : BorelSpace Cd := inferInstance
instance : StandardBorelSpace Cd := inferInstance

/-! ### The chart -/

/-- Holomorphic maps form a closed set. -/
theorem isClosed_diff : IsClosed {F : C(Hs, ℂ) | DifferentiableOn ℂ (ext0 F) H} := by
  refine IsSeqClosed.isClosed fun u F hu hF => ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hF
  have h2 : TendstoLocallyUniformlyOn (fun n => ext0 (u n)) (ext0 F) atTop H := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have e : ∀ f : C(Hs, ℂ), (fun x : Hs => ext0 f x) = f := fun f => funext fun x => ext0_eq f x.2
    have e1 : (fun (n : ℕ) (x : H) => ext0 (u n) x) = fun n => (u n : Hs → ℂ) := funext fun n => e (u n)
    have e2 : (ext0 F ∘ Subtype.val : H → ℂ) = F := e F
    rw [e1, e2]; exact h1
  exact h2.differentiableOn (Eventually.of_forall hu) isOpen_Hp

theorem meas_diff : Measurable fun c : Cd => DifferentiableOn ℂ (ext0 c.1.1) H :=
  measurableSet_setOfPred.1 ((isClosed_diff.preimage (by fun_prop : Continuous fun c : Cd => c.1.1)).measurableSet)

/-- The pairs of different points of the half-plane. -/
abbrev Hd := {q : Hs × Hs // q.1 ≠ q.2}

instance : LocallyCompactSpace Hd :=
  (isOpen_ne_fun continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace

theorem meas_inj : Measurable fun c : Cd => ∀ z w : Hs, z ≠ w → Complex.exp (c.1.1 z) ≠ Complex.exp (c.1.1 w) := by
  have h : IsClosed {q : Cd × Hd | Complex.exp (q.1.1.1 q.2.1.1) = Complex.exp (q.1.1.1 q.2.1.2)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  convert (meas_ex h).not using 2 with c
  constructor
  · rintro h1 ⟨⟨⟨z, w⟩, hzw⟩, h2⟩; exact h1 z w hzw h2
  · intro h1 z w hzw h2; exact h1 ⟨⟨(z, w), hzw⟩, h2⟩

theorem continuous_deck (i : ℤ) : Continuous (deck i) := by unfold deck; fun_prop

theorem meas_off : Measurable fun c : Cd => ∀ (z : Hs) (t : ℝ), c.1.1 z ≠ c.2.1.1 t ∧ c.1.1 z ≠ deck 1 (c.2.1.1 t) := by
  have hd := continuous_deck 1
  have h : IsClosed ({q : Cd × (Hs × ℝ) | q.1.1.1 q.2.1 = q.1.2.1.1 q.2.2} ∪
      {q : Cd × (Hs × ℝ) | q.1.1.1 q.2.1 = deck 1 (q.1.2.1.1 q.2.2)}) :=
    (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (hd.comp (by fun_prop)))
  convert (meas_ex h).not using 2 with c
  constructor
  · rintro h1 ⟨⟨z, t⟩, h2 | h2⟩
    · exact (h1 z t).1 h2
    · exact (h1 z t).2 h2
  · exact fun h1 z t => ⟨fun h2 => h1 ⟨(z, t), Or.inl h2⟩, fun h2 => h1 ⟨(z, t), Or.inr h2⟩⟩

theorem meas_lt {X : Type} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x < g x := measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem meas_le {X : Type} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x ≤ g x := measurableSet_setOfPred.1 (measurableSet_le hf hg)

theorem meas_prop : Measurable fun c : Cd => ∀ R m : ℕ, ∃ N : ℕ, ∀ i : ℕ,
    denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨ (R : ℝ) ≤ ‖c.1.1 (denseSeq Hs i)‖ ∨
    ∃ t : ℚ, ‖c.1.1 (denseSeq Hs i) - c.2.1.1 t‖ < 1 / ((m : ℝ) + 1) ∨
      ‖c.1.1 (denseSeq Hs i) - deck 1 (c.2.1.1 t)‖ < 1 / ((m : ℝ) + 1) := by
  have hd := continuous_deck 1
  refine .forall fun R => .forall fun m => .exists fun N => .forall fun i => measurable_const.or (.or ?_ ?_)
  · exact meas_le measurable_const (by fun_prop : Continuous fun c : Cd => ‖c.1.1 (denseSeq Hs i)‖).measurable
  · refine .exists fun t => .or (meas_lt ?_ measurable_const) (meas_lt ?_ measurable_const)
    · exact (by fun_prop : Continuous fun c : Cd => ‖c.1.1 (denseSeq Hs i) - c.2.1.1 t‖).measurable
    · exact ((by fun_prop : Continuous fun c : Cd => c.1.1 (denseSeq Hs i)).sub
        (hd.comp (by fun_prop : Continuous fun c : Cd => c.2.1.1 t))).norm.measurable

theorem meas_chart (n j : ℕ) : Measurable fun c : Cd => ChartOK n j (toCode c).L (toCode c).F := by
  have h1 : Measurable fun c : Cd => ∃ z : Hs, c.1.1 z = denseSeq ℂ n :=
    meas_ex (S := {q : Cd × Hs | q.1.1.1 q.2 = denseSeq ℂ n}) (isClosed_eq (by fun_prop) (by fun_prop))
  have h2 : Measurable fun c : Cd => ∀ i < j, ∀ z : Hs, Complex.exp (c.1.1 z) ≠ planeList i := by
    refine .forall fun i => measurable_const.imp ?_
    convert (meas_ex (S := {q : Cd × Hs | Complex.exp (q.1.1.1 q.2) = planeList i})
      (isClosed_eq (by fun_prop) (by fun_prop))).not using 2 with c
    exact ⟨fun h ⟨z, hz⟩ => h z hz, fun h z hz => h ⟨z, hz⟩⟩
  have h3 : Measurable fun c : Cd => ∃ z : Hs, ‖z.1‖ = 1 ∧ Complex.exp (c.1.1 z) = planeList j :=
    meas_ex (S := {q : Cd × Hs | ‖q.2.1‖ = 1 ∧ Complex.exp (q.1.1.1 q.2) = planeList j})
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  convert meas_diff.and (meas_inj.and (meas_off.and (meas_prop.and (h1.and (h2.and h3))))) using 2 with c
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-! ### The argument and the lines -/

theorem meas_arg (k : ℤ) : Measurable fun c : Cd => ArgOK k (toCode c).F (toCode c).A := by
  have h1 : Measurable fun c : Cd => ∀ i : ℕ, Tendsto (fun m : ℕ =>
      (c.1.1 (right (denseSeq Hs i) m) - c.1.1 (denseSeq Hs i)) /
      (‖c.1.1 (right (denseSeq Hs i) m) - c.1.1 (denseSeq Hs i)‖ : ℂ)) atTop (𝓝 (cis (c.1.2 (denseSeq Hs i)))) := by
    refine .forall fun i => measurableSet_setOfPred.1 (measurableSet_tendsto_fun (fun m => ?_) ?_)
    · exact (by fun_prop : Continuous fun c : Cd => c.1.1 (right (denseSeq Hs i) m) - c.1.1 (denseSeq Hs i)).measurable.div
        (by fun_prop : Continuous fun c : Cd =>
          (‖c.1.1 (right (denseSeq Hs i) m) - c.1.1 (denseSeq Hs i)‖ : ℂ)).measurable
    · unfold cis
      exact (by fun_prop : Continuous fun c : Cd =>
        Complex.exp (((c.1.2 (denseSeq Hs i) : ℝ) : ℂ) * Complex.I)).measurable
  have h2 : Measurable fun c : Cd => c.1.2 base ∈ Ico (2 * π * k) (2 * π * (k + 1)) :=
    measurableSet_setOfPred.1 ((by fun_prop : Continuous fun c : Cd => c.1.2 base).measurable measurableSet_Ico)
  convert h1.and h2 using 2 with c
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem meas_line : Measurable fun q : RayPath × C(ℝ, ℂ) => LineOK q.1 q.2 := by
  have h1 : IsClosed {q : RayPath × C(ℝ, ℂ) | ∀ t : ℝ, Complex.exp (q.2 t) = q.1.2.2 t} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {q : RayPath × C(ℝ, ℂ) | q.2 0 = log0 (rayDecode q.1)} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd)
      (measurable_log0.comp (measurable_rayDecode.comp measurable_fst))
  convert (measurableSet_setOfPred.1 h1.measurableSet).and (measurableSet_setOfPred.1 h2) using 2 with c
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### The path -/

theorem isOpen_half : IsOpen half := OnePoint.isOpen_image_coe.2 isOpen_Hp

/-- The value of the map at a measurable point. -/
theorem meas_ext0 {X : Type} [MeasurableSpace X] {f : X → C(Hs, ℂ)} (hf : Measurable f) {v : X → ℂ}
    (hv : Measurable v) : Measurable fun x => ext0 (f x) (v x) := by
  classical
  have hs : MeasurableSet {x | v x ∈ H} := hv isOpen_Hp.measurableSet
  have h1 : Measurable fun x : {x | v x ∈ H} => f x.1 ⟨v x.1, x.2⟩ :=
    (continuous_eval (F := C(Hs, ℂ)) (X := Hs) (Y := ℂ)).measurable.comp
      ((hf.comp measurable_subtype_coe).prodMk ((hv.comp measurable_subtype_coe).subtype_mk))
  have h2 := Measurable.dite (s := {x | v x ∈ H}) h1 (g := fun _ => (0 : ℂ)) measurable_const hs
  convert h2 using 2 with x
  split_ifs with h
  · exact ext0_eq _ (show v x ∈ H from h)
  · exact dite_eq_right (show v x ∉ H from h)

theorem measurable_lt : Measurable N29_5Fin.lt := by
  unfold N29_5Fin.lt
  exact Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

theorem continuous_il : Continuous N29_8Geo.il := by
  unfold N29_8Geo.il
  exact Real.continuous_exp.div (by fun_prop) fun t => by positivity

theorem meas_cover : Measurable fun c : Cd => ∀ (t : ℝ) (z : Hs), c.1.1 z = c.2.1.2 t →
    N29_8Geo.il t ∈ Ioo (c.2.2.2 0) (c.2.2.2 1) := by
  have hi := continuous_il
  have h : IsClosed ({q : Cd × (ℝ × Hs) | q.1.1.1 q.2.2 = q.1.2.1.2 q.2.1} ∩
      ({q : Cd × (ℝ × Hs) | N29_8Geo.il q.2.1 ≤ q.1.2.2.2 0} ∪ {q | q.1.2.2.2 1 ≤ N29_8Geo.il q.2.1})) :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_le (hi.comp (by fun_prop)) (by fun_prop)).union
      (isClosed_le (by fun_prop) (hi.comp (by fun_prop))))
  convert (meas_ex h).not using 2 with c
  constructor
  · rintro h1 ⟨⟨t, z⟩, h2, h3 | h3⟩
    · exact absurd (h1 t z h2).1 (not_lt.2 h3)
    · exact absurd (h1 t z h2).2 (not_lt.2 h3)
  · intro h1 t z h2
    refine ⟨?_, ?_⟩ <;> by_contra h3
    · exact h1 ⟨(t, z), h2, Or.inl (not_lt.1 h3)⟩
    · exact h1 ⟨(t, z), h2, Or.inr (not_lt.1 h3)⟩

theorem meas_path : Measurable fun c : Cd => PathOK (toCode c).M (toCode c).F (toCode c).r (toCode c).χ := by
  have hr : ∀ q : unitInterval, Continuous fun c : Cd => c.2.2.1 q := fun q => by fun_prop
  have hχ : ∀ q : unitInterval, Continuous fun c : Cd => c.2.2.2 q := fun q => by fun_prop
  have hin : ∀ q : unitInterval, Measurable fun c : Cd => c.2.2.1 q ∈ half := fun q =>
    measurableSet_setOfPred.1 ((isOpen_half.preimage (hr q)).measurableSet)
  have h1 : Measurable fun c : Cd => c.2.2.1 0 = pt 0 :=
    measurableSet_setOfPred.1 (isClosed_eq (hr 0) continuous_const).measurableSet
  have h2 : Measurable fun c : Cd => c.2.2.1 1 = pole :=
    measurableSet_setOfPred.1 (isClosed_eq (hr 1) continuous_const).measurableSet
  have h3 : Measurable fun c : Cd => ∀ p : unitInterval × unitInterval, p.1 ≤ p.2 → c.2.2.2 p.1 ≤ c.2.2.2 p.2 := by
    have : IsClosed {c : Cd | ∀ p : unitInterval × unitInterval, p.1 ≤ p.2 → c.2.2.2 p.1 ≤ c.2.2.2 p.2} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (hχ _) (hχ _)
    exact measurableSet_setOfPred.1 this.measurableSet
  have h4 : Measurable fun c : Cd => ∀ B ∈ countableBasis unitInterval, ∃ i : ℕ, denseSeq unitInterval i ∈ B ∧
      c.2.2.1 (denseSeq unitInterval i) ∈ half := by
    have : Countable (countableBasis unitInterval) := (countable_countableBasis unitInterval).to_subtype
    convert (Measurable.forall fun B : countableBasis unitInterval => Measurable.exists fun i : ℕ =>
      (measurable_const (a := denseSeq unitInterval i ∈ B.1)).and (hin (denseSeq unitInterval i))) using 2 with c
    exact ⟨fun h B => h B.1 B.2, fun h B hB => h ⟨B, hB⟩⟩
  have h5 : Measurable fun c : Cd => ∀ i : ℕ, c.2.2.1 (denseSeq unitInterval i) ∈ half →
      c.2.2.2 (denseSeq unitInterval i) ∈ Ioo (0 : ℝ) 1 ∧
      ext0 c.1.1 (value (c.2.2.1 (denseSeq unitInterval i))) =
        c.2.1.2 (N29_5Fin.lt (c.2.2.2 (denseSeq unitInterval i))) := by
    refine .forall fun i => (hin _).imp (.and ?_ (measurableSet_setOfPred.1 (measurableSet_eq_fun ?_ ?_)))
    · exact measurableSet_setOfPred.1 ((hχ _).measurable measurableSet_Ioo)
    · exact meas_ext0 (by fun_prop : Continuous fun c : Cd => c.1.1).measurable
        (N1_1.measurable_value.comp (hr _).measurable)
    · exact (continuous_eval (F := C(ℝ, ℂ)) (X := ℝ) (Y := ℂ)).measurable.comp
        ((by fun_prop : Continuous fun c : Cd => c.2.1.2).measurable.prodMk (measurable_lt.comp (hχ _).measurable))
  convert h1.and (h2.and (h3.and (h4.and (h5.and meas_cover)))) using 2 with c
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2⟩⟩

/-- **The relation is Borel.** -/
theorem meas_rel (n j : ℕ) (k : ℤ) : Measurable fun z : (RayPath × RayPath) × Cd =>
    Rel n j k z.1.1 z.1.2 (toCode z.2) := by
  have hL : Measurable fun c : Cd => c.2.1.1 := (by fun_prop : Continuous fun c : Cd => c.2.1.1).measurable
  have hM : Measurable fun c : Cd => c.2.1.2 := (by fun_prop : Continuous fun c : Cd => c.2.1.2).measurable
  have h1 : Measurable fun z : (RayPath × RayPath) × Cd => LineOK z.1.1 (toCode z.2).L :=
    meas_line.comp ((measurable_fst.comp measurable_fst).prodMk (hL.comp measurable_snd))
  have h2 : Measurable fun z : (RayPath × RayPath) × Cd => LineOK z.1.2 (toCode z.2).M :=
    meas_line.comp ((measurable_snd.comp measurable_fst).prodMk (hM.comp measurable_snd))
  convert h1.and (h2.and (((meas_chart n j).comp measurable_snd).and (((meas_arg k).comp measurable_snd).and
    (meas_path.comp measurable_snd)))) using 2 with z
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

end IGBlueprint.Lib.N29_8Plane
