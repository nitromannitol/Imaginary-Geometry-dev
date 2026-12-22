import IGBlueprint.Lib.N25_3FinTrans
import IGBlueprint.Lib.N25_2Plane

/-!
# Node 25.3: unions of walls that are independent given the field

`union_cont`: if finitely many walls satisfy containment and are independent given the field, then
their union satisfies containment. The events of one wall inside `O` generate a local σ-algebra;
independence gives the product rule, and the union is read from the joint σ-algebra.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open N25_1Fin

/-- Pinned restrictions are read from the field. -/
theorem measurable_localize {b : Background} (hb : b.valid) {O : Window} (hO : O ≤ b.U) :
    Measurable fun g : Fld b.U => b.gauge.localize O g := by
  obtain ⟨U, m, g⟩ := b
  have hr := N2_3R.measurable_restrictField hO
  cases g with
  | absolute => exact hr
  | constants => exact N25_2Pin.measurable_pin_constants.comp hr
  | turns r =>
    rcases hb with ⟨-, -, -, hg⟩ | ⟨-, -, hg⟩
    · exact Gauge.noConfusion hg
    · by_cases hne : (points O).Nonempty
      · exact (N25_2Pin.measurable_pin_turns hne hg).comp hr
      · have := N25_2.subsingleton_fld hne
        have e : (fun k : Fld U => (Gauge.turns r).localize O k) = fun _ => 0 :=
          funext fun k => Subsingleton.elim (α := Fld O) _ _
        exact e ▸ measurable_const

theorem sees_le_obs {Ω : Type} {b : Background} (hb : b.valid) (h : Ω → Fld b.U) (O : Window)
    (hO : O ≤ b.U) : sees b h O ≤ observed h :=
  measurable_iff_comap_le.1 ((measurable_localize hb hO).comp (comap_measurable h))

theorem coe_leaveOpen {ι : Type} [Finite ι] (U : Window) (V : ι → Window) :
    points (leaveOpen U V) = points U ∩ ⋂ i, points (V i) :=
  (U.isOpen.inter (isOpen_iInter_of_finite fun i => (V i).isOpen)).interior_eq

theorem measurable_leaveOpen {ι : Type} [Finite ι] (U : Window) :
    Measurable fun V : ι → Window => leaveOpen U V := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : (fun V : ι → Window => leaveOpen U V) ⁻¹' {W : Window | (G \ points W).Nonempty} =
      {_V | (G \ points U).Nonempty} ∪ ⋃ i, {V | (G \ points (V i)).Nonempty} := by
    ext V
    show (G \ points (leaveOpen U V)).Nonempty ↔ _
    rw [coe_leaveOpen]
    constructor
    · rintro ⟨z, hz, hzV⟩
      by_cases hzU : z ∈ points U
      · have : ∃ i, z ∉ points (V i) := by
          by_contra h'
          exact hzV ⟨hzU, mem_iInter.2 fun i => by by_contra h''; exact h' ⟨i, h''⟩⟩
        obtain ⟨i, hi⟩ := this
        exact Or.inr (mem_iUnion.2 ⟨i, z, hz, hi⟩)
      · exact Or.inl ⟨z, hz, hzU⟩
    · rintro (⟨z, hz, hzU⟩ | h')
      · exact ⟨z, hz, fun h'' => hzU h''.1⟩
      · obtain ⟨i, z, hz, hi⟩ := mem_iUnion.1 h'
        exact ⟨z, hz, fun h'' => hi (mem_iInter.1 h''.2 i)⟩
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun i => ?_)
  exact measurable_pi_apply (X := fun _ : ι => Window) i
    (MeasurableSpace.measurableSet_generateFrom ⟨G, hG, rfl⟩)

theorem wall_leaveOpen {ι : Type} [Finite ι] (b : Background) (V : ι → Window) (O : Set ℂ) :
    b.wall (leaveOpen b.U V) ⊆ O ↔ ∀ i, b.wall (V i) ⊆ O := by
  unfold Background.wall
  rw [coe_leaveOpen]
  constructor
  · intro h i z hz
    exact h ⟨hz.1, fun h' => hz.2 (mem_iInter.1 h'.2 i)⟩
  · rintro h z ⟨hzU, hz⟩
    have : ∃ i, z ∉ points (V i) := by
      by_contra h'
      exact hz ⟨hzU, mem_iInter.2 fun i => by by_contra h''; exact h' ⟨i, h''⟩⟩
    obtain ⟨i, hi⟩ := this
    exact h i ⟨hzU, hi⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U}

/-- The events of one wall inside `O`. -/
@[instance_reducible] def wallS {Ω : Type} (b : Background) (A : Ω → Window) (O : Window) :
    MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {D | ∃ B, MeasurableSet B ∧ Ev b A O B = D}

omit mΩ in
theorem mem_wallS {A : Ω → Window} {O : Window} {B : Set Window} (hB : MeasurableSet B) :
    MeasurableSet[wallS b A O] (Ev b A O B) :=
  MeasurableSpace.measurableSet_generateFrom ⟨B, hB, rfl⟩

omit [IsProbabilityMeasure P] in
theorem wallS_le {A : Ω → Window} (hA : Measurable A) (O : Window) : wallS b A O ≤ mΩ := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨B, hB, rfl⟩
  exact measurableSet_ev hA O hB

theorem locS_wall (hh : Measurable h) {A : Ω → Window} (hA : Measurable A) {O : Window}
    (hle : sees b h O ≤ observed h) (hc : ∀ B : Set Window, MeasurableSet B →
      AEStronglyMeasurable[sees b h O] (cp (observed h) P (Ev b A O B)) P) :
    LocS (observed h) (sees b h O) (wallS b A O) P := by
  refine locS_of_pi hle hh.comap_le ?_ ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ -
    exact ⟨B ∩ B', hB.inter hB', by ext x; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact measurableSet_ev hA O hB
  · rintro D hD _ ⟨B, hB, rfl⟩
    exact (loc_iff hle hh.comap_le (measurableSet_ev hA O hB)).1 (hc B hB) D hD

/-- **Unions of walls that are independent given the field.** -/
theorem union_cont (hb : b.valid) (hh : Measurable h) {ι : Type} [Fintype ι]
    {A : Ω → ι → Window} (hA : ∀ i, Measurable fun x => A x i) (hI : IndependentOver P h A)
    (hc : ∀ i, Cont b P h fun x => A x i) : Cont b P h fun x => leaveOpen b.U (A x) := by
  classical
  intro O hO B hB
  have hle := sees_le_obs hb h O hO
  let S : ι → MeasurableSpace Ω := fun i => wallS b (fun x => A x i) O
  have h1 : LocS (observed h) (sees b h O) (⨆ i, S i) P := by
    refine locS_family hle hh.comap_le (fun i => locS_wall hh (hA i) hle (hc i O hO)) fun D hD => ?_
    refine prod_rule hh hA hI D fun i => ?_
    refine le_cmp ((hh.prodMk (hA i)).comap_le) _ ?_
    refine (MeasurableSpace.generateFrom_le ?_ : S i ≤ observed fun x => (h x, A x i)) _ (hD i)
    rintro _ ⟨B', hB', rfl⟩
    exact @measurableSet_ev Ω (observed fun x => (h x, A x i)) b (fun x => A x i)
      (measurable_snd.comp (comap_measurable _)) O B' hB'
  refine ((locS_iff hle hh.comap_le).1 h1).2 _ ?_
  -- the event is read from the walls inside `O`
  have hS : ∀ i, S i ≤ ⨆ i, S i := le_iSup S
  let A' : ι → Ω → Window := fun i x => if b.wall (A x i) ⊆ points O then A x i else ⊥
  have hA' : ∀ i, Measurable[⨆ i, S i] (A' i) := fun i => by
    refine Measurable.mono ?_ (hS i) le_rfl
    intro B' hB'
    have hu := mem_wallS (b := b) (A := fun x => A x i) (O := O) MeasurableSet.univ
    have hB1 := mem_wallS (b := b) (A := fun x => A x i) (O := O) hB'
    by_cases h0 : (⊥ : Window) ∈ B'
    · have e : A' i ⁻¹' B' = Ev b (fun x => A x i) O B' ∪ (Ev b (fun x => A x i) O univ)ᶜ := by
        ext x
        by_cases hx : b.wall (A x i) ⊆ points O
        · have : A' i x = A x i := ite_eq_left hx
          show A' i x ∈ B' ↔ (_ ∧ A x i ∈ B') ∨ ¬ (_ ∧ _)
          rw [this]
          exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim (fun h => h.2) fun h =>
            absurd ⟨hx, trivial⟩ h⟩
        · have : A' i x = ⊥ := ite_eq_right hx
          show A' i x ∈ B' ↔ (_ ∧ A x i ∈ B') ∨ ¬ (_ ∧ _)
          rw [this]
          exact ⟨fun _ => Or.inr fun h => hx h.1, fun _ => h0⟩
      rw [e]; exact MeasurableSet.union hB1 (MeasurableSet.compl hu)
    · have e : A' i ⁻¹' B' = Ev b (fun x => A x i) O B' := by
        ext x
        by_cases hx : b.wall (A x i) ⊆ points O
        · have : A' i x = A x i := ite_eq_left hx
          show A' i x ∈ B' ↔ (_ ∧ A x i ∈ B')
          rw [this]; exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
        · have : A' i x = ⊥ := ite_eq_right hx
          show A' i x ∈ B' ↔ (_ ∧ A x i ∈ B')
          rw [this]; exact ⟨fun h => absurd h h0, fun h => absurd h.1 hx⟩
      rw [e]; exact hB1
  have e : Ev b (fun x => leaveOpen b.U (A x)) O B =
      (⋂ i, Ev b (fun x => A x i) O univ) ∩ (fun x => leaveOpen b.U fun i => A' i x) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      have h2 := (wall_leaveOpen b (A x) (points O)).1 hx
      refine ⟨mem_iInter.2 fun i => ⟨h2 i, trivial⟩, ?_⟩
      have : (fun i => A' i x) = A x := funext fun i => ite_eq_left (h2 i)
      show leaveOpen b.U (fun i => A' i x) ∈ B
      rw [this]; exact hxB
    · rintro ⟨hx, hxB⟩
      have h2 : ∀ i, b.wall (A x i) ⊆ points O := fun i => (mem_iInter.1 hx i).1
      have : (fun i => A' i x) = A x := funext fun i => ite_eq_left (h2 i)
      refine ⟨(wall_leaveOpen b (A x) (points O)).2 h2, ?_⟩
      have h3 : leaveOpen b.U (fun i => A' i x) ∈ B := hxB
      rwa [this] at h3
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => hS i _ (mem_wallS MeasurableSet.univ)) ?_
  have hpi : Measurable[⨆ i, S i] fun x i => A' i x :=
    (@measurable_pi_iff Ω ι (fun _ => Window) (⨆ i, S i) _ _).2 hA'
  exact (measurable_leaveOpen b.U).comp hpi hB

omit [IsProbabilityMeasure P] in
/-- Independence given the field does not depend on the versions. -/
theorem indep_congr {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {h h' : Ω → Y}
    {Z Z' : Ω → ι → X} (hh : h =ᵐ[P] h') (hZ : Z =ᵐ[P] Z') (hI : IndependentOver P h Z) :
    IndependentOver P h' Z' := by
  obtain ⟨K, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := hI
  have e : P.map h = P.map h' := Measure.map_congr hh
  refine ⟨K, ⟨h1.congr hh, h2.congr hZ, by rwa [← e], by rwa [← e], fun A B hA hB => ?_⟩, by rwa [← e]⟩
  have e1 : {ω | h' ω ∈ A ∧ Z' ω ∈ B} =ᵐ[P] {ω | h ω ∈ A ∧ Z ω ∈ B} := by
    filter_upwards [hh, hZ] with x hx hx'
    refine propext ?_
    show (h' x ∈ A ∧ Z' x ∈ B) ↔ (h x ∈ A ∧ Z x ∈ B)
    rw [hx, hx']
  have e2 : (h' ⁻¹' A : Set Ω) =ᵐ[P] h ⁻¹' A := by
    filter_upwards [hh] with x hx
    refine propext ?_
    show h' x ∈ A ↔ h x ∈ A
    rw [hx]
  rw [measure_congr e1, h5 A B hA hB, setLIntegral_congr e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hh] with x hx
  rw [hx]

end IGBlueprint.Lib.N25_3Fin
