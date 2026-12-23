import IGBlueprint.Lib.N30_3FinCo
import IGBlueprint.Lib.N30_3FinCoDet

/-!
# Node 30.3: the law at a compact record

`free_of`: two charged values of the integers differ by a free displacement, as the constraints on the
integers are read from the record. `plate_of`: each free displacement has a plate in the countable
group. `compact_step_of`: the law at a compact record, from the kernel and the geometry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinCo

open IGBlueprint IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin
  IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-! ### Free displacements -/

/-- The free displacements form a group. -/
def freeG (r : SurveyRun d m Ω) (x : Ω) : AddSubgroup (Charges m) where
  carrier := r.free x
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun i hi => ?_, fun i j hij => ?_, fun hU i hi hj => ?_⟩
    · show a i + b i = 0
      rw [h1 i hi, h1' i hi, add_zero]
    · show a i + b i = a j + b j
      rw [h2 i j hij, h2' i j hij]
    · show a i + b i = 0
      rw [h3 hU i hi hj, h3' hU i hi hj, add_zero]
  neg_mem' := by
    rintro a ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun i j hij => ?_, fun hU i hi hj => ?_⟩
    · show -a i = 0
      rw [h1 i hi, neg_zero]
    · show -a i = -a j
      rw [h2 i j hij]
    · show -a i = 0
      rw [h3 hU i hi hj, neg_zero]

/-- The integers vanish at absent entries, and in the plane at the first positive entry. -/
def Pin0 (U : Window) (f : Fin m → Bool) (k : Charges m) : Prop :=
  (∀ i, f i = true → k i = 0) ∧ (U = ⊤ → ∀ i, f i = false → (∀ j < i, f j = true) → k i = 0)

omit [MeasurableSpace Ω] in
theorem pin_J (r : SurveyRun d m Ω) (x : Ω) : Pin0 d.b.U (flags (r.s x)) (r.J x) := by
  rw [run_J, Jv_eq_Fc]
  refine ⟨fun i hi => by simp [Fc, hi], fun hU i hi hj => ?_⟩
  unfold Fc Oc
  simp only [ite_eq_left hU, hi, Bool.false_eq_true, ite_false]
  cases hf : (List.finRange m).find? (fun k => !flags (r.s x) k) with
  | none =>
    have h := List.find?_eq_none.1 hf i (List.mem_finRange i)
    simp [hi] at h
  | some k =>
    obtain ⟨h1, h2⟩ := find_first hf
    have hk : k = i := by
      rcases lt_trichotomy k i with h | h | h
      · rw [hj k h] at h1; simp at h1
      · exact h
      · have h3 := h2 i h
        rw [hi] at h3; simp at h3
    subst hk
    simp

/-- The known differences, given a reading `f` of the record. -/
def Diff0 (f : Reports n → Fin m → Fin m → Option ℤ) (L : Reports n) (k : Charges m) : Prop :=
  ∀ i j, f L i j = none ∨ f L i j = some (k i - k j)

theorem measurable_diff0 {f : Reports n → Fin m → Fin m → Option ℤ} (hf : Measurable f) (k : Charges m) :
    MeasurableSet {L | Diff0 f L k} := by
  have h0 : MeasurableSet ({none} : Set (Option ℤ)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h1 : ∀ c : ℤ, MeasurableSet ({some c} : Set (Option ℤ)) := fun c =>
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{c}, measurableSet_singleton c, image_singleton.symm⟩)
  have e : {L | Diff0 f L k} = ⋂ i, ⋂ j, (fun L => f L i j) ⁻¹' ({none} ∪ {some (k i - k j)}) := by
    ext L; simp only [mem_iInter]; rfl
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)) (h0.union (h1 _))

/-- **Two admissible values differ by a free displacement.** -/
theorem free_of (r : SurveyRun d m Ω) (x : Ω) {f : Reports n → Fin m → Fin m → Option ℤ}
    (hf : f (r.Z x) = fun i j => if r.sameComponent x i j then some (r.J x i - r.J x j) else none)
    {a : Charges m} (h1 : Pin0 d.b.U (flags (r.s x)) (r.J x + a)) (h2 : Diff0 f (r.Z x) (r.J x + a)) :
    a ∈ r.free x := by
  have h0 := pin_J r x
  have hz : ∀ i, r.J x i = 0 → (r.J x + a) i = 0 → a i = 0 := fun i h3 h4 => by
    have h5 : r.J x i + a i = 0 := h4
    rwa [h3, zero_add] at h5
  refine ⟨fun i hi => ?_, fun i j hij => ?_, fun hU i hi hj => ?_⟩
  · have hi' := (flags_iff' (r.s x) i).2 hi
    exact hz i (h0.1 i hi') (h1.1 i hi')
  · have h3 := h2 i j
    rw [hf] at h3
    simp only [ite_eq_left hij] at h3
    rcases h3 with h3 | h3
    · exact absurd h3 (Option.some_ne_none _)
    · have h4 : r.J x i - r.J x j = (r.J x i + a i) - (r.J x j + a j) := Option.some_injective _ h3
      linarith
  · have hi' := (flags_iff (r.s x) i).2 hi
    have hj' : ∀ j < i, flags (r.s x) j = true := fun j h => (flags_iff' (r.s x) j).2 (hj j h)
    exact hz i (h0.2 hU i hi' hj') (h1.2 hU i hi' hj')

/-! ### Plates in the countable group -/

/-- The geometry of one record. -/
def Geo (r : SurveyRun d m Ω) (x : Ω) : Prop :=
  (∀ i, r.active x i → IsCompact (r.pieces x i) ∧ IsConnected (r.pieces x i) ∧
      r.anchor x i ∈ r.pieces x i ∧ r.pieces x i ⊆ points d.b.U ∧ ∃ y ∈ r.pieces x i, y ≠ r.anchor x i) ∧
    (∀ i, ¬ r.active x i → r.pieces x i = ∅) ∧
    (∃ W : Window, points W = points d.b.U \ hole r x ∧ ZBAdmissible W) ∧
    ∀ v : zsSub (d.b.U : Set ℂ), (∀ l, d.z l ∈ Flat v.1) →
      (x ∈ Gd r v.1 ↔ hole r x ⊆ Flat v.1 ∧
        (d.b.U = ⊤ → ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) → chg r v.1 x i = 0))

variable {r : SurveyRun d m Ω} {x : Ω}

omit [MeasurableSpace Ω] in
theorem compact_hole (h : Geo r x) : IsCompact (hole r x) := by
  refine isCompact_iUnion fun i => ?_
  by_cases hi : r.active x i
  · exact (h.1 i hi).1
  · rw [h.2.1 i hi]; exact isCompact_empty

omit [MeasurableSpace Ω] in
theorem hole_sub (h : Geo r x) : hole r x ⊆ points d.b.U := by
  refine iUnion_subset fun i => ?_
  by_cases hi : r.active x i
  · exact (h.1 i hi).2.2.2.1
  · rw [h.2.1 i hi]; exact empty_subset _

theorem flat_of_plate {U : Window} {E : Plates m} {a : Charges m} {g : ℂ → ℝ} (hg : plateValues U E a g) :
    (⋃ i, E i) ⊆ Flat g := by
  refine iUnion_subset fun i z hz => ?_
  obtain ⟨V, hV, h1, h2⟩ := hg.2.2.2 i
  exact ⟨a i, by filter_upwards [hV.mem_nhds (h1 hz)] with y hy using h2 hy⟩

/-- A function which agrees with a plate near the set is a plate. -/
theorem plate_congr {U : Window} {E : Plates m} {a : Charges m} {g : ℂ → ℝ} (hg : plateValues U E a g)
    (w : zsSub (U : Set ℂ)) (h : ∀ z ∈ ⋃ i, E i, ∀ᶠ y in 𝓝 z, w.1 y = g y) : plateValues U E a w.1 := by
  refine ⟨w.2.1, w.2.2.1, w.2.2.2, fun i => ⟨interior {y | w.1 y = a i}, isOpen_interior, fun z hz => ?_,
    fun y hy => (interior_subset hy : y ∈ {y | w.1 y = a i})⟩⟩
  obtain ⟨V, hV, h1, h2⟩ := hg.2.2.2 i
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h z (mem_iUnion.2 ⟨i, hz⟩), hV.mem_nhds (h1 hz)] with y h3 h4
  exact h3.trans (h2 h4)

omit [MeasurableSpace Ω] in
/-- **Each free displacement has a plate in the countable group.** -/
theorem plate_of (hT : PlateTopo) (h : Geo r x) {𝒱 : AddSubgroup (zsSub (d.b.U : Set ℂ))}
    (h𝒱 : ∀ (K : Set ℂ) (v : zsSub (d.b.U : Set ℂ)), IsCompact K → K ⊆ points d.b.U → K ⊆ Flat v.1 →
      ∃ w ∈ 𝒱, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, w.1 y = v.1 y) {a : Charges m} (ha : a ∈ r.free x) :
    ∃ w ∈ 𝒱, plateValues d.b.U (r.pieces x) a w.1 := by
  obtain ⟨g, hg⟩ := ((hT d.b.U (r.pieces x) (r.anchor x) (r.active x)
    (fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, (h.1 i hi).2.2.1, (h.1 i hi).2.2.2.1⟩) h.2.1).1 a).2
    fun i j hi hj hij => ha.2.1 i j ⟨hi, hj, hij⟩
  obtain ⟨w, hw, hwg⟩ := h𝒱 (hole r x) ⟨g, hg.1, hg.2.1, hg.2.2.1⟩ (compact_hole h) (hole_sub h) (flat_of_plate hg)
  exact ⟨w, hw, plate_congr hg w hwg⟩

omit [MeasurableSpace Ω] in
/-- A plate of a free displacement can be used at the record, and moves the integers by it. -/
theorem gd_of (h : Geo r x) {v : zsSub (d.b.U : Set ℂ)} (hz : ∀ l, d.z l ∈ Flat v.1) {a : Charges m}
    (ha : a ∈ r.free x) (hv : plateValues d.b.U (r.pieces x) a v.1) : x ∈ Gd r v.1 ∧ chg r v.1 x = a := by
  have hc : chg r v.1 x = a := by
    funext i
    unfold chg
    by_cases hi : r.active x i
    · rw [ite_eq_left hi]
      obtain ⟨V, -, h1, h2⟩ := hv.2.2.2 i
      have h3 : v.1 (d.z (r.s x i).label) = a i := h2 (h1 (h.1 i hi).2.2.1)
      rw [h3, Int.floor_intCast]
    · rw [ite_eq_right hi, ha.1 i hi]
  refine ⟨(h.2.2.2 v hz).2 ⟨flat_of_plate hv, fun hU i hi hj => ?_⟩, hc⟩
  rw [hc]; exact ha.2.2 hU i hi hj

/-! ### The step -/

theorem locInt (hd : d.b.valid) : LocallyIntegrableOn d.b.m (points d.b.U) := by
  rcases hd with ⟨-, -, hm, -⟩ | ⟨-, hm, -⟩
  · exact (show ContinuousOn d.b.m (points d.b.U) from
      fun w hw => (hm w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn d.b.U.isOpen.measurableSet
  · rw [hm]; exact (locallyIntegrable_zero).locallyIntegrableOn _

theorem ext_refl {P : Measure Ω} (ha : r.geometric P) (hc : r.compact P) : Ext P r r :=
  ⟨rfl, rfl, ha, hc, ae_of_all _ fun _ => List.prefix_refl _, ae_of_all _ fun _ l hl => ⟨l, hl, rfl⟩⟩

/-- **The law at a compact record**, from the kernel, the geometry of the observed sets, the countable
group of plates and the topology of plates. -/
theorem compact_step_of (hK : KernAll) (hG : StageGeo) (hR : PlateRich) (hT : PlateTopo) : CompactStep := by
  intro n m Ω _ d P r hs ha hc hpos hrel M hM
  obtain ⟨hp, -, -, hfits, hprob, -, hray, -⟩ := id hs
  have hr : 0 < d.p.r := N21_3Fin.r_pos hp
  have hn : NeZero n := by
    refine ⟨fun h0 => ?_⟩
    obtain ⟨x, i, -⟩ := hpos.exists
    subst h0
    exact (r.s x i).label.elim0
  obtain ⟨𝒱, h𝒱c, h𝒱z, h𝒱⟩ := hR d.b.U d.z fun l => (hray l).1
  obtain ⟨K, N, hk⟩ := hK P r r hs hpos (ext_refl ha hc) (𝒱 : Set (zsSub (d.b.U : Set ℂ))) h𝒱c h𝒱z
  have hmean := hk.mean M hM
  have hres : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  obtain ⟨-, f, hf, hfe⟩ := id hrel
  have hstd : StandardBorelSpace (Fld d.b.U) := LQGMetric.standardBorelSpace_distOn d.b.U
  -- the constraints at charged values
  have hfl : ∀ x, fl (m := m) (r.Z x) = flags (r.s x) := fun x => by
    funext k
    show (if (entry (Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric) k).2.1 = .seed then true else false) = _
    rw [entry_record]; rfl
  have hc1 := ae_mass hk.given hk.meas (p := fun L k => Pin0 d.b.U (fl (m := m) L) k)
    (fun k => (measurable_fl (m := m)) (Set.to_countable {q | Pin0 d.b.U q k}).measurableSet)
    (ae_of_all _ fun x => by rw [hfl]; exact pin_J r x)
  have hc2 := ae_mass hk.given hk.meas (p := Diff0 f) (measurable_diff0 hf) (by
    filter_upwards [hfe] with x hx i j
    rw [hx]
    by_cases hij : r.sameComponent x i j
    · exact Or.inr (ite_eq_left hij)
    · exact Or.inl (ite_eq_right hij))
  unfold SurveyRun.compactLaw
  simp only [hres]
  refine ⟨hrel, graph K N, given_graph hk.given hk.meas hk.prob hk.measN hmean, ?_⟩
  filter_upwards [hmean, hfe, hc1, hc2, ae_pos hk.given hk.meas, hk.move, hG P r hs ha hc hpos]
    with x h1 h2 h3 h4 h5 h6 h7
  have h7' : Geo r x := h7
  obtain ⟨W, hW, hA⟩ := h7'.2.2.1
  have := hk.prob (r.Z x)
  obtain ⟨h8, h9⟩ := core (E := r.pieces x) (compact_hole h7') hW hA (freeG r x) 𝒱 (locInt hfits.1) hr (K (r.Z x))
    (N (r.Z x)) (r.J x) (fun a ha => plate_of hT h7' h𝒱 ha) (fun w hw a ha hwa => by
      obtain ⟨g1, g2⟩ := gd_of h7' (h𝒱z w hw) ha hwa
      obtain ⟨g3, g4⟩ := h6 w hw g1 (r.J x)
      rw [g2] at g3 g4
      exact ⟨g3, g4 h5⟩)
    h5 (fun a ha => free_of r x h2 (by have := h3 _ ha; rwa [hfl] at this) (h4 _ ha))
  refine ⟨by rw [graph_fst]; exact h8, fun a ha => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h9 a ha
  refine ⟨g1, g2, fun g hg => ⟨(g3 g hg).1, ?_⟩⟩
  have hmeas : MeasurableSet {y : Charges m × Fld d.b.U | y.1 = r.J x + a →
      y.2 = M x + d.p.r • plateU d.b.U (⋃ i, r.pieces x i) g} := by
    have e : {y : Charges m × Fld d.b.U | y.1 = r.J x + a → y.2 = M x + d.p.r • plateU d.b.U (⋃ i, r.pieces x i) g} =
        (Prod.fst ⁻¹' {r.J x + a})ᶜ ∪ Prod.snd ⁻¹' {M x + d.p.r • plateU d.b.U (⋃ i, r.pieces x i) g} := by
      ext y; exact imp_iff_not_or
    rw [e]
    exact (measurable_fst (measurableSet_singleton _)).compl.union (measurable_snd (measurableSet_singleton _))
  refine (ae_map_iff (measurable_of_countable _).aemeasurable hmeas).2 (ae_of_all _ fun k hk' => ?_)
  have hk'' : k = r.J x + a := hk'
  show N (r.Z x) k = _
  rw [hk'', (g3 g hg).2, h1]

end IGBlueprint.Lib.N30_3FinCo
