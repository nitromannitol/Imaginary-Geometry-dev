import IGBlueprint.Lib.N30_3FinKern
import IGBlueprint.Lib.N42_1FinMList

/-!
# Node 30.3, law at the limit: plates of a prolonged run

`PF r r' x`: the observed sets of `r'`, collected by the labels of `r`, are continua through the seeds, their
union is `hole r' x`, and the good event is read from this union and from the first positive request of `r`.
`pf_of`: this holds almost surely for a prolongation. `recovers_of_prefix`: a shorter record is read from a
longer one. The other statements are deterministic: a function in `Hit r r' v a` is a plate for `a`, its
remaining energy is the cost of `a`, and plates exist in the countable family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinLi

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_3Fin LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB QuantumZipper.K3

variable {n m m' m'' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-! ### Prefixes -/

theorem prefix_apply {s : Schedule n m} {s' : Schedule n m'} (h : (List.ofFn s).IsPrefix (List.ofFn s')) :
    ∃ hm : m ≤ m', ∀ i : Fin m, s' (Fin.castLE hm i) = s i := by
  have hm : m ≤ m' := by simpa using h.length_le
  refine ⟨hm, fun i => ?_⟩
  have h1 := h.getElem (i := i) (by simp)
  have h2 : s i = s' ⟨i, i.2.trans_le hm⟩ := by simpa using h1
  exact h2.symm

/-- **A shorter record is read from a longer one.** -/
theorem recovers_of_prefix {r₁ : SurveyRun d m Ω} {r₂ : SurveyRun d m' Ω} (hγ : r₂.γ = r₁.γ)
    (hZ : AEMeasurable r₂.Z P) (h : ∀ᵐ x ∂P, (List.ofFn (r₁.s x)).IsPrefix (List.ofFn (r₂.s x))) :
    Recovers P r₂.Z r₁.Z := by
  refine ⟨hZ, fun l => l.take m, N42_1Fin.measurable_take measurable_id m, ?_⟩
  filter_upwards [h] with x hx
  have h1 : r₁.Z x <+: r₂.Z x := by
    show Request.report _ _ (r₁.γ x) _ _ <+: Request.report _ _ (r₂.γ x) _ _
    rw [hγ, N30_2Rec.report_geometric, N30_2Rec.report_geometric]
    exact hx.map _
  have h2 : (r₁.Z x).length = m := by
    show (Request.report _ _ (r₁.γ x) (List.ofFn (r₁.s x)) _).length = m
    simp [Request.report]
  have h3 := List.prefix_iff_eq_take.1 h1
  rw [h2] at h3
  exact h3.symm

/-! ### Collected observed sets -/

/-- The geometry of the observed sets of `r'`, collected by the labels of `r`. -/
structure PF (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω) (x : Ω) : Prop where
  act : ∀ i, r.active x i → IsCompact (plt r r' x i) ∧ IsConnected (plt r r' x i) ∧
    r.anchor x i ∈ plt r r' x i ∧ plt r r' x i ⊆ points d.b.U
  un : ⋃ i, plt r r' x i = hole r' x
  win : ∃ W : Window, points W = points d.b.U \ hole r' x ∧ ZBAdmissible W
  good : ∀ v : zsSub (d.b.U : Set ℂ), (∀ l, d.z l ∈ Flat v.1) →
    (x ∈ Gd r' v.1 ↔ hole r' x ⊆ Flat v.1 ∧
      (d.b.U = ⊤ → ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) → chg r v.1 x i = 0))

omit [MeasurableSpace Ω] in
theorem chg_same {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {x : Ω} {i : Fin m} {i' : Fin m'}
    (h : r'.s x i' = r.s x i) (v : ℂ → ℝ) : chg r' v x i' = chg r v x i := by
  unfold chg SurveyRun.active; rw [h]

omit [MeasurableSpace Ω] in
/-- The condition at the first positive request does not change under a prolongation. -/
theorem first_iff {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {x : Ω}
    (h : (List.ofFn (r.s x)).IsPrefix (List.ofFn (r'.s x))) (hp : x ∈ r.positive) (v : ℂ → ℝ) :
    (∀ i, r'.active x i → (∀ j < i, ¬ r'.active x j) → chg r' v x i = 0) ↔
      ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) → chg r v x i = 0 := by
  obtain ⟨hm, hs⟩ := prefix_apply h
  have hact : ∀ i, r'.active x (Fin.castLE hm i) ↔ r.active x i := fun i => by
    unfold SurveyRun.active; rw [hs i]
  constructor
  · intro H i hi hj
    rw [← chg_same (hs i) v]
    refine H _ ((hact i).2 hi) fun j hji hja => ?_
    have hjm : (j : ℕ) < m := lt_trans (show (j : ℕ) < i from hji) i.2
    exact hj ⟨j, hjm⟩ hji ((hact ⟨j, hjm⟩).1 hja)
  · intro H i' hi' hj'
    obtain ⟨i₁, hi₁⟩ := hp
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m)) {i | r.active x i} ⟨i₁, hi₁⟩
    have h1 : i' = Fin.castLE hm i := by
      refine le_antisymm (not_lt.1 fun h => hj' _ h ((hact i).2 hi)) (not_lt.1 fun h => ?_)
      have hjm : (i' : ℕ) < m := lt_trans (show (i' : ℕ) < i from h) i.2
      exact hmin ⟨i', hjm⟩ ((hact ⟨i', hjm⟩).1 hi') h
    rw [h1, chg_same (hs i) v]
    exact H i hi fun j hj hja => hmin j hja hj

/-- **Geometry of a prolongation.** -/
theorem pf_of (hG : StageGeo) {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} (hs : d.samples P r.h r.γ)
    (hp : ∀ᵐ x ∂P, x ∈ r.positive) (hE : Ext P r r') : ∀ᵐ x ∂P, PF r r' x := by
  have hs' : d.samples P r'.h r'.γ := by rw [hE.h, hE.γ]; exact hs
  have hp' : ∀ᵐ x ∂P, x ∈ r'.positive := by
    filter_upwards [hp, hE.pre] with x h1 h2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨hm, h3⟩ := prefix_apply h2
    exact ⟨Fin.castLE hm i, by rw [h3 i]; exact hi⟩
  filter_upwards [hG P r' hs' hE.geo hE.cpt hp', hp, hE.pre, hE.lab] with x h1 h2 h3 h4
  obtain ⟨g1, g2, g3, g4⟩ := h1
  obtain ⟨hm, hpre⟩ := prefix_apply h3
  have hcpt : ∀ l, IsCompact (r'.pieces x l) := fun l => by
    by_cases hl : r'.active x l
    · exact (g1 l hl).1
    · rw [g2 l hl]; exact isCompact_empty
  have hmem : ∀ l y, y ∈ r'.pieces x l → r'.active x l := fun l y hy => by
    by_contra hl
    rw [g2 l hl] at hy; exact hy
  have hplt : ∀ i, r.active x i → plt r r' x i = ⋃ l, ⋃ (_ : (r'.s x l).label = (r.s x i).label), r'.pieces x l :=
    fun i hi => ite_eq_left hi
  refine ⟨fun i hi => ?_, ?_, g3, fun v hv => ?_⟩
  · have ha : r'.active x (Fin.castLE hm i) := by unfold SurveyRun.active; rw [hpre i]; exact hi
    have hanc : ∀ l, (r'.s x l).label = (r.s x i).label → r'.anchor x l = r.anchor x i := fun l hl => by
      unfold SurveyRun.anchor; rw [hl]
    have hin : r.anchor x i ∈ plt r r' x i := by
      rw [hplt i hi]
      have hl : (r'.s x (Fin.castLE hm i)).label = (r.s x i).label := by rw [hpre i]
      refine mem_iUnion₂.2 ⟨Fin.castLE hm i, hl, ?_⟩
      rw [← hanc _ hl]
      exact (g1 _ ha).2.2.1
    refine ⟨?_, ⟨⟨_, hin⟩, isPreconnected_of_forall (r.anchor x i) fun y hy => ?_⟩, hin, ?_⟩
    · rw [hplt i hi]
      exact isCompact_iUnion fun l => isCompact_iUnion fun _ => hcpt l
    · rw [hplt i hi] at hy ⊢
      obtain ⟨l, hl, hy⟩ := mem_iUnion₂.1 hy
      have h5 := g1 l (hmem l y hy)
      exact ⟨r'.pieces x l, subset_iUnion₂ (s := fun l (_ : (r'.s x l).label = (r.s x i).label) =>
        r'.pieces x l) l hl, hanc l hl ▸ h5.2.2.1, hy, h5.2.1.isPreconnected⟩
    · rw [hplt i hi]
      exact iUnion₂_subset fun l _ y hy => (g1 l (hmem l y hy)).2.2.2.1 hy
  · refine Subset.antisymm (iUnion_subset fun i y hy => ?_) (iUnion_subset fun l y hy => ?_)
    · by_cases hi : r.active x i
      · rw [hplt i hi] at hy
        obtain ⟨l, -, hy⟩ := mem_iUnion₂.1 hy
        exact mem_iUnion.2 ⟨l, hy⟩
      · rw [show plt r r' x i = ∅ from ite_eq_right hi] at hy
        exact absurd hy (notMem_empty y)
    · obtain ⟨i, hi, hl⟩ := h4 l (hmem l y hy)
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [hplt i hi]
      exact mem_iUnion₂.2 ⟨l, hl, hy⟩
  · rw [g4 v hv]
    exact and_congr_right fun _ => imp_congr_right fun _ => first_iff h3 h2 v.1

/-! ### Plates -/

theorem flat_add {v w : ℂ → ℝ} {z : ℂ} (hv : z ∈ Flat v) (hw : z ∈ Flat w) : z ∈ Flat (v + w) := by
  obtain ⟨j, hj⟩ := hv
  obtain ⟨k, hk⟩ := hw
  refine ⟨j + k, ?_⟩
  filter_upwards [hj, hk] with y h1 h2
  rw [Pi.add_apply, h1, h2]; push_cast; rfl

theorem flat_neg {v : ℂ → ℝ} {z : ℂ} (hv : z ∈ Flat v) : z ∈ Flat (-v) := by
  obtain ⟨j, hj⟩ := hv
  refine ⟨-j, ?_⟩
  filter_upwards [hj] with y h1
  rw [Pi.neg_apply, h1]; push_cast; rfl

theorem flat_floor {v : ℂ → ℝ} {z : ℂ} (hv : z ∈ Flat v) : ((⌊v z⌋ : ℤ) : ℝ) = v z := by
  obtain ⟨j, hj⟩ := hv
  have h1 : v z = j := hj.self_of_nhds
  rw [h1, Int.floor_intCast]

variable {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {x : Ω}

omit [MeasurableSpace Ω] in
theorem chg_add {v w : ℂ → ℝ} (hv : ∀ l, d.z l ∈ Flat v) (hw : ∀ l, d.z l ∈ Flat w) :
    chg r (v + w) x = chg r v x + chg r w x := by
  funext i
  unfold chg
  by_cases hi : r.active x i
  · simp only [Pi.add_apply, ite_eq_left hi]
    have h1 := flat_floor (hv (r.s x i).label)
    have h2 := flat_floor (hw (r.s x i).label)
    rw [← h1, ← h2]
    push_cast [Int.floor_intCast]
    rw [← Int.cast_add, Int.floor_intCast]
  · simp only [Pi.add_apply, ite_eq_right hi, add_zero]

omit [MeasurableSpace Ω] in
theorem chg_neg {v : ℂ → ℝ} (hv : ∀ l, d.z l ∈ Flat v) : chg r (-v) x = -chg r v x := by
  funext i
  unfold chg
  by_cases hi : r.active x i
  · simp only [Pi.neg_apply, ite_eq_left hi]
    rw [← flat_floor (hv (r.s x i).label), ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]
  · simp only [Pi.neg_apply, ite_eq_right hi, neg_zero]

omit [MeasurableSpace Ω] in
theorem hit_add (pf : PF r r' x) {v w : zsSub (d.b.U : Set ℂ)} {a b : Charges m}
    (hv : ∀ l, d.z l ∈ Flat v.1) (hw : ∀ l, d.z l ∈ Flat w.1) (h1 : x ∈ Hit r r' v.1 a)
    (h2 : x ∈ Hit r r' w.1 b) : x ∈ Hit r r' (v + w).1 (a + b) := by
  have h3 := (pf.good v hv).1 h1.1
  have h4 := (pf.good w hw).1 h2.1
  have h5 : chg r (v + w).1 x = chg r v.1 x + chg r w.1 x := chg_add hv hw
  refine ⟨(pf.good (v + w) fun l => flat_add (hv l) (hw l)).2
    ⟨fun z hz => flat_add (h3.1 hz) (h4.1 hz), fun hU i hi hj => ?_⟩, by rw [h5, h1.2, h2.2]⟩
  rw [h5, Pi.add_apply, h3.2 hU i hi hj, h4.2 hU i hi hj, add_zero]

omit [MeasurableSpace Ω] in
theorem hit_neg (pf : PF r r' x) {v : zsSub (d.b.U : Set ℂ)} {a : Charges m}
    (hv : ∀ l, d.z l ∈ Flat v.1) (h1 : x ∈ Hit r r' v.1 a) : x ∈ Hit r r' (-v).1 (-a) := by
  have h3 := (pf.good v hv).1 h1.1
  have h5 : chg r (-v).1 x = -chg r v.1 x := chg_neg hv
  refine ⟨(pf.good (-v) fun l => flat_neg (hv l)).2
    ⟨fun z hz => flat_neg (h3.1 hz), fun hU i hi hj => ?_⟩, by rw [h5, h1.2]⟩
  rw [h5, Pi.neg_apply, h3.2 hU i hi hj, neg_zero]

omit [MeasurableSpace Ω] in
/-- A function in `Hit r r' v a` is a plate for `a`. -/
theorem hit_plate (hTp : PlateTopo) (pf : PF r r' x) {v : zsSub (d.b.U : Set ℂ)} {a : Charges m}
    (hv : ∀ l, d.z l ∈ Flat v.1) (h : x ∈ Hit r r' v.1 a) : plateValues d.b.U (plt r r' x) a v.1 := by
  refine (hTp d.b.U (plt r r' x) (r.anchor x) (r.active x) pf.act fun i hi => ite_eq_right hi).2 v a
    (by rw [pf.un]; exact ((pf.good v hv).1 h.1).1) fun i hi => ?_
  rw [← h.2, chg, ite_eq_left hi]
  exact (flat_floor (hv _)).symm

omit [MeasurableSpace Ω] in
theorem compact_hole (pf : PF r r' x) : IsCompact (⋃ i, plt r r' x i) := isCompact_iUnion fun i => by
  by_cases hi : r.active x i
  · exact (pf.act i hi).1
  · rw [show plt r r' x i = ∅ from ite_eq_right hi]; exact isCompact_empty

omit [MeasurableSpace Ω] in
/-- The remaining energy of a plate is the cost. -/
theorem hit_cost (hTp : PlateTopo) (hMn : PlateMin) (pf : PF r r' x) {v : zsSub (d.b.U : Set ℂ)}
    {a : Charges m} (hv : ∀ l, d.z l ∈ Flat v.1) (h : x ∈ Hit r r' v.1 a) :
    plateQ d.b.U (hole r' x) v.1 = plateCost d.b.U (plt r r' x) a := by
  obtain ⟨W, hW, hA⟩ := pf.win
  rw [← pf.un] at hW ⊢
  exact ((hMn d.b.U W (plt r r' x) a v (compact_hole pf) hW hA (hit_plate hTp pf hv h)).1).symm

omit [MeasurableSpace Ω] in
/-- **Plates in the countable family.** -/
theorem exists_hit {𝒱 : Set (zsSub (d.b.U : Set ℂ))} (h𝒱 : ∀ v ∈ 𝒱, ∀ l, d.z l ∈ Flat v.1)
    (hR : ∀ (K : Set ℂ) (v : zsSub (d.b.U : Set ℂ)), IsCompact K → K ⊆ points d.b.U → K ⊆ Flat v.1 →
      ∃ w ∈ 𝒱, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, w.1 y = v.1 y) (pf : PF r r' x) {a : Charges m}
    (h0 : ∀ i, ¬ r.active x i → a i = 0)
    (h1 : d.b.U = ⊤ → ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) → a i = 0)
    (hex : ∃ g, plateValues d.b.U (plt r r' x) a g) : ∃ v ∈ 𝒱, x ∈ Hit r r' v.1 a := by
  obtain ⟨g, hg⟩ := hex
  have hval : ∀ i, ∀ z ∈ plt r r' x i, ∀ᶠ y in 𝓝 z, g y = a i := fun i z hz => by
    obtain ⟨V, hVo, hV, hVe⟩ := hg.2.2.2 i
    filter_upwards [hVo.mem_nhds (hV hz)] with y hy using hVe hy
  have hflat : (⋃ i, plt r r' x i) ⊆ Flat g := fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ⟨a i, hval i z hi⟩
  have hsub : (⋃ i, plt r r' x i) ⊆ points d.b.U := iUnion_subset fun i => by
    by_cases hi : r.active x i
    · exact (pf.act i hi).2.2.2
    · rw [show plt r r' x i = ∅ from ite_eq_right hi]; exact empty_subset _
  obtain ⟨w, hw, hwe⟩ := hR _ ⟨g, hg.1, hg.2.1, hg.2.2.1⟩ (compact_hole pf) hsub hflat
  have hchg : chg r w.1 x = a := funext fun i => by
    unfold chg
    by_cases hi : r.active x i
    · have h2 := (pf.act i hi).2.2.1
      have h3 : w.1 (r.anchor x i) = g (r.anchor x i) := (hwe _ (mem_iUnion.2 ⟨i, h2⟩)).self_of_nhds
      have h4 : g (r.anchor x i) = a i := (hval i _ h2).self_of_nhds
      rw [ite_eq_left hi]
      show ⌊w.1 (r.anchor x i)⌋ = a i
      rw [h3, h4, Int.floor_intCast]
    · rw [ite_eq_right hi, h0 i hi]
  refine ⟨w, hw, (pf.good w (h𝒱 w hw)).2 ⟨fun z hz => ?_, fun hU i hi hj => ?_⟩, hchg⟩
  · rw [← pf.un] at hz
    obtain ⟨j, hj⟩ := hflat hz
    exact ⟨j, by filter_upwards [hwe z hz, hj] with y h2 h3; rw [h2]; exact h3⟩
  · rw [hchg]; exact h1 hU i hi hj

end IGBlueprint.Lib.N30_3FinLi
