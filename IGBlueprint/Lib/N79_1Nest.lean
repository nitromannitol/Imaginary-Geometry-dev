import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.CurveMeasCore

/-!
Two simple curves from one point which follow arcs of a family of simple curves are nested, when two members of the
family which run along a common arc go on together. This is the part of node 79.1 which says that two stopped lines of
one field are nested. It has no probability in it: the family and its property are hypotheses.
-/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1Nest

open IGBlueprint IGBlueprint.Lib

/-- Two injective paths with one image and one start differ by an increasing change of time. -/
theorem change_of_time {X : Type*} [TopologicalSpace X] [T2Space X] {F G : ℝ → X} {a b p q : ℝ}
    (hab : a ≤ b) (hpq : p ≤ q) (hF : ContinuousOn F (Icc a b)) (hFi : InjOn F (Icc a b))
    (hG : ContinuousOn G (Icc p q)) (hGi : InjOn G (Icc p q)) (he : F '' Icc a b = G '' Icc p q) (h0 : F a = G p) :
    ∃ g : ℝ → ℝ, g a = p ∧ g b = q ∧ ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧
      MapsTo g (Icc a b) (Icc p q) ∧ (∀ x ∈ Icc a b, G (g x) = F x) ∧
      ∀ x ∈ Icc a b, F '' Icc a x = G '' Icc p (g x) := by
  have : CompactSpace (Icc p q) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hGe : IsClosedEmbedding ((Icc p q).domRestrict G) :=
    hG.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hGi)
  have hex : ∀ x : Icc a b, ∃ y : Icc p q, G y = F x := by
    intro x
    have h : F x ∈ G '' Icc p q := he ▸ mem_image_of_mem F x.2
    obtain ⟨y, hy, e⟩ := h
    exact ⟨⟨y, hy⟩, e⟩
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [hGe.isEmbedding.continuous_iff]
    have e : (Icc p q).domRestrict G ∘ φ = (Icc a b).domRestrict F := funext hφ
    rw [e]
    exact hF.domRestrict
  let g : ℝ → ℝ := fun x => (φ (projIcc a b hab x) : ℝ)
  have hg : ∀ x (hx : x ∈ Icc a b), g x = φ ⟨x, hx⟩ := fun x hx => by
    simp only [g, projIcc_of_mem hab hx]
  have hgm : MapsTo g (Icc a b) (Icc p q) := fun x _ => (φ _).2
  have hgG : ∀ x ∈ Icc a b, G (g x) = F x := fun x hx => by rw [hg x hx]; exact hφ _
  have hgc : ContinuousOn g (Icc a b) :=
    (continuous_subtype_val.comp (hφc.comp continuous_projIcc)).continuousOn
  have hgi : InjOn g (Icc a b) := fun x hx y hy h =>
    hFi hx hy (by rw [← hgG x hx, ← hgG y hy, h])
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hga : g a = p := hGi (hgm ha) (left_mem_Icc.2 hpq) (by rw [hgG a ha, h0])
  have hm : StrictMonoOn g (Icc a b) :=
    hgc.strictMonoOn_of_injOn_Icc hab (hga ▸ (hgm hb).1) hgi
  have hgb : g b = q := by
    have h : G q ∈ F '' Icc a b := he.symm ▸ mem_image_of_mem G (right_mem_Icc.2 hpq)
    obtain ⟨x, hx, e⟩ := h
    have h1 : g x = q := hGi (hgm hx) (right_mem_Icc.2 hpq) (by rw [hgG x hx, e])
    exact le_antisymm (hgm hb).2 (h1 ▸ hm.monotoneOn hx hb hx.2)
  refine ⟨g, hga, hgb, hgc, hm, hgm, hgG, fun x hx => ?_⟩
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have himg : g '' Icc a x = Icc p (g x) := by
    rw [← hga]
    exact (hgc.mono hsub).image_Icc_of_monotoneOn hx.1 (hm.monotoneOn.mono hsub)
  rw [← himg, image_image]
  exact image_congr fun y hy => (hgG y (hsub hy)).symm

theorem continuousOn_run (c : Curve) (s : Set ℝ) : ContinuousOn c.run s :=
  (N17_2Window.continuous_run c).continuousOn

theorem injOn_run {c : Curve} (hc : c.Simple) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : InjOn c.run (Icc a b) :=
  InjOn.mono (Icc_subset_Icc ha hb) hc

/-- The time change between two arcs of simple curves. -/
theorem arc_change {C D : Curve} (hC : C.Simple) (hD : D.Simple) {a b p q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (he : C.run '' Icc a b = D.run '' Icc p q)
    (h0 : C.run a = D.run p) :
    ∃ g : ℝ → ℝ, g a = p ∧ g b = q ∧ ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧
      MapsTo g (Icc a b) (Icc p q) ∧ (∀ x ∈ Icc a b, D.run (g x) = C.run x) ∧
      ∀ x ∈ Icc a b, C.run '' Icc a x = D.run '' Icc p (g x) :=
  change_of_time hab hpq (continuousOn_run C _) (injOn_run hC ha hb) (continuousOn_run D _) (injOn_run hD hp hq) he h0

/-- An arc which ends an image ends at the same point. -/
theorem finish_eq {C D : Curve} (hC : C.Simple) (hD : D.Simple) {a b p q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (he : C.run '' Icc a b = D.run '' Icc p q)
    (h0 : C.run a = D.run p) : C.run b = D.run q := by
  obtain ⟨g, _, hgb, _, _, _, hg, _⟩ := arc_change hC hD ha hab hb hp hpq hq he h0
  rw [← hg b (right_mem_Icc.2 hab), hgb]

theorem partOf_run (c : Curve) {s : ℝ} (hs : s ∈ unitInterval) (x : unitInterval) :
    CurveMeas.partOf c.rep 0 s x = c.run (s * x) := by
  have h : s * (x : ℝ) ∈ unitInterval := unitInterval.mul_mem hs x.2
  rw [N17_2Chart.run_coe c ⟨_, h⟩]
  show c.rep (CurveMeas.aff 0 s x) = c.rep ⟨s * x, h⟩
  simp only [CurveMeas.aff, zero_add, sub_zero]
  rw [projIcc_of_mem zero_le_one h]

theorem image_mul_unit {s : ℝ} (hs : 0 ≤ s) (f : ℝ → Sph) :
    range (fun x : unitInterval => f (s * x)) = f '' Icc 0 s := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨x, rfl⟩
    exact ⟨s * x, ⟨mul_nonneg hs x.2.1, mul_le_of_le_one_right hs x.2.2⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases hs.eq_or_lt with h | h
    · refine ⟨0, ?_⟩
      have : y = 0 := le_antisymm (h ▸ hy.2) hy.1
      simp [this]
    · refine ⟨⟨y / s, div_nonneg hy.1 hs, (div_le_one h).2 hy.2⟩, ?_⟩
      show f (s * (y / s)) = f y
      rw [mul_div_cancel₀ _ h.ne']

/-- Two simple curves from one point with one initial image have one initial part. -/
theorem part_eq_part {C D : Curve} (hC : C.Simple) (hD : D.Simple) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (he : C.run '' Icc 0 s = D.run '' Icc 0 t) (h0 : C.run 0 = D.run 0) :
    C.part 0 s = D.part 0 t := by
  have hs' : s ∈ unitInterval := ⟨hs.1.le, hs.2⟩
  have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2⟩
  have hinj : ∀ (c : Curve), c.Simple → ∀ r ∈ Ioc (0 : ℝ) 1, Function.Injective (CurveMeas.partOf c.rep 0 r) := by
    intro c hc r hr x y h
    have hr' : r ∈ unitInterval := ⟨hr.1.le, hr.2⟩
    rw [partOf_run c hr', partOf_run c hr'] at h
    have h1 := hc (unitInterval.mul_mem hr' x.2) (unitInterval.mul_mem hr' y.2) h
    exact Subtype.ext (mul_left_cancel₀ hr.1.ne' h1)
  have hran : ∀ (c : Curve), ∀ r ∈ Ioc (0 : ℝ) 1, range (CurveMeas.partOf c.rep 0 r) = c.run '' Icc 0 r := by
    intro c r hr
    rw [← image_mul_unit hr.1.le c.run]
    exact congrArg range (funext fun x => partOf_run c ⟨hr.1.le, hr.2⟩ x)
  have hend := finish_eq hC hD le_rfl hs.1.le hs.2 le_rfl ht.1.le ht.2 he h0
  rw [CurveMeas.part_eq_partOf, CurveMeas.part_eq_partOf]
  refine N7_1C.ofRaw_eq_of_range (hinj C hC s hs) (hinj D hD t ht) (by rw [hran C s hs, hran D t ht, he]) ?_ ?_
  · rw [partOf_run C hs', partOf_run D ht']
    simpa using h0
  · rw [partOf_run C hs', partOf_run D ht']
    simpa using hend

theorem part_one (c : Curve) : c.part 0 1 = c := by
  rw [CurveMeas.part_eq_partOf]
  have h : CurveMeas.partOf c.rep 0 1 = c.rep := by
    refine ContinuousMap.ext fun x => ?_
    rw [partOf_run c unitInterval.one_mem, one_mul, N17_2Chart.run_coe]
  rw [h]
  exact CurveMeas.ofRaw_rep c

/-- A simple curve is a prefix of a simple curve from the same point when its trace is an initial image. -/
theorem prefix_of_image {C D : Curve} (hC : C.Simple) (hD : D.Simple) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (he : C.run '' Icc 0 1 = D.run '' Icc 0 t) (h0 : C.run 0 = D.run 0) : C.Prefix D :=
  ⟨t, ⟨ht.1.le, ht.2⟩, by rw [← part_eq_part hC hD ⟨one_pos, le_rfl⟩ ht he h0, part_one]⟩

theorem image_split (f : ℝ → Sph) {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
    f '' Icc 0 u = f '' Icc 0 s ∪ f '' Icc s u := by
  rw [← image_union, Icc_union_Icc_eq_Icc hs hu]

/-- **Nesting.** Two simple curves from one point which begin together and go on together after each common point are
nested. -/
theorem prefix_or_prefix {A B : Curve} (hA : A.Simple) (hB : B.Simple) (h0 : A.run 0 = B.run 0)
    (hbeg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, A.run '' Icc 0 u = B.run '' Icc 0 v)
    (hgo : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, A.run s = B.run t → A.run '' Icc 0 s = B.run '' Icc 0 t →
      ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, A.run '' Icc s u = B.run '' Icc t v) :
    A.Prefix B ∨ B.Prefix A := by
  set T : Set (ℝ × ℝ) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧
    A.run '' Icc 0 x.1 = B.run '' Icc 0 x.2} with hT
  have hsub : ∀ (C D : Curve), IsClosed {x : ℝ × ℝ | ∀ r ∈ Icc (0 : ℝ) 1,
      C.run (min r x.1) ∈ D.run '' ((fun w => min w x.2) '' Icc (0 : ℝ) 1)} := by
    intro C D
    rw [ofPred_forall]
    refine isClosed_iInter fun r => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun _ => ?_
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc : IsClosed {y : (ℝ × ℝ) × Icc (0 : ℝ) 1 | C.run (min r y.1.1) = D.run (min (y.2 : ℝ) y.1.2)} :=
      isClosed_eq ((N17_2Window.continuous_run C).comp (by fun_prop))
        ((N17_2Window.continuous_run D).comp (by fun_prop))
    have h := isClosedMap_fst_of_compactSpace (Y := Icc (0 : ℝ) 1) _ hc
    convert h using 1
    ext x
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
      exact ⟨(x, ⟨w, hw⟩), e.symm, rfl⟩
    · rintro ⟨⟨y, w⟩, e, rfl⟩
      exact ⟨_, ⟨w, w.2, rfl⟩, e.symm⟩
  have hmin : ∀ s ∈ Icc (0 : ℝ) 1, (fun w => min w s) '' Icc (0 : ℝ) 1 = Icc 0 s := by
    intro s hs
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨le_min hw.1 hs.1, min_le_right _ _⟩
    · intro hy
      exact ⟨y, ⟨hy.1, hy.2.trans hs.2⟩, min_eq_left hy.2⟩
  have hTc : IsCompact T := by
    have e : T = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        ({x | ∀ r ∈ Icc (0 : ℝ) 1, A.run (min r x.1) ∈ B.run '' ((fun w => min w x.2) '' Icc (0 : ℝ) 1)} ∩
          Prod.swap ⁻¹' {x | ∀ r ∈ Icc (0 : ℝ) 1,
            B.run (min r x.1) ∈ A.run '' ((fun w => min w x.2) '' Icc (0 : ℝ) 1)}) := by
      ext ⟨s, t⟩
      simp only [hT, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, Prod.swap_prod_mk]
      rw [and_assoc]
      refine and_congr_right fun hs => and_congr_right fun ht => ?_
      rw [hmin s hs, hmin t ht]
      have key : ∀ (C : Curve), ∀ s ∈ Icc (0 : ℝ) 1, ∀ S : Set Sph,
          (C.run '' Icc 0 s ⊆ S ↔ ∀ r ∈ Icc (0 : ℝ) 1, C.run (min r s) ∈ S) := by
        intro C s hs S
        rw [← hmin s hs, image_image, image_subset_iff]
        rfl
      rw [Subset.antisymm_iff, key A s hs, key B t ht]
    rw [e]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right ((hsub A B).inter ((hsub B A).preimage continuous_swap))
  have hne : T.Nonempty := by
    refine ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [Icc_self, image_singleton, h0]
  obtain ⟨⟨s, t⟩, hm, hmax⟩ := hTc.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨hs, ht, he⟩ := hm
  obtain ⟨u, hu, v, hv, huv⟩ := hbeg
  have hsu : u ≤ s := hmax (show (u, v) ∈ T from ⟨⟨hu.1.le, hu.2⟩, ⟨hv.1.le, hv.2⟩, huv⟩)
  have hs0 : 0 < s := hu.1.trans_le hsu
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne fun h => ?_
    have he' : A.run '' Icc 0 s = B.run '' Icc 0 t := he
    have h1 : A.run s ∈ B.run '' Icc 0 t := he' ▸ mem_image_of_mem _ (right_mem_Icc.2 hs.1)
    change (0 : ℝ) = t at h
    rw [← h, Icc_self, image_singleton, mem_singleton_iff, ← h0] at h1
    exact hs0.ne' (hA hs ⟨le_rfl, zero_le_one⟩ h1)
  rcases hs.2.eq_or_lt with h1 | h1
  · exact Or.inl (prefix_of_image hA hB ⟨ht0, ht.2⟩ (h1 ▸ he) h0)
  rcases ht.2.eq_or_lt with h2 | h2
  · exact Or.inr (prefix_of_image hB hA ⟨hs0, hs.2⟩ (h2 ▸ he.symm) h0.symm)
  have hst := finish_eq hA hB le_rfl hs.1 hs.2 le_rfl ht.1 ht.2 he h0
  obtain ⟨u', hu', v', hv', h'⟩ := hgo s ⟨hs0, h1⟩ t ⟨ht0, h2⟩ hst he
  have hmem : (u', v') ∈ T := by
    refine ⟨⟨hs.1.trans hu'.1.le, hu'.2⟩, ⟨ht.1.trans hv'.1.le, hv'.2⟩, ?_⟩
    show A.run '' Icc 0 u' = B.run '' Icc 0 v'
    rw [image_split A.run hs.1 hu'.1.le, image_split B.run ht.1 hv'.1.le, he, h']
  exact absurd (show u' ≤ s from hmax hmem) (not_le.2 hu'.1)

/-- Two curves which run along a common arc up to a common point go on together. -/
def NoBranch (C D : Curve) :=
  ∀ p0 p q0 q : ℝ, 0 ≤ p0 → p0 < p → p < 1 → 0 ≤ q0 → q0 < q → q < 1 →
    C.run '' Icc p0 p = D.run '' Icc q0 q → C.run p0 = D.run q0 →
    ∃ u ∈ Ioc p 1, ∃ v ∈ Ioc q 1, C.run '' Icc p u = D.run '' Icc q v

/-- An arc of a simple curve which is a piece of a simple curve, with the change of time. -/
theorem piece_change {A R : Curve} (hA : A.Simple) (hR : R.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : (A.part a b).subarc R) :
    ∃ p q : ℝ, 0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ R.run p = A.run a ∧
      ∃ g : ℝ → ℝ, g a = p ∧ g b = q ∧ ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧
      MapsTo g (Icc a b) (Icc p q) ∧ (∀ x ∈ Icc a b, R.run (g x) = A.run x) ∧
      ∀ x ∈ Icc a b, A.run '' Icc a x = R.run '' Icc p (g x) := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hq1 : q ≤ 1 := hq.2
  have htr : A.run '' Icc a b = R.run '' Icc p q := by
    rw [← N15_1.trace_part A ha hab.le hb, ← e, N15_1.trace_part R hp.1 hq.1 hq1]
  have hst : R.run p = A.run a := by
    have h1 := congrArg Curve.start e
    rwa [N1_1J.part_start, N1_1J.part_start] at h1
  have hpq : p < q := by
    refine hq.1.lt_of_ne fun h => ?_
    have h1 : A.run b ∈ R.run '' Icc p q := htr ▸ mem_image_of_mem _ (right_mem_Icc.2 hab.le)
    rw [← h, Icc_self, image_singleton, mem_singleton_iff, hst] at h1
    exact hab.ne' (hA ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h1)
  exact ⟨p, q, hp.1, hpq, hq1, hst, arc_change hA hR ha hab.le hb hp.1 hq.1 hq1 htr hst.symm⟩

/-- Two curves whose first arcs are pieces of two members which begin together, also begin together. -/
theorem beg_of_pieces {A B R S : Curve} (hA : A.Simple) (hB : B.Simple) (hR : R.Simple) (hS : S.Simple)
    {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (hpA : (A.part 0 a).subarc R)
    (hpB : (B.part 0 b).subarc S) (hR0 : R.run 0 = A.run 0) (hS0 : S.run 0 = B.run 0) (h0 : A.run 0 = B.run 0)
    (hbeg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, R.run '' Icc 0 u = S.run '' Icc 0 v) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, A.run '' Icc 0 u = B.run '' Icc 0 v := by
  obtain ⟨p, q, hp, hpq, hq, hst, g, hg0, hgb, hgc, hgm, hgmap, _, hgim⟩ :=
    piece_change hA hR le_rfl ha.1 ha.2 hpA
  obtain ⟨p', q', hp', hpq', hq', hst', g', hg0', hgb', hgc', hgm', hgmap', _, hgim'⟩ :=
    piece_change hB hS le_rfl hb.1 hb.2 hpB
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp0 : p = 0 := hR ⟨hp, hpq.le.trans hq⟩ h01 (hst.trans hR0.symm)
  have hp0' : p' = 0 := hS ⟨hp', hpq'.le.trans hq'⟩ h01 (hst'.trans hS0.symm)
  subst hp0 hp0'
  obtain ⟨u, hu, v, hv, huv⟩ := hbeg
  obtain ⟨τ, hτ0, _, hτc, hτm, hτmap, _, hτim⟩ :=
    arc_change hR hS le_rfl hu.1.le hu.2 le_rfl hv.1.le hv.2 huv (hR0.trans (h0.trans hS0.symm))
  set w := min u q with hw
  have hw0 : 0 < w := lt_min hu.1 hpq
  have hwI : w ∈ Icc (0 : ℝ) u := ⟨hw0.le, min_le_left _ _⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) u := ⟨le_rfl, hu.1.le⟩
  have hτw : 0 < τ w := hτ0 ▸ hτm h0I hwI hw0
  set m := min (τ w) q' with hm
  have hm0 : 0 < m := lt_min hτw hpq'
  have himg : τ '' Icc 0 w = Icc 0 (τ w) := by
    have hsub : Icc (0 : ℝ) w ⊆ Icc 0 u := Icc_subset_Icc_right hwI.2
    have h := (hτc.mono hsub).image_Icc_of_monotoneOn hw0.le (hτm.monotoneOn.mono hsub)
    rwa [hτ0] at h
  have hmem : m ∈ τ '' Icc 0 w := himg ▸ ⟨hm0.le, min_le_left _ _⟩
  obtain ⟨x, hx, ex⟩ := hmem
  have hx0 : 0 < x := by
    refine hx.1.lt_of_ne fun h => ?_
    rw [← h, hτ0] at ex
    exact hm0.ne ex
  have hfin : R.run '' Icc 0 x = S.run '' Icc 0 m := ex ▸ hτim x ⟨hx.1, hx.2.trans hwI.2⟩
  have hgimg : g '' Icc 0 a = Icc 0 q := by
    have h := hgc.image_Icc_of_monotoneOn ha.1.le hgm.monotoneOn
    rwa [hg0, hgb] at h
  have hgimg' : g' '' Icc 0 b = Icc 0 q' := by
    have h := hgc'.image_Icc_of_monotoneOn hb.1.le hgm'.monotoneOn
    rwa [hg0', hgb'] at h
  have hxq : x ∈ g '' Icc 0 a := hgimg ▸ ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  have hmq : m ∈ g' '' Icc 0 b := hgimg' ▸ ⟨hm0.le, min_le_right _ _⟩
  obtain ⟨x1, hx1, ex1⟩ := hxq
  obtain ⟨y1, hy1, ey1⟩ := hmq
  have hx10 : 0 < x1 := hx1.1.lt_of_ne fun h => by rw [← h, hg0] at ex1; exact hx0.ne ex1
  have hy10 : 0 < y1 := hy1.1.lt_of_ne fun h => by rw [← h, hg0'] at ey1; exact hm0.ne ey1
  refine ⟨x1, ⟨hx10, hx1.2.trans ha.2⟩, y1, ⟨hy10, hy1.2.trans hb.2⟩, ?_⟩
  rw [hgim x1 hx1, hgim' y1 hy1, ex1, ey1, hfin]

/-- **Nesting from pieces.** `A` and `B` run along arcs of the family `R`. The predicate `Q` says which members may be
used at a point, and two members usable at one point do not branch. -/
theorem nested_of_pieces {ι : Type*} (R : ι → Curve) (Q : Sph → ι → Prop) {A B : Curve} (hA : A.Simple)
    (hB : B.Simple) (h0 : A.run 0 = B.run 0)
    (hbeg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, A.run '' Icc 0 u = B.run '' Icc 0 v)
    (hAR : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ i a b, 0 ≤ a ∧ a < s ∧ s < b ∧ b ≤ 1 ∧ Q (A.run s) i ∧ (R i).Simple ∧
      (A.part a b).subarc (R i))
    (hBR : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ i a b, 0 ≤ a ∧ a < s ∧ s < b ∧ b ≤ 1 ∧ Q (B.run s) i ∧ (R i).Simple ∧
      (B.part a b).subarc (R i))
    (hnb : ∀ x i j, Q x i → Q x j → (R i).Simple → (R j).Simple → NoBranch (R i) (R j)) :
    A.Prefix B ∨ B.Prefix A := by
  refine prefix_or_prefix hA hB h0 hbeg fun s hs t ht hst he => ?_
  obtain ⟨i, a, b, ha, has, hsb, hb, hQi, hRi, hpA⟩ := hAR s hs
  obtain ⟨j, a', b', ha', hat, htb, hb', hQj, hRj, hpB⟩ := hBR t ht
  obtain ⟨p, q, hp, _, hq, _, g, _, hgb, hgc, hgm, hgmap, hgR, hgim⟩ :=
    piece_change hA hRi ha (has.trans hsb) hb hpA
  obtain ⟨p', q', hp', _, hq', _, g', _, hgb', hgc', hgm', hgmap', hgR', hgim'⟩ :=
    piece_change hB hRj ha' (hat.trans htb) hb' hpB
  -- the change of time between the common initial arcs
  obtain ⟨σ, _, hσt, _, hσm, hσmap, hσB, hσim⟩ :=
    arc_change hA hB le_rfl hs.1.le hs.2.le le_rfl ht.1.le ht.2.le he h0
  -- a time `x` before `s` with `x` in the piece of `A` and `σ x` in the piece of `B`
  obtain ⟨y0, hy0, hy0t⟩ := exists_between (max_lt hat ht.1)
  have hy0' : B.run y0 ∈ A.run '' Icc 0 s :=
    he.symm ▸ mem_image_of_mem _ ⟨(le_max_right a' 0).trans hy0.le, hy0t.le⟩
  obtain ⟨x1, hx1, ex1⟩ := hy0'
  have hσx1 : σ x1 = y0 :=
    hB ⟨(hσmap hx1).1, (hσmap hx1).2.trans ht.2.le⟩
      ⟨(le_max_right a' 0).trans hy0.le, hy0t.le.trans ht.2.le⟩ (by rw [hσB x1 hx1, ex1])
  have hx1s : x1 < s := by
    refine hx1.2.lt_of_ne fun h => ?_
    rw [h, hσt] at hσx1
    exact hy0t.ne' hσx1
  obtain ⟨x, hx, hxs⟩ := exists_between (max_lt hx1s has)
  have hx0 : 0 ≤ x := hx1.1.trans ((le_max_left _ _).trans hx.le)
  have hxa : a ≤ x := (le_max_right _ _).trans hx.le
  have hxI : x ∈ Icc (0 : ℝ) s := ⟨hx0, hxs.le⟩
  have hsI : s ∈ Icc (0 : ℝ) s := ⟨hs.1.le, le_rfl⟩
  have hσx : y0 < σ x := hσx1 ▸ hσm hx1 hxI ((le_max_left _ _).trans_lt hx)
  have hσxa : a' ≤ σ x := (le_max_left a' 0).trans (hy0.le.trans hσx.le)
  have hσxt : σ x < t := hσt ▸ hσm hxI hsI hxs
  have hσx0 : 0 ≤ σ x := (hσmap hxI).1
  -- the arcs from `x` to `s`
  have hcommon : A.run '' Icc x s = B.run '' Icc (σ x) t := by
    have h := arc_change hA hB hx0 hxs.le hs.2.le hσx0 hσxt.le ht.2.le
    have key : A.run '' Icc x s = B.run '' Icc (σ x) t := by
      apply Set.eq_of_subset_of_subset
      · rintro _ ⟨y, hy, rfl⟩
        have hy' : y ∈ Icc (0 : ℝ) s := ⟨hx0.trans hy.1, hy.2⟩
        exact ⟨σ y, ⟨hσm.monotoneOn hxI hy' hy.1, (hσmap hy').2⟩, hσB y hy'⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : B.run z ∈ A.run '' Icc 0 s := he.symm ▸ mem_image_of_mem _ ⟨hσx0.trans hz.1, hz.2⟩
        obtain ⟨y, hy, ey⟩ := hz'
        have hσy : σ y = z :=
          hB ⟨(hσmap hy).1, (hσmap hy).2.trans ht.2.le⟩ ⟨hσx0.trans hz.1, hz.2.trans ht.2.le⟩
            (by rw [hσB y hy, ey])
        refine ⟨y, ⟨?_, hy.2⟩, ey⟩
        by_contra hyx
        have := hσm hy hxI (not_le.1 hyx)
        rw [hσy] at this
        exact absurd hz.1 (not_le.2 this)
    exact key
  have hxmem : x ∈ Icc a b := ⟨hxa, hxs.le.trans hsb.le⟩
  have hsmem : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  have hσxmem : σ x ∈ Icc a' b' := ⟨hσxa, hσxt.le.trans htb.le⟩
  have htmem : t ∈ Icc a' b' := ⟨hat.le, htb.le⟩
  have hg0 : 0 ≤ g x := hp.trans (hgmap hxmem).1
  have hg0' : 0 ≤ g' (σ x) := hp'.trans (hgmap' hσxmem).1
  have hgxs : g x < g s := hgm hxmem hsmem hxs
  have hgxt : g' (σ x) < g' t := hgm' hσxmem htmem hσxt
  have hbmem : b ∈ Icc a b := ⟨(has.trans hsb).le, le_rfl⟩
  have hbmem' : b' ∈ Icc a' b' := ⟨(hat.trans htb).le, le_rfl⟩
  have hgsq : g s < q := hgb ▸ hgm hsmem hbmem hsb
  have hgtq : g' t < q' := hgb' ▸ hgm' htmem hbmem' htb
  -- images of the arcs from `x` in the members of the family
  have harc : ∀ {C S : Curve} {c d : ℝ} {k : ℝ → ℝ}, StrictMonoOn k (Icc c d) → ContinuousOn k (Icc c d) →
      (∀ z ∈ Icc c d, S.run (k z) = C.run z) → ∀ z w : ℝ, z ∈ Icc c d → w ∈ Icc c d → z ≤ w →
      C.run '' Icc z w = S.run '' Icc (k z) (k w) := by
    intro C S c d k hkm hkc hkR z w hz hw hzw
    have hsub : Icc z w ⊆ Icc c d := Icc_subset_Icc hz.1 hw.2
    rw [← (hkc.mono hsub).image_Icc_of_monotoneOn hzw (hkm.monotoneOn.mono hsub), image_image]
    exact image_congr fun y hy => (hkR y (hsub hy)).symm
  have e1 : (R i).run '' Icc (g x) (g s) = (R j).run '' Icc (g' (σ x)) (g' t) := by
    rw [← harc hgm hgc hgR x s hxmem hsmem hxs.le, ← harc hgm' hgc' hgR' (σ x) t hσxmem htmem hσxt.le, hcommon]
  have e0 : (R i).run (g x) = (R j).run (g' (σ x)) := by
    rw [hgR x hxmem, hgR' (σ x) hσxmem, hσB x hxI]
  obtain ⟨u, hu, v, hv, huv⟩ := hnb (A.run s) i j hQi (hst ▸ hQj) hRi hRj _ _ _ _ hg0 hgxs (hgsq.trans_le hq) hg0' hgxt
    (hgtq.trans_le hq') e1 e0
  have hend : (R i).run (g s) = (R j).run (g' t) := by rw [hgR s hsmem, hgR' t htmem, hst]
  -- shorten until both arcs lie in the pieces
  obtain ⟨τ, _, _, hτc, hτm, hτmap, _, hτim⟩ :=
    arc_change hRi hRj (hp.trans (hgmap hsmem).1) hu.1.le hu.2 (hp'.trans (hgmap' htmem).1) hv.1.le hv.2 huv hend
  set u1 := min u q with hu1
  have hu1s : g s < u1 := lt_min hu.1 hgsq
  have hu1I : u1 ∈ Icc (g s) u := ⟨hu1s.le, min_le_left _ _⟩
  have hsI' : g s ∈ Icc (g s) u := left_mem_Icc.2 hu.1.le
  have hτs : τ (g s) = g' t := by
    obtain ⟨τ', h1, _⟩ := arc_change hRi hRj (hp.trans (hgmap hsmem).1) hu.1.le hu.2
      (hp'.trans (hgmap' htmem).1) hv.1.le hv.2 huv hend
    have h2 := hτim (g s) hsI'
    rw [Icc_self, image_singleton] at h2
    have h3 : (R j).run (τ (g s)) ∈ ({(R i).run (g s)} : Set Sph) :=
      h2 ▸ mem_image_of_mem _ (right_mem_Icc.2 (hτmap hsI').1)
    rw [mem_singleton_iff, hend] at h3
    have h4 := hτmap hsI'
    exact hRj ⟨(hp'.trans (hgmap' htmem).1).trans h4.1, h4.2.trans hv.2⟩
      ⟨hp'.trans (hgmap' htmem).1, hv.1.le.trans hv.2⟩ h3
  have hτu1 : g' t < τ u1 := hτs ▸ hτm hsI' hu1I hu1s
  set v1 := min (τ u1) q' with hv1
  have hv1t : g' t < v1 := lt_min hτu1 hgtq
  have hτimg : τ '' Icc (g s) u1 = Icc (g' t) (τ u1) := by
    rw [← hτs]
    exact (hτc.mono (Icc_subset_Icc_right hu1I.2)).image_Icc_of_monotoneOn hu1s.le
      (hτm.monotoneOn.mono (Icc_subset_Icc_right hu1I.2))
  have hv1mem : v1 ∈ τ '' Icc (g s) u1 := hτimg ▸ ⟨hv1t.le, min_le_left _ _⟩
  obtain ⟨u2, hu2, eu2⟩ := hv1mem
  have hu2I : u2 ∈ Icc (g s) u := ⟨hu2.1, hu2.2.trans hu1I.2⟩
  have hu2s : g s < u2 := by
    refine hu2.1.lt_of_ne fun h => ?_
    rw [← h, hτs] at eu2
    exact hv1t.ne eu2
  have hfin : (R i).run '' Icc (g s) u2 = (R j).run '' Icc (g' t) v1 := eu2 ▸ hτim u2 hu2I
  -- pull back to `A` and `B`
  have hgimg : g '' Icc s b = Icc (g s) q := by
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left has.le
    rw [← hgb]
    exact (hgc.mono hsub).image_Icc_of_monotoneOn hsb.le (hgm.monotoneOn.mono hsub)
  have hgimg' : g' '' Icc t b' = Icc (g' t) q' := by
    have hsub : Icc t b' ⊆ Icc a' b' := Icc_subset_Icc_left hat.le
    rw [← hgb']
    exact (hgc'.mono hsub).image_Icc_of_monotoneOn htb.le (hgm'.monotoneOn.mono hsub)
  have hu2q : u2 ∈ g '' Icc s b := hgimg ▸ ⟨hu2.1, hu2.2.trans (min_le_right _ _)⟩
  have hv1q : v1 ∈ g' '' Icc t b' := hgimg' ▸ ⟨hv1t.le, min_le_right _ _⟩
  obtain ⟨x2, hx2, ex2⟩ := hu2q
  obtain ⟨y2, hy2, ey2⟩ := hv1q
  have hx2s : s < x2 := hx2.1.lt_of_ne fun h => by rw [← h] at ex2; exact hu2s.ne ex2
  have hy2t : t < y2 := hy2.1.lt_of_ne fun h => by rw [← h] at ey2; exact hv1t.ne ey2
  refine ⟨x2, ⟨hx2s, hx2.2.trans hb⟩, y2, ⟨hy2t, hy2.2.trans hb'⟩, ?_⟩
  rw [harc hgm hgc hgR s x2 hsmem ⟨has.le.trans hx2.1, hx2.2⟩ hx2.1,
    harc hgm' hgc' hgR' t y2 htmem ⟨hat.le.trans hy2.1, hy2.2⟩ hy2.1, ex2, ey2, hfin]

/-- Of two nested curves, the longer one first meets a set at its end only if they are equal, when the shorter one
ends in the set. -/
theorem eq_of_prefix_of_firstTime {A B : Curve} {S : Set Sph} (hf : A.finish ∈ S) (hB : B.firstTime S = 1)
    (h : A.Prefix B) : A = B := by
  obtain ⟨t, ht, e⟩ := h
  have h1 : B.run t ∈ S := by
    have h2 := congrArg Curve.finish e
    rw [N1_1J.part_finish] at h2
    rwa [h2]
  have h3 : B.firstTime S ≤ t := by
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, h1⟩)
    rintro x (rfl | hx)
    exacts [zero_le_one, hx.1.1]
  rw [← e, le_antisymm ht.2 (hB ▸ h3), part_one]

end IGBlueprint.Lib.N79_1Nest
