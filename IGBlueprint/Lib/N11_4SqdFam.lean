import IGBlueprint.Lib.N11_4SqdRed
import IGBlueprint.Lib.N11_4SqdWrd
import IGBlueprint.Lib.N11_4RfcLus
import IGBlueprint.Lib.N34_4Reading

/-! # Node 11.4, the middle of a walk: `FamStep`

`famStep`: **shut gates of a Borel family are a Borel family.** The lift `L` of the gate is measurable (Lusin and Souslin). The core of the old chord and the
chart `h` of the new chord in the chart of the old one are charts of parts which one arc cuts off the half plane, with a point over the unit circle, so they
are measurable (`exists_chart`). The word of the new chord is read off `h` and the word of the old one (`Top.read_line`, `Top.read_end`, `meas_word`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Rgd (ChordFam)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A measurable map on a part of a space, with a second variable, extends to the whole space. -/
theorem ext_sub {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {V : Set Z} {f : V × Y → Sph} (hf : Measurable f) :
    ∃ G : Z × Y → Sph, Measurable G ∧ ∀ (q : V) (y : Y), G (q, y) = f (q, y) := by
  have : StandardBorelSpace Sph := N34_4.sph_standard
  have : Nonempty Sph := ⟨pole⟩
  let i : V × Y → Z × Y := fun p => (p.1.1, p.2)
  have e : (inferInstance : MeasurableSpace (V × Y)) = MeasurableSpace.comap i inferInstance := by
    show MeasurableSpace.prod (MeasurableSpace.comap _ _) _ = MeasurableSpace.comap _ (MeasurableSpace.prod _ _)
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  have hf' : Measurable[MeasurableSpace.comap i inferInstance] f := by rw [← e]; exact hf
  obtain ⟨G, mG, hG⟩ := hf'.exists_eq_measurable_comp
  exact ⟨G, mG, fun q y => (congrFun hG (q, y)).symm⟩

/-- "The point lies on the picture of a compact set" is a measurable condition. -/
theorem meas_hit {X : Type} [MeasurableSpace X] {T : Set ℂ} (hT : IsCompact T) (hne : T.Nonempty) {γ : X → ℂ → Sph} (h : ∀ x, ContinuousOn (γ x) T)
    (hm : ∀ p ∈ T, Measurable fun x => γ x p) {a : X → Sph} (ha : Measurable a) : MeasurableSet {x | a x ∈ γ x '' T} := by
  have : Nonempty T := hne.to_subtype
  let d : ℕ → T := denseSeq T
  have e : {x | a x ∈ γ x '' T} = ⋂ n : ℕ, ⋃ k : ℕ, {x | dist (γ x (d k)) (a x) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hc : Continuous fun y : T => γ x y := (h x).domRestrict
    constructor
    · rintro ⟨w, hw, e⟩ n
      obtain ⟨k, hk⟩ := (denseRange_denseSeq T).exists_mem_open ((Metric.isOpen_ball (x := a x) (ε := 1 / ((n : ℝ) + 1))).preimage hc)
        ⟨⟨w, hw⟩, by show γ x w ∈ Metric.ball (a x) (1 / ((n : ℝ) + 1)); rw [e]; exact Metric.mem_ball_self (by positivity)⟩
      exact ⟨k, hk⟩
    · intro hx
      have hcl : IsClosed (γ x '' T) := (hT.image_of_continuousOn (h x)).isClosed
      rw [← hcl.closure_eq]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨k, hk⟩ := hx n
      exact ⟨_, ⟨_, (d k).2, rfl⟩, by rw [dist_comm]; exact hk.trans hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => measurableSet_lt ((hm _ (d k).2).dist ha) measurable_const

/-- **A point of the half plane is measurable if its image under the chart of the family is.** -/
theorem meas_lift {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {d : Z → ChordData} (hF : ChordFam V d) {a p : V → Sph} (hp : Measurable p)
    (ha : ∀ q, a q ∈ half) (h : ∀ q : V, (d q).f (a q) = p q) : Measurable a := by
  have : StandardBorelSpace Sph := N34_4.sph_standard
  obtain ⟨f, mf, hf⟩ := hF.chart
  refine N11_4Rfc.meas_graph hF.ana (R := {x : V × Sph | x.2 ∈ half ∧ f (x.1, x.2) = p x.1}) (MeasurableSet.ana ?_) fun z y => ?_
  · refine (measurable_snd N17_2Far.isOpen_half.measurableSet).inter (measurableSet_eq_fun ?_ (hp.comp measurable_fst))
    exact mf.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  · constructor
    · rintro ⟨h1, h2⟩
      refine (hF.good z z.2).2.1.1.2.2.1.injOn h1 (ha z) ?_
      rw [h z, ← h2]
      exact hf z z.2 (subset_closure h1)
    · rintro rfl
      refine ⟨ha z, ?_⟩
      show f (z, a z) = p z
      rw [← h z]
      exact (hf z z.2 (subset_closure (ha z))).symm

/-- A half of the end of the gate, closed. -/
def shut4 (b : Bool) : Set ℂ := (fun y : ℝ => (⟨4, y⟩ : ℂ)) '' (if b then Icc (1/2) 1 else Icc 0 (1/2))

theorem shut4_compact (b : Bool) : IsCompact (shut4 b) := by
  have : Continuous fun y : ℝ => (⟨4, y⟩ : ℂ) := by
    have e : (fun y : ℝ => (⟨4, y⟩ : ℂ)) = fun y : ℝ => (4 : ℂ) + (y : ℂ) * Complex.I := funext fun y => Complex.ext (by simp) (by simp)
    rw [e]; fun_prop
  cases b
  · exact isCompact_Icc.image this
  · exact isCompact_Icc.image this

theorem shut4_ne (b : Bool) : (shut4 b).Nonempty := by
  cases b
  · exact ⟨_, 0, by norm_num, rfl⟩
  · exact ⟨_, 1, by norm_num, rfl⟩

theorem shut4_fin (b : Bool) : shut4 b ⊆ fin := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨⟨by norm_num, ?_⟩, rfl⟩
  cases b
  · have hy : y ∈ Icc (0 : ℝ) (1/2) := hy
    exact ⟨hy.1, by show y ≤ 1; linarith [hy.2]⟩
  · have hy : y ∈ Icc (1/2 : ℝ) 1 := hy
    exact ⟨by show 0 ≤ y; linarith [hy.1], hy.2⟩

/-- Off the points which are left out the closed half is the open one. -/
theorem shut4_half {L : ℂ → Sph} {u : Sph} (hb : ∀ i, u ≠ bad L i) {b : Bool} (h : u ∈ L '' shut4 b) : ∃ p ∈ half4 b, u = L p := by
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := h
  have h0 : y ≠ 0 := by rintro rfl; exact hb 2 rfl
  have h1 : y ≠ 1 := by rintro rfl; exact hb 3 rfl
  have h2 : y ≠ 1/2 := by rintro rfl; exact hb 4 rfl
  refine ⟨_, ⟨rfl, ?_⟩, rfl⟩
  cases b
  · have hy : y ∈ Icc (0 : ℝ) (1/2) := hy
    exact (⟨lt_of_le_of_ne hy.1 h0.symm, lt_of_le_of_ne hy.2 h2⟩ : y ∈ Ioo (0 : ℝ) (1/2))
  · have hy : y ∈ Icc (1/2 : ℝ) 1 := hy
    exact (⟨lt_of_le_of_ne hy.1 h2.symm, lt_of_le_of_ne hy.2 h1⟩ : y ∈ Ioo (1/2 : ℝ) 1)

theorem fin_cases {p : ℂ} (hp : p ∈ fin) : p ∈ shut4 false ∨ p ∈ shut4 true := by
  have e : p = ⟨4, p.im⟩ := Complex.ext hp.2 rfl
  rcases le_total p.im (1/2) with h | h
  · exact Or.inl ⟨p.im, ⟨hp.1.2.1, h⟩, e.symm⟩
  · exact Or.inr ⟨p.im, ⟨h, hp.1.2.2⟩, e.symm⟩

section
variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {E : Z → Comparison 1} {g : Z × ℂ → Sph} {far : Bool} {N : ℕ} {B δ : ℝ}
  (hF : ChordFam V (fun q => (E q).before.d)) (mg : Measurable g) (hv : ∀ q ∈ V, Comparison.validW (E q) N B δ) (hs : ∀ q ∈ V, Shut far δ (fun p => g (q, p)) (E q))
  {L : V → ℂ → Sph} (hL : ∀ q : V, Low (E q) (fun p => g (q, p)) (L q))
include hF mg hL

theorem meas_low : ∀ p ∈ long, Measurable fun q => L q p := by
  have h1 : ∀ p ∈ Inn, Measurable fun q => L q p := fun p hp =>
    meas_lift hF (p := fun q : V => g (q, p)) (mg.comp (measurable_subtype_coe.prodMk measurable_const)) (fun q => (hL q).maps hp) fun q => (hL q).pic hp.1
  intro p hp
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (long_sub_closure hp)
  refine measurable_of_tendsto_metrizable (fun n => h1 _ (rect_inn (hx n))) (tendsto_pi_nhds.2 fun q => ?_)
  exact (((hL q).cont p hp).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => rect_sub_long (hx n)⟩)

include hv hs

/-- **The core of the old chord is measurable.** -/
theorem meas_core (hc : ∀ q ∈ V, Canon far (fun p => g (q, p)) (E q)) :
    ∃ Φ : V × Sph → Sph, Measurable Φ ∧ ∀ q : V, EqOn (fun y => Φ (q, y)) (E q).before.core (closure half) := by
  have mL := meas_low hF mg hL
  have l1 : (⟨-1, 1/2⟩ : ℂ) ∈ Inn := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_chart mid_compact (γ := L) (fun q => (hL q).cont.mono N11_4Scw.trans_long) (fun p hp => mL p (N11_4Scw.trans_long hp))
    (mL _ l1.1) (measurable_const (a := pt 0)) (c := fun q => if far then L q rCenter else pole)
    (by cases far <;> simp only [ite_true, Bool.false_eq_true, ite_false]; exacts [measurable_const, mL _ (rect_sub_long N11_4Scw.rCenter_rect)]) fun q => (hL q).maps l1
  refine ⟨Φ, mΦ, fun q => ?_⟩
  obtain ⟨-, -, -, i0, z0, x0⟩ := core_facts (hv q q.2) false
  have p0 : (E q).before.core pole = if far then L q rCenter else pole := by
    cases hf : far
    · exact ((hs q q.2).goal hf).1
    · exact ((hc q q.2).tip hf false).trans ((hL q).gate (hv q q.2) (hs q q.2) (N11_4Tfr.rect_sub N11_4Scw.rCenter_rect))
  have e := (hL q).common_eq (hv q q.2) (hs q q.2)
  have x0 : Extended (E q).before.core half (E q).before.common := x0
  have a1 : LocalAt (E q).before.common (pt 0) := z0 ▸ localAt_of_unique x0 zero_cl fun u hu k => i0 hu zero_cl k
  have a2 : LocalAt (E q).before.common (if far then L q rCenter else pole) := p0 ▸ localAt_of_unique x0 pole_cl fun u hu k => i0 hu pole_cl k
  rw [e] at x0 a1 a2
  exact hΦ q _ x0 z0 p0 ((hL q).unit (hv q q.2) (hs q q.2) (hc q q.2)) a1 a2

/-- **The new chart in the old one is measurable.** -/
theorem meas_top (hc : ∀ q ∈ V, Canon far (fun p => g (q, p)) (E q)) {h : V → SphereMap} (hT : ∀ q : V, Top (E q) (L q) (h q)) :
    ∃ Φ : V × Sph → Sph, Measurable Φ ∧ ∀ q : V, EqOn (fun y => Φ (q, y)) (h q) (closure half) := by
  have mL := meas_low hF mg hL
  have l1 : (⟨4, 1/2⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_chart fin_compact (γ := L) (fun q => (hL q).cont.mono fin_long) (fun p hp => mL p (fin_long hp))
    (mL _ (rect_sub_long N11_4Scw.rCenter_rect)) (measurable_const (a := pt 0)) (c := fun q => if far then L q ⟨4, 1/2⟩ else pole)
    (by cases far <;> simp only [ite_true, Bool.false_eq_true, ite_false]; exacts [measurable_const, mL _ l1]) fun q => (hL q).maps (rect_inn N11_4Scw.rCenter_rect)
  refine ⟨Φ, mΦ, fun q => ?_⟩
  have z0 := (hT q).zero (hv q q.2)
  have p0 : h q pole = if far then L q ⟨4, 1/2⟩ else pole := by
    cases hf : far
    · exact (hT q).near (hv q q.2) (hs q q.2) hf
    · exact (hT q).away (hv q q.2) (hs q q.2) (hL q) hf
  have e := (hL q).cut_eq (hv q q.2) (hs q q.2)
  have x0 := (hT q).ext
  have a1 := (hL q).cut_local (hv q q.2) (hs q q.2) ((hT q).closed zero_cl)
  have a2 := (hL q).cut_local (hv q q.2) (hs q q.2) ((hT q).closed pole_cl)
  rw [z0] at a1
  rw [p0] at a2
  rw [e] at x0 a1 a2
  exact hΦ q _ x0 z0 p0 ((hT q).unit (hv q q.2) (hs q q.2) (hL q) (hc q q.2)) a1 a2

/-- **The word of the new chord is measurable.** -/
theorem meas_alt (hc : ∀ q ∈ V, Canon far (fun p => g (q, p)) (E q)) {h : V → SphereMap} (hT : ∀ q : V, Top (E q) (L q) (h q)) {Φ : V × Sph → Sph}
    (mΦ : Measurable Φ) (hΦ : ∀ q : V, EqOn (fun y => Φ (q, y)) (h q) (closure half)) : Measurable fun q : V => (E q).alt.d.w := by
  have mL := meas_low hF mg hL
  obtain ⟨v₀, mv, hw⟩ := hF.word
  let X : Side → ℚ → Sph := fun s r => realPt (s.sign * r)
  have hX : ∀ s r, X s r ∈ closure half := fun s r => N2_9.realPt_mem_closure_half _
  have mX : ∀ s r, Measurable fun q => Φ (q, X s r) := fun s r => mΦ.comp (measurable_id.prodMk measurable_const)
  have eX : ∀ (q : V) s r, Φ (q, X s r) = h q (X s r) := fun q s r => hΦ q (hX s r)
  have mb : ∀ i, Measurable fun q => bad (L q) i := by
    have c : ∀ x y : ℝ, |x| ≤ 4 → y ∈ Icc (0 : ℝ) 1 → Measurable fun q => L q ⟨x, y⟩ := fun x y h1 h2 => mL _ ⟨h1, h2⟩
    intro i
    fin_cases i
    · exact c (-4) 0 (by norm_num) (by norm_num)
    · exact c (-4) 1 (by norm_num) (by norm_num)
    · exact c 4 0 (by norm_num) (by norm_num)
    · exact c 4 1 (by norm_num) (by norm_num)
    · exact c 4 (1/2) (by norm_num) (by norm_num)
    · exact measurable_const
  let c₀ : Side → (V → Sph) → V → ℝ := fun s a q => (v₀ q).cum s |(value (a q)).re|
  have mc : ∀ s a, Measurable a → Measurable (c₀ s a) := fun s a ha =>
    (N7_3Fin.measurable_cum s).comp ((mv.comp measurable_subtype_coe).prodMk (Complex.measurable_re.comp (N11_4BorelChart.measurable_value.comp ha)).abs)
  have mfoot : ∀ b, Measurable fun q => L q (foot b) := fun b => mL _ (bend_long b (foot_bend b))
  have mS : ∀ s r b, MeasurableSet {q : V | Φ (q, X s r) ∈ L q '' shut4 b} := fun s r b =>
    meas_hit (shut4_compact b) (shut4_ne b) (fun q => (hL q).cont.mono ((shut4_fin b).trans fin_long)) (fun p hp => mL p (fin_long (shut4_fin b hp))) (mX s r)
  refine meas_word (w := fun q : V => (E q).alt.d.w) (fun q => fine_of (hc q q.2).word ((hv q q.2).2.2.2.1 true).1.1.1)
    (M := fun s r => {q | ∀ i, Φ (q, X s r) ≠ bad (L q) i})
    (C := fun s r q => if Φ (q, X s r) ∈ L q '' shut4 false then c₀ s (fun q => L q (foot false)) q else
      if Φ (q, X s r) ∈ L q '' shut4 true then c₀ s (fun q => L q (foot true)) q else c₀ s (fun q => Φ (q, X s r)) q) (fun s r => ?_) (fun s r => ?_)
    (fun q s => ?_) fun s r q hr hM => ?_
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (mX s r) (mb i)).compl
  · exact Measurable.ite (mS s r false) (mc s _ (mfoot false)) (Measurable.ite (mS s r true) (mc s _ (mfoot true)) (mc s _ (mX s r)))
  · refine Set.Finite.subset (Set.finite_iUnion fun i : Fin 6 => Set.Subsingleton.finite (s := {r : ℚ | Φ (q, X s r) = bad (L q) i}) ?_) fun r hr => ?_
    · intro r hr r' hr'
      have h1 : h q (X s r) = h q (X s r') := by rw [← eX, ← eX]; exact Eq.trans hr (Eq.symm hr')
      have h2 : s.sign * (r : ℝ) = s.sign * r' := realPt_inj ((hT q).inj (hX s r) (hX s r') h1)
      have h3 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
      exact_mod_cast mul_left_cancel₀ h3 h2
    · obtain ⟨-, hr⟩ := hr
      have : ∃ i, Φ (q, X s r) = bad (L q) i := by
        by_contra k; push Not at k; exact hr k
      exact mem_iUnion.2 this
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hx : s.sign * (r : ℝ) ∈ s.ray := by
      show 0 < s.sign * (s.sign * (r : ℝ))
      cases s <;> simpa [Side.sign] using hr'
    have ex : |s.sign * (r : ℝ)| = r := by cases s <;> simp [Side.sign, abs_of_pos hr']
    have hv' := hv q q.2
    have hs' := hs q q.2
    have hb : ∀ i, h q (realPt (s.sign * r)) ≠ bad (L q) i := fun i => by rw [← eX q s r]; exact hM i
    have ew : (E q).before.d.w = v₀ q := hw q q.2
    have fin' : ∀ b, Φ (q, X s r) ∈ L q '' shut4 b → (E q).alt.d.w.cum s r = c₀ s (fun q => L q (foot b)) q := by
      intro b k
      rw [eX] at k
      obtain ⟨p, hp, e⟩ := shut4_half hb k
      obtain ⟨y, -, h1, h2⟩ := (hT q).read_end hv' hs' (hL q) hx hp e
      rw [ex, ew] at h2
      show _ = (v₀ q).cum s |(value (L q (foot b))).re|
      rw [h1]; exact h2
    by_cases k0 : Φ (q, X s r) ∈ L q '' shut4 false
    · simp only [ite_eq_left k0]; exact fin' false k0
    by_cases k1 : Φ (q, X s r) ∈ L q '' shut4 true
    · simp only [ite_eq_right k0, ite_eq_left k1]; exact fin' true k1
    simp only [ite_eq_right k0, ite_eq_right k1]
    obtain ⟨y, -, h1, h2⟩ := (hT q).read_line hv' hs' (hL q) hx hb (by
      rintro ⟨p, hp, e⟩
      rw [eX] at k0 k1
      rcases fin_cases hp with k | k
      · exact k0 ⟨p, k, e⟩
      · exact k1 ⟨p, k, e⟩)
    rw [ex, ew] at h2
    show _ = (v₀ q).cum s |(value (Φ (q, X s r))).re|
    rw [eX, show h q (X s r) = realPt y from h1]; exact h2

end

/-- **`FamStep`.** -/
theorem famStep : FamStep := by
  intro Z _ _ V E g far N B δ _ hF mg H
  have hv := fun q hq => (H q hq).1
  have hs := fun q hq => (H q hq).2.1
  have hc := fun q hq => (H q hq).2.2
  choose L hL using fun q : V => exists_low (hv q q.2) (hs q q.2)
  choose h hT using fun q : V => (hL q).exists_top (hv q q.2) (hs q q.2)
  obtain ⟨Φ₀, m0, e0⟩ := meas_core hF mg hv hs hL hc
  obtain ⟨Φ₁, m1, e1⟩ := meas_top hF mg hv hs hL hc hT
  have mw := meas_alt hF mg hv hs hL hc hT m1 e1
  obtain ⟨v₀, mv, ew⟩ := hF.word
  obtain ⟨f₀, mf, ef⟩ := hF.chart
  have pull : ∀ {Φ : V × Sph → Sph}, Measurable Φ → Measurable fun p : V × Sph => f₀ (p.1, Φ p) := fun hΦ =>
    mf.comp ((measurable_subtype_coe.comp measurable_fst).prodMk hΦ)
  obtain ⟨φ, mφ, eφ⟩ := ext_sub (pull m0)
  obtain ⟨f₁, mf1, ef1⟩ := ext_sub (pull m1)
  obtain ⟨v₁, mv1, ev1⟩ : ∃ v₁ : Z → Word, Measurable v₁ ∧ ∀ q : V, (E q).alt.d.w = v₁ q := by
    have : Nonempty Word := ⟨default⟩
    obtain ⟨G, mG, hG⟩ := Measurable.exists_eq_measurable_comp (f := (Subtype.val : V → Z)) mw
    exact ⟨G, mG, fun q => congrFun hG q⟩
  have hφ : ∀ q (hq : q ∈ V), EqOn ((E q).before.d.f ∘ (E q).before.core) (fun p => φ (q, p)) (closure half) := fun q hq u hu => by
    have k := e0 ⟨q, hq⟩ hu
    have n := (core_facts (hv q hq) false).2.2.1 hu
    show (E q).before.d.f ((E q).before.core u) = φ (q, u)
    rw [eφ ⟨q, hq⟩ u, show Φ₀ (⟨q, hq⟩, u) = _ from k]
    exact ef q hq n
  refine ⟨⟨fun t => if t then v₁ else v₀, fun t => ?_, fun q hq t => ?_⟩, ⟨fun t => if t then f₁ else f₀, fun t => ?_, fun q hq t => ?_⟩, ⟨φ, mφ, fun q hq t => ?_⟩,
    ⟨fun _ => g, fun _ => mg, fun q hq t i => ?_⟩⟩
  · cases t
    · exact mv
    · exact mv1
  · cases t
    · exact ew q hq
    · exact ev1 ⟨q, hq⟩
  · cases t
    · exact mf
    · exact mf1
  · cases t
    · exact ef q hq
    · intro u hu
      show (E q).alt.d.f u = f₁ (q, u)
      have hT' := hT ⟨q, hq⟩
      rw [ef1 ⟨q, hq⟩ u, show Φ₁ (⟨q, hq⟩, u) = _ from e1 ⟨q, hq⟩ hu, ← hT'.pic hu]
      exact ef q hq (closure_mono ((hL ⟨q, hq⟩).cut_half (hv q hq) (hs q hq)) (hT'.closed hu))
  · cases t
    · exact hφ q hq
    · exact fun u hu => ((hv q hq).2.2.1.1 hu).symm.trans (hφ q hq hu)
  · rw [Subsingleton.elim i 0]; exact (hs q hq).place t

end IGBlueprint.Lib.N11_4Sqd
