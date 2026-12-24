import IGBlueprint.Lib.N79_1DmhGeo
import IGBlueprint.Lib.N79_1DmhAbs
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_5FinStbMea

/-!
# `TowerStep` of 79.1

`Rec`: what is known of almost every field given the grown cut `J`. `Rec.link`: where line 1 of `I` or of `J` lands, both land and are linked. So the lines determine
each other given `J`, and the grown cut is a function of a landed line 1 of `I` (`cut_same`). `towerStep` puts this into `tower` and `two_laws`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dmh

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Root79Transport (Good Reads GrownAt Continues)
open IGBlueprint.Lib.N79_1Dlv (TowerStep lineLaw rest_of_phys off_edge lid held_meas)

attribute [local instance] N22_1Fin.fldStd

variable {p : PairParameters} {I J : AnnularCut}

/-- What is known almost surely of the line 1 of one cut. -/
structure One (p : PairParameters) (I : AnnularCut) (h : Fld I.window) : Prop where
  line : I.lineOrConst p h false (I.experiment p h).1
  pre : ∀ A G, I.lineBefore p h false A → I.graphAt p h false G → A.Prefix G
  uniq : ∀ A B, I.graphAt p h false A → I.graphAt p h false B → A = B
  thin : ∀ G, I.graphAt p h false G → Thin I G

theorem one_ae (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, One p I h := by
  have lI := hL I hI hs
  filter_upwards [lI.1.2, lI.2.2.1, lI.2.2.2.2.1, N79_1RulMrk.markStep p hp hL I hI hs] with h h1 h2 h3 h5
  exact ⟨h1.1, h2 false, h3 false, fun G hG => (h5 false G hG).2.2⟩

theorem One.graph {h : Fld I.window} (o : One p I h) {G : Curve} (hG : I.graphAt p h false G) : I.graphAt p h false (I.experiment p h).1 := by
  rcases o.line with h1 | ⟨-, h2⟩
  · exact h1
  · exact absurd hG (h2 G)

/-- What is known almost surely given `J`. -/
structure Rec (p : PairParameters) (I J : AnnularCut) (s : ℝ) (h : Fld I.window) : Prop where
  oneI : One p I h
  oneJ : One p J (restrictField J.window h)
  grown : I.grownIn p h s J
  rest : ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
    (∀ G, I.graphAt p h false G → ∃ H, J.graphAt p (restrictField J.window h) false H ∧ Continues I J Φ G H) ∧
    ∀ H, J.graphAt p (restrictField J.window h) false H → ∃ G, I.graphAt p h false G ∧ Continues I J Φ G H

/-- Where one of the two lines lands, both land and are linked. -/
theorem Rec.link (hI : I.marked) (sI : I.separated) (mJ : J.marked) (sJ : J.separated) {s : ℝ} {h : Fld I.window} (k : Rec p I J s h)
    (r : I.graphAt p h false (I.experiment p h).1 ∨ J.graphAt p (restrictField J.window h) false (J.experiment p (restrictField J.window h)).1) :
    ∃ A T Φ Φc, Link I J A (I.experiment p h).1 (J.experiment p (restrictField J.window h)).1 T Φ Φc := by
  obtain ⟨A, hA, ho, -, -, -, -, T, hT, hst, Φ, hΦ⟩ := k.grown
  have g : Grown I J A T Φ := ⟨hI, sI, mJ, sJ, ho, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hT, hst, hΦ⟩
  obtain ⟨Φc, hc⟩ := Root79Tail.phiBar I J A T Φ g
  obtain ⟨u1, u2⟩ := k.rest A T hA ⟨hT, hst, Φ, hΦ⟩ Φ hΦ
  have key : ∃ G H, I.graphAt p h false G ∧ J.graphAt p (restrictField J.window h) false H ∧ Continues I J Φ G H := by
    rcases r with r | r
    · obtain ⟨H, h1, h2⟩ := u1 _ r; exact ⟨_, H, r, h1, h2⟩
    · obtain ⟨G, h1, h2⟩ := u2 _ r; exact ⟨G, _, h1, r, h2⟩
  obtain ⟨G, H, gG, gH, ⟨T₀, hT₀, e⟩, lim⟩ := key
  have oI := k.oneI.graph gG
  have oJ := k.oneJ.graph gH
  rw [k.oneI.uniq _ _ gG oI] at e lim
  rw [k.oneJ.uniq _ _ gH oJ] at e lim
  exact ⟨A, T, Φ, Φc, g, hc, k.oneI.pre _ _ hA oI,
    ⟨T₀, hT₀, rest_of_phys g hc hT₀ oI.1 oI.2.2.2.2.1 (off_edge oI.2.2.2.1) (k.oneI.thin _ oI) oJ.1 oJ.2.2.2.2.1 (off_edge oJ.2.2.2.1) (k.oneJ.thin _ oJ) oJ.2.2.1 e lim⟩,
    oI.1, oI.2.2.2.2.1, k.oneI.thin _ oI, oJ.1, oJ.2.2.2.2.1, k.oneJ.thin _ oJ, oJ.2.1⟩

/-- Two pieces of one line are comparable. -/
theorem prefix_total {A A' B : Curve} (h : A.Prefix B) (h' : A'.Prefix B) : A.Prefix A' ∨ A'.Prefix A := by
  have key : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b → (B.part 0 a).Prefix (B.part 0 b) := fun {a b} ha hb hab => by
    have h1 : a / b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha.1 hb.1, div_le_one_of_le₀ hab hb.1⟩
    refine ⟨a / b, h1, ?_⟩
    rw [N1_1.part_part B hb h1]
    rcases hb.1.eq_or_lt with h0 | h0
    · have : a = 0 := le_antisymm (hab.trans h0.ge) ha.1
      rw [this, ← h0]; simp
    · rw [mul_div_cancel₀ _ h0.ne']
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact (le_total a b).imp (key ha hb) (key hb ha)

/-- **The grown cut is a function of a landed line 1.** -/
theorem cut_same (hI : I.marked) (sI : I.separated) {s : ℝ} {h h' : Fld I.window} {J' : AnnularCut} (o : One p I h) (o' : One p I h')
    (d : ∀ A, I.lineBefore p h false A → QGrow.Driven I A) (d' : ∀ A, I.lineBefore p h' false A → QGrow.Driven I A)
    (g : I.grownIn p h s J) (g' : I.grownIn p h' s J') (r : I.graphAt p h false (I.experiment p h).1) (r' : I.graphAt p h' false (I.experiment p h').1)
    (e : (I.experiment p h).1 = (I.experiment p h').1) : J = J' := by
  obtain ⟨A, hA, hJ⟩ := g
  obtain ⟨A', hA', hJ'⟩ := g'
  have l : QGrow.LineData I A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have l' : QGrow.LineData I A' := ⟨hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2.1⟩
  rcases prefix_total (o.pre _ _ hA r) (e ▸ o'.pre _ _ hA' r') with h1 | h1
  · exact QGrow.growth_det_prefix I J J' s A A' hI sI l l' (d' A' hA') h1 hJ hJ'
  · exact (QGrow.growth_det_prefix I J' J s A' A hI sI l' l (d A hA) h1 hJ' hJ).symm

theorem restrict_map₀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {r : Ω → Ω'} (hr : Measurable r) {U : Set Ω'}
    (hU : NullMeasurableSet U (μ.map r)) : (μ.map r).restrict U = (μ.restrict (r ⁻¹' U)).map r := by
  obtain ⟨U', -, mU, e⟩ := hU.exists_measurable_superset_ae_eq
  have e2 : (r ⁻¹' U' : Set Ω) =ᵐ[μ] r ⁻¹' U := ae_of_ae_map hr.aemeasurable e
  rw [← Measure.restrict_congr_set e, ← Measure.restrict_congr_set e2, Measure.restrict_map hr mU]

/-- The event that line 1 lands in its receiver. -/
def hit (p : PairParameters) (I : AnnularCut) : Set (Fld I.window) := {h | (I.experiment p h).1.finish ∈ I.receive false}

theorem hit_null (hI : I.marked) {μ : Measure (Fld I.window)} (h : AEMeasurable (I.experiment p) μ) : NullMeasurableSet (hit p I) μ :=
  (measurable_fst.comp_aemeasurable h).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI false))

/-- **`TowerStep`.** -/
theorem towerStep : TowerStep := by
  intro p hp hL I gI s hs K hK K₁ hK₁ X₁ hX₁
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  have : Nonempty AnnularCut := ⟨I⟩
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp gI.1
  have lI := hL I gI.1 gI.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  have mI : 0 < I.modulus := gI.1.2.2.2.1
  have nI : NullMeasurableSet (hit p I) (I.gaussian p) := hit_null gI.1 lI.1.1
  have k₁ : Given ((I.gaussian p).restrict (hit p I)) (fun h => (I.experiment p h).1) id K₁ := hK₁
  have oI := one_ae hp hL gI.1 gI.2.1
  have x₁ : ∀ᵐ h ∂I.gaussian p, h ∈ hit p I → X₁ (I.experiment p h).1 :=
    (ae_restrict_iff'₀ nI).1 (ae_of_ae_map (f := fun h => (I.experiment p h).1) k₁.1 hX₁)
  have sP : ∀ᵐ h ∂I.gaussian p, h ∈ {h | One p I h ∧ I.grownIn p h s (I.unselectedGrowth p s h) ∧ ∀ A, I.lineBefore p h false A → QGrow.Driven I A} := by
    filter_upwards [oI, grows.2.1, N79_1Dkf.linesDriven p I hp gI.1 gI.2.1] with h a b c
    exact ⟨a, b, c⟩
  have gr : ∀ {h}, One p I h → h ∈ hit p I → I.graphAt p h false (I.experiment p h).1 := fun o h => N79_1RulOrd.graph_of_land mI o.line h.1
  have tow := tower hK nI k₁ sP fun h a h' a' r r' e => cut_same gI.1 gI.2.1 a.1 a'.1 a.2.2 a'.2.2 a.2.1 a'.2.1 (gr a.1 r) (gr a'.1 r') e
  filter_upwards [tow, hK.2.2.2.1, IGBlueprint.Root79Transport.fiber_given hK, IGBlueprint.Root79Transport.ae_given hK grows.2.1,
    IGBlueprint.Root79Transport.ae_given hK oI, IGBlueprint.Root79Transport.ae_given hK x₁, IGBlueprint.Root79Transport.ae_given hK lI.1.1.ae_eq_mk,
    N79_1Dkf.remainderFull_first p hp hL I gI s hs K hK] with J tJ pJ feq fgrow fI fx fm rem
  intro hJ hJs hlaw sJ K₂ hK₂ X₂ hX₂ N E hN mE hyp
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have : (ae (K J)).NeBot := ae_neBot.2 pJ.ne_zero
  obtain ⟨ho, hle⟩ : J.outer = I.outer ∧ J.window ≤ I.window := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact ⟨hc.1, N80_5FinStb.window_le hc.1 hc.2.2.2.2.1.1⟩
  have mr : Measurable (restrictField J.window : Fld I.window → Fld J.window) := N37_3.measurable_restrictField hle
  have lJ := hL J hJ sJ
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have eI : AEMeasurable (I.experiment p) (K J) := ⟨_, lI.1.1.measurable_mk, fm⟩
  have eJ : AEMeasurable (J.experiment p) ((K J).map (restrictField J.window)) := hlaw.2.symm ▸ lJ.1.1
  have n1 : NullMeasurableSet (hit p I) (K J) := hit_null gI.1 eI
  have n2' : NullMeasurableSet (hit p J) ((K J).map (restrictField J.window)) := hit_null hJ eJ
  have n2 : NullMeasurableSet (restrictField J.window ⁻¹' hit p J : Set (Fld I.window)) (K J) := n2'.preimage (mr.quasiMeasurePreserving _)
  have k₂' : Given (((K J).restrict (restrictField J.window ⁻¹' hit p J)).map (restrictField J.window)) (fun g => (J.experiment p g).1) id K₂ := by
    rw [← restrict_map₀ mr n2', hlaw.2]; exact hK₂
  have hNJ : Nonempty (Fld J.window) := ⟨0⟩
  have k₂ : Given ((K J).restrict (restrictField J.window ⁻¹' hit p J)) (fun h => (J.experiment p (restrictField J.window h)).1) (restrictField J.window) K₂ :=
    N79_1Fst.given_pull mr k₂'
  have rJ : ∀ᵐ h ∂K J, h ∈ {h | Rec p I J s h} := by
    have o2 := one_ae hp hL hJ sJ
    rw [← hlaw.2] at o2
    filter_upwards [fI, ae_of_ae_map hlaw.1 o2, fib, rem hJ hJs hlaw sJ] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have y₂ : ∀ᵐ h ∂(K J).restrict (restrictField J.window ⁻¹' hit p J), X₂ (J.experiment p (restrictField J.window h)).1 := by
    have h1 : ∀ᵐ C ∂((J.gaussian p).restrict (hit p J)).map (fun g => (J.experiment p g).1), X₂ C := hX₂
    rw [← hlaw.2, restrict_map₀ mr n2'] at h1
    exact ae_of_ae_map mr.aemeasurable (ae_of_ae_map (f := fun g => (J.experiment p g).1) k₂'.1 h1)
  have gJ : ∀ {h}, One p J (restrictField J.window h) → h ∈ (restrictField J.window ⁻¹' hit p J : Set (Fld I.window)) →
      J.graphAt p (restrictField J.window h) false (J.experiment p (restrictField J.window h)).1 := fun o h => N79_1RulOrd.graph_of_land mJ o.line h.1
  have t1 : ∀ {h h' : Fld I.window}, (I.experiment p h).1 = (I.experiment p h').1 → h ∈ hit p I → h' ∈ hit p I := fun {h h'} e r => by
    show (I.experiment p h').1.finish ∈ I.receive false
    rw [← e]; exact r
  have t2 : ∀ {h h' : Fld I.window}, (J.experiment p (restrictField J.window h)).1 = (J.experiment p (restrictField J.window h')).1 →
      h ∈ (restrictField J.window ⁻¹' hit p J : Set (Fld I.window)) → h' ∈ (restrictField J.window ⁻¹' hit p J : Set (Fld I.window)) := fun {h h'} e r => by
    show (J.experiment p (restrictField J.window h')).1.finish ∈ J.receive false
    rw [← e]; exact r
  have d1 : ∀ h ∈ {h | Rec p I J s h}, ∀ h' ∈ {h | Rec p I J s h}, h ∈ hit p I → (I.experiment p h).1 = (I.experiment p h').1 →
      (J.experiment p (restrictField J.window h)).1 = (J.experiment p (restrictField J.window h')).1 := fun h a h' a' r e => by
    obtain ⟨A, T, Φ, Φc, L⟩ := a.link gI.1 gI.2.1 hJ sJ (Or.inl (gr a.oneI r))
    obtain ⟨A', T', Φ', Φc', L'⟩ := a'.link gI.1 gI.2.1 hJ sJ (Or.inl (gr a'.oneI (t1 e r)))
    rw [← e] at L'
    exact L.same_rest L'
  have d2 : ∀ h ∈ {h | Rec p I J s h}, ∀ h' ∈ {h | Rec p I J s h}, h ∈ (restrictField J.window ⁻¹' hit p J : Set (Fld I.window)) →
      (J.experiment p (restrictField J.window h)).1 = (J.experiment p (restrictField J.window h')).1 → (I.experiment p h).1 = (I.experiment p h').1 := fun h a h' a' r e => by
    obtain ⟨A, T, Φ, Φc, L⟩ := a.link gI.1 gI.2.1 hJ sJ (Or.inr (gJ a.oneJ r))
    obtain ⟨A', T', Φ', Φc', L'⟩ := a'.link gI.1 gI.2.1 hJ sJ (Or.inr (gJ a'.oneJ (t2 e r)))
    rw [← e] at L'
    exact L.same_line L'
  obtain ⟨g1, law⟩ := two_laws n1 n2 tJ mr k₂ rJ d1 d2 (fun h h' => t1) (fun h h' => t2)
  set H : Set (Fld I.window) := hit p I ∩ restrictField J.window ⁻¹' hit p J with hH
  have nH : NullMeasurableSet H (K J) := n1.inter n2
  obtain ⟨E', sE, mE', eE⟩ := mE.exists_measurable_subset_ae_eq
  have all : ∀ᵐ h ∂(K J).restrict H, Rec p I J s h ∧ h ∈ N ∧ h ∈ H ∧ (h ∈ E' ↔ h ∈ E) := by
    filter_upwards [ae_restrict_of_ae rJ, ae_restrict_of_ae hN, ae_restrict_mem₀ nH, ae_restrict_of_ae eE.mem_iff] with h a b c d
    exact ⟨a, b, c, d⟩
  have see := N8_1Fin.given_ae g1 (p := fun z => (I.experiment p z.2).1 = z.1 ∧ Rec p I J s z.2 ∧ z.2 ∈ N ∧ z.2 ∈ H ∧ (z.2 ∈ E' ↔ z.2 ∈ E))
    (all.mono fun h h1 => ⟨rfl, h1⟩)
  have main := N8_1Fin.ae_of_given g1 (E := Prod.snd ⁻¹' E') (measurable_snd mE') (by
    filter_upwards [see, law, all, ae_of_ae_map g1.1 g1.2.2.2.1, ae_restrict_of_ae fx,
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)) y₂] with h h1 h2 h3 h4 h5 h6
    have h7 := hyp _ _ (h5 h3.2.2.1.1) h6 h4 ⟨mr.aemeasurable, h2⟩ (h1.mono fun h' b => ⟨b.2.2.1, b.1,
      (d1 h h3.1 h' b.2.1 h3.2.2.1.1 b.1.symm).symm, h3.2.2.1.1, h3.2.2.1.2⟩)
    filter_upwards [h1, h7] with h' b c
    exact b.2.2.2.2.2 c)
  filter_upwards [(ae_restrict_iff'₀ nH).1 main] with h h1 r1 r2
  exact sE (h1 ⟨r1, r2⟩)

end IGBlueprint.Lib.N79_1Dmh
