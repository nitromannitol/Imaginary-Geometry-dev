import IGBlueprint.Lib.N10_9FinSet
import IGBlueprint.Lib.N10_9MsFinC
import IGBlueprint.Lib.N8_1FinMart

/-!
# Node 10.9: the rows of a strip chain

`sp_rows`: if the last row costs its factors after the event of the earlier rows, all sites do. `peel`: a new
variable after an event of the observation. `rows_shields`, `rows_middles`: step S5 of node 10.9.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **The last row first.** -/
theorem sp_rows {P : Measure Chain} [IsProbabilityMeasure P] {θ : ℝ} (hθ : 0 ≤ θ) {U : Site → Chain → Prop}
    (h : ∀ (j : ℤ) (T : Finset ℕ) (S : Finset Site), (∀ u ∈ S, u.1 < j) →
      P {X | (∀ u ∈ S, U u X) ∧ ∀ i ∈ T, U (j, i) X} ≤ ENNReal.ofReal (θ ^ T.card) * P {X | ∀ u ∈ S, U u X}) :
    Sp P θ U := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one]; exact prob_le_one
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image Prod.fst hne
    set S' := S.filter fun u => ¬ u.1 = m.1 with hS'
    set R := S.filter fun u => u.1 = m.1 with hR
    set T := R.image Prod.snd with hT
    have hc : R.card + S'.card = S.card := Finset.card_filter_add_card_filter_not _
    have hTc : T.card = R.card := Finset.card_image_of_injOn fun a ha b hb e =>
      Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) e
    have hR0 : 0 < R.card := Finset.card_pos.2 ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
    have h1 := h m.1 T S' fun u hu => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hu
      exact lt_of_le_of_ne (hmax u h2) h3
    refine (measure_mono fun X hX => ?_).trans (h1.trans
      ((mul_le_mul' le_rfl (ih S'.card (by omega) S' rfl)).trans (le_of_eq ?_)))
    · refine ⟨fun u hu => hX u (Finset.mem_filter.1 hu).1, fun i hi => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hu
      rw [← h3]; exact hX u h2
    · rw [← ENNReal.ofReal_mul (by positivity), ← pow_add, hTc, hc]

/-- **A new variable after an event of the observation.** -/
theorem peel {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {a : X → Prop}
    {b : X → Y → Prop} (ha : NullMeasurableSet {ω | a (F ω)} P) (hb : NullMeasurableSet {ω | b (F ω) (G ω)} P)
    {c : ℝ≥0∞} (hc : ∀ᵐ ω ∂P, K (F ω) {y | b (F ω) y} ≤ c) :
    P {ω | a (F ω) ∧ b (F ω) (G ω)} ≤ c * P {ω | a (F ω)} := by
  set Λ : X × Y → ℝ≥0∞ := {z : X × Y | a z.1 ∧ b z.1 z.2}.indicator 1 with hΛ
  have e : (fun ω => Λ (F ω, G ω)) = {ω | a (F ω) ∧ b (F ω) (G ω)}.indicator 1 := rfl
  have hab : NullMeasurableSet {ω | a (F ω) ∧ b (F ω) (G ω)} P := ha.inter hb
  have h1 := (N8_1Fin.given_lint h (Λ := Λ) (by rw [e]; exact aemeasurable_one.indicator₀ hab)).2.2
  rw [e, lintegral_indicator_one₀ hab] at h1
  rw [← h1, ← lintegral_indicator_one₀ ha,
    ← lintegral_const_mul'' c (f := {ω | a (F ω)}.indicator 1) (aemeasurable_one.indicator₀ ha)]
  refine lintegral_mono_ae (hc.mono fun ω hω => ?_)
  by_cases hA : a (F ω)
  · rw [indicator_of_mem (show ω ∈ {ω | a (F ω)} from hA), Pi.one_apply, mul_one]
    refine le_trans (le_of_eq ?_) ((lintegral_indicator_one_le {y | b (F ω) y}).trans hω)
    refine lintegral_congr fun y => ?_
    by_cases hB : b (F ω) y
    · rw [indicator_of_mem (show y ∈ {y | b (F ω) y} from hB)]
      exact indicator_of_mem (show (F ω, y) ∈ {z : X × Y | a z.1 ∧ b z.1 z.2} from ⟨hA, hB⟩) _
    · rw [indicator_of_notMem (show y ∉ {y | b (F ω) y} from hB)]
      exact indicator_of_notMem (show (F ω, y) ∉ {z : X × Y | a z.1 ∧ b z.1 z.2} from fun h => hB h.2) _
  · refine le_trans (le_of_eq ?_) zero_le
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
    exact indicator_of_notMem (show (F ω, y) ∉ {z : X × Y | a z.1 ∧ b z.1 z.2} from fun h => hA h.1) _

/-! ### The past of a row -/

/-- A chain with the given past of the row `j`. -/
def rb (j : ℤ) (z : Curve × (ℕ → StripRow)) : Chain := fun i =>
  if i < j then z.2 (j - 1 - i).toNat else (z.1, (z.2 0).2)

theorem rb_lt {j i : ℤ} (h : i < j) (X : Chain) : rb j (X.past j) i = X i := by
  show (if i < j then X (j - 1 - ((j - 1 - i).toNat : ℤ)) else _) = X i
  rw [ite_eq_left h, Int.toNat_of_nonneg (by omega)]
  congr 1; ring

theorem rb_old {j i : ℤ} (h : i ≤ j) (X : Chain) : (rb j (X.past j)).old i = X.old i := by
  rcases h.lt_or_eq with h | rfl
  · exact congrArg Prod.fst (rb_lt h X)
  · show (if i < i then _ else (X.old i, _) : StripRow).1 = _
    rw [ite_eq_right (lt_irrefl i)]

theorem rb_vis (p : Profile) (k : ℝ) {j i : ℤ} (h : i < j) (X : Chain) :
    (rb j (X.past j)).visible p k i = X.visible p k i := by
  unfold Chain.visible
  rw [rb_old h.le, rb_old (by omega), rb_lt h]

variable {p : Profile} {k : ℝ} {P : Measure Chain}

theorem null_all {U : Site → Chain → Prop} (hU : ∀ u, NullMeasurableSet {X | U u X} P) (S : Finset Site) :
    NullMeasurableSet {X | ∀ u ∈ S, U u X} P := by
  have e : {X | ∀ u ∈ S, U u X} = ⋂ u ∈ S, {X | U u X} := by ext X; simp
  rw [e]
  exact .biInter S.countable_toSet fun u _ => hU u

theorem null_row {U : Site → Chain → Prop} (hU : ∀ u, NullMeasurableSet {X | U u X} P) (j : ℤ) (T : Finset ℕ) :
    NullMeasurableSet {X | ∀ i ∈ T, U (j, i) X} P := by
  have e : {X | ∀ i ∈ T, U (j, i) X} = ⋂ i ∈ T, {X | U (j, i) X} := by ext X; simp
  rw [e]
  exact .biInter T.countable_toSet fun i _ => hU (j, i)

/-- **S5, the shields.** -/
theorem rows_shields (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    {P : Measure Chain} (hP : StripChain p k P) {θ : ℝ} (hθ : 0 ≤ θ) {E : ℕ → Set (Curve × Shields)}
    (hE : ∀ i, MeasurableSet (E i))
    (h : ∀ M, Middle M → ∀ S : Finset ℕ, p.freshFields k M {f | ∀ i ∈ S,
      (M, shields (StripRow.walks (M, f) p k)) ∈ E i} ≤ ENNReal.ofReal (θ ^ S.card)) :
    Sp P θ (fun (u : Site) (X : Chain) => (X.old u.1, (X.visible p k u.1).2.1) ∈ E u.2) := by
  have hPp := hP.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hU : ∀ u : Site, NullMeasurableSet {X : Chain | (X.old u.1, (X.visible p k u.1).2.1) ∈ E u.2} P := fun u =>
    ((measurable_old u.1).aemeasurable.prodMk ((measurable_fst.comp measurable_snd).comp_aemeasurable
      (visible_aem p k hp hw hk hP u.1))).nullMeasurableSet_preimage (hE u.2)
  refine sp_rows hθ fun j T S hS => ?_
  obtain ⟨-, hmid, hG, -⟩ := hP.2 j
  have e1 : ∀ X : Chain, (∀ u ∈ S, ((rb j (X.past j)).old u.1, ((rb j (X.past j)).visible p k u.1).2.1) ∈ E u.2) ↔
      ∀ u ∈ S, (X.old u.1, (X.visible p k u.1).2.1) ∈ E u.2 := fun X => forall₂_congr fun u hu => by
    rw [rb_old (hS u hu).le, rb_vis p k (hS u hu)]
  have key := peel hG (a := fun z => ∀ u ∈ S, ((rb j z).old u.1, ((rb j z).visible p k u.1).2.1) ∈ E u.2)
    (b := fun z f => ∀ i ∈ T, (z.1, shields (StripRow.walks (z.1, f) p k)) ∈ E i)
    (by simp only [e1]; exact null_all hU S) (null_row hU j T) (hmid.mono fun X hX => h _ hX T)
  simp only [e1] at key
  exact key

/-! ### The shields of a row -/

/-- **The walks of fresh fields give shields around the middle path.** -/
theorem fresh_gp (hp : p.valid) (hk : ordinary k) {M : Curve} (hM : Middle M) :
    ∀ᵐ f ∂p.freshFields k M, (M, shields (StripRow.walks (M, f) p k)) ∈ GP := by
  have key : ∀ s, ∀ᵐ f ∂(p.run k s M).law, SafeWalks s M ((p.run k s M).all f) := fun s => by
    have hv : ((p.wall s).inSide (incident M s.sign)).valid := inSide_valid hM s (hp.1 s)
    show ∀ᵐ f ∂(passWord k s ((p.wall s).inSide (incident M s.sign))).field k, _
    filter_upwards [N7_3Fin.two_good hk hv] with f h1
    exact N7_3Fin.safe_of_good hM rfl h1.1 h1.2.1
  have i1 : ∀ s, IsProbabilityMeasure (p.run k s M).law := fun s => N7_1F.isProb_word k _
  have a1 := Measure.quasiMeasurePreserving_fst (μ := (p.run k .left M).law) (ν := (p.run k .right M).law)
    |>.ae (key .left)
  have a2 := Measure.quasiMeasurePreserving_snd (μ := (p.run k .left M).law) (ν := (p.run k .right M).law)
    |>.ae (key .right)
  filter_upwards [a1, a2] with f b1 b2 using ⟨⟨hM, N9_3Fin.shield_of b1⟩, ⟨hM, N9_3Fin.shield_of b2⟩⟩

/-- **The shields of a row of a strip chain.** -/
theorem row_gp (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hP : StripChain p k P) (j : ℤ) :
    ∀ᵐ X ∂P, (X.old j, (X.visible p k j).2.1) ∈ GP := by
  have hPp := hP.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨-, hmid, hG, -⟩ := hP.2 j
  have hn : NullMeasurableSet {X : Chain | (X.old j, (X.visible p k j).2.1) ∈ GP} P :=
    ((measurable_old j).aemeasurable.prodMk ((measurable_fst.comp measurable_snd).comp_aemeasurable
      (visible_aem p k hp hw hk hP j))).nullMeasurableSet_preimage N9_4Fin.measurableSet_gp
  have key := peel hG (a := fun _ => True) (b := fun z f => (z.1, shields (StripRow.walks (z.1, f) p k)) ∉ GP)
    (c := 0) (by simp) hn.compl (hmid.mono fun X hX => (ae_iff.1 (fresh_gp hp hk hX)).le)
  rw [zero_mul] at key
  refine ae_iff.2 (le_antisymm (le_trans (measure_mono fun X hX => ?_) key) zero_le)
  exact ⟨trivial, hX⟩

/-- **S5, the middle paths.** -/
theorem rows_middles (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    {P : Measure Chain} (hP : StripChain p k P) {θ : ℝ} (hθ : 0 ≤ θ) {E : ℕ → Set (Shields × Curve)}
    (hE : ∀ i, MeasurableSet (E i))
    (h : ∀ (M : Curve) (Z : Shields), (M, Z) ∈ GP → ∀ S : Finset ℕ, rd k Z {N | ∀ i ∈ S, (Z, N) ∈ E i} ≤
      ENNReal.ofReal (θ ^ S.card)) :
    Sp P θ (fun (u : Site) (X : Chain) => ((X.visible p k u.1).2.1, X.old (u.1 + 1)) ∈ E u.2) := by
  have hPp := hP.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hU : ∀ u : Site, NullMeasurableSet {X : Chain | ((X.visible p k u.1).2.1, X.old (u.1 + 1)) ∈ E u.2} P :=
    fun u => (((measurable_fst.comp measurable_snd).comp_aemeasurable
      (visible_aem p k hp hw hk hP u.1)).prodMk (measurable_old (u.1 + 1)).aemeasurable).nullMeasurableSet_preimage
        (hE u.2)
  refine sp_rows hθ fun j T S hS => ?_
  obtain ⟨-, -, -, hG⟩ := hP.2 j
  let g : StripRow × (ℕ → StripRow) → Chain := fun z => rb j (z.1.1, z.2)
  have e1 : ∀ X : Chain, (∀ u ∈ S, (((g (X.current j)).visible p k u.1).2.1, (g (X.current j)).old (u.1 + 1)) ∈ E u.2) ↔
      ∀ u ∈ S, ((X.visible p k u.1).2.1, X.old (u.1 + 1)) ∈ E u.2 := fun X => forall₂_congr fun u hu => by
    have h1 : g (X.current j) = rb j (X.past j) := rfl
    have h2 := hS u hu
    rw [h1, rb_old (by omega), rb_vis p k h2]
  have key := peel hG (a := fun z => ∀ u ∈ S, (((g z).visible p k u.1).2.1, (g z).old (u.1 + 1)) ∈ E u.2)
    (b := fun z N => ∀ i ∈ T, (shields (z.1.walks p k), N) ∈ E i)
    (by simp only [e1]; exact null_all hU S) (null_row hU j T) ((row_gp hp hw hk hP j).mono fun X hX => by
      show p.redraw k (shields ((X j).walks p k)) _ ≤ _
      rw [N9_4Fin.redraw_eq hw]
      exact h _ _ hX T)
  simp only [e1] at key
  exact key

end IGBlueprint.Lib.N10_9Fin
