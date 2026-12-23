import IGBlueprint.Lib.N10_9FinWp

/-!
# Node 10.9: bad sites of one chart

`chart_bad`, `chart_clear`: at all prescribed sites a bad window, or closeness to a protected bank, has probability at most
`θ ^ n`. The moduli depend on the size of the window; the necessary gap depends on the law and on `θ` only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos high_mono low_mono)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem isOpen_LpP (A A' : ℝ) (ρ : ℕ → ℝ) : IsOpen (LpP A A' ρ) := by
  have c1 : Continuous fun x : Tr => x.1 := continuous_fst
  have c2 : Continuous fun x : Tr => x.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun x : Tr => x.2.2 := continuous_snd.comp continuous_snd
  refine ((isOpen_Wd A).preimage c1).inter (((isOpen_Wd A).preimage c3).inter (((isOpen_Wd A').preimage c2).inter ?_))
  have e : {x : Tr | ∃ n : ℕ, dist x.1 x.2.2 < ρ n ∧
      (1 / ((n : ℝ) + 1) < dist x.1 x.2.1 ∨ 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1)} =
      ⋃ n : ℕ, {x : Tr | dist x.1 x.2.2 < ρ n} ∩ ({x : Tr | 1 / ((n : ℝ) + 1) < dist x.1 x.2.1} ∪
        {x : Tr | 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1}) := by ext x; simp
  show IsOpen {x : Tr | ∃ n : ℕ, dist x.1 x.2.2 < ρ n ∧
      (1 / ((n : ℝ) + 1) < dist x.1 x.2.1 ∨ 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1)}
  rw [e]
  exact isOpen_iUnion fun n => (isOpen_lt (c1.dist c3) continuous_const).inter
    ((isOpen_lt continuous_const (c1.dist c2)).union (isOpen_lt continuous_const (c3.dist c2)))

theorem isOpen_NrP (A δ : ℝ) (K : Set Sph) : IsOpen (NrP A δ K) := by
  refine (isOpen_Wd A).inter ?_
  have e : {p : Sph | ∃ y ∈ K, dist p y < δ} = ⋃ y ∈ K, ball y δ := by ext p; simp
  show IsOpen {p : Sph | ∃ y ∈ K, dist p y < δ}
  rw [e]
  exact isOpen_biUnion fun y _ => isOpen_ball

theorem isOpen_DkP (A : ℝ) (s : Side) (r : ℕ → ℝ) : IsOpen (DkP A s r) := by
  refine (isOpen_Wd A).inter ?_
  have e : {p : Sph | ∃ n : ℕ, dist p (logPoint (wp s n)) < r n} = ⋃ n : ℕ, ball (logPoint (wp s n)) (r n) := by
    ext p; simp
  show IsOpen {p : Sph | ∃ n : ℕ, dist p (logPoint (wp s n)) < r n}
  rw [e]
  exact isOpen_iUnion fun n => isOpen_ball

theorem isOpen_BdP (A A' : ℝ) (ρ r : ℕ → ℝ) (δ : ℝ) (P : Side → Prop) (K : Set Sph) :
    IsOpen (BdP A A' ρ r δ P K) := by
  refine ((isOpen_LpP _ _ _).union (isOpen_OnP (isOpen_NrP _ _ _))).union ?_
  have e : {x : Tr | ∃ s, ¬ P s ∧ x ∈ OnP (DkP A s r)} = ⋃ s : {s // ¬ P s}, OnP (DkP A s r) := by ext x; simp
  rw [e]
  exact isOpen_iUnion fun s => isOpen_OnP (isOpen_DkP _ _ _)

/-- The patterns of a window have their ends in it. -/
theorem sh_ends {A h : ℝ} {O : Set Tr} (hO : ∀ x ∈ O, x.1 ∈ Wd A ∧ x.2.2 ∈ Wd A) :
    ∀ x ∈ sh h O, high (h - A) x.1 ∧ low (h + A) x.2.2 := fun _ hx =>
  ⟨(mem_wd_dl.1 (hO _ hx).1).1, (mem_wd_dl.1 (hO _ hx).2).2⟩

theorem BdP_ends {A A' : ℝ} {ρ r : ℕ → ℝ} {δ : ℝ} {P : Side → Prop} {K : Set Sph} :
    ∀ x ∈ BdP A A' ρ r δ P K, x.1 ∈ Wd A ∧ x.2.2 ∈ Wd A := by
  rintro x ((h | h) | ⟨s, -, h⟩)
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1.1, h.2.2.1⟩
  · exact ⟨h.1.1, h.2.2.1⟩

/-- **Bad windows at all prescribed sites of a chart.** -/
theorem chart_bad {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {A g d : ℝ}, 0 < A → 0 ≤ g → 0 < d → d ≤ 1 → ∃ (ρ q : ℕ → ℝ) (δ : ℝ),
      (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧ 0 < δ ∧ (∀ n, q (pn n) = q n) ∧
      ∀ {x y : ℝ}, Pos ε x y → ∀ {P : Side → Prop}, (∀ s, P s → (Word.two l r x y).protects k s) →
      ∀ {Φ : SphereMap} {K : Side → Set Sph}, Zp Φ → ∀ {β : ℝ}, 0 ≤ β → β + G ≤ g → ∀ {ι : Type} (S : Finset ι)
      {h : ι → ℝ}, (∀ i ∈ S, Scn Φ K (h i) (A + 2 * g + 6)) → (∀ i ∈ S, Apt K (h i) (A + 2 * g + 4) d) →
      (∀ i ∈ S, Wal P K (h i) (A + 2 * g + 6)) →
      (∀ i ∈ S, ∀ κ, HasCut Φ β (h i + lv (A + g + 1) (A + 3 * g + 6) κ)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * A + 5 * g + 7 < |h i - h j|) → ∀ A' : ℝ,
      chordal k (.two l r x y) {c | ∀ i ∈ S, Occ (Φ ∘ c.rep) (sh (h i) (BdP A A' ρ q δ P (Kp P K (h i))))} ≤
        ENNReal.ofReal (θ ^ S.card) := by
  obtain ⟨G, θ', hG, hθ', H⟩ := site_bound hk hl hr ε hθ
  refine ⟨G, hG, fun {A g d} hA hg hd hd1 => ?_⟩
  obtain ⟨ρ, q, δ, hρ, hq, hδ, hsy, H1⟩ := win_pat hk hl hr hA hg hd hd1 hθ'
  refine ⟨ρ, q, δ, hρ, hq, hδ, hsy, fun {x y} hxy {P} hP {Φ K} hΦ {β} hβ hβg {ι} S {h} hS ha hw hc hsp A' => ?_⟩
  refine H hxy hP hΦ hβ hβg hA.le (A₁ := A + g + 1) (A₂ := A + 3 * g + 6) (by linarith) (by linarith) S hc
    (fun i hi j hj hij => by linarith [hsp i hi j hj hij])
    (O := fun i => sh (h i) (BdP A A' ρ q δ P (Kp P K (h i))))
    (fun i => isOpen_sh _ (isOpen_BdP _ _ _ _ _ _ _)) (fun i _ => sh_ends BdP_ends) fun i hi => ?_
  exact H1 A' P (hS i hi) (ha i hi) (hw i hi) (by linarith)

/-- **Closeness to a protected bank at all prescribed sites of a chart.** -/
theorem chart_clear {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {A d : ℝ}, 0 < A → 0 < d → ∃ δ : ℝ, 0 < δ ∧
      ∀ {x y : ℝ}, Pos ε x y → ∀ {s : Side}, (Word.two l r x y).protects k s →
      ∀ {Φ : SphereMap} {K : Side → Set Sph}, Zp Φ → ∀ {β g : ℝ}, 0 ≤ β → β + G ≤ g → ∀ {ι : Type} (S : Finset ι)
      {h : ι → ℝ}, (∀ i ∈ S, Scn Φ K (h i) (A + 2)) →
      (∀ i ∈ S, ∀ κ, HasCut Φ β (h i + lv (A + g + 1) (A + 3 * g + 6) κ)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * A + 5 * g + 7 < |h i - h j|) →
      chordal k (.two l r x y) {c | ∀ i ∈ S, Occ (Φ ∘ c.rep)
        (sh (h i) (OnP (ClP A d δ (dl (h i) '' K s) (dl (h i) '' K s.opp))))} ≤ ENNReal.ofReal (θ ^ S.card) := by
  obtain ⟨G, θ', hG, hθ', H⟩ := site_bound hk hl hr ε hθ
  refine ⟨G, hG, fun {A d} hA hd => ?_⟩
  obtain ⟨δ, hδ, H1⟩ := win_clear hk hl hr hA hd hθ'
  refine ⟨δ, hδ, fun {x y} hxy {s} hs {Φ K} hΦ {β g} hβ hβg {ι} S {h} hS hc hsp => ?_⟩
  refine H hxy (P := fun s' => s' = s) (by rintro _ rfl; exact hs) hΦ hβ hβg hA.le (A₁ := A + g + 1)
    (A₂ := A + 3 * g + 6) (by linarith) (by linarith) S hc
    (fun i hi j hj hij => by linarith [hsp i hi j hj hij])
    (O := fun i => sh (h i) (OnP (ClP A d δ (dl (h i) '' K s) (dl (h i) '' K s.opp))))
    (fun i => isOpen_sh _ (isOpen_OnP (isOpen_ClP _ _ _ _ _)))
    (fun i _ => sh_ends fun _ hx => ⟨hx.1.1, hx.2.2.1⟩) fun i hi => ?_
  exact H1 (fun s' => s' = s) s rfl (hS i hi) (ℓ := h i - (A + 3 * g + 6) + g) (by linarith) _

end IGBlueprint.Lib.N10_9Fin
