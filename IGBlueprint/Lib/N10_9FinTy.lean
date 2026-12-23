import IGBlueprint.Lib.N10_9FinRow

/-!
# Node 10.9: the rare patterns of the shield under a chart with a flat wall

`clear_refl`: closeness to the middle away from the wall; `bad_refl`: near loops, closeness to the middle, small disks at the
wall. `Op_clear`, `Op_bad`: the same patterns seen from the other end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Seen from the other end -/

theorem dl_rays (h : ℝ) (s : Side) : dl h '' closure s.physicalRay = closure s.physicalRay := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => dl_ray.2 hq) fun q hq => ⟨dl (-h) q, dl_ray.2 hq, ?_⟩
  have := dl_neg (-h) q
  rwa [neg_neg] at this

theorem exch_dls (h : ℝ) (A : Set Sph) : exchange '' (dl h '' A) = dl (-h) '' (exchange '' A) := by
  rw [image_image, image_image]
  exact image_congr fun p _ => exch_dl h p

theorem opp_op (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- Closeness to the middle, away from the wall. -/
def PC (A d δ h : ℝ) (s : Side) (M : Curve) : Set Tr :=
  sh h (OnP (ClP A d δ (dl h '' M.trace) (closure s.physicalRay)))

theorem Op_clear (b : Bool) {A d δ h : ℝ} (s : Side) (M : Curve) :
    Op b (PC A d δ h s M) = PC A d δ (lb b h) (sd b s) (cb b M) := by
  cases b
  · rfl
  · show Fx (sh h _) = sh (-h) (OnP (ClP A d δ (dl (-h) '' (changeEnds M).trace) (closure s.opp.physicalRay)))
    rw [Fx_sh, Fx_OnP, exch_ClP, exch_dls, ex_clos, trace_ce]

/-- The bad window of a shield. -/
def PB (A A' : ℝ) (ρ q : ℕ → ℝ) (δ h : ℝ) (s : Side) (M : Curve) : Set Tr :=
  sh h (BdP A A' ρ q δ (fun s' => s' = s.opp) (dl h '' M.trace))

theorem Op_bad (b : Bool) {A A' : ℝ} {ρ q : ℕ → ℝ} (hq : ∀ n, q (pn n) = q n) {δ h : ℝ} (s : Side) (M : Curve) :
    Op b (PB A A' ρ q δ h s M) = PB A A' ρ q δ (lb b h) (sd b s) (cb b M) := by
  cases b
  · rfl
  · show Fx (sh h _) = sh (-h) (BdP A A' ρ q δ (fun s' => s' = s.opp.opp) (dl (-h) '' (changeEnds M).trace))
    rw [Fx_sh]
    congr 1
    show Fx (LpP A A' ρ ∪ OnP (NrP A δ (dl h '' M.trace)) ∪ {x | ∃ s', ¬ s' = s.opp ∧ x ∈ OnP (DkP A s' q)}) =
      LpP A A' ρ ∪ OnP (NrP A δ (dl (-h) '' (changeEnds M).trace)) ∪ {x | ∃ s', ¬ s' = s.opp.opp ∧ x ∈ OnP (DkP A s' q)}
    rw [Fx_union, Fx_union, Fx_LpP, Fx_OnP, exch_NrP, exch_dls, trace_ce]
    congr 1
    ext x
    have key : ∀ s', x ∈ Fx (OnP (DkP A s' q)) ↔ x ∈ OnP (DkP A s'.opp q) := fun s' => by
      rw [Fx_OnP, exch_DkP A s' hq]
    constructor
    · rintro ⟨s', h1, h2⟩
      exact ⟨s'.opp, fun h => h1 (by rw [← opp_op s', h, opp_op]), (key s').1 h2⟩
    · rintro ⟨s', h1, h2⟩
      refine ⟨s'.opp, fun h => h1 (by rw [← opp_op s', h]), (key s'.opp).2 (by rwa [opp_op])⟩

/-! ### Monotonicity -/

theorem PC_mono {A d δ δ' h : ℝ} (hδ : δ ≤ δ') (s : Side) (M : Curve) : PC A d δ h s M ⊆ PC A d δ' h s M := by
  have h1 : ClP A d δ (dl h '' M.trace) (closure s.physicalRay) ⊆ ClP A d δ' (dl h '' M.trace) (closure s.physicalRay) :=
    fun p hp => ⟨hp.1, hp.2.1.imp fun y hy => ⟨hy.1, hy.2.trans_le hδ⟩, hp.2.2⟩
  exact fun x hx => ⟨h1 hx.1, h1 hx.2.1, h1 hx.2.2⟩

theorem PB_mono {A A' : ℝ} {ρ ρ' q q' : ℕ → ℝ} {δ δ' h : ℝ} (hρ : ∀ n, ρ n ≤ ρ' n) (hq : ∀ n, q n ≤ q' n) (hδ : δ ≤ δ')
    (s : Side) (M : Curve) : PB A A' ρ q δ h s M ⊆ PB A A' ρ' q' δ' h s M := by
  have h1 : NrP A δ (dl h '' M.trace) ⊆ NrP A δ' (dl h '' M.trace) := fun p hp =>
    ⟨hp.1, hp.2.imp fun y hy => ⟨hy.1, hy.2.trans_le hδ⟩⟩
  have h2 : ∀ s', DkP A s' q ⊆ DkP A s' q' := fun s' p hp => ⟨hp.1, hp.2.imp fun n hn => hn.trans_le (hq n)⟩
  rintro x ((⟨a, b, c, n, h3, h4⟩ | hx) | ⟨s', h3, hx⟩)
  · exact Or.inl (Or.inl ⟨a, b, c, n, h3.trans_le (hρ n), h4⟩)
  · exact Or.inl (Or.inr ⟨h1 hx.1, h1 hx.2.1, h1 hx.2.2⟩)
  · exact Or.inr ⟨s', h3, h2 _ hx.1, h2 _ hx.2.1, h2 _ hx.2.2⟩

/-! ### The estimates -/

theorem two_protects' {k l r x y : ℝ} (hk : ordinary k) {s : Side} (h : avoid k ≤ s.select l r) :
    (Word.two l r x y).protects k s := fun z _ => by
  rw [N10_8Fin.cum_two]
  split_ifs
  · exact h
  · exact N9_3Fin.avoid_nonpos hk

theorem lv_ge {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : A₁ ≤ A₂) (κ : Fin 3) : |lv A₁ A₂ κ| ≤ A₂ := by
  fin_cases κ
  · show |-A₂| ≤ A₂; rw [abs_neg, abs_of_nonneg (h1.trans h2)]
  · show |-A₁| ≤ A₂; rw [abs_neg, abs_of_nonneg h1]; exact h2
  · show |A₁| ≤ A₂; rw [abs_of_nonneg h1]; exact h2

theorem sign_lv {e : End} {h v B : ℝ} (hv : |v| ≤ B) : e.sign * h - B ≤ e.sign * (h + v) := by
  have := abs_le.1 hv
  cases e <;> simp only [End.sign] <;> linarith

variable {k : ℝ} {s : Side} {u : Wall} {e : End}

theorem clear_refl (hk : ordinary k) (s : Side) (u : Wall) (e : End) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) : ∃ G : ℝ, 0 < G ∧
    ∀ {A d : ℝ}, 0 < A → 0 < d → ∃ δ : ℝ, 0 < δ ∧ (e.displacement u ≠ 0 → ∀ (b : Bool) {x y : ℝ}, Pos ε x y →
      ∀ {Φ : SphereMap} {N : Curve} {e' : End} {d₀ : ℝ}, Middle N → Ban Φ (sd b s) N.trace e' d₀ → ∀ {g : ℝ}, G ≤ g →
      ∀ (T : Finset ℕ) {h : ℕ → ℝ}, (∀ i ∈ T, d₀ + (A + 3 * g + 7) ≤ e'.sign * h i) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * A + 5 * g + 7 < |h i - h j|) →
      refl' k s u e b x y {c | ∀ i ∈ T, Occ (Φ ∘ c.rep) (PC A d δ (h i) (sd b s) N)} ≤ ENNReal.ofReal (θ ^ T.card)) := by
  by_cases hz : e.displacement u = 0
  · exact ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun h => absurd hz h⟩⟩
  have h1 : -2 < -2 + |e.displacement u| := by linarith [abs_pos.2 hz]
  have h2 := N9_3Fin.avoid_low hk
  choose G hG H using fun b : Bool => chart_clear hk (sel_low (σ := sd b s) h1 h2) (sel_low (σ := sd b s) h2 h1) ε hθ
  refine ⟨max (G false) (G true), lt_max_of_lt_left (hG _), fun {A d} hA hd => ?_⟩
  choose δ hδ H1 using fun b => H b hA hd
  refine ⟨min (δ false) (δ true), lt_min (hδ _) (hδ _), fun _ b {x y} hxy {Φ N e' d₀} hN hB {g} hg T {h} hh hs => ?_⟩
  have hGg : G b ≤ g := by cases b; exacts [(le_max_left _ _).trans hg, (le_max_right _ _).trans hg]
  have hδb : min (δ false) (δ true) ≤ δ b := by cases b; exacts [min_le_left _ _, min_le_right _ _]
  have hg0 : 0 ≤ g := (hG b).le.trans hGg
  have hpr : (Word.two ((sd b s).select (-2 + |e.displacement u|) (avoid k))
      ((sd b s).select (avoid k) (-2 + |e.displacement u|)) x y).protects k (sd b s).opp := by
    refine two_protects' hk (le_of_eq ?_)
    cases sd b s <;> rfl
  have h3 := H1 b hxy hpr hB.zp (K := Kb (sd b s) N.trace) (β := 0) le_rfl (by linarith) T (h := h)
    (fun i hi => hB.scn hN.1.2.2 (by linarith [hh i hi]))
    (fun i hi κ => hB.cut hN (lt_of_lt_of_le (by linarith [hh i hi]) (sign_lv (lv_ge (by linarith) (by linarith) κ)))) hs
  refine (measure_mono fun c hc i hi => ?_).trans h3
  rw [Kb_opp, opp_op, Kb_self, dl_rays]
  exact occ_mono (PC_mono hδb _ _) (hc i hi)

theorem bad_refl (hk : ordinary k) (s : Side) (u : Wall) (e : End) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) : ∃ G : ℝ, 0 < G ∧
    ∀ {A g d : ℝ}, 0 < A → G ≤ g → 0 < d → d ≤ 1 → ∃ (ρ q : ℕ → ℝ) (δ : ℝ), (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧ 0 < δ ∧
      (∀ n, q (pn n) = q n) ∧ (e.displacement u ≠ 0 → ∀ (b : Bool) {x y : ℝ}, Pos ε x y →
      ∀ {Φ : SphereMap} {N : Curve} {e' : End} {d₀ : ℝ}, Middle N → Ban Φ (sd b s) N.trace e' d₀ →
      ∀ (T : Finset ℕ) {h : ℕ → ℝ}, (∀ i ∈ T, d₀ + (A + 3 * g + 7) ≤ e'.sign * h i) →
      (∀ i ∈ T, Apt (Kb (sd b s) N.trace) (h i) (A + 2 * g + 4) d) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * A + 5 * g + 7 < |h i - h j|) → ∀ A' : ℝ,
      refl' k s u e b x y {c | ∀ i ∈ T, Occ (Φ ∘ c.rep) (PB A A' ρ q δ (h i) (sd b s) N)} ≤
        ENNReal.ofReal (θ ^ T.card)) := by
  by_cases hz : e.displacement u = 0
  · exact ⟨1, one_pos, fun _ _ _ _ => ⟨fun _ => 1, fun _ => 1, 1, fun _ => one_pos, fun _ => one_pos, one_pos,
      fun _ => rfl, fun h => absurd hz h⟩⟩
  have h1 : -2 < -2 + |e.displacement u| := by linarith [abs_pos.2 hz]
  have h2 := N9_3Fin.avoid_low hk
  choose G hG H using fun b : Bool => chart_bad hk (sel_low (σ := sd b s) h1 h2) (sel_low (σ := sd b s) h2 h1) ε hθ
  refine ⟨max (G false) (G true), lt_max_of_lt_left (hG _), fun {A g d} hA hg hd hd1 => ?_⟩
  have hGg : ∀ b, G b ≤ g := fun b => by cases b; exacts [(le_max_left _ _).trans hg, (le_max_right _ _).trans hg]
  have hg0 : 0 ≤ g := (hG false).le.trans (hGg _)
  choose ρ q δ hρ hq hδ hsy H1 using fun b => H b hA hg0 hd hd1
  refine ⟨fun n => min (ρ false n) (ρ true n), fun n => min (q false n) (q true n), min (δ false) (δ true),
    fun n => lt_min (hρ _ _) (hρ _ _), fun n => lt_min (hq _ _) (hq _ _), lt_min (hδ _) (hδ _),
    fun n => by simp only [hsy], fun _ b {x y} hxy {Φ N e' d₀} hN hB T {h} hh ha hs A' => ?_⟩
  have hδb : min (δ false) (δ true) ≤ δ b := by cases b; exacts [min_le_left _ _, min_le_right _ _]
  have hρb : ∀ n, min (ρ false n) (ρ true n) ≤ ρ b n := fun n => by cases b; exacts [min_le_left _ _, min_le_right _ _]
  have hqb : ∀ n, min (q false n) (q true n) ≤ q b n := fun n => by cases b; exacts [min_le_left _ _, min_le_right _ _]
  have hpr : ∀ s', s' = (sd b s).opp → (Word.two ((sd b s).select (-2 + |e.displacement u|) (avoid k))
      ((sd b s).select (avoid k) (-2 + |e.displacement u|)) x y).protects k s' := by
    rintro _ rfl
    refine two_protects' hk (le_of_eq ?_)
    cases sd b s <;> rfl
  have h3 := H1 b hxy hpr hB.zp (K := Kb (sd b s) N.trace) (β := 0) le_rfl (by linarith [hGg b]) T (h := h)
    (fun i hi => hB.scn hN.1.2.2 (by linarith [hh i hi])) ha
    (fun i hi s' => by
      rcases side_cases (sd b s) s' with rfl | rfl
      · rw [Kb_self]; exact Or.inr fun q hq _ => hq
      · exact Or.inl rfl)
    (fun i hi κ => hB.cut hN (lt_of_lt_of_le (by linarith [hh i hi]) (sign_lv (lv_ge (by linarith) (by linarith) κ)))) hs A'
  refine (measure_mono fun c hc i hi => ?_).trans h3
  have e1 : Kp (fun s' => s' = (sd b s).opp) (Kb (sd b s) N.trace) (h i) = dl (h i) '' N.trace := by
    ext p
    constructor
    · rintro ⟨_, rfl, hp⟩; rwa [Kb_opp] at hp
    · intro hp; exact ⟨_, rfl, by rwa [Kb_opp]⟩
  rw [e1]
  exact occ_mono (PB_mono hρb hqb hδb _ _) (hc i hi)

end IGBlueprint.Lib.N10_9Fin
