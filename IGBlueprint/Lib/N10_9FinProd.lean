import IGBlueprint.Lib.N10_9FinRes

/-!
# Node 10.9: many windows

At each site there are three crosscuts, two below the window and one above. `Bad`: up to each crosscut the
path is low, and the pattern of the site occurs between the outer crosscuts. `prod_bound`: joint badness of
all sites has at most the product of the probabilities. The proof goes through the sites one after the other;
the past of a site enters only by a chart with the same banks near the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N10_8Fin (Full Wc tr ae_full hit_spec high_mono low_mono high_not_low τ τ_ES τ_lt same_cut
  measurable_τ step_bound lo up lo_gt up_nonneg low_mem open_low zp_zp)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

/-! ### Patterns in the values of a chart -/

open Classical in
/-- An open pattern on the closed half-plane with the given pattern in the values. -/
def pl (Φ : SphereMap) (O : Set Tr) : Set Tr :=
  if h : ContinuousOn Φ (closure half) ∧ IsOpen O then Classical.choose (pull h.1 h.2) else ∅

theorem isOpen_pl (Φ : SphereMap) (O : Set Tr) : IsOpen (pl Φ O) := by
  unfold pl
  split_ifs with h
  · exact (Classical.choose_spec (pull h.1 h.2)).1
  · exact isOpen_empty

theorem mem_pl {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half)) {O : Set Tr} (hO : IsOpen O) {p q r : Sph}
    (hp : p ∈ closure half) (hq : q ∈ closure half) (hr : r ∈ closure half) :
    (p, q, r) ∈ pl Φ O ↔ (Φ p, Φ q, Φ r) ∈ O := by
  unfold pl
  rw [dite_eq_left ⟨hΦ, hO⟩]
  exact (Classical.choose_spec (pull hΦ hO)).2 p hp q hq r hr

/-- The first point is high. -/
def hi (ℓ : ℝ) : Set Tr := {x | high ℓ x.1}

theorem isOpen_hi (ℓ : ℝ) : IsOpen (hi ℓ) := (N14_1.isOpen_high ℓ).preimage continuous_fst

/-- A return from above `H + g` to below `H - g`. -/
def Rt (H g : ℝ) : Set Tr := {x | high (H + g) x.1 ∧ low (H - g) x.2.2}

theorem isOpen_Rt (H g : ℝ) : IsOpen (Rt H g) := ((N14_1.isOpen_high _).preimage continuous_fst).inter
  ((N14_1.isOpen_low _).preimage (continuous_snd.comp continuous_snd))

variable {k l r : ℝ} {w : Word}

theorem eta_mem {a : Stage} (h : Full w a) (t : ℝ≥0) : pt (a.η t) ∈ closure half := N10_8Fin.mem_closed.2 (h.im t)

/-! ### The sites -/

/-- The levels of the three crosscuts. -/
def lv (A₁ A₂ : ℝ) : Fin 3 → ℝ := ![-A₂, -A₁, A₁]

/-- Sites with three crosscuts each. -/
structure Tri (Φ : SphereMap) (N : ℕ) (γ : ℕ → Fin 3 → ℝ → Sph) (b : ℕ → Fin 3 → Side → ℝ) (h : ℕ → ℝ)
    (A₁ A₂ g : ℝ) : Prop where
  zp : Zp Φ
  wc : ∀ i < N, ∀ κ, Wc (γ i κ) (b i κ)
  lev : ∀ i < N, ∀ κ, ∀ p ∈ tr (γ i κ), Φ p ∈ atLevel (h i + lv A₁ A₂ κ)
  inc : ∀ i j, i < j → j < N → h i + A₁ + g < h j - A₂
  zero : ∀ i < N, low (h i - A₂) (Φ (pt 0))

/-- The same banks above a level, up to new banks of the class outside `P`. -/
structure Bnk (Φ Ψ : SphereMap) (P : Side → Prop) (ℓ : ℝ) : Prop where
  zp : Zp Ψ
  sub : ∀ s : Side, ∀ q ∈ Ψ '' closure s.physicalRay, high ℓ q → q ∈ Φ '' closure s.physicalRay
  sup : ∀ s : Side, P s → ∀ q ∈ Φ '' closure s.physicalRay, high ℓ q → q ∈ Ψ '' closure s.physicalRay

/-- **The estimate for one window**, uniform over the past. -/
def Win (k l r : ℝ) (P : Side → Prop) (Φ : SphereMap) (ℓ : ℝ) (O NC : Set Tr) (θ : ℝ≥0∞) : Prop :=
  ∀ w : Word, Wcl k l r P w → ∀ Ψ : SphereMap, Bnk Φ Ψ P ℓ →
    chordal k w {c | c.trace ⊆ closure half ∧ Occ (Ψ ∘ c.rep) O ∧ ¬ Occ (Ψ ∘ c.rep) NC} ≤ θ

/-- The site is bad, with low pasts. -/
def Bad (Φ : SphereMap) (γ : Fin 3 → ℝ → Sph) (h A₁ A₂ g : ℝ) (O : Set Tr) (a : Stage) : Prop :=
  (∀ κ, τ (tr (γ κ)) a ≤ τ (tr (γ 2)) a ∧
    ¬ Oc 0 (τ (tr (γ κ)) a) (pl Φ (hi (h + lv A₁ A₂ κ + g))) a) ∧
  Oc (τ (tr (γ 0)) a) (τ (tr (γ 2)) a) (pl Φ O) a

/-- The first `m` sites are bad and passed before the time `T`. -/
def Ev (Φ : SphereMap) (γ : ℕ → Fin 3 → ℝ → Sph) (h : ℕ → ℝ) (A₁ A₂ g : ℝ) (O : ℕ → Set Tr) (m : ℕ)
    (T : Stage → ℝ≥0∞) : Set Stage :=
  {a | a ∈ Gd ∧ ∀ i < m, Bad Φ (γ i) (h i) A₁ A₂ g (O i) a ∧ τ (tr (γ i 2)) a < T a}

theorem measurableSet_bad {Φ : SphereMap} {γ : Fin 3 → ℝ → Sph} (hγ : ∀ κ, IsClosed (tr (γ κ))) (h A₁ A₂ g : ℝ)
    (O : Set Tr) : MeasurableSet {a | a ∈ Gd ∧ Bad Φ γ h A₁ A₂ g O a} := by
  have h1 : {a | a ∈ Gd ∧ Bad Φ γ h A₁ A₂ g O a} = (⋂ κ, ({a | τ (tr (γ κ)) a ≤ τ (tr (γ 2)) a} ∩
      (Gd \ {a | a ∈ Gd ∧ Oc 0 (τ (tr (γ κ)) a) (pl Φ (hi (h + lv A₁ A₂ κ + g))) a}))) ∩
      {a | a ∈ Gd ∧ Oc (τ (tr (γ 0)) a) (τ (tr (γ 2)) a) (pl Φ O) a} := by
    ext a
    simp only [Bad, mem_inter_iff, mem_iInter, mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun κ => ⟨(h2 κ).1, h1, fun h4 => (h2 κ).2 h4.2⟩, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨h1, fun κ => ⟨(h2 κ).1, fun h4 => (h2 κ).2.2 ⟨h1, h4⟩⟩, h3⟩
  rw [h1]
  refine (MeasurableSet.iInter fun κ => ?_).inter
    (measurableSet_oc (measurable_τ (hγ 0)) (measurable_τ (hγ 2)) (isOpen_pl _ _))
  exact (measurableSet_le (measurable_τ (hγ κ)) (measurable_τ (hγ 2))).inter (measurableSet_Gd.diff
    (measurableSet_oc measurable_const (measurable_τ (hγ κ)) (isOpen_pl _ _)))

theorem measurableSet_ev {Φ : SphereMap} {γ : ℕ → Fin 3 → ℝ → Sph} {h : ℕ → ℝ} {A₁ A₂ g : ℝ} {O : ℕ → Set Tr}
    {m : ℕ} (hγ : ∀ i < m, ∀ κ, IsClosed (tr (γ i κ))) {T : Stage → ℝ≥0∞} (hT : Measurable T) :
    MeasurableSet (Ev Φ γ h A₁ A₂ g O m T) := by
  have h1 : Ev Φ γ h A₁ A₂ g O m T = Gd ∩ ⋂ i ∈ Finset.range m,
      ({a | a ∈ Gd ∧ Bad Φ (γ i) (h i) A₁ A₂ g (O i) a} ∩ {a | τ (tr (γ i 2)) a < T a}) := by
    ext a
    simp only [Ev, mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi => ⟨⟨h1, (h2 i hi).1⟩, (h2 i hi).2⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi => ⟨(h2 i hi).1.2, (h2 i hi).2⟩⟩
  rw [h1]
  refine measurableSet_Gd.inter (Finset.measurableSet_biInter _ fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  exact (measurableSet_bad (hγ i hi') _ _ _ _ _).inter (measurableSet_lt (measurable_τ (hγ i hi' 2)) hT)

/-! ### What is read off a cut -/

/-- A visit time before the time of agreement is the same. -/
theorem tau_agree {F : Set Sph} (hF : IsClosed F) (h0 : pt 0 ∉ F) {a a' : Stage} (h : Full w a) (h' : Full w a')
    {T : ℝ≥0∞} (hag : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → a.η s = a'.η s) (hT : τ F a < T) : τ F a' = τ F a := by
  have key : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → (τ F a < t ↔ τ F a' < t) := fun t ht => by
    rw [τ_lt hF h0 h, τ_lt hF h0 h']
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [hag s ((ENNReal.coe_lt_coe.2 hs).trans_le ht)]
  refine le_antisymm (not_lt.1 fun hn => ?_) (not_lt.1 fun hn => ?_)
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hn hT)
    exact absurd ((key t (h2.trans_le (min_le_right _ _)).le).1 h1) (not_lt.2 (h2.trans_le (min_le_left _ _)).le)
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hn
    exact absurd ((key t (h2.trans hT).le).2 h1) (not_lt.2 h2.le)

theorem bad_agree {Φ : SphereMap} {γ : Fin 3 → ℝ → Sph} (hγ : ∀ κ, IsClosed (tr (γ κ))) (h0 : ∀ κ, pt 0 ∉ tr (γ κ))
    {h A₁ A₂ g : ℝ} {O : Set Tr} {a a' : Stage} (hF : Full w a) (hF' : Full w a')
    {T : ℝ≥0∞} (hag : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → a.η s = a'.η s) (hT : τ (tr (γ 2)) a < T)
    (hb : Bad Φ γ h A₁ A₂ g O a) : Bad Φ γ h A₁ A₂ g O a' ∧ τ (tr (γ 2)) a' < T := by
  have h1 : ∀ κ, τ (tr (γ κ)) a' = τ (tr (γ κ)) a := fun κ =>
    tau_agree (hγ κ) (h0 κ) hF hF' hag ((hb.1 κ).1.trans_lt hT)
  have h2 : ∀ κ, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ (tr (γ κ)) a → a.η s = a'.η s := fun κ s hs =>
    hag s (hs.trans ((hb.1 κ).1.trans_lt hT))
  refine ⟨⟨fun κ => ?_, ?_⟩, by rw [h1]; exact hT⟩
  · rw [h1 κ, h1 2]
    exact ⟨(hb.1 κ).1, fun hn => (hb.1 κ).2 (oc_congr (fun s hs => (h2 κ s hs).symm) hn)⟩
  · rw [h1 0, h1 2]
    exact oc_congr (h2 2) hb.2

/-- **The event of the earlier sites is read off the cut.** -/
theorem ev_cut {Φ : SphereMap} {γ : ℕ → Fin 3 → ℝ → Sph} {h : ℕ → ℝ} {A₁ A₂ g : ℝ} {O : ℕ → Set Tr} {m : ℕ}
    (hγ : ∀ i < m, ∀ κ, IsClosed (tr (γ i κ))) (h0 : ∀ i < m, ∀ κ, pt 0 ∉ tr (γ i κ)) {F : Set Sph}
    (hF : IsClosed F) {a a' : Stage} (ha : Full w a) (ha' : Full w a') (hE : a ∈ ES (closedHit F))
    (hE' : a' ∈ ES (closedHit F)) (hc : cutM (closedHit F) a = cutM (closedHit F) a')
    (hv : a ∈ Ev Φ γ h A₁ A₂ g O m (τ F)) : a' ∈ Ev Φ γ h A₁ A₂ g O m (τ F) := by
  obtain ⟨e1, e2⟩ := same_cut hF ha ha' hE hE' hc
  refine ⟨ha'.gd, fun i hi => ?_⟩
  have h1 := bad_agree (hγ i hi) (h0 i hi) ha ha' e2 (hv.2 i hi).2 (hv.2 i hi).1
  rwa [e1] at h1

/-! ### Times and levels -/

/-- A time with a high value lies after the visit of a level curve with a low past. -/
theorem after_of_high {Φ : SphereMap} (hΦ : Zp Φ) {G : Set Sph} (hG : IsClosed G) (h0 : pt 0 ∉ G) {ℓ ℓ' : ℝ}
    (hlev : ∀ p ∈ G, Φ p ∈ atLevel ℓ) (hℓ : ℓ ≤ ℓ') {a : Stage} (ha : Full w a)
    (hn : ¬ Oc 0 (τ G a) (pl Φ (hi ℓ')) a) {T : ℝ≥0} (hT : 0 < T) (hh : high ℓ' (Φ (pt (a.η T)))) : τ G a < T := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h1 | h1
  · refine hn ⟨T, T, T, by exact_mod_cast hT, le_rfl, le_rfl, h1, ?_⟩
    exact (mem_pl hΦ.cont (isOpen_hi _) (eta_mem ha T) (eta_mem ha T) (eta_mem ha T)).2 hh
  · have h2 : a ∈ ES (closedHit G) := ES_of_lt_top ha.gd (show τ G a < ⊤ by rw [← h1]; exact ENNReal.coe_lt_top)
    rw [τ_ES hG h2, ENNReal.coe_inj] at h1
    have h3 := (hit_spec hG h0 h2).2.2
    rw [← h1] at h3
    exact (hlev _ h3).1 (high_mono hℓ hh)

end IGBlueprint.Lib.N10_9Fin
