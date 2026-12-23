import IGBlueprint.Lib.N14_1FinTstNear

/-!
# Node 14.1, uniqueness: returns, small loops and wall points of a shore curve

`ret_gen`: returns of a shore curve at the levels far from zero. `bad_gen`: near loops, and visits of the small disks at
the wall, when the wall and the given curve are apart in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos high_mono low_mono)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ}

/-- **Returns of a shore curve.** -/
theorem ret_gen (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) {τ : ℝ} (hτ : 0 < τ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {b g : ℝ}, G ≤ g → ∀ {z : Curve} {Φ : SphereMap}, Cfg s z Φ → ∃ H₀ : ℝ, ∀ h : ℝ, H₀ ≤ |h| →
      chordal k (sw s w Φ) {c | Occ (Φ ∘ c.rep) (sh h (Rt b g))} ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := by
  obtain ⟨ε, -, H⟩ := gen_pat hk hw s
  have p1 : WP s w _ _ := Or.inl ⟨rfl, rfl⟩
  have p2 : WP s w _ _ := Or.inr ⟨rfl, rfl⟩
  obtain ⟨G₁, hG₁, H₁⟩ := ret_sites hk (p1.gt hw).1 (p1.gt hw).2 ε hτ
  obtain ⟨G₂, hG₂, H₂⟩ := ret_sites hk (p2.gt hw).1 (p2.gt hw).2 ε hτ
  refine ⟨max G₁ G₂, lt_max_of_lt_left hG₁, fun {b g} hg {z Φ} hC => ?_⟩
  have g1 := (le_max_left G₁ G₂).trans hg
  have g2 := (le_max_right G₁ G₂).trans hg
  obtain ⟨H₀, H⟩ := H hC (|b| + g + 1) hτ
  have b1 := neg_abs_le b
  have b2 := le_abs_self b
  refine ⟨H₀, fun h hh => H h hh (isOpen_Rt _ _) (fun x hx => ⟨high_mono (by linarith) hx.1,
    low_mono (by linarith) hx.2⟩) fun Ψ hN l r hlr x y hxy => ?_⟩
  have hc : ∀ i ∈ ({()} : Finset Unit), N10_9Fin.HasCut Ψ 0 ((fun _ => h + b) i) := fun _ _ =>
    hN.cut hC.chord hC.off (by linarith)
  have hs : ∀ i ∈ ({()} : Finset Unit), ∀ j ∈ ({()} : Finset Unit), i ≠ j →
      g + 1 / 2 < |(fun _ : Unit => h + b) i - (fun _ : Unit => h + b) j| :=
    fun i _ j _ hij => absurd (Subsingleton.elim i j) hij
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := H₁ hxy hN.zp le_rfl (by linarith) {()} hc hs
    rw [Finset.card_singleton, pow_one] at h1
    exact (measure_mono fun c hcc i _ => by rw [← sh_rt]; exact hcc).trans h1
  · have h1 := H₂ hxy hN.zp le_rfl (by linarith) {()} hc hs
    rw [Finset.card_singleton, pow_one] at h1
    exact (measure_mono fun c hcc i _ => by rw [← sh_rt]; exact hcc).trans h1

/-- Near loops, and visits of the small disks at the wall. -/
def Bd (s : Side) (A : ℝ) (ρ q : ℕ → ℝ) : Set Tr := LpP A A ρ ∪ OnP (DkP A s q)

theorem isOpen_Bd (s : Side) (A : ℝ) (ρ q : ℕ → ℝ) : IsOpen (Bd s A ρ q) :=
  (isOpen_LpP _ _ _).union (isOpen_OnP (isOpen_DkP _ _ _))

theorem Bd_ends {s : Side} {A : ℝ} {ρ q : ℕ → ℝ} : ∀ x ∈ Bd s A ρ q, x.1 ∈ Wd A ∧ x.2.2 ∈ Wd A := by
  rintro x (h | h)
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1.1, h.2.2.1⟩

theorem Bd_mono {s : Side} {A : ℝ} {ρ ρ' q q' : ℕ → ℝ} (hρ : ∀ n, ρ n ≤ ρ' n) (hq : ∀ n, q n ≤ q' n) :
    Bd s A ρ q ⊆ Bd s A ρ' q' := by
  have h2 : DkP A s q ⊆ DkP A s q' := fun p hp => ⟨hp.1, hp.2.imp fun n hn => hn.trans_le (hq n)⟩
  rintro x (⟨a, b, c, n, h3, h4⟩ | hx)
  · exact Or.inl ⟨a, b, c, n, h3.trans_le (hρ n), h4⟩
  · exact Or.inr ⟨h2 hx.1, h2 hx.2.1, h2 hx.2.2⟩

theorem occ_sub {O O' : Set Tr} (h0 : O ⊆ O') (h : ℝ) (Ψ : SphereMap) :
    {c : Curve | Occ (Ψ ∘ c.rep) (sh h O)} ⊆ {c | Occ (Ψ ∘ c.rep) (sh h O')} := fun _ hc =>
  N10_9Fin.Ts.occ_mono (fun _ hx => h0 hx) hc

/-- **Bad windows in a chart.** -/
theorem bad_win (hk : ordinary k) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {A g d : ℝ}, 0 < A → G ≤ g → 0 < d → d ≤ 1 → ∃ (ρ q : ℕ → ℝ), (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧
      ∀ {s : Side}, s.opp.select l r = 0 → ∀ {z : Curve} {h : ℝ} {Ψ : SphereMap}, halfChord z →
        Disjoint z.openTrace s.physicalRay → Nb s z (h - (A + 3 * g + 7)) Ψ → Apt (KK s z) h (A + 2 * g + 4) d →
        ∀ {x y : ℝ}, Pos ε x y → chordal k (.two l r x y) {c | Occ (Ψ ∘ c.rep) (sh h (Bd s A ρ q))} ≤ ENNReal.ofReal τ := by
  obtain ⟨G, hG, H⟩ := chart_bad hk hl hr ε hτ
  refine ⟨G, hG, fun {A g d} hA hg hd hd1 => ?_⟩
  obtain ⟨ρ, q, δ, hρ, hq, -, -, H⟩ := H hA (hG.le.trans hg) hd hd1
  refine ⟨ρ, q, hρ, hq, fun {s} hs {z h Ψ} hz hoff hN hap {x y} hxy => ?_⟩
  have hne : ¬ s = s.opp := by cases s <;> simp [Side.opp]
  have h1 := H hxy (P := fun σ => σ = s.opp) (by rintro _ rfl; exact opp_protects hk hs) (K := KK s z) hN.zp (β := 0)
    le_rfl (by linarith) {()} (h := fun _ => h) (fun _ _ => hN.scn hz (by linarith)) (fun _ _ => hap)
    (fun _ _ σ => by
      rcases side_cases σ s with rfl | rfl
      · exact Or.inr fun q hq _ => by rwa [KK_self] at hq
      · exact Or.inl rfl)
    (fun _ _ κ => hN.cut hz hoff (by fin_cases κ <;> simp [lv] <;> linarith))
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) A
  rw [Finset.card_singleton, pow_one] at h1
  suffices hsub : Bd s A ρ q ⊆ BdP A A ρ q δ (fun σ => σ = s.opp) (Kp (fun σ => σ = s.opp) (KK s z) h) by
    refine (measure_mono ?_).trans h1
    intro c hc i _
    exact occ_sub hsub h Ψ hc
  rintro x (hx | hx)
  · exact Or.inl (Or.inl hx)
  · exact Or.inr ⟨s, hne, hx⟩

/-- **Bad windows of a shore curve.** -/
theorem bad_gen (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) {τ : ℝ} (hτ : 0 < τ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {A d : ℝ}, 0 < A → 0 < d → d ≤ 1 → ∃ (ρ q : ℕ → ℝ), (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧
      ∀ {z : Curve} {Φ : SphereMap}, Cfg s z Φ → ∃ H₀ : ℝ, ∀ h : ℝ, H₀ ≤ |h| → Apt (KK s z) h (A + 2 * G + 4) d →
        chordal k (sw s w Φ) {c | Occ (Φ ∘ c.rep) (sh h (Bd s A ρ q))} ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := by
  obtain ⟨ε, -, H⟩ := gen_pat hk hw s
  have p1 : WP s w _ _ := Or.inl ⟨rfl, rfl⟩
  have p2 : WP s w _ _ := Or.inr ⟨rfl, rfl⟩
  obtain ⟨G₁, hG₁, H₁⟩ := bad_win hk (p1.gt hw).1 (p1.gt hw).2 ε hτ
  obtain ⟨G₂, hG₂, H₂⟩ := bad_win hk (p2.gt hw).1 (p2.gt hw).2 ε hτ
  refine ⟨max G₁ G₂, lt_max_of_lt_left hG₁, fun {A d} hA hd hd1 => ?_⟩
  obtain ⟨ρ₁, q₁, h1, h2, H₁⟩ := H₁ hA (le_max_left G₁ G₂) hd hd1
  obtain ⟨ρ₂, q₂, h3, h4, H₂⟩ := H₂ hA (le_max_right G₁ G₂) hd hd1
  refine ⟨fun n => min (ρ₁ n) (ρ₂ n), fun n => min (q₁ n) (q₂ n), fun n => lt_min (h1 n) (h3 n),
    fun n => lt_min (h2 n) (h4 n), fun {z Φ} hC => ?_⟩
  have g1 : 0 < max G₁ G₂ := lt_max_of_lt_left hG₁
  obtain ⟨H₀, H⟩ := H hC (A + 3 * max G₁ G₂ + 7) hτ
  refine ⟨H₀, fun h hh hap => H h hh (isOpen_Bd _ _ _ _) (fun x hx => ⟨high_mono (by linarith) (Bd_ends x hx).1.1,
    low_mono (by linarith) (Bd_ends x hx).2.2⟩) fun Ψ hN l r hlr x y hxy => ?_⟩
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (measure_mono (occ_sub (Bd_mono (fun n => min_le_left (ρ₁ n) (ρ₂ n)) fun n => min_le_left (q₁ n) (q₂ n)) h Ψ)).trans
        (H₁ p1.opp hC.chord hC.off hN hap hxy)
  · exact (measure_mono (occ_sub (Bd_mono (fun n => min_le_right (ρ₁ n) (ρ₂ n)) fun n => min_le_right (q₁ n) (q₂ n)) h Ψ)).trans
        (H₂ p2.opp hC.chord hC.off hN hap hxy)

end IGBlueprint.Lib.N14_1FinTst
