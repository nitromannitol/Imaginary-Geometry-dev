import IGBlueprint.Lib.N14_1FinTstMem
import IGBlueprint.Lib.N14_1FinTstLim
import IGBlueprint.Lib.N14_1FinTrnCov

/-!
# Node 14.1, uniqueness: the cover

`coverIn`: with probability at least one half the two windows of the left curve are in a compact family of models
without returns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A right curve away from the left wall is apart from it. -/
theorem apt_of (B : ℝ) {η : ℝ} (hη : 0 < η) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {y : Curve} {h : ℝ},
    ¬ Occ y.rep (sh h (Nw .right (B + 1) η)) → Apt (KK .left y) h B d := by
  obtain ⟨δ, hδ, H⟩ := log_dist B (half_pos hη)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun {y h} hn => ?_⟩
  have key : ∀ u ∈ Sclosed, ∀ v ∈ Sclosed, logPoint u ∈ dl h '' KK .left y .left →
      logPoint v ∈ dl h '' KK .left y Side.left.opp → |v.re| ≤ B → 2 * min (δ / 2) 1 ≤ ‖v - u‖ := by
    intro u hu v hv h1 h2 h3
    by_contra h4
    rw [KK_self, dl_rays] at h1
    rw [KK_opp] at h2
    have h5 := H v ⟨hv, h3⟩ u hu (by linarith [min_le_left (δ / 2) 1])
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h2
    refine hn (occ_onP (f := fun t => dl h (y.rep t)).2 ⟨⟨t, ht⟩, ?_⟩)
    have e2 : dl h (y.rep ⟨t, ht⟩) = logPoint v := by rw [← e, ← N17_2Chart.run_coe]
    show dl h (y.rep ⟨t, ht⟩) ∈ NrP (B + 1) η (closure Side.left.physicalRay)
    rw [e2]
    exact ⟨Wd_log.2 (by linarith), _, h1, by linarith⟩
  intro s u hu v hv h1 h2 h3 h4
  cases s
  · rw [norm_sub_rev]; exact key u hu v hv h1 h2 h4
  · exact key v hv u hu h2 h1 h3

variable {k : ℝ} {w : Word}

theorem shore_left (hk : ordinary k) (hw : w.legal) {y : Curve} (hy : Rgt y) {O : Set Tr} (hO : IsOpen O) {p : ℝ≥0∞}
    (h : chordal k (sw .left w (betweenChart (alongRay .left) y))
      {c | Occ (betweenChart (alongRay .left) y ∘ c.rep) O} ≤ p) :
    shoreLaw k w (alongRay .left) y true false {c | Occ c.rep O} ≤ p :=
  (law_occ hk hw (cfg_left hy) hO).trans h

theorem shore_right (hk : ordinary k) (hw : w.legal) {x : Curve} (hx : Lft x) {O : Set Tr} (hO : IsOpen O) {p : ℝ≥0∞}
    (h : chordal k (sw .right w (betweenChart x (alongRay .right)))
      {c | Occ (betweenChart x (alongRay .right) ∘ c.rep) O} ≤ p) :
    shoreLaw k w x (alongRay .right) false true {c | Occ c.rep O} ≤ p :=
  (law_occ hk hw (cfg_right hx) hO).trans h

theorem abs_lev (n : ℕ) (e : End) : |lev n e| = n := by
  cases e <;> simp [lev, End.sign]

theorem lev_ge {H₀ : ℝ} {n : ℕ} (hn : ⌈H₀⌉₊ ≤ n) (e : End) : H₀ ≤ |lev n e| := by
  rw [abs_lev]; exact (Nat.le_ceil _).trans (by exact_mod_cast hn)

/-- A window of a left curve is good. -/
def Okw (a : ℝ) (K : Set Curve) (h : ℝ) (x : Curve) : Prop :=
  arc (4 * a) (moveHeight h x) ∈ K ∧ (noReturn (h + 29 * (4 * a) / 32) (4 * a / 32) x ∧
    noReturn (h - 29 * (4 * a) / 32) (4 * a / 32) x) ∧
    noReturn (h + 15 * a / 16) (a / 16) x ∧ noReturn (h - 15 * a / 16) (a / 16) x

/-- **One window of the left curve.** -/
theorem one_end (hk : ordinary k) (hw : w.legal) {a₀ : ℝ} (h0 : 0 < a₀) : ∃ a, a₀ ≤ a ∧ ∃ θ, 0 < θ ∧ θ < π / 8 ∧
    ∃ K : Set Curve, IsCompact K ∧ (∀ γ ∈ K, Model a θ γ) ∧ ∀ σ, Bichord k w σ → ∀ e : End, ∃ N : ℕ, ∀ n, N ≤ n →
      σ {z | ¬ Okw a K (lev n e) z.1} ≤ ENNReal.ofReal (1 / 4) := by
  have hτ : (0 : ℝ) < 1 / 100 := by norm_num
  set t := ENNReal.ofReal (1 / 100) with ht
  have ht0 : 0 < t := ENNReal.ofReal_pos.2 hτ
  obtain ⟨G, hG, Hr⟩ := ret_gen hk hw .left hτ
  obtain ⟨G', hG', Hb⟩ := bad_gen hk hw .left hτ
  have haa : a₀ ≤ max a₀ (32 * G) := le_max_left _ _
  have haG : 32 * G ≤ max a₀ (32 * G) := le_max_right _ _
  set a := max a₀ (32 * G)
  have ha : 0 < a := h0.trans_le haa
  have hA : 0 < 4 * a + 1 := by linarith
  obtain ⟨η₁, hη₁, Hy⟩ := near_gen hk hw .right hτ (A := 4 * a + 1 + 2 * G' + 4 + 1) (by linarith)
  obtain ⟨d, hd, hd1, Ha⟩ := apt_of (4 * a + 1 + 2 * G' + 4) hη₁
  obtain ⟨ρ, q, hρ, hq, Hb⟩ := Hb hA hd hd1
  obtain ⟨η₂, hη₂, Hx⟩ := near_gen hk hw .left hτ hA
  obtain ⟨θ, hθ, hθ', K, hK, hKm, HK⟩ := exists_models ha hη₂ hρ hq
  refine ⟨a, haa, θ, hθ, hθ', K, hK, hKm, fun σ hσ e => ?_⟩
  obtain ⟨hp, hord, g1, g2⟩ := hσ
  have hL : ∀ᵐ z ∂σ, Lft z.1 := hord.mono fun z hz => ⟨hz.1.1, hz.1.2.2.1, hz.2.2.1⟩
  have hR : ∀ᵐ z ∂σ, Rgt z.2 := hord.mono fun z hz => ⟨hz.1.2.1, hz.1.2.2.2.1, hz.2.2.2⟩
  have mO : ∀ {O : ℕ → Set Tr}, (∀ n, IsOpen (O n)) → ∀ n, MeasurableSet {c : Curve | Occ c.rep (sh (lev n e) (O n))} :=
    fun hO n => measurableSet_occ_rep (isOpen_sh _ (hO n))
  -- the right curve near the left wall
  obtain ⟨N₁, h₁⟩ := limit_bound g2 measurable_fst (A := fun _ => univ) (fun _ => MeasurableSet.univ)
    (mO (O := fun _ => Nw .right (4 * a + 1 + 2 * G' + 4 + 1) η₁) fun _ => isOpen_Nw _ _ _) (p := t + t) (by
      filter_upwards [hL] with z hz
      obtain ⟨H₀, H⟩ := Hy (cfg_right hz)
      exact ⟨⌈H₀⌉₊, fun n hn _ => shore_right hk hw hz (isOpen_sh _ (isOpen_Nw _ _ _)) (H _ (lev_ge hn e))⟩) ht0
  -- bad windows
  obtain ⟨N₂, h₂⟩ := limit_bound g1 measurable_snd
    (fun n => (mO (O := fun _ => Nw .right (4 * a + 1 + 2 * G' + 4 + 1) η₁) (fun _ => isOpen_Nw _ _ _) n).compl)
    (mO (O := fun _ => Bd .left (4 * a + 1) ρ q) fun _ => isOpen_Bd _ _ _ _) (p := t + t) (by
      filter_upwards [hR] with z hz
      obtain ⟨H₀, H⟩ := Hb (cfg_left hz)
      exact ⟨⌈H₀⌉₊, fun n hn hm => shore_left hk hw hz (isOpen_sh _ (isOpen_Bd _ _ _ _)) (H _ (lev_ge hn e) (Ha hm))⟩) ht0
  -- the left curve near the right wall
  obtain ⟨N₃, h₃⟩ := limit_bound g1 measurable_snd (A := fun _ => univ) (fun _ => MeasurableSet.univ)
    (mO (O := fun _ => Nw .left (4 * a + 1) η₂) fun _ => isOpen_Nw _ _ _) (p := t + t) (by
      filter_upwards [hR] with z hz
      obtain ⟨H₀, H⟩ := Hx (cfg_left hz)
      exact ⟨⌈H₀⌉₊, fun n hn _ => shore_left hk hw hz (isOpen_sh _ (isOpen_Nw _ _ _)) (H _ (lev_ge hn e))⟩) ht0
  -- returns
  have ret : ∀ b g : ℝ, G ≤ g → ∃ N : ℕ, ∀ n, N ≤ n → σ {z | ¬ noReturn (lev n e + b) g z.1} ≤ t + t + t := by
    intro b g hg
    obtain ⟨N, h⟩ := limit_bound g1 measurable_snd (A := fun _ => univ) (fun _ => MeasurableSet.univ)
      (mO (O := fun _ => Rt b g) fun _ => isOpen_Rt _ _) (p := t + t) (by
        filter_upwards [hR] with z hz
        obtain ⟨H₀, H⟩ := Hr (b := b) hg (cfg_left hz)
        exact ⟨⌈H₀⌉₊, fun n hn _ => shore_left hk hw hz (isOpen_sh _ (isOpen_Rt _ _)) (H _ (lev_ge hn e))⟩) ht0
    refine ⟨N, fun n hn => le_trans (measure_mono ?_) (h n hn)⟩
    intro z hz
    refine ⟨trivial, ?_⟩
    have hz : ¬ noReturn (lev n e + b) g z.1 := hz
    rw [noReturn_iff (hG.le.trans hg), not_not, ← sh_rt] at hz
    exact hz
  obtain ⟨N₄, h₄⟩ := ret (29 * (4 * a) / 32) (4 * a / 32) (by linarith)
  obtain ⟨N₅, h₅⟩ := ret (-(29 * (4 * a) / 32)) (4 * a / 32) (by linarith)
  obtain ⟨N₆, h₆⟩ := ret (15 * a / 16) (a / 16) (by linarith)
  obtain ⟨N₇, h₇⟩ := ret (-(15 * a / 16)) (a / 16) (by linarith)
  refine ⟨N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + N₇, fun n hn => ?_⟩
  have u2 : ∀ {S T : Set (Curve × Curve)} {b c : ℝ≥0∞}, σ S ≤ b → σ T ≤ c → σ (S ∪ T) ≤ b + c :=
    fun h h' => (measure_union_le _ _).trans (add_le_add h h')
  have hsum := u2 (h₁ n (by omega)) (u2 (h₂ n (by omega)) (u2 (h₃ n (by omega)) (u2 (h₄ n (by omega))
    (u2 (h₅ n (by omega)) (u2 (h₆ n (by omega)) (h₇ n (by omega)))))))
  have e3 : t + t + t = ENNReal.ofReal (3 / 100) := by
    rw [ht, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> norm_num
  refine (measure_mono_ae ?_).trans (hsum.trans ?_)
  · filter_upwards [hL] with z hz hn
    by_contra hnn
    simp only [mem_union, not_or] at hnn
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hnn
    have m1 : ¬ Occ z.2.rep (sh (lev n e) (Nw .right (4 * a + 1 + 2 * G' + 4 + 1) η₁)) := fun h => n1 ⟨trivial, h⟩
    have m4 := not_not.1 n4
    have m5 := not_not.1 n5
    have m6 := not_not.1 n6
    have m7 := not_not.1 n7
    rw [← sub_eq_add_neg] at m5 m7
    exact hn ⟨HK hz.chord (fun h => n2 ⟨m1, h⟩) fun h => n3 ⟨trivial, h⟩, ⟨m4, m5⟩, m6, m7⟩
  · rw [e3, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add,
      ← ENNReal.ofReal_add]
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    all_goals norm_num

/-- **The cover by compact families of models without returns.** -/
theorem coverIn (hk : ordinary k) (hw : w.legal) : CoverIn k w := by
  refine coverIn_of fun a₀ h0 => ?_
  obtain ⟨a, ha, θ, h1, h2, K, hK, hKm, H⟩ := one_end hk hw h0
  refine ⟨a, ha, θ, h1, h2, fun _ => K, fun _ => ⟨hK, hKm⟩, fun σ hσ => ?_⟩
  have := hσ.1
  obtain ⟨N₁, h3⟩ := H σ hσ .bottom
  obtain ⟨N₂, h4⟩ := H σ hσ .top
  refine ⟨N₁ + N₂, fun n hn => ?_⟩
  set S := InK a n (fun _ => K) ∩ InnerOk a n
  have h5 : (univ : Set (Curve × Curve)) ⊆ Prod.fst ⁻¹' S ∪ ({z | ¬ Okw a K (lev n .bottom) z.1} ∪
      {z | ¬ Okw a K (lev n .top) z.1}) := by
    intro z _
    by_cases b1 : Okw a K (lev n .bottom) z.1
    · by_cases b2 : Okw a K (lev n .top) z.1
      · refine Or.inl ⟨fun e => ?_, fun e => ?_⟩ <;> cases e
        exacts [⟨b1.1, b1.2.1⟩, ⟨b2.1, b2.2.1⟩, b1.2.2, b2.2.2]
      · exact Or.inr (Or.inr b2)
    · exact Or.inr (Or.inl b1)
  have h6 : (1 : ℝ≥0∞) ≤ (σ.map Prod.fst) S + 1 / 2 := by
    calc (1 : ℝ≥0∞) = σ univ := measure_univ.symm
      _ ≤ _ := (measure_mono h5).trans (measure_union_le _ _)
      _ ≤ (σ.map Prod.fst) S + (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) :=
        add_le_add (Measure.le_map_apply measurable_fst.aemeasurable _)
          ((measure_union_le _ _).trans (add_le_add (h3 n (by omega)) (h4 n (by omega))))
      _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 2⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
  have h7 : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
  exact (ENNReal.add_le_add_iff_right (a := 1 / 2) (by norm_num)).1 (h7.le.trans h6)

end IGBlueprint.Lib.N14_1FinTst
