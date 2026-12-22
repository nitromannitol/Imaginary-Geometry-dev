import IGBlueprint.Lib.N10_9FinWn

/-!
# Node 10.9: a bad window after every past

`win_pat`: near loops, closeness to a protected bank and small disks at the other bank are rare in one window, for every
chart whose banks near the window are given sets at a distance from each other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint logPoint_mem Rim)
open IGBlueprint.Lib.N10_8Fin (zp_zp high_mono low_mono)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The index of the reflected wall point. -/
def pn (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem pn_pn (n : ℕ) : pn (pn n) = n := by unfold pn; split_ifs <;> omega

theorem ws_pn (n : ℕ) : ws (pn n) = -ws n := by
  unfold ws pn
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), show (n + 1) / 2 = n / 2 by omega]; ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega), show (n - 1) / 2 = n / 2 by omega]; ring

theorem ray_im {s : Side} {y : ℂ} (hy : y ∈ Sclosed) (h : logPoint y ∈ closure s.physicalRay) : y.im = bankCoord s := by
  rw [closure_ray] at h
  rcases h with h | h | ⟨x, hx, h⟩
  · exact absurd h logPoint_ne.1
  · exact absurd h logPoint_ne.2
  · rw [← lg_logPoint hy, ← h]
    exact N9_3Fin.lg_bank hx

/-- The two banks are apart near the level `h`. -/
def Apt (K : Side → Set Sph) (h B d : ℝ) : Prop := ∀ s : Side, ∀ y ∈ Sclosed, ∀ y' ∈ Sclosed,
  logPoint y ∈ dl h '' K s → logPoint y' ∈ dl h '' K s.opp → |y.re| ≤ B → |y'.re| ≤ B → 2 * d ≤ ‖y - y'‖

/-- The banks outside the class `P` lie in the wall near the level `h`. -/
def Wal (P : Side → Prop) (K : Side → Set Sph) (h B : ℝ) : Prop :=
  ∀ s, P s ∨ ∀ q ∈ K s, dl h q ∈ Wd B → q ∈ closure s.physicalRay

/-- The union of the protected banks, recentred. -/
def Kp (P : Side → Prop) (K : Side → Set Sph) (h : ℝ) : Set Sph := {q | ∃ s, P s ∧ q ∈ dl h '' K s}

/-- The pattern of a bad window. -/
def BdP (A A' : ℝ) (ρ r : ℕ → ℝ) (δ : ℝ) (P : Side → Prop) (K : Set Sph) : Set Tr :=
  LpP A A' ρ ∪ OnP (NrP A δ K) ∪ {x | ∃ s, ¬ P s ∧ x ∈ OnP (DkP A s r)}

theorem bed_after {Φ Ψ : SphereMap} {K : Side → Set Sph} {h B B' d : ℝ} (hBB : B < B') {P : Side → Prop} {ℓ : ℝ}
    (hS : Scn Φ K h B') (ha : Apt K h B d) (hw : Wal P K h B') (hℓ : ℓ ≤ h - B') (hb : Bnk Φ Ψ P ℓ) :
    Bed (dl h ∘ Ψ) P d B := by
  obtain ⟨b1, -⟩ := hS.after hℓ hb
  have key : ∀ s, ∀ y ∈ bankLog (dl h ∘ Ψ) s, |y.re| ≤ B →
      logPoint (y + h) ∈ K s ∧ dl h (logPoint (y + h)) ∈ Wd B' ∧ dl h (logPoint (y + h)) = logPoint y := fun s y hy hyB => by
    obtain ⟨-, m2, m3⟩ := (bankLog_dl (h := h) (hyB.trans_lt hBB)).1 hy
    exact ⟨b1 s _ m2 m3, m2, by rw [dl_log]; congr 1; ring⟩
  refine ⟨zp_dl hb.zp h, fun s y hy y' hy' h1 h2 => ?_, fun s => (hw s).imp_right fun h1 y hy hyB => ?_⟩
  · obtain ⟨m1, -, m2⟩ := key s y hy h1
    obtain ⟨m3, -, m4⟩ := key s.opp y' hy' h2
    exact ha s y hy.1 y' hy'.1 ⟨_, m1, m2⟩ ⟨_, m3, m4⟩ h1 h2
  · obtain ⟨m1, m2, m3⟩ := key s y hy hyB
    refine ray_im hy.1 ?_
    rw [← m3, dl_ray]
    exact h1 _ m1 m2

/-- **A bad window is rare after every past.** -/
theorem win_pat {k l r A g d θ : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hA : 0 < A) (hg : 0 ≤ g)
    (hd : 0 < d) (hd1 : d ≤ 1) (hθ : 0 < θ) : ∃ (ρ q : ℕ → ℝ) (δ : ℝ), (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧ 0 < δ ∧
      (∀ n, q (pn n) = q n) ∧ ∀ (A' : ℝ) (P : Side → Prop) {Φ : SphereMap} {K : Side → Set Sph} {h : ℝ},
      Scn Φ K h (A + 2 * g + 6) → Apt K h (A + 2 * g + 4) d → Wal P K h (A + 2 * g + 6) →
      ∀ {ℓ : ℝ}, ℓ ≤ h - (A + 2 * g + 6) →
        Win k l r P Φ ℓ (sh h (BdP A A' ρ q δ P (Kp P K h))) (NC h (A + g + 1) g) (ENNReal.ofReal θ) := by
  obtain ⟨m, hm, H1, H2⟩ := window hk hl hr hA (show 0 ≤ 2 * g + 1 by linarith) hd hd1 hθ
  have hgap : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n => by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨fun n => min (min (m.ρ n) (m.ρ (n + 1))) (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)),
    fun n => min (m.r n) (m.r (pn n)), m.δ, fun n => lt_min (lt_min (hm.ρ _) (hm.ρ _)) (hgap n),
    fun n => lt_min (hm.r _) (hm.r _), hm.δ, fun n => by
      show min (m.r (pn n)) (m.r (pn (pn n))) = min (m.r n) (m.r (pn n))
      rw [pn_pn, min_comm],
    fun A' P {Φ K h} hS ha hw {ℓ} hℓ w hwc Ψ hb => ?_⟩
  have hB : Bed (dl h ∘ Ψ) P d (A + (2 * g + 1) + 3) :=
    (bed_after (by linarith) hS ha hw hℓ hb).mono (by linarith)
  obtain ⟨-, b2⟩ := hS.after hℓ hb
  refine (measure_mono ?_).trans (H2 w hwc.1 (dl h ∘ Ψ) P hB hwc.2)
  rintro c ⟨hc, ⟨s, u, t, hsu, hut, ho⟩, hn⟩
  refine ⟨⟨fun s t hst h1 h2 => hn ⟨s, s, t, le_rfl, hst, Or.inl ⟨?_, ?_⟩⟩,
    fun s t hst h1 h2 => hn ⟨s, s, t, le_rfl, hst, Or.inr ⟨?_, ?_⟩⟩⟩, ?_⟩
  · have h3 : high (h + (A + (2 * g + 1))) (Ψ (c.rep s)) := high_dl.1 h1
    exact high_mono (by linarith) h3
  · have h3 : low (h + (A + 1)) (Ψ (c.rep t)) := low_dl.1 h2
    exact low_mono (by linarith) h3
  · have h3 : high (h + -(A + 1)) (Ψ (c.rep s)) := high_dl.1 h2
    exact high_mono (by linarith) h3
  · have h3 : low (h + -(A + (2 * g + 1))) (Ψ (c.rep t)) := low_dl.1 h1
    exact low_mono (by linarith) h3
  have hcm : ∀ t : I, (dl h ∘ Ψ) (c.rep t) ∈ closure half := fun t => dl_half (hb.zp.maps (rep_mem hc t))
  rcases ho with (⟨g1, g2, g3, n, g4, g5⟩ | ⟨⟨g1, y, ⟨σ, hσ, q, hq, rfl⟩, g4⟩, -, -⟩) | ⟨σ, hσ, ⟨g1, n, g4⟩, -, -⟩
  · refine ⟨s, u, t, hsu, hut, g1, Or.inl ⟨g2, ?_⟩⟩
    rcases g5 with g5 | g5
    · exact ⟨n, g4.trans_le ((min_le_left _ _).trans (min_le_left _ _)), g5⟩
    · refine ⟨n + 1, g4.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
      have h1 := dist_triangle_left (dl h (Ψ (c.rep t))) (dl h (Ψ (c.rep u))) (dl h (Ψ (c.rep s)))
      have h2 := g4.trans_le (min_le_right _ _)
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      have g5' : 1 / ((n : ℝ) + 1) < dist (dl h (Ψ (c.rep t))) (dl h (Ψ (c.rep u))) := g5
      have h2' : dist (dl h (Ψ (c.rep s))) (dl h (Ψ (c.rep t))) < 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := h2
      show 1 / ((n : ℝ) + 2) < dist (dl h (Ψ (c.rep s))) (dl h (Ψ (c.rep u)))
      linarith
  · refine ⟨s, s, s, le_rfl, le_rfl, g1, Or.inr (Or.inl ⟨dl h q, ⟨σ, hσ, ?_⟩, g4⟩)⟩
    have h1 : dl h q ∈ Wd (A + 1) := H1 _ (hcm s) g1 _ (dl_half (hS.sub σ hq)) g4
    obtain ⟨p, hp, e⟩ := b2 σ q hσ (wd_mono (by linarith) h1) hq
    exact ⟨p, hp, congrArg (dl h) e⟩
  · exact ⟨s, s, s, le_rfl, le_rfl, g1, Or.inr (Or.inr ⟨σ, hσ, n, g4.trans_le (min_le_left _ _)⟩)⟩

end IGBlueprint.Lib.N10_9Fin
