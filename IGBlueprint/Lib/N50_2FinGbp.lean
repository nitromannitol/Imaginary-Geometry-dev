import IGBlueprint.Lib.N50_2FinGbo

/-!
# Node 50.2, `LaterStep`: the deviation of the two arguments along the right wall

`dev`: the argument of a secant of the wall, minus the argument along the walk, minus the lift of the logarithm at the target. It is a multiple of the
period. `Wlk.same`: it has the same value for all secants before the entry of the lower disk and for the secants which end on the side of this disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Path01 br ar0 br_argOf br_cont br_time argMul argDiv)

/-- The deviation of the arguments of a secant. -/
def dev (a : Passage) (W : ℝ → ℂ) (L : ℂ → ℂ → ℝ) (t s s' : ℝ) (p y : ℂ) : ℝ := a.arg s s' - br W t y - L p y

variable {a : Passage} {W : ℝ → ℂ} {L : ℂ → ℂ → ℝ} {ζ : ℂ → ℂ} {c : ℂ} {t s s' : ℝ} {p y : ℂ}

theorem dev_int (hW : Path01 W) (hL : PairLift (closure H \ {0}) ζ L) (hA : liftedSecants univ a.pos a.arg) (ht : t ∈ Ico (0:ℝ) 1) (e : W t = p)
    (hp : p ∈ closure H \ {0}) (hy : y ∈ closure H \ {0}) (hoff : ∀ r ∈ Icc 0 t, W r ≠ y) (h1 : ζ p = a.pos s + c) (h2 : ζ y = a.pos s' + c)
    (hs : s < s') : ∃ j : ℤ, dev a W L t s s' p y = j * fullTurn := by
  have hne : p ≠ y := fun h => hoff t ⟨ht.1, le_rfl⟩ (e.trans h)
  have k1 := hA.2 (s, s') ⟨mem_univ _, mem_univ _, hs⟩
  have k2 := br_argOf ht.1 (hW.seg ht.2) hoff
  have k3 := (hL.2 p hp y hy hne).1
  have k4 := argMul k2 k3
  rw [e, mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm), h1, h2, add_sub_add_right_eq_sub] at k4
  obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff k1 k4
  exact ⟨j, by rw [← hj]; unfold dev; ring⟩

theorem dev_tail (hW : Path01 W) (hL : PairLift (closure H \ {0}) ζ L) (hA : liftedSecants univ a.pos a.arg) (ht : t ∈ Ico (0:ℝ) 1) (e : W t = p)
    (hp : p ∈ closure H \ {0}) (h1 : ζ p = a.pos s + c) {Q : Set ℝ} (hQ : IsPreconnected Q) {σ : ℝ → ℝ} {Y : ℝ → ℂ} (hσ : ContinuousOn σ Q)
    (hY : ContinuousOn Y Q) (h : ∀ u ∈ Q, s < σ u ∧ Y u ∈ closure H \ {0} ∧ (∀ r ∈ Icc 0 t, W r ≠ Y u) ∧ ζ (Y u) = a.pos (σ u) + c) {u u' : ℝ}
    (hu : u ∈ Q) (hu' : u' ∈ Q) : dev a W L t s (σ u) p (Y u) = dev a W L t s (σ u') p (Y u') := by
  refine N29_1.connected_turn_constant hQ (d := fun u => dev a W L t s (σ u) p (Y u)) ?_ (fun u hu => ?_) hu hu'
  · refine (ContinuousOn.sub ?_ ?_).sub ?_
    · exact hA.1.comp (f := fun u : ℝ => (s, σ u)) (continuousOn_const.prodMk hσ) fun u hu => ⟨mem_univ _, mem_univ _, (h u hu).1⟩
    · intro u hu
      exact ContinuousAt.comp_continuousWithinAt (g := br W t) (br_cont ht.1 (hW.seg ht.2) hW.zero (N47_2FinLaw.cl_iff.1 (h u hu).2.1.1) (h u hu).2.2.1) (hY u hu)
    · exact hL.1.comp (f := fun u : ℝ => (p, Y u)) (continuousOn_const.prodMk hY) fun u hu =>
        ⟨hp, (h u hu).2.1, fun e' => (h u hu).2.2.1 t ⟨ht.1, le_rfl⟩ (e.trans e')⟩
  · obtain ⟨k1, k2, k3, k4⟩ := h u hu
    exact dev_int hW hL hA ht e hp k2 k3 h1 k4 k1

variable {d : Host} {F Φ : SphereMap} {j : ℤ} {t₀ s₀ : ℝ} {v : ℝ → ℂ} {tt : ℝ → ℝ}

theorem Wlk.head (K : Wlk d F Φ ζ j W t₀ s₀ v tt) (hL : PairLift (closure H \ {0}) ζ L) (hA : Wpa (wal d .right)) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    (h20 : s₂ ≤ s₀) (hs : s₂ < s') (hy : y ∈ closure H \ {0}) (hoff : ∀ r ∈ Icc 0 (tt s₂), W r ≠ y)
    (h2 : ζ y = (wal d .right).pos s' + j * (2 * π * Complex.I)) :
    dev (wal d .right) W L (tt s₁) s₁ s' (v s₁) y = dev (wal d .right) W L (tt s₂) s₂ s' (v s₂) y := by
  have hsub : Icc s₁ s₂ ⊆ Iic s₀ := fun u hu => hu.2.trans h20
  have hle : ∀ u ∈ Icc s₁ s₂, tt u ≤ tt s₂ := fun u hu => K.mono.monotoneOn (hsub hu) h20 hu.2
  have hoff' : ∀ u ∈ Icc s₁ s₂, ∀ r ∈ Icc 0 (tt u), W r ≠ y := fun u hu r hr => hoff r ⟨hr.1, hr.2.trans (hle u hu)⟩
  refine N29_1.connected_turn_constant (U := Icc s₁ s₂) isPreconnected_Icc (d := fun u => dev (wal d .right) W L (tt u) u s' (v u) y) ?_ (fun u hu => ?_)
    ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩
  · refine (ContinuousOn.sub ?_ ?_).sub ?_
    · exact hA.sec.1.comp (f := fun u : ℝ => (u, s')) (continuousOn_id.prodMk continuousOn_const) fun u hu =>
        ⟨mem_univ _, mem_univ _, hu.2.trans_lt hs⟩
    · exact (br_time (K.mem01 s₂ h20).1 (K.path.seg (K.mem01 s₂ h20).2) hoff).comp (K.cont.mono hsub) fun u hu => ⟨(K.mem01 u (hsub hu)).1, hle u hu⟩
    · exact hL.1.comp (f := fun u : ℝ => (v u, y)) ((K.vc.mono hsub).prodMk continuousOn_const) fun u hu =>
        ⟨K.mem u (hsub hu), hy, fun e' => hoff' u hu (tt u) ⟨(K.mem01 u (hsub hu)).1, le_rfl⟩ ((K.run u (hsub hu)).trans e')⟩
  · exact dev_int K.path hL hA.sec (K.mem01 u (hsub hu)) (K.run u (hsub hu)) (K.mem u (hsub hu)) hy (hoff' u hu) (K.log u (hsub hu)) h2
      (hu.2.trans_lt hs)

theorem Wlk.ne (K : Wlk d F Φ ζ j W t₀ s₀ v tt) {u : ℝ} (hu : u ≤ s₀) (h : s < u) : ∀ r ∈ Icc 0 (tt s), W r ≠ v u := fun r hr e => by
  have hs : s ∈ Iic s₀ := h.le.trans hu
  rw [← K.run u hu] at e
  have := K.path.inj ⟨hr.1, hr.2.trans_lt (K.mem01 s hs).2⟩ (K.mem01 u hu) e
  exact absurd (K.mono hs hu h) (not_lt.2 (this ▸ hr.2))

/-- **The deviation has one value.** -/
theorem Wlk.same (K : Wlk d F Φ ζ j W t₀ s₀ v tt) (hL : PairLift (closure H \ {0}) ζ L) (hA : Wpa (wal d .right)) (hR : ContinuousOn (Rch F) (closure H))
    (hR0 : ∀ z ∈ closure H, Rch F z ∈ closure H \ {0}) (h : s < s') (hs' : s' ≤ s₀) {δ : ℝ} (hδ : 0 < δ) {σ : ℝ → ℝ} (σ0 : σ 0 = s₀)
    (σc : ContinuousOn σ (Icc 0 δ)) (σm : ∀ x ∈ Ioc 0 δ, s₀ < σ x)
    (σζ : ∀ x ∈ Ioc 0 δ, ζ (Rch F x) = (wal d .right).pos (σ x) + j * (2 * π * Complex.I)) :
    dev (wal d .right) W L (tt s) s s' (v s) (v s') = dev (wal d .right) W L t₀ s₀ (σ δ) (Rch F 0) (Rch F δ) := by
  have hs : s ∈ Iic s₀ := h.le.trans hs'
  have hlt : s < s₀ := h.trans_le hs'
  have k1 := dev_tail K.path hL hA.sec (K.mem01 s hs) (K.run s hs) (K.mem s hs) (K.log s hs) (Q := Icc s' s₀) isPreconnected_Icc (σ := fun u => u) (Y := v)
    continuousOn_id (K.vc.mono fun u hu => hu.2) (fun u hu => ⟨h.trans_le hu.1, K.mem u hu.2, K.ne hu.2 (h.trans_le hu.1), K.log u hu.2⟩)
    (u := s') (u' := s₀) ⟨le_rfl, hs'⟩ ⟨hs', le_rfl⟩
  have hoff : ∀ x ∈ Ioc 0 δ, ∀ r ∈ Icc 0 (tt s), W r ≠ Rch F x := fun x hx r hr =>
    K.off r ⟨hr.1, hr.2.trans (by rw [← K.last]; exact (K.mono hs (mem_Iic.2 le_rfl) hlt).le)⟩ x (real_cl' x) (Complex.ofReal_ne_zero.2 hx.1.ne')
  have k2 := dev_tail K.path hL hA.sec (K.mem01 s hs) (K.run s hs) (K.mem s hs) (K.log s hs) (Q := Icc 0 δ) isPreconnected_Icc (σ := σ)
    (Y := fun x : ℝ => Rch F x) σc (hR.comp Complex.continuous_ofReal.continuousOn fun x _ => real_cl' x) (fun x hx => by
      rcases hx.1.eq_or_lt with h1 | h1
      · rw [← h1, σ0, Complex.ofReal_zero, ← K.base]
        exact ⟨hlt, K.mem s₀ (mem_Iic.2 le_rfl), K.ne le_rfl hlt, K.log s₀ (mem_Iic.2 le_rfl)⟩
      · exact ⟨hlt.trans (σm x ⟨h1, hx.2⟩), hR0 _ (real_cl' x), hoff x ⟨h1, hx.2⟩, σζ x ⟨h1, hx.2⟩⟩)
    (u := 0) (u' := δ) ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩
  have k3 := K.head hL hA hlt.le le_rfl (σm δ ⟨hδ, le_rfl⟩) (hR0 _ (real_cl' δ)) (fun r hr => K.off r (by rw [← K.last]; exact hr) δ (real_cl' δ)
    (Complex.ofReal_ne_zero.2 hδ.ne')) (σζ δ ⟨hδ, le_rfl⟩)
  simp only [σ0, Complex.ofReal_zero, ← K.base] at k2
  rw [k1, k2, k3, K.last, K.base]

end IGBlueprint.Lib.N50_2Fin
