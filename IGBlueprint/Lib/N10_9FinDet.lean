import IGBlueprint.Lib.N10_9FinOcc

/-!
# Node 10.9: no near loops in the physical strip

`exists_cen`: boundedly many levels of the chart strip are close to all clear points of a window. `map_time`:
the times of an image curve. `det_loop`: if the chord, recentered at each of these levels, is in a compact set
of simple chords, then its image has a uniform modulus in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)

local notation "I" => unitInterval

/-- The levels `t j`, `j < N`, are close to the clear points of the window `A`. -/
def Cen (Φ : SphereMap) (d A : ℝ) (N : ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ ζ ∈ Sclosed, Fi Φ ζ → Clr Φ d (F Φ ζ) → |(F Φ ζ).re| ≤ A → ∃ j < N, |ζ.re - t j| ≤ 1

/-- **Boundedly many levels.** -/
theorem exists_cen (A : ℝ) {d : ℝ} (hd : 0 < d) : ∃ N : ℕ, ∀ {Φ : SphereMap}, Zp Φ → ∃ t, Cen Φ d A N t := by
  obtain ⟨ρ, hρ, -, H⟩ := chart_near one_pos
  obtain ⟨T, hT⟩ := (isCompact_win0 A).elim_nhds_subcover' (fun z _ => ball z (ρ * d / 2))
    fun z _ => ball_mem_nhds z (by positivity)
  classical
  refine ⟨T.card, fun {Φ} hΦ => ?_⟩
  set Q : ℂ → ℂ → Prop := fun z ζ => ζ ∈ Sclosed ∧ Fi Φ ζ ∧ Clr Φ d (F Φ ζ) ∧ F Φ ζ ∈ ball z (ρ * d / 2) with hQ
  set e := T.equivFin with he
  refine ⟨fun j => if hj : j < T.card then (Classical.epsilon (Q (e.symm ⟨j, hj⟩).1.1)).re else 0,
    fun ζ hζ hf hc hA => ?_⟩
  have h1 := hT (show F Φ ζ ∈ win0 A from ⟨(F_spec hΦ hζ hf).1, hA⟩)
  obtain ⟨z, hz, hzb⟩ := mem_iUnion₂.1 h1
  refine ⟨e ⟨z, hz⟩, (e ⟨z, hz⟩).2, ?_⟩
  beta_reduce
  rw [dite_eq_left (e ⟨z, hz⟩).2]
  simp only [Fin.eta, Equiv.symm_apply_apply]
  have h2 : Q z.1 (Classical.epsilon (Q z.1)) := Classical.epsilon_spec ⟨ζ, hζ, hf, hc, hzb⟩
  obtain ⟨q1, q2, q3, q4⟩ := h2
  have h3 := H hΦ hd hζ q1 hf q2 hc (by
    rw [← dist_eq_norm]
    calc dist (F Φ ζ) (F Φ (Classical.epsilon (Q z.1))) ≤ dist (F Φ ζ) z + dist (F Φ (Classical.epsilon (Q z.1))) z :=
          dist_triangle_right _ _ _
      _ < ρ * d / 2 + ρ * d / 2 := add_lt_add hzb q4
      _ = ρ * d := by ring)
  have h4 := (Complex.abs_re_le_norm _).trans h3
  rwa [Complex.sub_re, abs_sub_comm] at h4

/-- **The times of an image curve.** -/
theorem map_time {c : Curve} (hc : c.trace ⊆ closure half) {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧ ∀ x, (c.map f).rep (φ x) = f (c.rep x) := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf]
  exact raw_time _

/-- The chord recentred at the level `t`. -/
def shiftC (t : ℝ) (c : Curve) : Curve := c.map (dilation (Real.exp (-t)))

theorem dil_log (t : ℝ) (ζ : ℂ) : dilation (Real.exp (-t)) (logPoint ζ) = logPoint (ζ - t) := by
  show pt (((Real.exp (-t) : ℝ) : ℂ) * Complex.exp ζ) = pt (Complex.exp (ζ - t))
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 2; push_cast; ring

theorem dil_cont (t : ℝ) : Continuous (dilation (Real.exp (-t))) :=
  N61_1.continuous_dilation (Real.exp_pos _).ne'

theorem dil_pt (t : ℝ) (z : ℂ) : dilation (Real.exp (-t)) (pt z) = pt ((Real.exp (-t) : ℝ) * z) := rfl

theorem dil_pole (t : ℝ) : dilation (Real.exp (-t)) pole = pole := rfl

theorem Bed.mono {Φ : SphereMap} {P : Side → Prop} {d B B' : ℝ} (h : Bed Φ P d B) (hB : B' ≤ B) : Bed Φ P d B' where
  zp := h.zp
  sep := fun s y hy y' hy' h1 h2 => h.sep s y hy y' hy' (h1.trans hB) (h2.trans hB)
  side := fun s => (h.side s).imp_right fun h1 y hy hyB => h1 y hy (hyB.trans hB)

/-- **No near loops of the image.** -/
theorem det_loop {K : Set Curve} (hK : compactCurves K) (hKs : ∀ c ∈ K, halfChord c ∧ c.Simple)
    {A g d δ : ℝ} (hA : 0 < A) (hg : 0 ≤ g) (hδ : 0 < δ) (hδd : δ ≤ d) (hd1 : d ≤ 1) {ω : ℝ} (hω : 0 < ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {Φ : SphereMap} {P : Side → Prop}, Bed Φ P d (A + g + 3) → ∀ {c : Curve},
      Ok Φ P d δ A g c → ∀ {N : ℕ} {T : ℕ → ℝ}, Cen Φ δ A N T → (∀ j < N, shiftC (T j) c ∈ K) →
      ∀ s u t : I, s ≤ u → u ≤ t → ∀ x ∈ win0 A, ∀ y ∈ Sclosed, Φ (c.rep s) = logPoint x →
        Φ (c.rep t) = logPoint y → ‖x - y‖ ≤ ρ → ∃ z ∈ Sclosed, Φ (c.rep u) = logPoint z ∧ ‖x - z‖ ≤ ω := by
  obtain ⟨ρg, hρg, H1⟩ := gate hA hg hδ hδd hd1
  obtain ⟨δ₀, hδ₀, H2⟩ := phys_near A hω
  obtain ⟨η, hη, H3⟩ := H2 (min ρg δ₀) (by positivity)
  obtain ⟨ρK, hρK, H4⟩ := loop_log hK hKs 1 hη
  obtain ⟨ρc, hρc, hρc1, H5⟩ := chart_near hρK
  refine ⟨ρc * δ / 2, by positivity, fun {Φ P} hB {c} hc {N T} hT hj s u t hsu hut x hx y hy hsx hty hxy => ?_⟩
  have hΦ := hB.zp
  have hcl := hc.clr hδd hd1 hg hB hx hsx
  have hlt : ‖x - y‖ < ρc * δ := by have : 0 < ρc * δ := by positivity
                                    linarith
  have hltd : ‖x - y‖ < δ := hlt.trans (by nlinarith)
  obtain ⟨n1, n2⟩ := not_end hcl (by rw [sub_self, norm_zero]; exact hδ) hx.1 hsx
  obtain ⟨m1, m2⟩ := not_end hcl hltd hy hty
  have hcc := hc.half.2.2
  obtain ⟨a1, a2⟩ := lg_spec (rep_mem hcc s) n1 n2
  obtain ⟨b1, b2⟩ := lg_spec (rep_mem hcc t) m1 m2
  set ζ := lg (c.rep s) with hζ
  set ζ' := lg (c.rep t) with hζ'
  obtain ⟨f1, f2⟩ := F_eq (Φ := Φ) hx.1 (by rw [a2]; exact hsx)
  obtain ⟨f1', f2'⟩ := F_eq (Φ := Φ) hy (by rw [b2]; exact hty)
  have h6 := H5 hΦ hδ a1 b1 f1 f1' (by rw [f2]; exact hcl) (by rw [f2, f2']; exact hlt)
  obtain ⟨j, hjN, hjt⟩ := hT ζ a1 f1 (by rw [f2]; exact hcl) (by rw [f2]; exact hx.2)
  obtain ⟨φ, hφ, -, hφr⟩ := map_time hcc (dil_cont (T j)).continuousOn
  have g1 : ∀ v z, c.rep v = logPoint z → (shiftC (T j) c).rep (φ v) = logPoint (z - T j) := fun v z hz => by
    rw [shiftC, hφr, hz, dil_log]
  obtain ⟨k1, k2, k3⟩ := H4 _ (hj j hjN) (φ s) (φ u) (φ t) (hφ hsu) (hφ hut) (ζ - T j)
    ⟨by simpa [Sclosed] using a1, by simpa using hjt⟩ (ζ' - T j) (by simpa [Sclosed] using b1)
    (g1 s ζ a2.symm) (g1 t ζ' b2.symm) (by rw [sub_sub_sub_cancel_right, norm_sub_rev]; exact h6)
  have hru : (shiftC (T j) c).rep (φ u) = dilation (Real.exp (-T j)) (c.rep u) := hφr u
  have q1 : c.rep u ≠ pt 0 := fun e => k1 (by rw [hru, e, dil_pt, mul_zero])
  have q2 : c.rep u ≠ pole := fun e => k2 (by rw [hru, e, dil_pole])
  obtain ⟨c1, c2⟩ := lg_spec (rep_mem hcc u) q1 q2
  set ξ := lg (c.rep u) with hξ
  have h7 : ‖ζ - ξ‖ ≤ η := by
    rw [g1 u ξ c2.symm, lg_logPoint (by simpa [Sclosed] using c1), sub_sub_sub_cancel_right] at k3
    exact k3
  have hgate := H1 hB hc a1 a2.symm f1 (by rw [f2]; exact hx.2)
  obtain ⟨e1, e2⟩ := H3 hΦ a1 c1 f1 (by rw [f2]; exact hx.2) (by
    by_cases hcase : ∀ s : Side, min ρg δ₀ ≤ |ζ.im - bankCoord s|
    · exact Or.inl hcase
    · push Not at hcase
      obtain ⟨σ, hσ⟩ := hcase
      refine Or.inr ⟨σ, ?_, (hσ.trans_le (min_le_right _ _)).le⟩
      rcases (hB.mono (show A + 3 ≤ A + g + 3 by linarith)).side σ with h8 | h8
      · exact absurd (hgate σ h8) (not_lt.2 (hσ.trans_le (min_le_left _ _)).le)
      · exact h8) h7
  obtain ⟨e3, e4⟩ := F_spec hΦ c1 e1
  exact ⟨F Φ ξ, e3, by rw [e4, c2], by rw [← f2]; exact e2⟩

end IGBlueprint.Lib.N10_9Fin
