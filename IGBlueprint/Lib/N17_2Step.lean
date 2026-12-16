import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Node 17.2: the deterministic chamber step read in a chart, and the cut times

* `firstTime_spec`, `sSup_times_spec`: for `z` on the trace, the first and the last visit times
  of `z` lie in `[0, 1]` and the curve is at `z` then.
* `chamber_glue`: two curves cut into pieces by layouts with the same index set and the same
  order, whose pieces read in a chart `f` are pairwise in `E32 ε m`, and whose cut point read in
  `f` is `ε/32`-far from both ends, are in `E32 ε (m+1)` read in `f`. This is `N17_2Raw.step_raw`
  through the identities `part_map`, `Moves_map_iff`, `fd_map`, `comp_pr`.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N17_2Step

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N17_2Moves
  IGBlueprint.Lib.N17_2Glue IGBlueprint.Lib.N17_2Raw

/-! ### Cut times -/

theorem firstTime_spec {c : Curve} {z : Sph} (hz : z ∈ c.trace) :
    c.firstTime {z} ∈ unitInterval ∧ c.run (c.firstTime {z}) = z := by
  obtain ⟨t₀, ht₀, hrun⟩ := hz
  let S : Set ℝ := {t ∈ unitInterval | c.run t ∈ ({z} : Set Sph)}
  have hScl : IsClosed S := by
    show IsClosed (unitInterval ∩ c.run ⁻¹' {z})
    exact isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run c))
  have hne : S.Nonempty := ⟨t₀, ht₀, hrun⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf S ∈ S := hScl.csInf_mem hne hbdd
  have hle : sInf S ≤ 1 := (csInf_le hbdd ⟨ht₀, hrun⟩).trans ht₀.2
  have e : c.firstTime {z} = sInf S := by
    show sInf (insert 1 S) = sInf S
    rw [csInf_insert hbdd hne, inf_eq_right.2 hle]
  rw [e]
  exact ⟨hmem.1, hmem.2⟩

theorem sSup_times_spec {c : Curve} {z : Sph} (hz : z ∈ c.trace) :
    sSup (c.times z) ∈ unitInterval ∧ c.run (sSup (c.times z)) = z := by
  obtain ⟨t₀, ht₀, hrun⟩ := hz
  have hScl : IsClosed (c.times z) := by
    show IsClosed (unitInterval ∩ c.run ⁻¹' {z})
    exact isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run c))
  have hne : (c.times z).Nonempty := ⟨t₀, ht₀, hrun⟩
  have hbdd : BddAbove (c.times z) := ⟨1, fun t ht => ht.1.2⟩
  exact hScl.csSup_mem hne hbdd

/-! ### Measurability of pieces -/

theorem part_eq_piece (c : Curve) (a b : ℝ) : c.part a b = Curve.ofRaw (piece c.rep a b) := by
  rw [part_eq]
  congr 1
  ext s
  rw [partRaw_apply, piece_apply, N17_2Window.run_eq]

theorem continuous_piece :
    Continuous fun x : RawCurve × ℝ × ℝ => piece x.1 x.2.1 x.2.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  show Continuous fun y : (RawCurve × ℝ × ℝ) × unitInterval =>
    y.1.1 (pr (y.1.2.1 + (y.1.2.2 - y.1.2.1) * (y.2 : ℝ)))
  have hin : Continuous fun y : (RawCurve × ℝ × ℝ) × unitInterval =>
      y.1.2.1 + (y.1.2.2 - y.1.2.1) * (y.2 : ℝ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).add
      (((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd))
  have hpr : Continuous fun y : (RawCurve × ℝ × ℝ) × unitInterval =>
      pr (y.1.2.1 + (y.1.2.2 - y.1.2.1) * (y.2 : ℝ)) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp hin
  exact continuous_eval.comp
    (f := fun y : (RawCurve × ℝ × ℝ) × unitInterval =>
      (y.1.1, pr (y.1.2.1 + (y.1.2.2 - y.1.2.1) * (y.2 : ℝ))))
    ((continuous_fst.comp continuous_fst).prodMk hpr)

/-- Pieces at measurable times are measurable in the curve. -/
theorem measurable_part {a b : Curve → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun c : Curve => c.part (a c) (b c) := by
  have e : (fun c : Curve => c.part (a c) (b c)) =
      (Curve.ofRaw ∘ fun x : RawCurve × ℝ × ℝ => piece x.1 x.2.1 x.2.2) ∘
        fun c => (c.rep, a c, b c) :=
    funext fun c => part_eq_piece c _ _
  rw [e]
  exact (continuous_ofRaw.comp continuous_piece).measurable.comp
    (IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.prodMk (ha.prodMk hb))

/-! ### The chamber step -/

/-- **The deterministic chamber step.** -/
theorem chamber_glue {c c' : Curve} {f : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hc' : c'.trace ⊆ K) (hf : ContinuousOn f K)
    {A : Set ℕ} {u v u' v' : ℕ → ℝ} {e : ℕ → ℕ → Bool} {ε t : ℝ} {m : ℕ}
    (hD : Data A u v) (hD' : Data A u' v')
    (he : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (e i j = true ↔ v i ≤ u j))
    (he' : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (e i j = true ↔ v' i ≤ u' j))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hside : ∀ i ∈ A, v i ≤ t ∨ t ≤ u i)
    (hfar0 : ε / 32 ≤ sdist (f (c.run 0)) (f (c.run t)))
    (hfar1 : ε / 32 ≤ sdist (f (c.run t)) (f (c.run 1)))
    (hp : ∀ i ∈ A, ((c.part (u i) (v i)).map f, (c'.part (u' i) (v' i)).map f) ∈ E32 ε m) :
    (c.map f, c'.map f) ∈ E32 ε (m + 1) := by
  have hstep := step_raw (q := comp f c.rep hf fun u => hc (rep_mem_trace c u))
    (q' := comp f c'.rep hf fun u => hc' (rep_mem_trace c' u)) (ε := ε) (δ := ε / 32) (m := m)
    hD hD' (fun i hi j hj hij => (he i hi j hj hij).symm.trans (he' i hi j hj hij)) ht0 ht1 hside
    (by rw [comp_pr hf hc, comp_pr hf hc]; exact hfar0)
    (by rw [comp_pr hf hc, comp_pr hf hc]; exact hfar1)
    (fun i hi => by
      have h := hp i hi
      simp only [E32, mem_setOf_eq] at h
      rw [part_map hK hc hf, part_map hK hc' hf] at h
      rcases h with h | h
      · exact Or.inl ((Moves_iff _ _ _).1 h)
      · rw [fd_ofRaw] at h
        exact Or.inr h)
  show Moves (c.map f) (ε / 32) (m + 1) ∨ (c.map f).fd (c'.map f) ≤ ε
  rcases hstep with h | h
  · exact Or.inl ((Moves_map_iff hK hc hf _ _).2 h)
  · right
    rw [fd_map hK hc hc' hf]
    exact h

end IGBlueprint.Lib.N17_2Step
