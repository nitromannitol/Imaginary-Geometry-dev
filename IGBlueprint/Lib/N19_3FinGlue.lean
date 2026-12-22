import IGBlueprint.Lib.N19_3FinDefs

/-!
# Node 19.3: charts and gluing for one cut

`strip_refl`: the reflected chart. `nice_comp`: the charts of chambers of chambers. `rev_glue`: a reversed path in two
pieces and a path in two pieces, compared piece by piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob mob_translate)
open IGBlueprint.Lib.N17_2Comp (pole_not_mem_half stripChart_comp)
open IGBlueprint.Lib.N17_2Raw (E32 piece pr step_raw)
open IGBlueprint.Lib.N17_2Rev (revRaw)
open IGBlueprint.Lib.N17_2Moves (moves Moves Moves_iff)

variable {f g h S : SphereMap} {U V : Region} {x y p q : Sph}

local notation "cl" => closure (half : Set Sph)

/-! ### Charts -/

theorem strip_post (hS : Mob S) (hf : StripChart f U x y) (hU : U ⊆ half) :
    StripChart (S ∘ f) (S '' U) (S x) (S y) ∧ S '' U ⊆ half :=
  ⟨stripChart_comp pole_not_mem_half (N17_3Fin.mob_strip hS) hf hU, by
    rintro _ ⟨z, hz, rfl⟩; exact hS.half.mapsTo (hU hz)⟩

theorem mob_one : Mob (translate 1) := by simpa using mob_translate 1
theorem mob_neg : Mob (translate (-1)) := by simpa using mob_translate (-1)

/-- **The reflected chart.** -/
theorem strip_refl (hf : StripChart h U x y) (hU : U ⊆ half) :
    StripChart (refl h) (stripMirror '' U) (stripMirror y) (stripMirror x) ∧ stripMirror '' U ⊆ half := by
  obtain ⟨h1, h2⟩ := strip_post mob_one hf hU
  have h3 := N17_3Fin.strip_anti (C := ⟨translate 1 '' U, translate 1 x, translate 1 y⟩) h2 h1
  have h4 : antiExchange '' (translate 1 '' U) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact N3_2.anti_half (h2 hz)
  obtain ⟨h5, h6⟩ := strip_post mob_neg h3 h4
  have e : stripMirror '' U = translate (-1) '' (antiExchange '' (translate 1 '' U)) := by
    rw [image_image, image_image]; rfl
  rw [e]
  exact ⟨h5, h6⟩

theorem refl_refl (h : SphereMap) : refl (refl h) = h := by
  funext z
  show stripMirror (stripMirror (h (antiExchange (antiExchange z)))) = h z
  rw [N15_8Fin.sm_invol, N3_2.anti_invol]

theorem mirror_sub (hV : V ⊆ half) : mirror '' V ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩; exact (N5_4.mirror_mem_half_iff z).2 (hV hz)

/-- **A chart of a chamber read in a chart.** -/
theorem nice_comp (hg : Nice g) (hf : StripChart f V p q) (hV : V ⊆ half) : Nice (g ∘ f) := by
  have hpV : pole ∉ V := fun h => pole_not_mem_half (hV h)
  obtain ⟨U, x, y, hU, h | h⟩ := hg <;> have hpU : pole ∉ U := fun h => pole_not_mem_half (hU h)
  · refine ⟨g '' V, g p, g q, ?_, Or.inl (stripChart_comp hpU h hf hV)⟩
    rintro _ ⟨z, hz, rfl⟩; exact hU (h.1.1.1.2.2.1.mapsTo (hV hz))
  · have h1 := N15_8Fin.strip_mirror hf hpV
    refine ⟨(g ∘ mirror) '' (mirror '' V), (g ∘ mirror) (mirror p), (g ∘ mirror) (mirror q), ?_, Or.inr ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact hU (h.1.1.1.2.2.1.mapsTo (mirror_sub hV hz))
    · have h2 := stripChart_comp hpU h h1 (mirror_sub hV)
      have e : (g ∘ mirror) ∘ (mirror ∘ f ∘ mirror) = (g ∘ f) ∘ mirror := by
        funext z
        show g (mirror (mirror (f (mirror z)))) = g (f (mirror z))
        rw [N1_1.mirror_mirror]
      rw [e] at h2
      exact h2

theorem nice_mirror (hg : Nice g) : Nice (g ∘ mirror) := by
  obtain ⟨U, x, y, hU, h⟩ := hg
  have e : (g ∘ mirror) ∘ mirror = g := funext fun z => congrArg g (N1_1.mirror_mirror z)
  exact ⟨U, x, y, hU, by rw [e]; exact h.symm⟩

theorem nice_cont (hg : Nice g) : ContinuousOn g cl := by
  obtain ⟨U, x, y, hU, h | h⟩ := hg
  · exact h.1.1.2
  · have h1 := h.1.1.2.comp N3_2.continuous_mirror.continuousOn N19_1Rep.mirror_maps
    have e : (g ∘ mirror) ∘ mirror = g := funext fun z => congrArg g (N1_1.mirror_mirror z)
    rwa [e] at h1

/-! ### Two pieces -/

/-- Two intervals fill the unit interval. -/
theorem data_two : N17_2Glue.Data ({0, 1} : Set ℕ) (fun i => (i : ℝ) / 2) fun i => ((i : ℝ) + 1) / 2 := by
  refine ⟨?_, ?_, fun a b ha hab hb => ?_⟩
  · rintro i (rfl | rfl) <;> norm_num
  · rintro i (rfl | rfl) j (rfl | rfl) hij <;> first | exact absurd rfl hij | norm_num
  · rcases lt_or_ge a (1 / 2) with h1 | h1
    · refine ⟨0, Or.inl rfl, (a + min b (1 / 2)) / 2, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        have h2 : a < min b (1 / 2) := lt_min hab h1 <;> have h3 := min_le_left b (1 / 2) <;>
        have h4 := min_le_right b (1 / 2) <;> norm_num <;> linarith
    · refine ⟨1, Or.inr rfl, (a + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> norm_num <;> linarith

/-- **The step for two pieces.** -/
theorem two_raw {q q' : RawCurve} {ε δ : ℝ} {m : ℕ} (h0 : δ ≤ sdist (q (pr 0)) (q (pr (1 / 2))))
    (h1 : δ ≤ sdist (q (pr (1 / 2))) (q (pr 1)))
    (hp0 : moves (piece q 0 (1 / 2)) δ m ∨ matchCost (piece q 0 (1 / 2)) (piece q' 0 (1 / 2)) ≤ ε)
    (hp1 : moves (piece q (1 / 2) 1) δ m ∨ matchCost (piece q (1 / 2) 1) (piece q' (1 / 2) 1) ≤ ε) :
    moves q δ (m + 1) ∨ matchCost q q' ≤ ε := by
  refine step_raw data_two data_two (fun _ _ _ _ _ => Iff.rfl) (t := 1 / 2) (by norm_num) (by norm_num) ?_ h0 h1 ?_
  · rintro i (rfl | rfl) <;> norm_num
  · rintro i (rfl | rfl)
    · have e1 : (((0 : ℕ) : ℝ)) / 2 = 0 := by norm_num
      have e2 : (((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 := by norm_num
      rw [e1, e2]; exact hp0
    · have e1 : (((1 : ℕ) : ℝ)) / 2 = 1 / 2 := by norm_num
      have e2 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
      rw [e1, e2]; exact hp1

section Join

variable {a b a' b' : Curve}

theorem pj_left (hab : a.finish = b.start) (s : unitInterval) {u : unitInterval} (hu : (u : ℝ) = s / 2) :
    WindSwap.pj hab u = a.rep s := by
  rw [N7_3Fin.pj_apply, ite_eq_left (by rw [hu]; linarith [s.2.2]), hu, ← N17_2Chart.run_coe]
  congr 1; ring

theorem pj_right (hab : a.finish = b.start) (s : unitInterval) {u : unitInterval} (hu : (u : ℝ) = (1 + s) / 2) :
    WindSwap.pj hab u = b.rep s := by
  rw [N7_3Fin.pj_apply, ← N17_2Chart.run_coe]
  rcases s.2.1.eq_or_lt with h | h
  · rw [ite_eq_left (by rw [hu, ← h]; norm_num), hu, ← h]
    have e : (2 * ((1 + 0) / 2) : ℝ) = 1 := by norm_num
    rw [e]; exact hab
  · rw [ite_eq_right (by rw [hu]; linarith), hu]
    congr 1; ring

theorem pr_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ((pr t : unitInterval) : ℝ) = t := by
  show ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t
  rw [projIcc_of_mem zero_le_one ⟨h0, h1⟩]

theorem fwd_left (hab : a.finish = b.start) : piece (WindSwap.pj hab) 0 (1 / 2) = a.rep := by
  ext s
  refine pj_left hab s ?_
  rw [pr_val (by linarith [s.2.1]) (by linarith [s.2.2])]; ring

theorem fwd_right (hab : a.finish = b.start) : piece (WindSwap.pj hab) (1 / 2) 1 = b.rep := by
  ext s
  refine pj_right hab s ?_
  rw [pr_val (by linarith [s.2.1]) (by linarith [s.2.2])]; ring

theorem rev_left (hab : a.finish = b.start) : piece (revRaw (WindSwap.pj hab)) 0 (1 / 2) = revRaw b.rep := by
  ext s
  refine pj_right hab (unitInterval.symm s) ?_
  show 1 - ((pr _ : unitInterval) : ℝ) = _
  rw [unitInterval.coe_symm_eq, pr_val (by linarith [s.2.1]) (by linarith [s.2.2])]; ring

theorem rev_right (hab : a.finish = b.start) : piece (revRaw (WindSwap.pj hab)) (1 / 2) 1 = revRaw a.rep := by
  ext s
  refine pj_left hab (unitInterval.symm s) ?_
  show 1 - ((pr _ : unitInterval) : ℝ) = _
  rw [unitInterval.coe_symm_eq, pr_val (by linarith [s.2.1]) (by linarith [s.2.2])]; ring

/-- **A reversed path in two pieces and a path in two pieces.** -/
theorem rev_glue (hab : a.finish = b.start) (hab' : a'.finish = b'.start) {ε : ℝ} {m : ℕ}
    (h0 : ε / 32 ≤ sdist b.finish b.start) (h1 : ε / 32 ≤ sdist a.finish a.start)
    (e1 : (b.rev, a') ∈ E32 ε m) (e2 : (a.rev, b') ∈ E32 ε m) :
    ((a.join b).rev, a'.join b') ∈ E32 ε (m + 1) := by
  have r1 : ∀ c c' : Curve, (c.rev, c') ∈ E32 ε m → moves (revRaw c.rep) (ε / 32) m ∨ matchCost (revRaw c.rep) c'.rep ≤ ε := by
    intro c c' hc
    rcases hc with hc | hc
    · left
      have hc : Moves c.rev (ε / 32) m := hc
      rwa [N17_2Rev.rev_eq, Moves_iff] at hc
    · right
      have hc : c.rev.fd c' ≤ ε := hc
      rw [N17_2Rev.rev_eq, ← N17_2Chart.ofRaw_rep c', CurveBorel.fd_ofRaw] at hc
      exact hc
  have hq := two_raw (q := revRaw (WindSwap.pj hab)) (q' := WindSwap.pj hab') (ε := ε) (δ := ε / 32) (m := m) ?_ ?_
    (by rw [rev_left, fwd_left]; exact r1 _ _ e1) (by rw [rev_right, fwd_right]; exact r1 _ _ e2)
  · show Moves (a.join b).rev (ε / 32) (m + 1) ∨ (a.join b).rev.fd (a'.join b') ≤ ε
    rw [WindSwap.join_eq hab, WindSwap.join_eq hab', N17_2Rev.rev_ofRaw, Moves_iff, CurveBorel.fd_ofRaw]
    exact hq
  · have e3 : revRaw (WindSwap.pj hab) (pr 0) = b.finish := by
      refine (pj_right hab 1 ?_).trans (N1_2.run_eq_rep b 1).symm
      show 1 - ((pr _ : unitInterval) : ℝ) = _
      rw [pr_val le_rfl zero_le_one, Set.Icc.coe_one]; norm_num
    have e4 : revRaw (WindSwap.pj hab) (pr (1 / 2)) = b.start := by
      refine (pj_right hab 0 ?_).trans (N1_2.run_eq_rep b 0).symm
      show 1 - ((pr _ : unitInterval) : ℝ) = _
      rw [pr_val (by norm_num) (by norm_num), Set.Icc.coe_zero]; norm_num
    rw [e3, e4]; exact h0
  · have e3 : revRaw (WindSwap.pj hab) (pr 1) = a.start := by
      refine (pj_left hab 0 ?_).trans (N1_2.run_eq_rep a 0).symm
      show 1 - ((pr _ : unitInterval) : ℝ) = _
      rw [pr_val zero_le_one le_rfl, Set.Icc.coe_zero]; norm_num
    have e4 : revRaw (WindSwap.pj hab) (pr (1 / 2)) = a.finish := by
      refine (pj_left hab 1 ?_).trans (N1_2.run_eq_rep a 1).symm
      show 1 - ((pr _ : unitInterval) : ℝ) = _
      rw [pr_val (by norm_num) (by norm_num), Set.Icc.coe_one]; norm_num
    rw [e3, e4]; exact h1

end Join

end IGBlueprint.Lib.N19_3Fin
