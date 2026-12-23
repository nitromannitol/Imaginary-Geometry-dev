import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N23_1Polarity

/-!
# Node 6.3 from nodes 4.1 and 5.4

* `ae_piece`: the null event for the chords that miss a box around `y`;
* `null_chord`: every null terminal germ set of the terminal reference is null for the reversed
  chord of a legal word (IG.tex 2365-2412);
* **`n6_3_of`**: node 6.3 from the frozen statements of nodes 4.1 and 5.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3

theorem ae_piece {k : ℝ} (hk : flowing k) (h41 : Local41 k) (h54 : Land54 k) {w : Word}
    (hw : w.legal) {M : ℝ} (hM : Within w M) {G : Set Curve} (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) {y R : ℝ} (hR : 0 < R)
    (hyR : R < y - M) :
    ∀ᵐ c ∂chordal k w, Disjoint c.trace (oneBox y R).union → N4_5I.Good c → Over M y c →
      c.rev ∉ G := by
  have hM0 := hM.pos
  obtain ⟨L, hLsub, -, hdom, -⟩ := dom_front hk.1 hw hM hR hyR le_rfl (by linarith)
  have h1 := ae_front hk h41 hw hM (y := y) (t := y - R / 4) (by linarith) h54 (by linarith) hG h0
  set N : Set Curve := {c | ¬(N4_5I.Good c → Over M y c → c.rev ∉ G)} with hN
  have h2 : chordal k ((front k w y (y - R / 4)).word k 0 0) N = 0 := h1
  have h3 := hdom (toMeasurable (chordal k ((front k w y (y - R / 4)).word k 0 0)) N)
    (measurableSet_toMeasurable _ _)
    (measure_mono_null inter_subset_left ((measure_toMeasurable _).trans h2))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with c hc hmiss
  by_contra hno
  exact hc ⟨subset_toMeasurable _ _ hno, hmiss.mono_right hLsub⟩

/-- **The terminal null events of a legal chord.** -/
theorem null_chord {k : ℝ} (hk : flowing k) (h41 : Local41 k) (h54 : Land54 k) {w : Word}
    (hw : w.legal) {G : Set Curve} (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) :
    chordal k w (Curve.rev ⁻¹' G) = 0 := by
  obtain ⟨M, hM⟩ := exists_within w
  have hgood := N4_5I.C3a k w ⟨hk.1, hk.2.le⟩
    (IGBlueprint.Lib.N5_2Fin.ready_of_cum hw.1 fun s => hw.2 s 0 le_rfl) hw
  have hoff : ∀ᵐ c ∂chordal k w, ∀ m : ℕ, (m : ℝ) ≠ 0 → (m : ℝ) ∉ c.realTrace :=
    ae_all_iff.2 fun m => by
      by_cases hm : (m : ℝ) = 0
      · exact Eventually.of_forall fun _ h => absurd hm h
      · exact (N23_1.ae_chordal_real_point_polar hk hw hm).mono fun _ h _ => h
  have hpiece : ∀ᵐ c ∂chordal k w, ∀ m n : ℕ, 1 / ((n : ℝ) + 1) < (m : ℝ) - M →
      Disjoint c.trace (oneBox (m : ℝ) (1 / ((n : ℝ) + 1))).union → N4_5I.Good c →
        Over M (m : ℝ) c → c.rev ∉ G :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => by
      by_cases hmn : 1 / ((n : ℝ) + 1) < (m : ℝ) - M
      · exact (ae_piece hk h41 h54 hw hM hG h0 (by positivity) hmn).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hmn
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hgood, hoff, hpiece] with c hc h1 h2 hcG
  obtain ⟨y₀, hy₀⟩ := exists_over hc hM.pos
  obtain ⟨m, hm⟩ := exists_nat_gt (max y₀ (M + 1))
  have hm1 : y₀ < m := (le_max_left _ _).trans_lt hm
  have hm2 : M + 1 < m := (le_max_right _ _).trans_lt hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith [hM.pos]
  have hmc : realPt (m : ℝ) ∉ c.trace := h1 m hm0
  obtain ⟨η₀, hη₀, hstrip⟩ := strip_small (N9_8.isClosed_trace c) (a := (m : ℝ)) (b := m) (by
    intro x hx
    rw [le_antisymm hx.2 hx.1]
    exact hmc)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη₀
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact h2 m n (by linarith)
    ((hstrip _ hn.le).mono_right (oneBox_sub le_rfl le_rfl le_rfl)) hc (hy₀ m hm1 hmc) hcG

/-- **Node 6.3 from nodes 4.1 and 5.4**, both taken with their exact frozen statements. -/
theorem n6_3_of
    (h41 : ∀ (q : ℝ), 0 < q →
      (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
        Equivalent (A.experiment N q) (B.experiment N q) ∧
        ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
      (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
        w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m))
    (h54 : ∀ (k : ℝ) (w : Word), flowing k → w.ready →
      ∀ (s : Side) (J : Set ℝ) (r : ℝ), OpenReading w s J r → Disjoint J w.marks →
      r ∈ Ioo (crit k) (avoid k) →
      ∀ (a : Curve), Crosscut half a → a.start = pt 0 → a.finish ∈ realPt '' J →
      ∀ (T U : Region), IsOpen T → a.trace ⊆ T → U ∈ 𝓝 (pt 0) →
      Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)})
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have h1 : Local41 k := (h41 k hk.1).1
  have h2 : Land54 k := fun w hw => h54 k w hk hw
  exact n6_3_of_hid' h1 w hk hw fun w' hw' =>
    N6_3Hid.termIdent_of_null hk hw' fun G hG h0 => null_chord hk h1 h2 hw' hG h0

end IGBlueprint.Lib.N6_3Fin
