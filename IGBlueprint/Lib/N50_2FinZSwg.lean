import IGBlueprint.Lib.N50_2FinZInc
import IGBlueprint.Lib.N40_4FinClb

/-!
# Node 50.2, step `LastStep`: a disk of the walls at one point is a disk of the walls at a close point

`Lk.symm`: the link of two lines in the other direction. `Rys`: the rays from two close points are linked. `Rys.swing`: a bounded lens at the
walls of the first point, far from the second point, is a lens at the walls of the second point, with the same chart in the plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_11Fin (line Alt properLine)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N34_5Fin (sheet_pos)
open IGBlueprint.Lib.N40_4Fin (LineP exists_calibrated exists_occupied)

variable {l : Lens} {δ : ℂ} {r₀ r₁ R k : ℝ} {f h : ℝ → ℂ} {E E' F F' : PlaneRay} {d d' : ℤ} {z z' : ℂ}

/-- **The link in the other direction.** -/
theorem Lk.symm (H : Lk f h δ r₀ R) (hF : ∀ t, r₀ ≤ t → f t ∈ Far' δ) : ∃ s₀, Lk h f (-δ) s₀ R := by
  obtain ⟨h1, s₀, φ, h2, h3⟩ := H
  refine ⟨s₀, h2, r₀, φ.symm, h1, fun s => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (φ.symm s)
  rw [φ.apply_symm_apply] at h5
  have h6 := hF _ (φ.symm s).2
  rw [h5]
  exact ⟨lam_far h6, (lam_lam h6).symm⟩

theorem lineP (hE : Nice E) (p : Seed) (θ : ℝ) (n j : ℤ) : LineP (sheets p θ (E.addIndex n).sequence j) := by
  have h1 := sheet_pos hE p θ n j
  refine ⟨by rw [h1]; exact properLine hE _, N36_2Fin.sheet_I hE p θ n j, ?_⟩
  rw [N36_2Fin.sheet_arg hE, h1]
  exact (N29_7Fin.logSecants_deck E.tipLog univ (n + j)).symm

/-- The walls of the rays from one point. -/
abbrev wl (E E' : PlaneRay) (d : ℤ) : Walls := (E.sequence, (E'.addIndex (-d)).sequence)

/-- The rays from the two points `z` and `z'` are linked, with the difference `δ` of the points. -/
structure Rys (E E' F F' : PlaneRay) (d d' : ℤ) (δ : ℂ) (R : ℝ) : Prop where
  nE : Nice E
  nE' : Nice E'
  nF : Nice F
  nF' : Nice F'
  aE : Alt E E' d
  aF : Alt F F' d'
  lk : ∃ (n n' : ℤ) (r r' : ℝ), Lk (line E 0) (line F n) δ r R ∧ Lk (line E' 0) (line F' n') δ r' R ∧ d = n' + d' - n

theorem below_alt (h : Alt E E' d) (nE : Nice E) (nE' : Nice E') (m : ℤ) : Below (line E' m) (line E (m + d)) ∧ Below (line E (m + d)) (line E' (m + 1)) := by
  have key : ∀ {f g : ℝ → ℂ}, ProperLine f → ProperLine g → downSet f ⊆ downSet g → Below f g := fun {f g} hf hg hs =>
    below_of_pt hf hg fun t ht => (N29_5Fin.range_notMem_sides hg t).2 (hs ht)
  exact ⟨key (properLine nE' _) (properLine nE _) (h m).1, key (properLine nE _) (properLine nE' _) (h m).2⟩

/-- The two walls of one side, with the index of the sheet. -/
def pr (k : ℝ) (E E' : PlaneRay) (d : ℤ) (n : ℤ) (s : Side) : Passage × Passage :=
  s.select (sheets (Seed.flow k 0 0) (π / 2) E.sequence n, sheets (Seed.flow k 0 0) (-π / 2) (E'.addIndex (-d)).sequence (n + 1))
    (sheets (Seed.flow k 0 0) (-π / 2) (E'.addIndex (-d)).sequence n, sheets (Seed.flow k 0 0) (π / 2) E.sequence n)

theorem pr_zero (s : Side) : pr k E E' d 0 s = incidentPair k (wl E E' d) s := by unfold pr incidentPair; rw [zero_add]

theorem sheet_pos0 (hE : Nice E) (p : Seed) (θ : ℝ) (n : ℤ) : (sheets p θ E.sequence n).pos = line E n := by
  have := sheet_pos hE p θ 0 n
  rwa [N26_1Fin.addIndex_zero, zero_add] at this

theorem lineP0 (hE : Nice E) (p : Seed) (θ : ℝ) (n : ℤ) : LineP (sheets p θ E.sequence n) := by
  have := lineP hE p θ 0 n
  rwa [N26_1Fin.addIndex_zero] at this

theorem pr_ok (nE : Nice E) (nE' : Nice E') (h : Alt E E' d) (n : ℤ) (s : Side) :
    LineP (pr k E E' d n s).1 ∧ LineP (pr k E E' d n s).2 ∧ Below (pr k E E' d n s).1.pos (pr k E E' d n s).2.pos := by
  cases s
  · refine ⟨lineP0 nE _ _ _, lineP nE' _ _ _ _, ?_⟩
    show Below (sheets _ _ _ _).pos (sheets _ _ _ _).pos
    rw [sheet_pos0 nE, sheet_pos nE']
    have := (below_alt h nE nE' (n - d)).2
    rwa [sub_add_cancel, show n - d + 1 = -d + (n + 1) by ring] at this
  · refine ⟨lineP nE' _ _ _ _, lineP0 nE _ _ _, ?_⟩
    show Below (sheets _ _ _ _).pos (sheets _ _ _ _).pos
    rw [sheet_pos0 nE, sheet_pos nE']
    have := (below_alt h nE nE' (n - d)).1
    rwa [sub_add_cancel, show n - d = -d + n by ring] at this

/-- **A disk at the walls of a close point.** -/
theorem Rys.swing (H : Rys E E' F F' d d' δ R) (hz : z = z' + δ) {s : Side} (hl : l.incident (pr k E E' d 0 s).1 (pr k E E' d 0 s).2)
    (hc : IsCompact (closure (points l.dom))) (hF : closure (points l.dom) ⊆ Far δ) (hR : ∀ ζ ∈ closure (points l.dom), R + 1 / 2 ≤ ζ.re) :
    ∃ l' : Lens, l'.atWalls k (wl F F' d') s ∧ (∀ x ∈ closure half, l'.chartAt z' x = l.chartAt z x) ∧ IsCompact (closure (points l'.dom)) := by
  obtain ⟨o1, o2, -⟩ := pr_ok (k := k) H.nE H.nE' H.aE 0 s
  obtain ⟨n, n', r, r', k1, k2, hd⟩ := H.lk
  obtain ⟨q1, q2, q3⟩ := pr_ok (k := k) H.nF H.nF' H.aF n s
  have hf : Frr l δ := ⟨hl.1, (exists_walls o1.line o2.line hl.1 hl.2.2).1, hc, hF⟩
  have hi : (mv l δ).incident (pr k F F' d' n s).1 (pr k F F' d' n s).2 := by
    cases s
    · refine hf.incident_mv o1.line q1.line o2.line q2.line (r₀ := r) (r₁ := r') (R := R) ?_ ?_ hR hl
      · show Lk (sheets _ _ _ _).pos (sheets _ _ _ _).pos _ _ _
        rw [sheet_pos0 H.nE, sheet_pos0 H.nF]; exact k1
      · show Lk (sheets _ _ _ _).pos (sheets _ _ _ _).pos _ _ _
        rw [sheet_pos H.nE', sheet_pos H.nF']
        have := k2.shift (-d + (0 + 1))
        rwa [← line_shift, add_zero, show -d + (0 + 1) + n' = -d' + (n + 1) by omega] at this
    · refine hf.incident_mv o1.line q1.line o2.line q2.line (r₀ := r') (r₁ := r) (R := R) ?_ ?_ hR hl
      · show Lk (sheets _ _ _ _).pos (sheets _ _ _ _).pos _ _ _
        rw [sheet_pos H.nE', sheet_pos H.nF']
        have := k2.shift (-d + 0)
        rwa [← line_shift, show -d + 0 + n' = -d' + n by omega, add_zero (-d + 0)] at this
      · show Lk (sheets _ _ _ _).pos (sheets _ _ _ _).pos _ _ _
        rw [sheet_pos0 H.nE, sheet_pos0 H.nF]; exact k1
  obtain ⟨m, hm⟩ := exists_calibrated q1 q2 q3 hi
  have hi' := incident_turnBy hi m
  have hdom : points (N36_2Fin.dl (turnBy (mv l δ) m) (-n)).dom = deck (-n) '' (lam δ '' points l.dom) := by
    rw [N36_2Fin.dom_dl]; show deck (-n) '' points (mv l δ).dom = _; rw [hf.dom]
  refine ⟨N36_2Fin.dl (turnBy (mv l δ) m) (-n), ?_, fun x hx => ?_, ?_⟩
  · have e0 : F.sequence = (F.addIndex 0).sequence := by rw [N26_1Fin.addIndex_zero]
    show (N36_2Fin.dl _ _).incident (incidentPair k (wl F F' d') s).1 (incidentPair k (wl F F' d') s).2 ∧
      (N36_2Fin.dl _ _).calibrated (incidentPair k (wl F F' d') s).1 (incidentPair k (wl F F' d') s).2
    rw [← pr_zero]
    cases s
    · have := N36_2Fin.move (l := turnBy (mv l δ) m) (E := F) (E' := F') (θ := π / 2) (θ' := -π / 2) (φ := π / 2) (φ' := -π / 2) (n := 0) (n' := -d')
        (m := 0) (m' := -d') (i := n) (i' := n + 1) (a := 0) (a' := 0 + 1) (j := -n) H.nF H.nF' (by ring) (by ring) (p := Seed.flow k 0 0)
        (by rw [← e0]; exact ⟨hi', hm⟩)
      rw [← e0] at this; exact this
    · have := N36_2Fin.move (l := turnBy (mv l δ) m) (E := F') (E' := F) (θ := -π / 2) (θ' := π / 2) (φ := -π / 2) (φ' := π / 2) (n := -d') (n' := 0)
        (m := -d') (m' := 0) (i := n) (i' := n) (a := 0) (a' := 0) (j := -n) H.nF' H.nF (by ring) (by ring) (p := Seed.flow k 0 0)
        (by rw [← e0]; exact ⟨hi', hm⟩)
      rw [← e0] at this; exact this
  · rw [N36_2Fin.chartAt_dl]; exact hf.chartAt_mv hz hx
  · rw [hdom]
    have h1 : IsCompact (deck (-n) '' (lam δ '' closure (points l.dom))) :=
      (hc.image_of_continuousOn ((lam_cont δ).mono hF)).image (N36_2Fin.dH (-n)).continuous
    exact h1.of_isClosed_subset isClosed_closure (closure_minimal (image_mono (image_mono subset_closure)) h1.isClosed)

/-- **The link in the other direction.** -/
theorem Rys.symm (nE : Nice E) (nE' : Nice E') (nF : Nice F) (nF' : Nice F') (aE : Alt E E' d) (aF : Alt F F' d')
    (H : ∃ (n n' : ℤ) (r r' : ℝ), Lk (line E 0) (line F n) δ r R ∧ Lk (line E' 0) (line F' n') δ r' R ∧ d = n' + d' - n ∧
      (∀ t, r ≤ t → line E 0 t ∈ Far' δ) ∧ ∀ t, r' ≤ t → line E' 0 t ∈ Far' δ) : Rys F F' E E' d' d (-δ) R := by
  obtain ⟨n, n', r, r', k1, k2, hd, f1, f2⟩ := H
  obtain ⟨s, h1⟩ := k1.symm f1
  obtain ⟨s', h2⟩ := k2.symm f2
  have g1 := h1.deck (-n)
  have g2 := h2.deck (-n')
  rw [← line_shift, ← line_eq_deck, neg_add_cancel] at g1 g2
  exact ⟨nF, nF', nE, nE', aF, aE, -n, -n', s, s', g1, g2, by omega⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
