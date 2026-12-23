import IGBlueprint.Lib.N40_4FinUpr
import IGBlueprint.Lib.N40_4FinBta

/-!
# Node 40.4: how a line between the two walls runs through a gap

`runs_between`: a fine ray whose line lies between two walls runs through every calibrated lens between them, in the sense of
`N29_8Geo.Runs` (node 29.8 has this for a wall and its next sheet). `ae_wallP`: the first wall line carries its secant argument.
`gap_runs`: the switched ray of a plan in an occupied gap.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)

variable {a b c : Passage} {l : Lens} {e : PlaneRay}

/-- On each interval a line without an arc on either wall has a point off both walls. -/
theorem off_both {f g k : ℝ → ℂ} (hf : ProperLine f) (hk : Continuous k)
    (hr : ∀ x y, x < y → ¬ k '' Icc x y ⊆ range f ∧ ¬ k '' Icc x y ⊆ range g) {s t : ℝ} (hst : s < t) :
    ∃ r ∈ Ioo s t, k r ∉ range f ∧ k r ∉ range g := by
  obtain ⟨s', h1, h2⟩ := exists_between hst
  obtain ⟨t', h3, h4⟩ := exists_between h2
  obtain ⟨_, ⟨r, hr1, rfl⟩, hrf⟩ := not_subset.1 (hr s' t' h3).1
  have hO : k ⁻¹' (range f)ᶜ ∩ Ioo s t ∈ 𝓝 r := inter_mem
    (hk.continuousAt.preimage_mem_nhds ((isClosed_rg hf).isOpen_compl.mem_nhds hrf))
    (Ioo_mem_nhds (h1.trans_le hr1.1) (hr1.2.trans_lt h4))
  obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨_, ⟨x, hx, rfl⟩, hxg⟩ := not_subset.1 (hr r (r + δ / 2) (by linarith)).2
  have h6 := h5 (show x ∈ ball r δ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  exact ⟨x, h6.2, h6.1, hxg⟩

/-- **A line between the walls runs through every calibrated lens between them.** -/
theorem runs_between (ha : LineP a) (hC : ProperLine c.pos) (hf : Fine e)
    (h1 : Below a.pos e.tipLog) (h2 : Below e.tipLog c.pos)
    (hr : ∀ x y, x < y → ¬ e.tipLog '' Icc x y ⊆ range a.pos ∧ ¬ e.tipLog '' Icc x y ⊆ range c.pos)
    (hi : InjOn Complex.exp (a.gapRegion c)) (hl : l.incident a c) (hcal : l.agrees a .right) (p : Seed) (φ : ℝ) :
    N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e) := by
  set b := sheets p φ e.sequence 0 with hb
  have hbP : LineP b := lineP_sheet hf p φ
  have hbe : b.pos = e.tipLog := sheet_zero hf p φ
  obtain ⟨-, -, -, -, t₀, t₁, χ, -, -, -, -, -, -, h⟩ := exists_trip ha.line hbP.line hC (hbe ▸ h1) (hbe ▸ h2) hl hbe
  have hUG : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨z, hz, hU⟩ := hl.2.1
    rw [hU]; exact connectedComponentIn_subset _ _
  have hsep : ∀ z ∈ H, ∀ s : ℝ, ∀ k : ℤ, k ≠ 0 → l.liftMap z ≠ e.tipLog s + 2 * π * k * I := by
    intro z hz s k hk he
    have h3 := line_cl ha.line (b := b) hbP.line hC (hbe ▸ h1) (hbe ▸ h2) (hbe ▸ hr) s
    rw [hbe] at h3
    have h4 := cl_dom hi l.dom.isOpen hUG h3 (lift_open hl.1 hz).1
      (Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by rw [he]; push_cast; ring⟩)
    exact hk (deck_zero_iff (z := e.tipLog s) (by rw [he] at h4; linear_combination h4))
  obtain ⟨-, τ, σ, hW⟩ := exists_walls (l := l) ha.line hC hl.1 hl.2.2
  have hR := h.run fun s t hst hsub => by
    obtain ⟨r, hr1, hra, hrc⟩ := off_both ha.line (hbe ▸ hbP.line.cont) hr hst
    refine ⟨r, hr1, ?_⟩
    obtain ⟨p1, p2⟩ := Trip.pos_spec (hsub (Ioo_subset_Icc_self hr1))
    by_contra hcon
    obtain ⟨x, hx, h3 | h3⟩ := (real_cases p1).resolve_left hcon
    · exact hra ⟨τ x, by rw [← p2, hx, hW.right x h3]⟩
    · exact hrc ⟨σ x, by rw [← p2, hx, hW.left x h3]⟩
  have hup := upright_between ha hbP hC (hbe ▸ h1) (hbe ▸ h2) hl hbe hcal
  obtain ⟨Φ, hΦ, hs, hX⟩ := h.exists_clock hR
  obtain ⟨hA1, hA2⟩ := h.secants
  set A := (boundaryPassage 0 0 (l.traversal b.packedLine)).arg with hA
  set ρ := value ∘ (l.traversal b.packedLine).run with hρ
  refine ⟨hR, ⟨hf, run_valid hR, run_inj hR, h.ok.diff, h.ok.cont, h.ok.inj, hl.1.2.2.2.2, kp_mono hR,
    fun u hu => ?_, fun s hs z hz => h.ext hf hR hsep hs hz,
    hsep, h.start hR, fun s s' h0 hss _ _ => ?_⟩, fun t ht => (Trip.pos_spec ht).2,
    Trip.curve hR h⟩
  · rw [run_eq hu]; exact (Trip.pos_spec (kp_mem hR hu)).2
  · have h0' := h0.trans hss
    obtain ⟨hx, hx'⟩ := hs s h0
    obtain ⟨hy, hy'⟩ := hs s' h0'
    set y := Φ (cp s') with hyd
    have hlt : ∀ u : ℝ, 0 ≤ u → u ≤ s → Φ (cp u) < y := fun u hu hus =>
      hΦ.mono (Ico_subset_Icc_self (cp_mem hu)) (Ico_subset_Icc_self (cp_mem s'.2))
        (cp_lt hu (hus.trans_lt (by exact_mod_cast hss)))
    have hdom : ∀ u ∈ Icc (0 : ℝ) s, (Φ (cp u), y) ∈ secantDomain (Ico (0 : ℝ) 1) := fun u hu =>
      ⟨⟨(hΦ.maps (Ico_subset_Icc_self (cp_mem hu.1))).1, (hlt u hu.1 hu.2).trans hy.2⟩, Ioo_subset_Ico_self hy,
        hlt u hu.1 hu.2⟩
    refine ⟨fun u => A (Φ (cp u)) y, ?_, fun u hu => ?_, ?_, ?_⟩
    · refine ContinuousOn.comp (g := Function.uncurry A) hA1.1 (ContinuousOn.prodMk ?_ continuousOn_const) hdom
      exact hΦ.cont.comp (cp_cont.mono fun u hu => hu.1) fun u hu => Ico_subset_Icc_self (cp_mem hu.1)
    · have h1 := hA1.2 _ (hdom u hu)
      rw [hX, hX, Real.coe_toNNReal _ hu.1]
      exact h1
    · have h1 := hA2 y hy
      have h2 : Φ (cp 0) = 0 := by rw [show cp 0 = 0 by simp [cp], hΦ.zero]
      rw [hX, hX, NNReal.coe_zero, h2]
      show A (Φ (cp 0)) y = _
      rw [h2]
      exact h1
    · have hxy : Φ (cp s) < y := hlt s s.2 le_rfl
      have hI := (sheet_line hf p φ 0).1
      have h1 := hup (Φ (cp s)) hx y hy hxy _ (by rw [hI]; trivial) _ (by rw [hI]; trivial)
        ((h.time_lt hx hy).2 hxy) (h.trav.lift _ hx).symm (h.trav.lift _ hy).symm
      rw [(sheet_line hf p φ 0).2.2, hx', hy'] at h1
      rw [h1, hX, hX]
      rfl

variable {p : Seed} {K : ℝ} {u : StrictPlan}

/-- The lower wall line is a proper line with its secant argument. -/
theorem ae_wallP (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, LineP (wallLines p (walls p h)).1 := by
  filter_upwards [ae_origin_line hp (π/2)] with h h1
  obtain ⟨m, hm⟩ := sector_shift p h
  show LineP (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0)
  rw [hm, (h1.2 m).1]
  exact lineP_sheet (h1.1.addIndex m) p (π/2)

/-- **The switched ray of a plan in an occupied gap.** -/
theorem Btw.runs {d : Walls} {h : PlaneField} (B : Btw u p d h) (hf : Fine (run u p h).e) (hw : LineP (wallLines p d).1)
    (hl : l.occupied p d) :
    N29_8Geo.Runs p u.first (run u p h).e l (timesIn l (run u p h).e) (posIn l (run u p h).e) :=
  runs_between hw B.hc hf (B.pos ▸ B.h1) (B.pos ▸ B.h2) (B.pos ▸ B.fr) B.inj hl.1 hl.2.1 p u.first

theorem Btw.curve {d : Walls} {h : PlaneField} (B : Btw u p d h) (hf : Fine (run u p h).e) (hw : LineP (wallLines p d).1)
    (hl : l.occupied p d) :
    hcurve (runPath (timesIn l (run u p h).e) (posIn l (run u p h).e)) = l.traversal (line u p h).packedLine :=
  (B.runs hf hw hl).curve

end IGBlueprint.Lib.N40_4Fin
