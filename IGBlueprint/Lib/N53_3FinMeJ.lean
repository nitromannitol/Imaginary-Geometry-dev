import IGBlueprint.Lib.N53_3FinMeI

/-!
# Node 53.3, `MeasStep`: the part of the boundary which is visited early

`late_flank`: away from the driver the flank is in the past of an earlier time of the chord. `late_shore`: so are the two old walls, away from the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up Pas strip_data)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig sig_lt)
open IGBlueprint.Lib.N29_5Fin (pk lt)

variable {c : ThinCut} {G : HGraph} {Ts : Set Lens} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {L : Lens} {x₀ l₀ h₀ : ℝ}

theorem Sit.stop (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) : c.stop ∈ Ioo (0 : ℝ) 1 := H.val.2.2.2.2.1

/-- A point of the chord in the lifted plane. -/
theorem Sit.point (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {y : ℝ} (e : c.cut.hydroChart (realPt y) = c.chord.run r) :
    Fl c.l c.cut y = S' (ψ L r) := by
  have hE := H.cfg.era
  have hm : c.chord.run r ∈ closure half := by
    rw [H.crd]; exact (hE.two.ch L H.mem).sub ⟨r, hr, rfl⟩
  rw [hE.two.path L H.mem r hr]
  show unpack (c.l.chart (exchange (c.cut.hydroChart (realPt y)))) = unpack (L.chart (exchange ((N48_4Fin.crd c.K c.p c.h L).run r)))
  rw [e, H.cht (N48_4Fin.exch_closure hm), H.crd]

/-- The tip. -/
theorem Sit.tip (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) : Fl c.l c.cut (driver c) = S' (ψ L c.stop) := by
  refine H.point (Ioo_subset_Icc_self H.stop) ?_
  refine H.cell.cut.tip.trans ?_
  show (c.chord.part 0 c.stop).run 1 = _
  rw [N48_3Fin.part_run _ (Ioo_subset_Icc_self H.stop) ⟨zero_le_one, le_rfl⟩, mul_one]

/-- **The flank away from the driver.** -/
theorem Sit.late_flank (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) {δ : ℝ} (hδ : 0 < δ) : ∃ t ∈ Ioo 0 c.stop,
    ∀ y ∈ Icc (c.newEdge .left) (c.newEdge .right), δ ≤ |y - driver c| → Fl c.l c.cut y ∈ Pas S' (Real.sigmoid (ψ L t)) := by
  obtain ⟨t, ht, h⟩ := H.late δ hδ
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans H.stop.2.le⟩
  refine ⟨t, ht, fun y hy hd => ?_⟩
  have h1 := h y hy hd
  rw [N15_1.trace_part _ le_rfl ht1.1 ht1.2] at h1
  obtain ⟨r, hr, e⟩ := h1
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht1.2⟩
  rw [H.point hr1 e.symm, pas_iff]
  exact ⟨_, (H.cfg.era.two.mono L H.mem).monotoneOn hr1 ht1 hr.2, rfl⟩

/-- The past at an earlier time of the chord has two feet. -/
theorem Sit.feet (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ l' h' : ℝ, Raw (lo c) (up c) (Pas S' (Real.sigmoid (ψ L t))) l' h' := by
  obtain ⟨W₀, hW⟩ := H.part t ht
  rw [H.crd] at hW
  obtain ⟨l', h', R, -⟩ := strip_data H.cfg.era.two H.mem ht hW (U := ⊤) fun _ _ => trivial
  exact ⟨l', h', R⟩

/-- **An old wall away from the driver.** -/
theorem Sit.late_shore (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) {W : ℝ → ℂ} {m e τ X w : ℝ} {k : ℝ → ℝ} {ε : ℝ} (hi : Function.Injective W)
    (hm : ∀ u, W u ∈ Pas S' (Real.sigmoid (ψ L c.stop)) ↔ m ≤ u)
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ m', ∀ u, W u ∈ Pas S' (Real.sigmoid (ψ L t)) ↔ m' ≤ u)
    (he : e ∈ Icc (c.newEdge .left) (c.newEdge .right)) (heW : Fl c.l c.cut e = W m) (hτ : Real.sigmoid m ≤ τ) (hk : ContinuousOn k (Icc (Real.sigmoid m) τ))
    (hk0 : k (Real.sigmoid m) = X) (hX : e = driver c → X = w) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 c.stop, ∀ r ∈ Icc (Real.sigmoid m) τ, r < 1 → ε ≤ |k r - w| → W (lt r) ∈ Pas S' (Real.sigmoid (ψ L t)) := by
  have hE := H.cfg.era
  have hst := H.stop
  have hsm := sig_mem m
  by_cases hd : e = driver c
  · -- the tip is the foot
    have h0 := hX hd
    obtain ⟨η, η0, hη⟩ := Metric.continuousWithinAt_iff.1 (hk (Real.sigmoid m) ⟨le_rfl, hτ⟩) ε hε
    set r₁ := min (Real.sigmoid m + η) ((Real.sigmoid m + 1) / 2) with hr₁
    have r1 : Real.sigmoid m < r₁ := lt_min (by linarith) (by linarith [hsm.2])
    have r2 : r₁ < 1 := (min_le_right _ _).trans_lt (by linarith [hsm.2])
    have r3 : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨hsm.1.trans r1, r2⟩
    have hu : m < lt r₁ := by have := N29_5Fin.lt_strictMono hsm r3 r1; rwa [lt_sig] at this
    -- the visit to the point at `r₁` is before the tip
    have h1 := (hm (lt r₁)).2 hu.le
    rw [pas_iff] at h1
    obtain ⟨y, hy, ey⟩ := h1
    have hy' : y < ψ L c.stop := lt_of_le_of_ne hy fun e0 => by
      have h2 := H.tip
      rw [← hd, heW, ← e0, ey] at h2
      exact hu.ne (hi h2)
    have h3 := (hE.two.cont L H.mem c.stop (Ioo_subset_Icc_self hst)).eventually (lt_mem_nhds hy')
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhdsWithin_iff.1 h3
    set t := max (c.stop / 2) (c.stop - ρ / 2) with ht
    have t1 : 0 < t := lt_max_of_lt_left (by linarith [hst.1])
    have t2 : t < c.stop := max_lt (by linarith [hst.1]) (by linarith)
    have t3 : t ∈ Ioo (0 : ℝ) 1 := ⟨t1, t2.trans hst.2⟩
    have h4 : y < ψ L t := hρ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (c.stop / 2) (c.stop - ρ / 2)],
      Ioo_subset_Icc_self t3⟩
    obtain ⟨m', hm'⟩ := hp t t3
    have h5 : m' ≤ lt r₁ := (hm' _).1 (by rw [pas_iff]; exact ⟨y, h4.le, ey⟩)
    refine ⟨t, ⟨t1, t2⟩, fun r hr hr1 hw => (hm' _).2 (h5.trans ?_)⟩
    have hr0 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsm.1.trans_le hr.1, hr1⟩
    refine N29_5Fin.lt_strictMono.monotoneOn r3 hr0 (not_lt.1 fun hlt => ?_)
    have h6 : dist r (Real.sigmoid m) < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [min_le_left (Real.sigmoid m + η) ((Real.sigmoid m + 1) / 2)]
    have h7 := hη hr h6
    rw [hk0, h0, Real.dist_eq] at h7
    exact absurd h7 (not_lt.2 hw)
  · have h1 : 0 < |e - driver c| := abs_pos.2 (sub_ne_zero.2 hd)
    obtain ⟨t, ht, h2⟩ := H.late_flank h1
    have h3 := h2 e he le_rfl
    rw [heW] at h3
    obtain ⟨m', hm'⟩ := hp t ⟨ht.1, ht.2.trans hst.2⟩
    refine ⟨t, ht, fun r hr hr1 _ => (hm' _).2 (((hm' _).1 h3).trans ?_)⟩
    have := (N53_2Fin.lt_mono_le hsm ⟨hsm.1.trans_le hr.1, hr1⟩).2 hr.1
    rwa [lt_sig] at this

end IGBlueprint.Lib.N53_3Fin.Me
