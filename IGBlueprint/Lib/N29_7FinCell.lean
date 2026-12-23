import IGBlueprint.Lib.N29_7FinLim
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N25_1FinLocP

/-! The lenses of the log lines of one good plane ray: their coordinates, the calibration of the
turn, and the change of scale of the chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay} {l : Lens} {a c : Passage}

theorem good_addIndex (h : GoodPlane e) (i : ℤ) : GoodPlane (e.addIndex i) where
  gen := fun t => N26_1Fin.geometricTo_addIndex e i (h.gen t)
  ne := h.ne
  lift := h.lift
  passive := fun c => by
    have h1 := h.passive c
    unfold N21_3.PassiveFrom at h1 ⊢
    have h2 : (fun t : ℝ≥0 => -((e.addIndex i).U (c + t) - (e.addIndex i).U c)) =
        fun t : ℝ≥0 => -(e.U (c + t) - e.U c) := by
      funext t
      show -(e.U (c + t) + i * fullTurn - (e.U c + i * fullTurn)) = _
      ring
    rw [h2]; exact h1
  simple := fun s => by rw [N26_1Fin.inward_addIndex]; exact h.simple s
  side := fun s => by
    have : inn (e.addIndex i) (s : ℝ) = inn e (s : ℝ) := by unfold inn; rw [N26_1Fin.inward_addIndex]
    rw [this]; exact h.side s

theorem log_addIndex (h : LogProps e) (i : ℤ) : LogProps (e.addIndex i) where
  toTipProps := tipProps_addIndex h.toTipProps i
  tip := fun t => ⟨(h.tip t).1, by rw [N26_1Fin.w_addIndex]; exact (h.tip t).2⟩
  ne := h.ne
  lift := h.lift

theorem Fine.addIndex (h : Fine e) (i : ℤ) : Fine (e.addIndex i) :=
  ⟨good_addIndex h.good i, log_addIndex h.log i⟩

theorem deck_zero_fun (v : ℝ → ℂ) : deck 0 ∘ v = v := by funext t; exact deck_zero' _

theorem logSecants_deck (v : ℝ → ℂ) (I : Set ℝ) (j : ℤ) : logSecants I (deck j ∘ v) = logSecants I v := by
  have h : ∀ s t, (deck j ∘ v) s - (deck j ∘ v) t = v s - v t := fun s t => by
    simp only [Function.comp_apply, deck]; ring
  unfold logSecants liftedSecants
  simp only [h]

/-- The log lines of the sampled sequence of a fine ray. -/
theorem sheet_line (hf : Fine e) (p : Seed) (θ : ℝ) (j : ℤ) :
    (sheets p θ e.sequence j).I = univ ∧ (sheets p θ e.sequence j).pos = deck j ∘ e.tipLog ∧
      (sheets p θ e.sequence j).arg = arc e := by
  have h0 : e.addIndex 0 = e := N25_1Fin.addIndex_zero' e
  have h1 := logLine_pos hf.log.toTipProps 0 j ⊤ rfl p θ
  have h2 := logLine_I hf.log.toTipProps 0 j p θ
  rw [h0] at h1 h2
  rw [zero_add] at h1
  refine ⟨h2, h1, ?_⟩
  change logSecants (sheets p θ e.sequence j).I (sheets p θ e.sequence j).pos = _
  rw [show (sheets p θ e.sequence j).I = univ from h2, show (sheets p θ e.sequence j).pos = _ from h1,
    logSecants_deck]
  rfl

theorem sheet_zero (hf : Fine e) (p : Seed) (θ : ℝ) : (sheets p θ e.sequence 0).pos = e.tipLog := by
  rw [(sheet_line hf p θ 0).2.1, deck_zero_fun]

theorem properLine_deck (hf : Fine e) : ProperLine (deck 1 ∘ e.tipLog) := by
  have h := hf.line
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deck; exact (hf.cont.add continuous_const)
  · intro s t hst
    exact h.inj (by simpa [deck] using hst)
  · refine h.lo.congr fun t => ?_
    simp [deck]
  · refine h.hi.congr fun t => ?_
    simp [deck]

/-- **An incident lens of the log lines of a fine ray.** -/
theorem exists_cellmap (hf : Fine e) (p : Seed) (θ : ℝ)
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    LiftOK l ∧ ∃ τ σ, Cellmap e l.liftMap τ σ l.turn := by
  have ha := sheet_zero hf p θ
  have hc := (sheet_line hf p θ 1).2.1
  obtain ⟨h1, τ, σ, h2⟩ := exists_walls (l := l) (by rw [ha]; exact hf.line) (by rw [hc]; exact properLine_deck hf)
    hl.1 hl.2.2
  rw [ha, hc] at h2
  exact ⟨h1, τ, σ, hf, h1.diff, h1.cont, h1.inj, h2, hl.1.2.2.2.2⟩

/-- Calibration in the frozen sense is calibration of the turn on the two walls. -/
theorem calibrated_iff (hf : Fine e) (p : Seed) (θ : ℝ) {F : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ}
    (C : Cellmap e F τ σ T) (hF : l.liftMap = F) (hT : l.turn = T) :
    l.calibrated (sheets p θ e.sequence 0) (sheets p θ e.sequence 1) ↔ Calib e τ σ T := by
  subst hF hT
  obtain ⟨a1, -, a3⟩ := sheet_line hf p θ 0
  have a2 := sheet_zero hf p θ
  obtain ⟨c1, c2, c3⟩ := sheet_line hf p θ 1
  have hinj := hf.line.inj
  have hinj1 := (properLine_deck hf).inj
  have hsym : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → u ≠ v → l.turn u v = l.turn v u := fun u v hu hv huv =>
    (C.turn.2 u ⟨ofReal_clH u, by simpa using hu⟩ v ⟨ofReal_clH v, by simpa using hv⟩
      (by exact_mod_cast huv)).2
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro u v hu huv
      have hv : 0 < v := hu.trans huv
      have := h1 (τ u) (by rw [a1]; trivial) (τ v) (by rw [a1]; trivial) (C.wall.rm hu hv huv) u
        (mem_ray.1.2 hu) v (mem_ray.1.2 hv) (by rw [a2]; exact C.wall.right u hu) (by rw [a2]; exact C.wall.right v hv)
      rw [a3] at this
      simpa [Side.select] using this.symm
    · intro u v huv hv
      have hu : u < 0 := huv.trans hv
      have := h2 (σ v) (by rw [c1]; trivial) (σ u) (by rw [c1]; trivial) (C.wall.la hu hv huv) v
        (mem_ray.2.2 hv) u (mem_ray.2.2 hu) (by rw [c2]; exact C.wall.left v hv) (by rw [c2]; exact C.wall.left u hu)
      rw [c3] at this
      rw [hsym u v hu.ne hv.ne huv.ne]
      simp only [Side.select, ite_true] at this
      linarith
  · intro h
    constructor
    · intro s _ t _ hst x hx y hy hxs hyt
      rw [a2] at hxs hyt
      rw [mem_ray.1] at hx hy
      rw [C.wall.right x hx] at hxs
      rw [C.wall.right y hy] at hyt
      have h1 := hinj hxs
      have h2 := hinj hyt
      subst h1 h2
      rw [a3, h.right x y hx ((C.wall.rm.lt_iff_lt hx hy).1 hst)]
      simp [Side.select]
    · intro s _ t _ hst x hx y hy hxs hyt
      rw [c2] at hxs hyt
      rw [mem_ray.2] at hx hy
      rw [C.wall.left x hx] at hxs
      rw [C.wall.left y hy] at hyt
      have h1 := hinj1 hxs
      have h2 := hinj1 hyt
      subst h1 h2
      have hyx : y < x := (C.wall.la.lt_iff_gt hx hy).1 hst
      rw [c3, hsym x y hx.ne hy.ne hyx.ne', h.left y x hyx hx]
      simp [Side.select]

end IGBlueprint.Lib.N29_7Fin
