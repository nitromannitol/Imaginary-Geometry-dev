import IGBlueprint.Lib.N72_11FinCore

/-!
# Node 72.11: the assembly

`assemble`: `Stm72_11` from `TailStep`, `LateStep`, `ChartStep`, `NearStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib

/-- **72.11, corrected, from the four steps.** -/
theorem assemble (hTail : TailStep) (hLate : LateStep) (hChart : ChartStep) (hNear : NearStep) : Stm72_11 := by
  intro p hp hc
  obtain ⟨E, hE, hgood, hae⟩ := hNear p hp hc
  have h1 : ∀ᵐ x ∂markedLaw p, ∀ d ∈ E, Tail p.K d.word (d.path p.K x.2) ∧ Late (d.path p.K x.2) := by
    refine (ae_ball_iff hE).2 fun d hd => ?_
    have g := hgood d hd
    exact ae_of_ae_map g.meas (g.law.ae_le ((hTail p.K d.word hp.1 g.legal).and (hLate p.K d.word hp.1 g.legal)))
  filter_upwards [hae, h1] with x ⟨hr, hx⟩ hE1 t B s a b _ hF hO
  obtain ⟨e₀, he₀, hch, -, hfree, -, hmark⟩ := hF
  obtain ⟨ha, hb, hab, hout, -⟩ := hO
  obtain ⟨θ₀, hθ₀⟩ := hChart _ _ he₀ hch
  -- the sums of a frame behind the near end of the interval
  have hsum : ∀ d ∈ E, ∀ θ₁, Turn d.chart d.e θ₁ → ∀ y ∈ s.ray, ∀ y' ∈ s.ray, min |a| |b| < |y'| → θ₁ y = θ₀ y' → d.word.cum s |y| = p.c := by
    intro d hd θ₁ hθ₁ y hy y' hy' hlt h
    have hne : ∀ z ∈ s.ray, z ≠ 0 := fun z hz h0 => by
      rw [h0] at hz
      have : 0 < s.sign * (0 : ℝ) := hz
      simp at this
    obtain ⟨h2, h3⟩ := hθ₁.mem y (hne y hy)
    obtain ⟨h4, h5⟩ := hθ₀.mem y' (hne y' hy')
    obtain ⟨h6, h7⟩ := hmark s y' hy' _ h4 h5
    obtain ⟨h8, h9⟩ := hout y' hy' hlt
    have h10 : ¬IGBlueprint.Lib.N72_2Fin.circleMark p (θ₀ y') := fun h => h8 (h6.2 h)
    rw [((hgood d hd).marks s y hy _ h2 h3).2 (by rw [h]; exact h10), h, ← h7 h10, h9]
  suffices h : ∃ d ∈ E, cis d.e ∈ closure (x.1.dom t) \ x.1.trace t ∧
      (∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = ((d.path p.K x.2).part 0 τ).map d.chart) ∧ Reread B.chart d.chart d.word s a b p.c by
    obtain ⟨d, hd, h2, ⟨τ, hτ, h3⟩, h4⟩ := h
    exact core hr (hgood d hd).chart (hgood d hd).inj h2 hτ h3 (hE1 d hd).1 (hE1 d hd).2 h4
  cases s with
  | right =>
    rw [mem_right] at ha hb
    have hmin : min |a| |b| = a := by rw [abs_of_pos ha, abs_of_pos hb, min_eq_left hab.le]
    obtain ⟨d, hd, he, h2, h3⟩ := hx t e₀ (θ₀ b) e₀ hfree (hθ₀.mem b hb.ne').1.1.le (hθ₀.right b hb) he₀.2.le ⟨(hθ₀.right b hb).le, le_rfl⟩
    obtain ⟨θ₁, hθ₁⟩ := hChart _ _ (hgood d hd).mem (hgood d hd).chart
    refine ⟨d, hd, h2, h3, reread_right hθ₀ hθ₁ ha hab he fun y hy y' hy' h => ?_⟩
    refine hsum d hd θ₁ hθ₁ y (mem_right.2 hy) y' (mem_right.2 (ha.trans hy')) ?_ h
    rw [hmin, abs_of_pos (ha.trans hy')]; exact hy'
  | left =>
    rw [mem_left] at ha hb
    have hmin : min |a| |b| = -b := by rw [abs_of_neg ha, abs_of_neg hb, min_eq_right (neg_le_neg hab.le)]
    obtain ⟨d, hd, he, h2, h3⟩ := hx t e₀ e₀ (θ₀ a) hfree he₀.1.le (hθ₀.left a ha) (hθ₀.mem a ha.ne).1.2.le ⟨le_rfl, (hθ₀.left a ha).le⟩
    obtain ⟨θ₁, hθ₁⟩ := hChart _ _ (hgood d hd).mem (hgood d hd).chart
    refine ⟨d, hd, h2, h3, reread_left hθ₀ hθ₁ hb hab he fun y hy y' hy' h => ?_⟩
    refine hsum d hd θ₁ hθ₁ y (mem_left.2 hy) y' (mem_left.2 (hy'.trans hb)) ?_ h
    rw [hmin, abs_of_neg (hy'.trans hb)]; exact neg_lt_neg hy'

end IGBlueprint.Lib.N72_11Fin
