import MoT.S13C1

/-!
# 15.B2, part B: the times of the pieces of one side in one bead (deterministic)

`Good c`: a simple chord from `0` to `∞`. The time intervals of two pieces on one side are disjoint, the order of the pieces along the ray is the
order along the chord, and every interval of time contains an open interval of times of a piece on either side, if the contacts have no length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S15B2

open MoT.Anc MoT.S13C1 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases contacts contact_order)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {W : Curve} {s : Side} {p p' : Piece}

/-- The piece `p` is on the side `s` of the chord `W`. -/
def On (W : Curve) (s : Side) (p : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p

theorem on_runs (hp : On W s p) (t : Side) : 0 ≤ p.a t ∧ p.a t < p.b t ∧ p.b t ≤ 1 ∧ ContinuousOn (p.u t) (Ioi 0) ∧
    StrictMonoOn (p.u t) (Ioi 0) ∧ p.u t '' Ioi 0 = Ioo (p.a t) (p.b t) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := (hp.2 t).2
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem on_time (hp : On W s p) (t : Side) {x : ℝ} (hx : 0 < x) : p.u t x ∈ Ioo (p.a t) (p.b t) :=
  (on_runs hp t).2.2.2.2.2 ▸ mem_image_of_mem _ hx

/-- **The order along the ray is the order along the chord.** -/
theorem on_order (hc : Good W) (hp : On W s p) (hp' : On W s p') (t : Side) : p.a t < p'.a t ↔ p.a s.opp < p'.a s.opp := by
  have hm : ∀ {p : Piece} {t : Side}, On W s p → p.a t ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨(on_runs h _).1, (on_runs h _).2.1.le.trans (on_runs h _).2.2.1⟩
  have he : ∀ {p : Piece}, On W s p → W.run (p.a s.opp) = (rayCurve s).run (p.a s) := fun {p} h => by
    have h1 := (h.2 s.opp).1.2.1
    have h2 := (h.2 s).1.2.1
    rw [wall_in] at h1
    rw [wall_out] at h2
    exact h1.symm.trans h2
  have hk : ∀ {p : Piece}, On W s p → p.a s.opp ∈ contacts s W := fun h =>
    ⟨hm h, by show _ ∈ shore s; rw [he h]; exact ray_mem_shore s (hm h)⟩
  have key : p.a s < p'.a s ↔ p.a s.opp < p'.a s.opp := by
    rw [← (contact_order hc).lt_iff_lt (hk hp) (hk hp'), ← (ray_height s).lt_iff_lt (hm hp) (hm hp')]
    simp only [Function.comp_apply, he hp, he hp']
  have hst : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]
  rcases hst with rfl | rfl
  exacts [key, Iff.rfl]

/-- **Different pieces on one side have disjoint intervals of time.** -/
theorem on_apart (hc : Good W) (hp : On W s p) (hp' : On W s p') (hU : p.U ≠ p'.U) :
    p.b s.opp ≤ p'.a s.opp ∨ p'.b s.opp ≤ p.a s.opp := by
  obtain ⟨q, hq, hs, hqU, h1, h2⟩ := piece_pocket_times hc hp
  obtain ⟨q', hq', hs', hqU', h1', h2'⟩ := piece_pocket_times hc hp'
  rw [← h1, ← h2, ← h1', ← h2']
  exact S12G.apart_pockets hc hq hq' (hs.trans hs'.symm) fun h => hU (by rw [← hqU, ← hqU', h])

/-- The domain of a piece determines its times. -/
theorem on_same (hc : Good W) (hp : On W s p) (hp' : On W s p') (hU : p.U = p'.U) :
    p.a s.opp = p'.a s.opp ∧ p.b s.opp = p'.b s.opp := by
  obtain ⟨q, hq, hs, hqU, h1, h2⟩ := piece_pocket_times hc hp
  obtain ⟨q', hq', hs', hqU', h1', h2'⟩ := piece_pocket_times hc hp'
  obtain ⟨-, e1, e2⟩ := S12G.same_pocket hc hq hq' (SetLike.coe_injective (OnePoint.coe_injective.image_injective (hqU.trans (hU.trans hqU'.symm))))
  rw [← h1, ← h2, ← h1', ← h2']
  exact ⟨e1, e2⟩

/-- A time at which the chord is in the open half-plane is in the interval of a piece, on either side. -/
theorem on_cover (hc : Good W) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : W.run v ∈ half) (s : Side) :
    ∃ p, On W s p ∧ v ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨q, hq, rfl, hu⟩ := N5_3Fin.interval_exists (σ := s) hc hv fun h' => S12G.shore_not_half h'.2 h
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece_times hc hq
  exact ⟨p, hp, h1.symm ▸ h2.symm ▸ hu⟩

/-- **In every interval of time the chord is somewhere in the open half-plane**, if its contacts with the line have no length. -/
theorem exists_inside (hc : Good W) (h0 : volume W.realTrace = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ v ∈ Ioo a b, W.run v ∈ half := by
  by_contra! H
  have hI : Ioo a b ⊆ Icc 0 1 := fun v hv => ⟨ha.trans hv.1.le, hv.2.le.trans hb⟩
  have hreal : ∀ v ∈ Ioo a b, W.run v = realPt (value (W.run v)).re := fun v hv => by
    have h1 : W.run v ∈ closure half := hc.2.2.2 (N9_8.run_mem_trace W v)
    have h2 : W.run v ≠ pole := fun e => (hv.2.trans_le hb).ne (hc.1 (hI hv) unitInterval.one_mem (e.trans hc.2.2.1.symm))
    obtain ⟨z, hz⟩ : ∃ z : ℂ, W.run v = pt z := by
      cases h : W.run v with
      | none => exact (h2 h).elim
      | some z => exact ⟨z, rfl⟩
    have h3 : 0 ≤ z.im := by
      by_contra! hneg
      have : pt z ∈ closure half := hz ▸ h1
      have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
      obtain ⟨_, ⟨w, hw, rfl⟩, w', hw', e⟩ := mem_closure_iff.1 this _ ho ⟨z, hneg, rfl⟩
      have : w' = w := OnePoint.coe_injective e
      subst this
      exact lt_asymm (show w'.im < 0 from hw) hw'
    have h4 : z.im = 0 := le_antisymm (not_lt.1 fun h => H v hv (hz ▸ ⟨z, h, rfl⟩)) h3
    rw [hz]
    show pt z = pt ((z.re : ℝ) : ℂ)
    congr 1
    exact Complex.ext rfl (by simpa using h4)
  set g : ℝ → ℝ := fun v => (value (W.run v)).re
  have hg : ContinuousOn g (Ioo a b) := by
    have h1 : ContinuousOn (fun v => pt ((g v : ℝ) : ℂ)) (Ioo a b) :=
      (N17_2Window.continuous_run W).continuousOn.congr fun v hv => (hreal v hv).symm
    have h2 : ContinuousOn (fun v => ((g v : ℝ) : ℂ)) (Ioo a b) :=
      OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 h1
    exact (Complex.continuous_re.comp_continuousOn h2).congr fun v _ => (Complex.ofReal_re _).symm
  obtain ⟨v, hv1, hv2⟩ := exists_between hab
  obtain ⟨w, hw1, hw2⟩ := exists_between hv2
  have hv : v ∈ Ioo a b := ⟨hv1, hv2⟩
  have hw : w ∈ Ioo a b := ⟨hv1.trans hw1, hw2⟩
  have hsub : Icc v w ⊆ Ioo a b := fun x hx => ⟨hv1.trans_le hx.1, hx.2.trans_lt hw2⟩
  have hne : g v ≠ g w := fun e => hw1.ne (hc.1 (hI hv) (hI hw) (by rw [hreal v hv, hreal w hw]; exact congrArg realPt e))
  have h1 : uIcc (g v) (g w) ⊆ W.realTrace := by
    refine (intermediate_value_uIcc (by rw [uIcc_of_le hw1.le]; exact hg.mono hsub)).trans ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le hw1.le] at hx
    show realPt (g x) ∈ W.trace
    rw [← hreal x (hsub hx)]; exact N9_8.run_mem_trace W x
  have h2 := measure_mono_null h1 h0
  rw [uIcc, Real.volume_Icc, max_sub_min_eq_abs, ENNReal.ofReal_eq_zero] at h2
  exact hne (sub_eq_zero.1 (abs_nonpos_iff.1 h2)).symm

end MoT.S15B2
