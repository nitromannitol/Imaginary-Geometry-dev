import IGBlueprint.Lib.N44_2FinLft

/-!
# Node 44.2, step `EdgeStep`: the bank of the first arc and the target

`J` is the arm of the other colour from the seed `z` to the real point `p'`, `T` the lift of the rest of the arm from its first landing
`x` to the real point `p`, and `N` a connected set in the slit chart of the first arc, which joins a point `u` of a bank to the
coordinate `t` of the target `e`. The bank and the position of the target determine each other.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open QuantumZipper (Hbar)

variable {c : Curve} {z : ℂ} {x : ℝ} {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} {J N T : Set ℂ} {e p p' u t s : ℝ}

/-- The other arm, off the arc. -/
structure Other (c : Curve) (z : ℂ) (x p' : ℝ) (J : Set ℂ) : Prop where
  comp : IsCompact J
  conn : IsPreconnected J
  sub : J ⊆ Hbar
  seed : z ∈ J
  foot : (p' : ℂ) ∈ J
  ne : p' ≠ x
  meet : ∀ v ∈ J, v ∈ c.finiteTrace → v = z

/-- A connected set in the slit chart from the point `u` of a bank to the coordinate `t` of `e`. -/
structure Reach (Φ : ℂ → ℂ) (x e u t : ℝ) (J N : Set ℂ) : Prop where
  comp : IsCompact N
  conn : IsPreconnected N
  sub : N ⊆ Hbar
  bank : (u : ℂ) ∈ N
  goal : (t : ℂ) ∈ N
  val : Φ t = e
  ne : e ≠ x
  off : ∀ v ∈ N, Φ v ∉ J

variable (P : PlnC c z x Φ τ op sd ot) (hA : ArcC c z x)
include P hA

/-- **The lifts of the other arm and of the path do not cross.** -/
theorem side_alt (hJ : Other c z x p' J) (hN : Reach Φ x e u t J N) (hs : Φ s = p') (h1 : ot < s) (h0 : u ∈ Ioo 0 ot) :
    (u < sd → ¬ (x < e ∧ e < p')) ∧ (sd < u → x < e ∧ e < p') := by
  have o1 := P.sdp
  have o2 := P.otp
  have LJ := lift_conn P hA hJ.comp hJ.conn hJ.sub hJ.meet
  have CJ := lift_compact P hJ.comp
  have hdis : ¬ ((Hbar ∩ Φ ⁻¹' J) ∩ N).Nonempty := fun ⟨v, hv, hv'⟩ => hN.off v hv' hv.2
  have msd : (sd : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (sd : ℂ).im; simp, by show Φ sd ∈ J; rw [P.atS]; exact hJ.seed⟩
  have ms : (s : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (s : ℂ).im; simp, by show Φ s ∈ J; rw [hs]; exact hJ.foot⟩
  have hxp : x < p' := ((crd_lt P hA hs hs hJ.ne hJ.ne).1.2).2 h1
  have hiff : (x < e ∧ e < p') ↔ ot < t ∧ t < s := by
    obtain ⟨⟨-, k1⟩, -, k2⟩ := crd_lt P hA hs hN.val hJ.ne hN.ne
    obtain ⟨-, -, k3⟩ := crd_lt P hA hN.val hs hN.ne hJ.ne
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨k1.1 h2, k3 h3 h2⟩
    · rintro ⟨h2, h3⟩
      refine ⟨k1.2 h2, lt_of_not_ge fun h4 => ?_⟩
      rcases h4.eq_or_lt with h5 | h5
      · exact hdis ⟨s, ms, by
          have : t = s := P.injO (e : ℂ) (by simp) (by exact_mod_cast hN.ne) _ _ hN.val (by rw [hs, h5])
          rw [← this]; exact hN.goal⟩
      · linarith [k2 h5 hxp]
  rw [hiff]
  have hout := out_of_real P hA hN.val hN.ne
  constructor
  · rintro h2 ⟨h3, h4⟩
    exact hdis (chords_meet CJ LJ (fun v hv => hv.1) hN.comp hN.conn hN.sub msd ms hN.goal hN.bank (by linarith) h4 (.inl h2))
  · intro h2
    by_contra h3
    have h4 : t < sd ∨ s < t := by
      rcases hout with h4 | h4
      · exact .inl (by linarith)
      · refine .inr (lt_of_le_of_ne (not_lt.1 fun h5 => h3 ⟨h4, h5⟩) fun h5 => hdis ⟨s, ms, by rw [h5]; exact hN.goal⟩)
    exact hdis (chords_meet CJ LJ (fun v hv => hv.1) hN.comp hN.conn hN.sub msd ms hN.bank hN.goal h2 (by linarith [h0.2]) h4)

omit hA in
theorem side_alt' (hA : ArcC c z x) (hJ : Other c z x p' J) (hN : Reach Φ x e u t J N) (hp : x < p') (h0 : u ∈ Ioo 0 ot) :
    (u < sd → ¬ (x < e ∧ e < p')) ∧ (sd < u → x < e ∧ e < p') := by
  obtain ⟨s, hs, -, h⟩ := exists_crd P hJ.ne
  exact side_alt P hA hJ hN hs (h hp) h0

/-- The lift `T` of the second stage, from the west access of the landing point to the coordinate `s` of the end `p`. -/
structure Stage2 (Φ : ℂ → ℂ) (x p s : ℝ) (J T : Set ℂ) : Prop where
  comp : IsCompact T
  conn : IsPreconnected T
  sub : T ⊆ Hbar
  west : (0 : ℂ) ∈ T
  goal : (s : ℂ) ∈ T
  val : Φ s = p
  low : p < x
  off : ∀ v ∈ T, Φ v ∉ J

/-- **With a second stage**: the foot of the other arm is beyond the landing point, and the target is outside the interval between the
feet, or between the landing point and the other foot. -/
theorem side_two (hJ : Other c z x p' J) (hN : Reach Φ x e u t J N) (hT : Stage2 Φ x p s J T) (hTN : ∀ v ∈ T, v ∉ N) (hpp : p < p')
    (h0 : u ∈ Ioo 0 ot) : x < p' ∧ (u < sd → e < p ∨ p' < e) ∧ (sd < u → x < e ∧ e < p') := by
  have o1 := P.sdp
  have o2 := P.otp
  have LJ := lift_conn P hA hJ.comp hJ.conn hJ.sub hJ.meet
  have CJ := lift_compact P hJ.comp
  have msd : (sd : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (sd : ℂ).im; simp, by show Φ sd ∈ J; rw [P.atS]; exact hJ.seed⟩
  have hpx : p ≠ x := hT.low.ne
  have hs0 : s < 0 := ((crd_lt P hA hT.val hT.val hpx hpx).1.1).1 hT.low
  -- the foot of the other arm
  have hxp : x < p' := by
    by_contra hcon
    have h1 : p' < x := lt_of_le_of_ne (not_lt.1 hcon) hJ.ne
    obtain ⟨t', ht', h2, -⟩ := exists_crd P hJ.ne
    have h3 : s < t' := (crd_lt P hA hT.val ht' hpx hJ.ne).2.1 hpp h1
    have mt : (t' : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (t' : ℂ).im; simp, by show Φ t' ∈ J; rw [ht']; exact hJ.foot⟩
    obtain ⟨v, hv, hv'⟩ := chords_meet (α := s) (β := 0) (s := t') (e := sd) hT.comp hT.conn hT.sub CJ LJ (fun v hv => hv.1) hT.goal
      (by simpa using hT.west) mt msd h3 (h2 h1) (.inr o1)
    exact hT.off v hv hv'.2
  obtain ⟨a1, a2⟩ := side_alt' P hA hJ hN hxp h0
  refine ⟨hxp, fun h1 => ?_, a2⟩
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h2 : e ≤ x := by
    by_contra h2
    refine a1 h1 ⟨not_le.1 h2, lt_of_le_of_ne hcon.2 fun h3 => ?_⟩
    exact hN.off _ hN.goal (by rw [hN.val, h3]; exact hJ.foot)
  have h3 : e < x := lt_of_le_of_ne h2 hN.ne
  have h4 : t < 0 := ((crd_lt P hA hN.val hN.val hN.ne hN.ne).1.1).1 h3
  have h5 : s < t := by
    rcases hcon.1.eq_or_lt with h6 | h6
    · refine absurd hN.goal (hTN _ ?_)
      have : t = s := P.injO (e : ℂ) (by simp) (by exact_mod_cast hN.ne) _ _ hN.val (by rw [hT.val, h6])
      rw [this]; exact hT.goal
    · exact (crd_lt P hA hT.val hN.val hpx hN.ne).2.1 h6 h3
  obtain ⟨v, hv, hv'⟩ := chords_meet (α := s) (β := 0) (s := t) (e := u) hT.comp hT.conn hT.sub hN.comp hN.conn hN.sub hT.goal
    (by simpa using hT.west) hN.goal hN.bank h5 h4 (.inr h0.1)
  exact hTN v hv hv'

omit hA in
/-- **With a second stage**, the foot of the other arm is beyond the landing point. -/
theorem stage_lt (hA : ArcC c z x) (hJ : Other c z x p' J) (hT : Stage2 Φ x p s J T) (hpp : p < p') : x < p' := by
  have o1 := P.sdp
  have LJ := lift_conn P hA hJ.comp hJ.conn hJ.sub hJ.meet
  have CJ := lift_compact P hJ.comp
  have msd : (sd : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (sd : ℂ).im; simp, by show Φ sd ∈ J; rw [P.atS]; exact hJ.seed⟩
  by_contra hcon
  have h1 : p' < x := lt_of_le_of_ne (not_lt.1 hcon) hJ.ne
  obtain ⟨t', ht', h2, -⟩ := exists_crd P hJ.ne
  have h3 : s < t' := (crd_lt P hA hT.val ht' hT.low.ne hJ.ne).2.1 hpp h1
  have mt : (t' : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (t' : ℂ).im; simp, by show Φ t' ∈ J; rw [ht']; exact hJ.foot⟩
  obtain ⟨v, hv, hv'⟩ := chords_meet (α := s) (β := 0) (s := t') (e := sd) hT.comp hT.conn hT.sub CJ LJ (fun v hv => hv.1) hT.goal
    (by simpa using hT.west) mt msd h3 (h2 h1) (.inr o1)
  exact hT.off v hv hv'.2

omit hA in
/-- If the foot of the other arm and then the target lie before the landing point, the bank is the west bank. -/
theorem side_low (hA : ArcC c z x) (hJ : Other c z x p' J) (hN : Reach Φ x e u t J N) (h1 : p' < e) (h2 : e < x) : u ≤ sd := by
  have o1 := P.sdp
  have LJ := lift_conn P hA hJ.comp hJ.conn hJ.sub hJ.meet
  have CJ := lift_compact P hJ.comp
  have msd : (sd : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (sd : ℂ).im; simp, by show Φ sd ∈ J; rw [P.atS]; exact hJ.seed⟩
  obtain ⟨t', ht', h3, -⟩ := exists_crd P hJ.ne
  have mt : (t' : ℂ) ∈ Hbar ∩ Φ ⁻¹' J := ⟨by show 0 ≤ (t' : ℂ).im; simp, by show Φ t' ∈ J; rw [ht']; exact hJ.foot⟩
  have h4 : t' < t := (crd_lt P hA ht' hN.val hJ.ne hN.ne).2.1 h1 h2
  have h5 : t < 0 := ((crd_lt P hA hN.val hN.val hN.ne hN.ne).1.1).1 h2
  by_contra hcon
  obtain ⟨v, hv, hv'⟩ := chords_meet (α := t') (β := sd) (s := t) (e := u) CJ LJ (fun v hv => hv.1) hN.comp hN.conn hN.sub mt msd
    hN.goal hN.bank h4 (h5.trans o1) (.inr (not_le.1 hcon))
  exact hN.off v hv' hv.2

end IGBlueprint.Lib.N44_2Fin
