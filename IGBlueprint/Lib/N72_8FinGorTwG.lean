import IGBlueprint.Lib.N72_8FinGorTwD
import IGBlueprint.Lib.N72_8FinGorTwF
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N40_3FinPerSlf
import IGBlueprint.Lib.N59_1FinRst

/-!
# Node 72.8, `TwinStep`: the two restarts in one picture

`Close`: the two walks close to the common real point, in a disc in which the map `ψ` between their planes is a `Bri`. `Close.seen`: the parts of the two walks before the
restarts agree in this disc. `Close.tip`: the tips correspond.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (seen seen_iff same_before arc_run)
open IGBlueprint.Lib.N62_8Fin (Sample)
open QuantumZipper (Hbar)

variable {C : Set Sample} {k θ : ℝ} {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X Y : Curve} {σ : Side} {t v z : ℝ}
  {A : Curve} {b : Steps} {G : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {o y ρ ε : ℝ} {κ : ℝ → ℝ}
  {A' : Curve} {b' : Steps} {G' : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ}

/-! ### One walk -/

theorem Look.ends (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) : o - ε ∈ Icc (o - ε) (o + ε) ∧ o ∈ Icc (o - ε) (o + ε) :=
  ⟨⟨le_rfl, by linarith [L.tpos]⟩, ⟨by linarith [L.tpos], by linarith [L.tpos]⟩⟩

/-- From the walk to the curve. -/
theorem Look.push (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) {s : ℝ} (hs : s ∈ Icc (o - ε) (o + ε)) {ζ : ℂ} (h : A.run s = pt ζ) :
    ζ ∈ ball (y : ℂ) ρ ∧ X.run (κ s) = pt (φ ζ) := by
  obtain ⟨w, hw, h1, h2⟩ := L.run s hs
  obtain rfl : w = ζ := OnePoint.coe_injective (h1.symm.trans h)
  exact ⟨hw, h2⟩

/-- From the curve to the walk. -/
theorem Look.pull (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) {s : ℝ} (hs : s ∈ Icc (o - ε) (o + ε)) {ζ : ℂ} (hζ : ζ ∈ ball (y : ℂ) ρ)
    (h : X.run (κ s) = pt (φ ζ)) : A.run s = pt ζ := by
  obtain ⟨w, hw, h1, h2⟩ := L.run s hs
  rw [h1, L.inj hw hζ (OnePoint.coe_injective (h2.symm.trans h))]

/-- The times of the curve are times of the walk. -/
theorem Look.find (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) {m n : ℝ} (hm : m ∈ Icc (o - ε) (o + ε)) (hn : n ∈ Icc (o - ε) (o + ε)) (hmn : m ≤ n) {p : ℝ}
    (hp : p ∈ Icc (κ m) (κ n)) : ∃ s ∈ Icc m n, κ s = p :=
  intermediate_value_Icc hmn (L.clk.mono (Icc_subset_Icc hm.1 hn.2)) hp

/-! ### Two walks -/

/-- **The two walks close to the common point.** The restarts are at the times `u` and `e`. -/
structure Close (X Y A A' : Curve) (φ φ' ψ : ℂ → ℂ) (α : ℂ → ℝ) (σ : Side) (κ κ' : ℝ → ℝ) (o o' ε ε' y y' ρ' r t v u e : ℝ) : Prop where
  bri : Bri ψ α y r
  at_ : ψ y = y'
  val : ∀ w ∈ ball (y : ℂ) r, ψ w ∈ ball (y' : ℂ) ρ' ∧ φ' (ψ w) = φ w
  side : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) r → 0 < σ.sign * v ∧ 0 < σ.sign * (ψ v).re
  far : ∀ ζ ∈ ball (y : ℂ) r, (pt ζ ∉ A.run '' Icc 0 (o - ε) ∧ pt (φ ζ) ∉ X.run '' Icc 0 (κ (o - ε))) ∧
    pt (ψ ζ) ∉ A'.run '' Icc 0 (o' - ε') ∧ pt (φ ζ) ∉ Y.run '' Icc 0 (κ' (o' - ε'))
  hu : u ∈ Ioc (o - ε) o
  he : e ∈ Ioc (o' - ε') o'
  hin : ∀ s ∈ Icc u o, ∃ ζ ∈ ball (y : ℂ) r, A.run s = pt ζ
  hm : X.part 0 t = Y.part 0 v
  hue : X.part (κ u) t = Y.part (κ' e) v

variable {ψ : ℂ → ℂ} {α : ℂ → ℝ} {r u e : ℝ}

theorem Close.ne (Q : Close X Y A A' φ φ' ψ α σ κ κ' o o' ε ε' y y' ρ' r t v u e) {ζ : ℂ} (h : ζ ∈ ball (y : ℂ) r) (hH : ζ ∈ Hbar) : ζ ≠ 0 ∧ ψ ζ ≠ 0 := by
  constructor <;> intro h0
  · have := (Q.side 0 (by rw [Complex.ofReal_zero, ← h0]; exact h)).1
    rw [mul_zero] at this; exact lt_irrefl _ this
  · rcases (show (0 : ℝ) ≤ ζ.im from hH).eq_or_lt with h1 | h1
    · have e1 := N59_1Fin.real_of h1.symm
      rw [e1] at h h0
      have := (Q.side _ h).2
      rw [h0, Complex.zero_re, mul_zero] at this; exact lt_irrefl _ this
    · have h2 : 0 < (ψ ζ).im := Q.bri.up ζ h h1
      rw [h0] at h2; exact lt_irrefl _ h2

/-- The curves agree until the restarts. -/
theorem Close.before (Q : Close X Y A A' φ φ' ψ α σ κ κ' o o' ε ε' y y' ρ' r t v u e) (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ)
    (L' : Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ') (hX : X.Simple) (hY : Y.Simple) (h1 : t ∈ Ioo (0 : ℝ) 1) (h2 : v ∈ Ioo (0 : ℝ) 1) :
    (u ∈ Icc (o - ε) (o + ε) ∧ e ∈ Icc (o' - ε') (o' + ε') ∧ κ u ∈ Ioc 0 t ∧ κ' e ∈ Ioc 0 v) ∧ X.run (κ u) = Y.run (κ' e) ∧
      X.run '' Icc 0 (κ u) = Y.run '' Icc 0 (κ' e) ∧ X.run '' Icc (κ u) t = Y.run '' Icc (κ' e) v := by
  have mu : u ∈ Icc (o - ε) (o + ε) := ⟨Q.hu.1.le, by linarith [Q.hu.2, L.tpos]⟩
  have me : e ∈ Icc (o' - ε') (o' + ε') := ⟨Q.he.1.le, by linarith [Q.he.2, L'.tpos]⟩
  have k1 : κ u ∈ Ioc 0 t := ⟨(L.maps mu).1, by rw [← L.mid]; exact L.incr.monotoneOn mu L.ends.2 Q.hu.2⟩
  have k2 : κ' e ∈ Ioc 0 v := ⟨(L'.maps me).1, by rw [← L'.mid]; exact L'.incr.monotoneOn me L'.ends.2 Q.he.2⟩
  obtain ⟨-, h3⟩ := same_before hX hY ⟨le_rfl, h1.1⟩ h1.2.le ⟨le_rfl, h2.1⟩ h2.2.le Q.hm k1 k2 Q.hue
  refine ⟨⟨mu, me, k1, k2⟩, (arc_run h3).2, ?_, ?_⟩
  · rw [← N47_3Fin.trace_part X le_rfl k1.1.le (k1.2.trans h1.2.le), h3, N47_3Fin.trace_part Y le_rfl k2.1.le (k2.2.trans h2.2.le)]
  · rw [← N47_3Fin.trace_part X k1.1.le k1.2 h1.2.le, Q.hue, N47_3Fin.trace_part Y k2.1.le k2.2 h2.2.le]

/-- **The tips correspond.** -/
theorem Close.tip (Q : Close X Y A A' φ φ' ψ α σ κ κ' o o' ε ε' y y' ρ' r t v u e) (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ)
    (L' : Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ') (hX : X.Simple) (hY : Y.Simple) (h1 : t ∈ Ioo (0 : ℝ) 1) (h2 : v ∈ Ioo (0 : ℝ) 1) {w₁ w₂ : ℝ}
    (e1 : A.run u = pt w₁) (e2 : A'.run e = pt w₂) : (w₁ : ℂ) ∈ ball (y : ℂ) r ∧ ψ w₁ = w₂ := by
  obtain ⟨⟨mu, me, -, -⟩, h3, -, -⟩ := Q.before L L' hX hY h1 h2
  obtain ⟨ζ, hζ, h4⟩ := Q.hin u ⟨le_rfl, Q.hu.2⟩
  have hw : (w₁ : ℂ) ∈ ball (y : ℂ) r := by rwa [show (w₁ : ℂ) = ζ from OnePoint.coe_injective (e1.symm.trans h4)]
  have h5 := (L.push mu e1).2
  obtain ⟨h6, h7⟩ := L'.push me e2
  refine ⟨hw, L'.inj (Q.val _ hw).1 h6 ?_⟩
  rw [(Q.val _ hw).2]
  exact OnePoint.coe_injective (h5.symm.trans (h3.trans h7))

/-- **The parts before the restarts agree close to the common point.** -/
theorem Close.seen (Q : Close X Y A A' φ φ' ψ α σ κ κ' o o' ε ε' y y' ρ' r t v u e) (hrρ : r ≤ ρ) (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ)
    (L' : Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ') (hX : X.Simple) (hY : Y.Simple) (h1 : t ∈ Ioo (0 : ℝ) 1) (h2 : v ∈ Ioo (0 : ℝ) 1) :
    ∀ ζ ∈ ball (y : ℂ) r, ζ ∈ Hbar → (ζ ∈ N59_1Fin.seen stem0 A u ↔ ψ ζ ∈ N59_1Fin.seen stem0 A' e) := by
  intro ζ hζ hH
  obtain ⟨⟨mu, me, k1, k2⟩, h3, h4, -⟩ := Q.before L L' hX hY h1 h2
  obtain ⟨n1, n2⟩ := Q.ne hζ hH
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := Q.far ζ hζ
  obtain ⟨v1, v2⟩ := Q.val ζ hζ
  have u0 : 0 ≤ u := (L.time L.ends.1).1.le.trans mu.1
  have u1 : u ≤ 1 := Q.hu.2.trans (L.time L.ends.2).2.le
  have e0 : 0 ≤ e := (L'.time L'.ends.1).1.le.trans me.1
  have e1 : e ≤ 1 := Q.he.2.trans (L'.time L'.ends.2).2.le
  rw [seen_iff u0 u1, seen_iff e0 e1]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact absurd (stem_zero h) n1
    · right
      have s1 : o - ε < s := by
        by_contra hn; exact f1 ⟨s, ⟨hs.1, not_lt.1 hn⟩, h⟩
      have ms : s ∈ Icc (o - ε) (o + ε) := ⟨s1.le, hs.2.trans mu.2⟩
      have h5 := (L.push ms h).2
      have h6 : pt (φ ζ) ∈ Y.run '' Icc 0 (κ' e) := by
        rw [← h4, ← h5]; exact mem_image_of_mem _ ⟨(L.maps ms).1.le, L.incr.monotoneOn ms mu hs.2⟩
      obtain ⟨p, hp, h7⟩ := h6
      have p1 : κ' (o' - ε') ≤ p := by
        by_contra hn; exact f4 ⟨p, ⟨hp.1, (not_le.1 hn).le⟩, h7⟩
      obtain ⟨s', hs', rfl⟩ := L'.find L'.ends.1 me me.1 ⟨p1, hp.2⟩
      exact ⟨s', ⟨(L'.time L'.ends.1).1.le.trans hs'.1, hs'.2⟩, L'.pull ⟨hs'.1, hs'.2.trans me.2⟩ v1 (by rw [v2]; exact h7)⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact absurd (stem_zero h) n2
    · right
      have s1 : o' - ε' < s := by
        by_contra hn; exact f3 ⟨s, ⟨hs.1, not_lt.1 hn⟩, h⟩
      have ms : s ∈ Icc (o' - ε') (o' + ε') := ⟨s1.le, hs.2.trans me.2⟩
      have h5 := (L'.push ms h).2
      rw [v2] at h5
      have h6 : pt (φ ζ) ∈ X.run '' Icc 0 (κ u) := by
        rw [h4, ← h5]; exact mem_image_of_mem _ ⟨(L'.maps ms).1.le, L'.incr.monotoneOn ms me hs.2⟩
      obtain ⟨p, hp, h7⟩ := h6
      have p1 : κ (o - ε) ≤ p := by
        by_contra hn; exact f2 ⟨p, ⟨hp.1, (not_le.1 hn).le⟩, h7⟩
      obtain ⟨s', hs', rfl⟩ := L.find L.ends.1 mu mu.1 ⟨p1, hp.2⟩
      exact ⟨s', ⟨(L.time L.ends.1).1.le.trans hs'.1, hs'.2⟩, L.pull ⟨hs'.1, hs'.2.trans mu.2⟩ (ball_subset_ball hrρ hζ) h7⟩

/-- The relation of the fields after a shift. -/
theorem shift_fld (h : Bri ψ α y r) {χ : ℝ} (hf : restrictField (win (H ∩ ball (y : ℂ) r)) G = coordField (win (H ∩ ball (y : ℂ) r)) ψ α χ G') (c : ℝ) :
    restrictField (win (H ∩ ball (y : ℂ) r)) (shift G c) = coordField (win (H ∩ ball (y : ℂ) r)) ψ α χ (shift G' c) := by
  have p0 : points (win (H ∩ ball (y : ℂ) r)) = H ∩ ball (y : ℂ) r := N61_3Fin.pts isOpen_ball
  have p1 : points (win (H ∩ ball (y : ℂ) r)) ⊆ ball (y : ℂ) r := by rw [p0]; exact inter_subset_right
  rw [N29_12Fin.restrict_shift (N61_3Fin.win_sub isOpen_ball), hf]
  exact (N40_3Fin.coord_shift (U := hWin) (h.diff.mono p1) (h.inj.mono p1) (fun w hw => h.up w (p1 hw) (by rw [p0] at hw; exact hw.1))
    (h.lift.1.mono (by rw [p0, inter_comm])) χ G' c).symm

end IGBlueprint.Lib.N72_8Fin
