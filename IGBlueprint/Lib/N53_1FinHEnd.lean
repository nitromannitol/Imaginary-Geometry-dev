import IGBlueprint.Lib.N53_1FinHGap
import IGBlueprint.Lib.N53_1FinHGl
import IGBlueprint.Lib.N53_1FinHDefs
import IGBlueprint.Lib.N53_1FinLft

/-!
# Node 53.1, `HitStep`: the ends of the two arms

**`ends_ae`**, from `LandStep`: almost surely the two arms of each logarithm of a label end on two origin lines. The angles are `π/2` and `3π/2` exactly
if the logarithm is in the band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N46_2Fin (Arcy)
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N40_4Fin (ae_origin_line)

variable {p : Seed} {K : ℝ} {v : ℂ}

/-- The path ends on the origin line of the angle `θ`. -/
def Ends (p : Seed) (g : PlaneField) (a : OffRay) (θ : ℝ) : Prop := ∃ t σ, Tl a.u (ln p θ g 0).pos t σ

/-- The angles of the lines. -/
def ang (i : ℤ) : ℝ := π / 2 + i * π

/-- The origin line of an angle is one of the raised field. -/
theorem ln_raise {θ β c : ℝ} {g : PlaneField} (e : β * p.σ = θ * p.σ + c) (hf : Fine (originRay p β g)) :
    (ln p θ (shift g c) 0).pos = (ln p β g 0).pos ∧ originRay p θ (shift g c) = originRay p β g := by
  have h1 : originRay p θ (shift g c) = originRay p β g := by
    have : shift (shift g c) (θ * p.σ) = shift g (β * p.σ) := by
      rw [N25_2Pin.shift_shift, e, add_comm]
    unfold originRay
    rw [this]
  refine ⟨?_, h1⟩
  rw [(ln_facts (h1 ▸ hf) 0).1, (ln_facts hf 0).1, h1]

/-- The lines of one section: facts for all angles. -/
structure Lns (p : Seed) (g : PlaneField) : Prop where
  fine : ∀ i : ℤ, Fine (originRay p (ang i) g)
  next : ∀ i : ℤ, Below (ln p (ang i) g 0).pos (ln p (ang (i + 1)) g 0).pos
  far : ∃ N : ℕ, ∀ i : ℤ, Below (deck 1 ∘ (ln p (ang i) g 0).pos) (ln p (ang (i + N)) g 0).pos
  self : Below (ln p (ang 0) g 0).pos (deck 1 ∘ (ln p (ang 0) g 0).pos)

theorem Lns.line {g : PlaneField} (L : Lns p g) (i : ℤ) : ProperLine (ln p (ang i) g 0).pos := (ln_line (L.fine i) 0).line

/-- The height angle of the field raised by `i` half periods. -/
def hf (p : Seed) (i : ℤ) : ℝ := i * (π * p.σ)

theorem wall_lo {g : PlaneField} (L : Lns p g) (i : ℤ) :
    (wallLines p (sectorWalls p (shift g (hf p i)))).1.pos = (ln p (ang i) g 0).pos :=
  (ln_raise (θ := π / 2) (by unfold ang hf; ring) (L.fine i)).1

theorem wall_up {g : PlaneField} (L : Lns p g) (i : ℤ) :
    (wallLines p (sectorWalls p (shift g (hf p i)))).2.pos = (ln p (ang (i + 1)) g 0).pos :=
  (ln_raise (θ := 3 * π / 2) (by unfold ang hf; push_cast; ring) (L.fine (i + 1))).1

theorem band_iff {g : PlaneField} (L : Lns p g) (i : ℤ) (z : ℂ) : z ∈ sectorInterior p (sectorWalls p (shift g (hf p i))) ↔
    z ∈ upSet (ln p (ang i) g 0).pos ∧ z ∈ downSet (ln p (ang (i + 1)) g 0).pos := by
  rw [← wall_lo L, ← wall_up L]
  exact Iff.rfl

theorem hf_zero (g : PlaneField) : shift g (hf p 0) = g := by
  unfold hf; rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]

/-- **The lines of all sections.** -/
theorem lns_ae (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, ∀ n : ℤ, Lns p (shift h.rep (n * p.r)) := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  set N := ⌈(p.r / p.σ) / π⌉₊ with hN
  have n1 : p.r / p.σ ≤ N * π := (div_le_iff₀ hπ).1 (Nat.le_ceil _)
  have n2 : N * π < p.r / p.σ + π := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (p.r / p.σ) / π from div_nonneg (by linarith) hπ.le)
    have h2 := mul_lt_mul_of_pos_right this hπ
    rwa [add_mul, div_mul_cancel₀ _ hπ.ne', one_mul] at h2
  have m1 : ∀ i : ℤ, ∀ᵐ h ∂wpField p.r, downSet (wl p (ang i) h.rep) ⊆ downSet (wl p (ang (i + 1)) h.rep) := fun i => by
    filter_upwards [N40_3Fin.ae_order hg hk (α := ang i) (β := ang i + π / 2) ⟨by linarith, by linarith⟩,
      N40_3Fin.ae_order hg hk (α := ang i + π / 2) (β := ang (i + 1)) ⟨by unfold ang; push_cast; linarith, by unfold ang; push_cast; linarith⟩]
      with h a1 a2 using a1.trans a2
  have m2 : ∀ i : ℤ, ∀ᵐ h ∂wpField p.r, downSet (wl p (ang i + p.r / p.σ) h.rep) ⊆ downSet (wl p (ang (i + N)) h.rep) := fun i => by
    have e : ang (i + N) = ang i + N * π := by unfold ang; push_cast; ring
    rcases n1.eq_or_lt with h | h
    · rw [e, ← h]; exact ae_of_all _ fun _ => subset_rfl
    · exact N40_3Fin.ae_order hg hk ⟨by rw [e]; linarith, by rw [e]; linarith⟩
  filter_upwards [ae_all_iff.2 fun i : ℤ => ae_origin_line hp (ang i), ae_all_iff.2 m1, ae_all_iff.2 m2, next_ae hp (ang 0)] with h h1 h2 h3 h4 n
  have hF : ∀ (i n : ℤ), Fine (originRay p (ang i) (shift h.rep (n * p.r))) := fun i n => ((h1 i).2 n).1 ▸ (h1 i).1.addIndex n
  have hw : ∀ i : ℤ, wl p (ang i) h.rep = (originRay p (ang i) h.rep).tipLog := fun i => N40_4Fin.wl_eq (h1 i).1
  have hl : ∀ i : ℤ, ProperLine (wl p (ang i) h.rep) := fun i => hw i ▸ (h1 i).1.line
  have hs : ∀ i : ℤ, (ln p (ang i) (shift h.rep (n * p.r)) 0).pos = deck n ∘ wl p (ang i) h.rep := fun i => by
    rw [hw]; exact ((h1 i).2 n).2
  have hd : ∀ i : ℤ, wl p (ang i + p.r / p.σ) h.rep = deck 1 ∘ wl p (ang i) h.rep := fun i => by
    have e1 := originRay_adds hσ (ang i) h.rep 1
    rw [Int.cast_one, one_mul] at e1
    have e2 := (h1 i).2 1
    rw [Int.cast_one] at e2
    rw [N40_4Fin.wl_eq (by rw [e1, e2.1]; exact (h1 i).1.addIndex 1), e1, e2.1, hw]
    funext t
    rw [N29_1.tipLog_addIndex]; simp [deck]
  refine ⟨fun i => hF i n, fun i => ?_, ⟨N, fun i => ?_⟩, ?_⟩
  · rw [hs, hs]
    exact N40_4Fin.below_shift (hl _) (hl _) (N40_4Fin.below_of_downSet (hl _) (hl _) (h2 i)) n
  · rw [hs, hs]
    have h5 := h3 i
    rw [hd] at h5
    have hl' := N29_2.properLine_deck (hl i) 1
    have h6 := N40_4Fin.below_shift hl' (hl _) (N40_4Fin.below_of_downSet hl' (hl _) h5) n
    have e : deck n ∘ (deck 1 ∘ wl p (ang i) h.rep) = deck 1 ∘ (deck n ∘ wl p (ang i) h.rep) := by
      funext t; simp only [deck, Function.comp]; push_cast; ring
    rwa [e] at h6
  · have h5 := (h4 n).1
    have e : (ln p (ang 0) (shift h.rep (n * p.r)) 0).pos = (originRay p (ang 0) (shift h.rep (n * p.r))).tipLog := by
      rw [(ln_facts (hF 0 n) 0).1]; funext t; simp [deck]
    rw [e]; exact h5

/-- A label is on none of the lines. -/
theorem off_lines (hK : narrow K) (hp : p.sector K) (hv : v ≠ 0) : ∀ᵐ h ∂wpField p.r, ∀ n : ℤ, ∀ i j : ℤ,
    deck j v.log ∉ range (ln p (ang i) (shift h.rep (n * p.r)) 0).pos := by
  have h1 : ∀ᵐ h ∂wpField p.r, ∀ n : ℤ, ∀ s : ℝ, Complex.exp ((wallLines p (sectorWalls p (shift h.rep (n * p.r)))).1.pos s) ≠ v := by
    filter_upwards [off_ae hK hp hv, N48_6Fin.shf_ae hp] with h ⟨a1, _⟩ a2 n s
    rw [(a2 n).1.pos, Function.comp, exp_deck']
    exact (a1.off s).1
  have h2 := ae_all_iff.2 fun i : ℤ => all_raise hp.2.2.1 (Q := fun g => ∀ s : ℝ, Complex.exp ((wallLines p (sectorWalls p g)).1.pos s) ≠ v) h1 (hf p i)
  filter_upwards [h2, lns_ae hp] with h a1 a2 n i j
  rintro ⟨s, hs⟩
  have h3 := a1 i n s
  rw [wall_lo (a2 n), hs, exp_deck', Complex.exp_log hv] at h3
  exact h3 rfl

/-- The two arms of a raised field: the same for an even number of half periods, exchanged for an odd number. -/
theorem arms_raise (hp : p.sector K) (u : ℂ) (i : ℤ) : ∀ᵐ h ∂wpField p.r, ∀ n : ℤ, let g := shift h.rep (n * p.r)
    ((Arcy (regularArms p g u).1 ∧ Arcy (regularArms p g u).2) ∧
      Arcy (regularArms p (shift g (hf p i)) u).1 ∧ Arcy (regularArms p (shift g (hf p i)) u).2) ∧
    (Even i → (regularArms p (shift g (hf p i)) u).1.sample = (regularArms p g u).1.sample ∧
      (regularArms p (shift g (hf p i)) u).2.sample = (regularArms p g u).2.sample) ∧
    (Odd i → (regularArms p (shift g (hf p i)) u).1.sample = (regularArms p g u).2.sample ∧
      (regularArms p (shift g (hf p i)) u).2.sample = (regularArms p g u).1.sample) := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hP : (N28_4Fin.sd p.q).r = 2 * π * p.σ := N29_11Fin.sd_r (N29_12Fin.flowing_of hg hk)
  have hP' : period p.q = 2 * π * p.σ := rfl
  rcases Int.even_or_odd' i with ⟨k, rfl | rfl⟩
  · have e1 : period p.q / 4 + hf p (2 * k) = period p.q / 4 + k * (N28_4Fin.sd p.q).r := by rw [hP, hP']; unfold hf; push_cast; ring
    have e2 : 3 * period p.q / 4 + hf p (2 * k) = 3 * period p.q / 4 + k * (N28_4Fin.sd p.q).r := by rw [hP, hP']; unfold hf; push_cast; ring
    filter_upwards [start_raise hg hk u k e1, start_raise hg hk u k e2] with h a1 a2 n
    refine ⟨⟨⟨(a1 n).1, (a2 n).1⟩, (a1 n).2.1, (a2 n).2.1⟩, fun _ => ⟨(a1 n).2.2, (a2 n).2.2⟩, fun h => absurd h (by simp)⟩
  · have e1 : period p.q / 4 + hf p (2 * k + 1) = 3 * period p.q / 4 + k * (N28_4Fin.sd p.q).r := by rw [hP, hP']; unfold hf; push_cast; ring
    have e2 : 3 * period p.q / 4 + hf p (2 * k + 1) = period p.q / 4 + (k + 1 : ℤ) * (N28_4Fin.sd p.q).r := by
      rw [hP, hP']; unfold hf; push_cast; ring
    filter_upwards [start_raise hg hk u k e1, start_raise hg hk u (k + 1) e2] with h a1 a2 n
    refine ⟨⟨⟨(a2 n).1, (a1 n).1⟩, (a1 n).2.1, (a2 n).2.1⟩, fun h => absurd h (by simp), fun _ => ⟨(a1 n).2.2, (a2 n).2.2⟩⟩

/-- **The ends of the two arms of a label.** -/
theorem ends_ae (hL : LandStep) (hK : narrow K) (hp : p.sector K) (hv : v ≠ 0) : ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
    let g := shift h.rep (n * p.r)
    let u := deck j v.log
    (Arcy (regularArms p g u).1 ∧ Arcy (regularArms p g u).2) ∧ ∃ i₁ i₂ : ℤ, Ends p g (regularArms p g u).1 (ang i₁) ∧
      Ends p g (regularArms p g u).2 (ang i₂) ∧ (u ∈ sectorInterior p (sectorWalls p g) ↔ ang i₁ = π / 2 ∧ ang i₂ = 3 * π / 2) := by
  have h1 := ae_all_iff.2 fun i : ℤ => all_raise hp.2.2.1 (Q := fun g => ∀ j : ℤ, deck j v.log ∈ sectorInterior p (sectorWalls p g) →
    Land p g (deck j v.log)) (hL K p v hK hp hv) (hf p i)
  filter_upwards [h1, lns_ae hp, off_lines hK hp hv, ae_all_iff.2 fun i : ℤ => ae_all_iff.2 fun j : ℤ => arms_raise hp (deck j v.log) i]
    with h a1 a2 a3 a4 n j
  intro g u
  have L := a2 n
  have hπ := Real.pi_pos
  refine ⟨(a4 0 j n).1.1, ?_⟩
  obtain ⟨i, hi, hi0⟩ : ∃ i : ℤ, u ∈ sectorInterior p (sectorWalls p (shift g (hf p i))) ∧ (u ∈ sectorInterior p (sectorWalls p g) ↔ i = 0) := by
    by_cases hu : u ∈ sectorInterior p (sectorWalls p g)
    · exact ⟨0, by rw [hf_zero]; exact hu, fun _ => rfl, fun _ => hu⟩
    · obtain ⟨N, hN⟩ := L.far
      obtain ⟨i, b1, b2⟩ := find_gap (M := fun i => (ln p (ang i) g 0).pos) L.line hN L.self (z := u) fun i => a3 n i j
      have hi := (band_iff L i u).2 ⟨b1, b2⟩
      exact ⟨i, hi, fun h => absurd h hu, fun h => by rw [h, hf_zero] at hi; exact absurd hi hu⟩
  obtain ⟨⟨t₁, -, σ₁, T₁⟩, t₂, -, σ₂, T₂⟩ := a1 i n j hi
  rw [wall_lo L] at T₁
  rw [wall_up L] at T₂
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5, c6⟩ := a4 i j n
  have hang : ∀ i : ℤ, ang i = π / 2 → i = 0 := fun i h => by
    have h2 : (i : ℝ) * π = 0 := by unfold ang at h; linarith
    exact_mod_cast (mul_eq_zero.1 h2).resolve_right hπ.ne'
  rcases Int.even_or_odd i with h | h
  · obtain ⟨d1, d2⟩ := c5 h
    obtain ⟨s₁, -, τ₁, U₁⟩ := Tl.move c1 c3 d1.symm T₁
    obtain ⟨s₂, -, τ₂, U₂⟩ := Tl.move c2 c4 d2.symm T₂
    refine ⟨i, i + 1, ⟨s₁, τ₁, U₁⟩, ⟨s₂, τ₂, U₂⟩, hi0.trans ⟨?_, fun h => hang i h.1⟩⟩
    rintro rfl
    exact ⟨by unfold ang; simp, by unfold ang; push_cast; ring⟩
  · obtain ⟨d1, d2⟩ := c6 h
    obtain ⟨s₁, -, τ₁, U₁⟩ := Tl.move c2 c3 d1.symm T₁
    obtain ⟨s₂, -, τ₂, U₂⟩ := Tl.move c1 c4 d2.symm T₂
    refine ⟨i + 1, i, ⟨s₂, τ₂, U₂⟩, ⟨s₁, τ₁, U₁⟩, hi0.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · rw [h0] at h; exact absurd h (by simp)
    · have h2 := hang _ h0.1
      have h3 : i = -1 := by linarith
      rw [h3] at h0
      have h4 := h0.2
      unfold ang at h4
      push_cast at h4
      linarith

end IGBlueprint.Lib.N53_1Fin
