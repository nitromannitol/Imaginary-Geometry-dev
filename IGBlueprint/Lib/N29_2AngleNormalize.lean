import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N21_2

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- A good flow seed below four has positive angular coefficient. -/
theorem seed_sigma_pos {p : Seed} (hp : p.good) (hk : p.q < 4) : 0 < p.σ := by
  have hs := Real.sqrt_pos.2 hp.1
  have hsq := Real.sq_sqrt hp.1.le
  change 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2
  rw [sub_pos]
  apply (lt_div_iff₀ hs).2
  nlinarith

/-- Subtracting the integer floor of the period-normalized angle puts it in the fixed
half-open period interval. -/
theorem angle_normalized_mem {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    θ + ((-⌊θ / T⌋ : ℤ) : ℝ) * T ∈ Ico 0 T := by
  have h0 : (⌊θ/T⌋ : ℝ) ≤ θ/T := Int.floor_le _
  have h1 : θ/T < (⌊θ/T⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h0' := (le_div_iff₀ hT).1 h0
  have h1' := (div_lt_iff₀ hT).1 h1
  push_cast
  exact ⟨by nlinarith, by nlinarith⟩

/-- Two angles differing by a nonzero fraction of one period have distinct normalized
representatives, independently of their absolute starting angles. -/
theorem angle_normalized_ne {T θ φ : ℝ} (hT : 0 < T) (hd : φ - θ ∈ Ioo 0 T) :
    θ + ((-⌊θ / T⌋ : ℤ) : ℝ) * T ≠ φ + ((-⌊φ / T⌋ : ℤ) : ℝ) * T := by
  intro he
  have h : φ - θ = ((⌊φ/T⌋ - ⌊θ/T⌋ : ℤ) : ℝ) * T := by push_cast at he ⊢; linarith
  rw [h] at hd
  have hz : (0 : ℝ) < ((⌊φ/T⌋ - ⌊θ/T⌋ : ℤ) : ℝ) := (mul_pos_iff_of_pos_right hT).1 hd.1
  have ho : ((⌊φ/T⌋ - ⌊θ/T⌋ : ℤ) : ℝ) < 1 := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hT.le
    rw [one_mul] at hm
    exact hd.2.not_ge hm
  have hz' : (0 : ℤ) < ⌊φ/T⌋ - ⌊θ/T⌋ := by exact_mod_cast hz
  have ho' : ⌊φ/T⌋ - ⌊θ/T⌋ < (1 : ℤ) := by exact_mod_cast ho
  omega

/-- A signed integer deck shift of the stored ray and the corresponding angle shift give
the identical passage with its deck label changed. This includes the secants and offset,
not only the image of the log line. -/
theorem logLine_reindex {p : Seed} (hσ : p.σ ≠ 0) (U : Window) (γ : Ray)
    (θ : ℝ) (i j : ℤ) :
    Passage.logLine U (Ray.addIndex γ j) p (θ + (j : ℝ) * (p.r / p.σ)) i =
      Passage.logLine U γ p θ (j+i) := by
  have hl : Ray.logPath U (Ray.addIndex γ j) = deck j ∘ Ray.logPath U γ := by
    funext t
    change ((Ray.atClock U γ t).addIndex j).tipLog t = deck j ((Ray.atClock U γ t).tipLog t)
    exact tipLog_addIndex j t
  have hv : deck i ∘ Ray.logPath U (Ray.addIndex γ j) = deck (j+i) ∘ Ray.logPath U γ := by
    rw [hl]
    funext t
    exact deck_deck j i _
  have hI : {t | Ray.live U (Ray.addIndex γ j) t} = {t | Ray.live U γ t} := rfl
  unfold Passage.logLine
  simp only [hI, hv]
  congr 1
  rw [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hσ]
  push_cast
  ring

end IGBlueprint.Lib.N29_2
