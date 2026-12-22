import IGBlueprint.Lib.N27_5BankDomain
import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N27_5BankRev
import IGBlueprint.Lib.N27_5BankCompare
import IGBlueprint.Lib.N27_5BankMatch

/-! Node 27.5, the bank values: the two samples agree at every fresh marked time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Assembly -/

/-- The deck index does not move the line. -/
theorem LineReg.line_cont {d : View Ω} {x : Ω} (h : LineReg d x) (m : ℤ) :
    ContinuousOn (d.line x m).pos (d.line x m).I := by
  have e : (d.line x m).pos = (d.line x 0).pos := by
    funext t
    change Complex.exp (deck m _) + _ = Complex.exp (deck 0 _) + _
    simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Complex.exp_add, show (fullTurn : ℂ) * (m : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) by
      simp [fullTurn]; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]
  exact h.1

theorem banks {k : ℝ} (hk : flowing k) : Banks k := by
  intro X Y _ _ P Q O a b hP hQ ha hb
  refine ⟨{x | LineReg a x ∧ ∀ (q : ℚ) (i : BankIndex) (m : ℤ) (dir : Bool) (s0 s1 : ℝ)
      (τ : ℝ → ℝ), Config a O x q i m dir s0 s1 τ →
      BankData a O k x m dir τ (bankMap (history a x q) i)},
    {y | LineReg b y ∧ ∀ (q : ℚ) (i : BankIndex) (m : ℤ) (dir : Bool) (s0 s1 : ℝ)
      (τ : ℝ → ℝ), Config b O y q i m dir s0 s1 τ →
      BankData b O k y m dir τ (bankMap (history b y q) i)},
    (line_regular hk P O a ha).and (sample_banks hk P O a ha),
    (line_regular hk Q O b hb).and (sample_banks hk Q O b hb), ?_⟩
  rintro x ⟨hxr, hxd⟩ y ⟨hyr, hyd⟩ hread m n s t u v hf hO hm hn
  constructor
  · intro hsame
    refine matched_of_contact u v k s t hf (LineReg.line_cont hxr m) (LineReg.line_cont hyr n)
      hxr.2.1 hyr.2.1 (hxr.2.2.2.2.1 m) (hyr.2.2.2.2.1 n) hsame fun u0 v0 hu hv hu0 hv0 he δ hδ => ?_
    obtain ⟨q, q', i, dir, s0, s1, τ, t0, t1, τ', hcx, hcy, hmap, hpos, hτ, hτ'⟩ :=
      geometry_same O a b x y hxr hyr m n s t u0 v0 hf hO hm hn hu hv hu0 hv0 he
    have hdx := hxd q i m dir s0 s1 τ hcx
    have hdy := hyd q' i n dir t0 t1 τ' hcy
    rw [← hmap] at hdy
    have h := compare_banks O a b k x y _ m n dir dir τ τ' hread hdx hdy
    have hτc := hcx.2.1.2.2.2.2.2.2.1
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (hτc.continuousAt
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))) δ hδ
    obtain ⟨w, w0, wη, w1⟩ : ∃ w : ℝ, 0 < w ∧ w < η ∧ w < 1 :=
      ⟨min (η / 2) (1 / 2), lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 : w ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, w1⟩
    have hd : |τ w - τ 0| < δ := by
      have := hη' (x := w) (by rwa [Real.dist_eq, sub_zero, abs_of_pos w0])
      rwa [Real.dist_eq] at this
    have hc := h _ h0 _ h1 w0
    have hmono := hcx.2.1.2.2.2.2.2.2.2.1
    have hmono' := hcy.2.1.2.2.2.2.2.2.2.1
    cases dir
    · have l1 : τ w < τ 0 := hmono h0 h1 w0
      have l2 : τ' w < τ' 0 := hmono' h0 h1 w0
      have ld : τ 0 - τ w < δ := by
        rw [abs_sub_comm] at hd
        exact lt_of_le_of_lt (le_abs_self _) hd
      refine ⟨τ w, hτ h1, τ 0, hτ h0, τ' w, hτ' h1, τ' 0, hτ' h0,
        l1, ld, hpos _ h1, hpos _ h0, ?_⟩
      simp only [argSel, bankConst, Bool.false_eq_true, if_false] at hc
      change u.offset + chi k * u.arg _ _ = v.offset + chi k * v.arg _ _
      change _ * (u.arg _ _ - π) + (u.offset + _) = _ * (v.arg _ _ - π) + (v.offset + _) at hc
      linear_combination hc
    · have l1 : τ 0 < τ w := hmono h0 h1 w0
      have l2 : τ' 0 < τ' w := hmono' h0 h1 w0
      have ld : τ w - τ 0 < δ := lt_of_le_of_lt (le_abs_self _) hd
      refine ⟨τ 0, hτ h0, τ w, hτ h1, τ' 0, hτ' h0, τ' w, hτ' h1,
        l1, ld, hpos _ h0, hpos _ h1, ?_⟩
      simp only [argSel, bankConst, if_true] at hc
      change u.offset + chi k * u.arg _ _ = v.offset + chi k * v.arg _ _
      change _ * u.arg _ _ + (u.offset + _) = _ * v.arg _ _ + (v.offset + _) at hc
      linear_combination hc
  · rintro ⟨i, hi, j, hj, hsi, hjt, he⟩
    obtain ⟨q1, q1', i1, s0, s1, τ, t0, t1, τ', q2, q2', i2, σ0, σ1, κ, ρ0, ρ1, κ', hcx, hcy,
      hmap, hcx2, hcy2, hmap2, z1, hz1, z2, hz2, w1, hw1, w2, hw2, hz, hw, e1, e2, e3, e4⟩ :=
      geometry_rev O a b x y hxr hyr m n s t i j hf hO hm hn hsi hjt hi hj he
    have hdy := hyd q1' i1 n false t0 t1 τ' hcy
    have hdy2 := hyd q2' i2 n true ρ0 ρ1 κ' hcy2
    rw [← hmap] at hdy
    rw [← hmap2] at hdy2
    have h := compare_banks O a b k x y _ m n true false τ τ' hread
      (hxd q1 i1 m true s0 s1 τ hcx) hdy z1 hz1 z2 hz2 hz
    have h' := compare_banks O a b k x y _ m n false true κ κ' hread
      (hxd q2 i2 m false σ0 σ1 κ hcx2) hdy2 w1 hw1 w2 hw2 hw
    simp only [argSel, bankConst, Bool.false_eq_true, if_true, if_false, ← e1, ← e2, ← e3,
      ← e4] at h h'
    have hne : chi k * π ≠ 2 * lam k := by
      have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
      have hs2 := Real.sq_sqrt hk.1.le
      intro hh
      unfold chi QuantumZipper.chiC lam InteractingSLE.sleLambda at hh
      field_simp at hh
      nlinarith [hh, hs2, hk.1, Real.pi_pos]
    exact hne (by linear_combination (h - h') / 2)

end IGBlueprint.Lib.N27_5
