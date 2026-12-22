import IGBlueprint.Lib.N30_3FinSplit

/-!
# Node 30.3: the two algebraic steps

`limit_alg` : a limit of discrete Gaussian laws is a discrete Gaussian law on the subgroup where the
forms stay bounded. `positive_alg` : the form of a discrete Gaussian law of finite mass is positive.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint

section Alg

variable {m : ℕ} {B : AddSubgroup (Charges m)}

/-- A form with the parallelogram law vanishes at zero. -/
theorem par_zero {Q : Charges m → ℝ}
    (hQ : ∀ a ∈ B, ∀ b ∈ B, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b) : Q 0 = 0 := by
  have h := hQ 0 B.zero_mem 0 B.zero_mem
  simp only [add_zero, sub_zero] at h
  linarith

/-- A form with the parallelogram law is even. -/
theorem par_neg {Q : Charges m → ℝ}
    (hQ : ∀ a ∈ B, ∀ b ∈ B, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b) {a : Charges m}
    (ha : a ∈ B) : Q (-a) = Q a := by
  have h := hQ 0 B.zero_mem a ha
  rw [zero_add, zero_sub, par_zero hQ] at h
  linarith

/-- A function which is additive on `B` is odd on `B`. -/
theorem add_neg_on {f : Charges m → ℝ} (hf : ∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b)
    {a : Charges m} (ha : a ∈ B) : f (-a) = -f a := by
  have h0 := hf 0 B.zero_mem 0 B.zero_mem
  have h := hf a ha (-a) (B.neg_mem ha)
  rw [add_zero] at h0
  rw [add_neg_cancel] at h
  linarith

/-- Opposite weights of a discrete Gaussian law: the linear part cancels. -/
theorem opp_mul {q : ℝ} {J : Charges m} {p Q f : Charges m → ℝ}
    (hf : ∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b)
    (hp : ∀ a ∈ B, p (J + a) = p J * Real.exp (f a - q ^ 2 * Q a / 2))
    (hQ : ∀ a ∈ B, ∀ b ∈ B, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b) {a : Charges m}
    (ha : a ∈ B) : p (J + a) * p (J + -a) = p J ^ 2 * Real.exp (-(q ^ 2 * Q a)) := by
  rw [hp a ha, hp (-a) (B.neg_mem ha), par_neg hQ ha, add_neg_on hf ha,
    mul_mul_mul_comm, ← Real.exp_add, ← sq]
  congr 2
  ring

/-- An additive function on a subgroup of `ℤ ^ m` is the restriction of a linear form. -/
theorem exists_linear (A : AddSubgroup (Charges m)) (g : A →+ ℝ) :
    ∃ L : Fin m → ℝ, ∀ a : A, g a = ∑ i, L i * ((a : Charges m) i : ℝ) := by
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom A.subtype
    A.subtype_injective g
  refine ⟨fun i => h (Pi.single i 1), fun a => ?_⟩
  have h1 : g a = h (a : Charges m) := by rw [← hh]; rfl
  have h2 : (a : Charges m) = ∑ i, ((a : Charges m) i) • (Pi.single i 1 : Charges m) := by
    conv_lhs => rw [← Finset.univ_sum_single (a : Charges m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1]
  conv_lhs => rw [h2]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

end Alg

/-- **The form of a discrete Gaussian law of finite mass is positive.** -/
theorem positive_alg : PositiveAlg := by
  intro m B q J p Q f hs _ hJ hf hp hQ hQ0 a ha hne
  by_contra hcon
  have hQa : Q a = 0 := le_antisymm (not_lt.mp hcon) (hQ0 a ha)
  have hmem : ∀ n : ℕ, n • a ∈ B := fun n => B.nsmul_mem ha n
  have hz : ∀ n : ℕ, Q (n • a) = 0 ∧ Q ((n + 1) • a) = 0 := by
    intro n
    induction n with
    | zero => simp [par_zero hQ, hQa]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hQ _ (hmem (n + 1)) a ha
      have e1 : (n + 1) • a + a = (n + 1 + 1) • a := (succ_nsmul a (n + 1)).symm
      have e2 : (n + 1) • a - a = n • a := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2, ih.1, ih.2, hQa] at h
      linarith
  have hinj : Function.Injective fun n : ℕ => n • a := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    intro n k hnk
    have h := congrFun hnk i
    simp only [Pi.smul_apply, nsmul_eq_mul] at h
    exact_mod_cast mul_right_cancel₀ hi h
  have h1 : Tendsto (fun n : ℕ => p (J + n • a)) atTop (𝓝 0) :=
    (hs.comp_injective (i := fun n : ℕ => J + n • a)
      fun n k h => hinj (add_left_cancel h)).tendsto_atTop_zero
  have h2 : Tendsto (fun n : ℕ => p (J + -(n • a))) atTop (𝓝 0) :=
    (hs.comp_injective (i := fun n : ℕ => J + -(n • a))
      fun n k h => hinj (neg_injective (add_left_cancel h))).tendsto_atTop_zero
  have h3 := h1.mul h2
  have h4 : (fun n : ℕ => p (J + n • a) * p (J + -(n • a))) = fun _ => p J ^ 2 := by
    funext n
    rw [opp_mul hf hp hQ (hmem n), (hz n).1, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [h4, mul_zero] at h3
  exact (pow_pos hJ 2).ne' (tendsto_nhds_unique tendsto_const_nhds h3)

/-- **A limit of discrete Gaussian laws.** -/
theorem limit_alg : LimitAlg := by
  intro m B q J p p' Q hJ hout hform hQ hQ0 hmono hlim hJ' hbd
  choose f hf hp using hform
  -- where the forms are bounded, the weights stay positive and the linear parts converge
  have key : ∀ a ∈ B, BddAbove (range fun n => Q n a) → 0 < p' (J + a) ∧
      Tendsto (fun n => f n a) atTop
        (𝓝 (Real.log (p' (J + a) / p' J) + q ^ 2 * sSup (range fun n => Q n a) / 2)) := by
    intro a ha hb
    have hS : Tendsto (fun n => Q n a) atTop (𝓝 (sSup (range fun n => Q n a))) :=
      tendsto_atTop_ciSup (hmono a ha) hb
    have hpos : 0 < p' (J + a) := by
      have h0 : 0 ≤ p' (J + a) := ge_of_tendsto' (hlim (J + a)) fun n => by
        rw [hp n a ha]; exact (mul_pos (hJ n) (Real.exp_pos _)).le
      have h1 := (hlim (J + a)).mul (hlim (J + -a))
      have h2 : Tendsto (fun n => p n J ^ 2 * Real.exp (-(q ^ 2 * Q n a))) atTop
          (𝓝 (p' J ^ 2 * Real.exp (-(q ^ 2 * sSup (range fun n => Q n a))))) :=
        ((hlim J).pow 2).mul ((Real.continuous_exp.tendsto _).comp (hS.const_mul _).neg)
      have h3 : p' (J + a) * p' (J + -a) =
          p' J ^ 2 * Real.exp (-(q ^ 2 * sSup (range fun n => Q n a))) :=
        tendsto_nhds_unique h1 (h2.congr fun n => (opp_mul (hf n) (hp n) (hQ n) ha).symm)
      refine h0.lt_of_ne fun h => ?_
      rw [← h, zero_mul] at h3
      exact (mul_pos (pow_pos hJ' 2) (Real.exp_pos _)).ne h3
    refine ⟨hpos, ?_⟩
    have h1 : Tendsto (fun n => Real.log (p n (J + a) / p n J)) atTop
        (𝓝 (Real.log (p' (J + a) / p' J))) :=
      ((hlim (J + a)).div (hlim J) hJ'.ne').log (div_pos hpos hJ').ne'
    refine (h1.add ((hS.const_mul (q ^ 2)).div_const 2)).congr fun n => ?_
    rw [hp n a ha, mul_div_cancel_left₀ _ (hJ n).ne', Real.log_exp]
    ring
  refine ⟨fun a => ⟨fun h => ?_, fun h => (key a h.1 h.2).1⟩, ?_⟩
  · have ha : a ∈ B := by
      by_contra ha
      have h0 : p' (J + a) = 0 :=
        tendsto_nhds_unique (hlim (J + a)) (by simp only [hout _ a ha]; exact tendsto_const_nhds)
      exact h.ne' h0
    exact ⟨ha, hbd a ha h⟩
  -- the subgroup where the forms are bounded
  let A : AddSubgroup (Charges m) :=
    { carrier := {a | a ∈ B ∧ BddAbove (range fun n => Q n a)}
      zero_mem' := ⟨B.zero_mem, 0, by rintro _ ⟨n, rfl⟩; exact (par_zero (hQ n)).le⟩
      add_mem' := by
        rintro a b ⟨ha, C, hC⟩ ⟨hb, D, hD⟩
        refine ⟨B.add_mem ha hb, 2 * C + 2 * D, ?_⟩
        rintro _ ⟨n, rfl⟩
        have h1 := hQ n a ha b hb
        have h2 := hQ0 n _ (B.sub_mem ha hb)
        have h3 : Q n a ≤ C := hC ⟨n, rfl⟩
        have h4 : Q n b ≤ D := hD ⟨n, rfl⟩
        change Q n (a + b) ≤ _
        linarith
      neg_mem' := by
        rintro a ⟨ha, C, hC⟩
        refine ⟨B.neg_mem ha, C, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (par_neg (hQ n) ha).le.trans (hC ⟨n, rfl⟩) }
  let g : A →+ ℝ := AddMonoidHom.mk'
    (fun a => Real.log (p' (J + a) / p' J) + q ^ 2 * sSup (range fun n => Q n a) / 2) <| by
      intro a b
      have h1 := (key a a.2.1 a.2.2).2.add (key b b.2.1 b.2.2).2
      have h2 := (key _ (a + b).2.1 (a + b).2.2).2
      exact tendsto_nhds_unique h2 (h1.congr fun n => (hf n a a.2.1 b b.2.1).symm)
  obtain ⟨L, hL⟩ := exists_linear A g
  refine ⟨L, fun a ha hb => ?_⟩
  have h : Real.log (p' (J + a) / p' J) + q ^ 2 * sSup (range fun n => Q n a) / 2 =
      ∑ i, L i * (a i : ℝ) := hL ⟨a, ha, hb⟩
  linarith

end IGBlueprint.Lib.N30_3Fin
