import IGBlueprint.Profiles
import InteractingSLE.Spec.Ito.Observable
import InteractingSLE.Spec.Ito.Localize
import InteractingSLE.Spec.Ito.TwoPointGen

/-!
# Node 7.2: the logarithm of the change of weights

For marks `v i` with weights `ρ i` (old) and `ρ' i` (new) at a driver value `w`, and the accumulated
rates `L i = ∫ 2/(v i - w)²`, the logarithm of the density is

  `pot = - ∑ Δh(ρ i) L i + ∑ (Δρ i / k) log|w - v i| + ∑∑ (Δ(ρ i ρ j) / 4k) log|v i - v j|`,

the last sum over ordered pairs (`Real.log 0 = 0` removes the diagonal). In the Itô coordinates
`((v, L), b)` with `w = √k b + c - ½ ∑ ρ i v i` its generator is `- A²/2`,
`A = ∑ Δρ i / (√k (w - v i))` (`itoGen_obs`), so the generator of its exponential vanishes
(`itoGen_exp_obs`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.Ito (itoGen partialFst partialSnd partialSndSnd partialFst_eq_of_hasDerivAt
  partialSnd_eq_of_hasDerivAt partialSndSnd_eq_of_hasDerivAt)

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

variable {ι : Type} [Fintype ι]

/-- The states at which the density is smooth: a mark whose weight changes is neither at the driver
nor at another mark. -/
def Reg (ρ ρ' : ι → ℝ) : Set (ℝ × (ι → ℝ)) :=
  {s | ∀ i, ρ i ≠ ρ' i → s.1 ≠ s.2 i ∧ ∀ j, j ≠ i → s.2 i ≠ s.2 j}

theorem isOpen_Reg (ρ ρ' : ι → ℝ) : IsOpen (Reg ρ ρ') := by
  have e : Reg ρ ρ' = ⋂ i, {s | ρ i ≠ ρ' i → s.1 ≠ s.2 i ∧ ∀ j, j ≠ i → s.2 i ≠ s.2 j} := by
    ext s; simp [Reg]
  rw [e]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : ρ i = ρ' i
  · simp [h]
  · have e2 : {s : ℝ × (ι → ℝ) | ρ i ≠ ρ' i → s.1 ≠ s.2 i ∧ ∀ j, j ≠ i → s.2 i ≠ s.2 j} =
        {s | s.1 ≠ s.2 i} ∩ ⋂ j, {s | j ≠ i → s.2 i ≠ s.2 j} := by
      ext s; simp [h]
    rw [e2]
    have hc : ∀ i, Continuous fun s : ℝ × (ι → ℝ) => s.2 i := fun i =>
      (continuous_apply i).comp continuous_snd
    refine (isOpen_ne_fun continuous_fst (hc i)).inter
      (isOpen_iInter_of_finite fun j => ?_)
    by_cases hj : j = i
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, forall_true_left]
      exact isOpen_ne_fun (hc i) (hc j)

omit [Fintype ι] in
theorem Reg_symm (ρ ρ' : ι → ℝ) : Reg ρ' ρ = Reg ρ ρ' := by
  ext s; simp only [Reg, mem_ofPred_eq, ne_comm]

/-- The logarithm of the density at a state. -/
def pot (k : ℝ) (ρ ρ' : ι → ℝ) (L : ι → ℝ) (s : ℝ × (ι → ℝ)) : ℝ :=
  -(∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * L i)
  + (∑ i, (ρ' i - ρ i) / k * Real.log (s.1 - s.2 i))
  + ∑ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (s.2 i - s.2 j)

theorem pot_symm (k : ℝ) (ρ ρ' L : ι → ℝ) (s : ℝ × (ι → ℝ)) :
    pot k ρ' ρ L s = -pot k ρ ρ' L s := by
  have e1 : ∀ i, (hExponent k (ρ i) - hExponent k (ρ' i)) * L i =
      -((hExponent k (ρ' i) - hExponent k (ρ i)) * L i) := fun i => by ring
  have e2 : ∀ i, (ρ i - ρ' i) / k * Real.log (s.1 - s.2 i) =
      -((ρ' i - ρ i) / k * Real.log (s.1 - s.2 i)) := fun i => by ring
  have e3 : ∀ i j, (ρ i * ρ j - ρ' i * ρ' j) / (4 * k) * Real.log (s.2 i - s.2 j) =
      -((ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (s.2 i - s.2 j)) := fun i j => by ring
  simp only [pot, e1, e2, e3, Finset.sum_neg_distrib]
  ring

/-! ### The Itô coordinates -/

/-- The marks and the accumulated rates. -/
abbrev Crd (ι : Type) := (ι → ℝ) × (ι → ℝ)

/-- The driver from the marks and the noise. -/
def wOf (k : ℝ) (ρ : ι → ℝ) (c : ℝ) (v : ι → ℝ) (b : ℝ) : ℝ :=
  √k * b + c - 1 / 2 * ∑ i, ρ i * v i

/-- The logarithm of the density in the Itô coordinates. -/
def obs (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) (p : Crd ι × ℝ) : ℝ :=
  pot k ρ ρ' p.1.2 (wOf k ρ c p.1.1 p.2, p.1.1)

/-- The region of the Itô coordinates. -/
def Dom (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) : Set (Crd ι × ℝ) :=
  {p | (wOf k ρ c p.1.1 p.2, p.1.1) ∈ Reg ρ ρ'}

theorem contDiff_wOf (k : ℝ) (ρ : ι → ℝ) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : Crd ι × ℝ => wOf k ρ c p.1.1 p.2 := by
  unfold wOf
  refine ((contDiff_const.mul contDiff_snd).add contDiff_const).sub (contDiff_const.mul
    (ContDiff.sum fun i _ => contDiff_const.mul ?_))
  exact (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_fst)

theorem isOpen_Dom (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) : IsOpen (Dom k ρ ρ' c) :=
  (isOpen_Reg ρ ρ').preimage ((contDiff_wOf k ρ c (n := 0)).continuous.prodMk
    (continuous_fst.comp continuous_fst))

omit [Fintype ι] in
theorem coef_eq_zero_or {ρ ρ' : ι → ℝ} {s : ℝ × (ι → ℝ)} (hs : s ∈ Reg ρ ρ') (k : ℝ) (i j : ι) :
    (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) = 0 ∨ i = j ∨ s.2 i - s.2 j ≠ 0 := by
  by_cases hij : i = j
  · exact Or.inr (Or.inl hij)
  by_cases hi : ρ i = ρ' i
  · by_cases hj : ρ j = ρ' j
    · left; rw [hi, hj, sub_self, zero_div]
    · exact Or.inr (Or.inr (sub_ne_zero.2 fun h => (hs j hj).2 i hij h.symm))
  · exact Or.inr (Or.inr (sub_ne_zero.2 ((hs i hi).2 j fun h => hij h.symm)))

omit [Fintype ι] in
theorem coef1_eq_zero_or {ρ ρ' : ι → ℝ} {s : ℝ × (ι → ℝ)} (hs : s ∈ Reg ρ ρ') (k : ℝ) (i : ι) :
    (ρ' i - ρ i) / k = 0 ∨ s.1 - s.2 i ≠ 0 := by
  by_cases hi : ρ i = ρ' i
  · left; rw [hi, sub_self, zero_div]
  · exact Or.inr (sub_ne_zero.2 (hs i hi).1)

theorem contDiffAt_obs (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) {p : Crd ι × ℝ} (hp : p ∈ Dom k ρ ρ' c)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (obs k ρ ρ' c) p := by
  have hv : ∀ i, ContDiff ℝ n fun p : Crd ι × ℝ => p.1.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_fst)
  have hL : ∀ i, ContDiff ℝ n fun p : Crd ι × ℝ => p.1.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst)
  unfold obs pot
  refine ((ContDiff.sum fun i _ => contDiff_const.mul (hL i)).neg.contDiffAt.add
    (ContDiffAt.sum fun i _ => ?_)).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_)
  · rcases coef1_eq_zero_or hp k i with h | h
    · simp only [h, zero_mul]; exact contDiffAt_const
    · exact contDiffAt_const.mul (((contDiff_wOf k ρ c).sub (hv i)).contDiffAt.log h)
  · rcases coef_eq_zero_or hp k i j with h | h | h
    · simp only [h, zero_mul]; exact contDiffAt_const
    · subst h; simp only [sub_self, Real.log_zero, mul_zero]; exact contDiffAt_const
    · exact contDiffAt_const.mul (((hv i).sub (hv j)).contDiffAt.log h)

/-- The noise coefficient of the logarithm. -/
def coefA (k : ℝ) (ρ ρ' : ι → ℝ) (s : ℝ × (ι → ℝ)) : ℝ :=
  ∑ i, (ρ' i - ρ i) / k * (√k / (s.1 - s.2 i))

/-- The velocity of the coordinates: the marks follow the flow, the rates accumulate at the marks
whose weight changes. -/
def vel (ρ ρ' : ι → ℝ) (s : ℝ × (ι → ℝ)) : Crd ι :=
  (fun i => 2 / (s.2 i - s.1), fun i => if ρ i = ρ' i then 0 else 2 / (s.2 i - s.1) ^ 2)

theorem hasDerivAt_mul_log {a : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (h : a = 0 ∨ f t ≠ 0) : HasDerivAt (fun s => a * Real.log (f s)) (a * (f' / f t)) t := by
  rcases h with h | h
  · simp only [h, zero_mul]; exact hasDerivAt_const _ _
  · exact (hf.log h).const_mul a

theorem partialSnd_obs (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) {p : Crd ι × ℝ} (hp : p ∈ Dom k ρ ρ' c) :
    partialSnd (obs k ρ ρ' c) p = coefA k ρ ρ' (wOf k ρ c p.1.1 p.2, p.1.1) := by
  refine partialSnd_eq_of_hasDerivAt
    ((contDiffAt_obs k ρ ρ' c hp (n := 1)).differentiableAt one_ne_zero) ?_
  have hw : HasDerivAt (fun y => wOf k ρ c p.1.1 y) (√k) p.2 := by
    unfold wOf
    simpa using (((hasDerivAt_id p.2).const_mul (√k)).add_const c).sub_const
      (1 / 2 * ∑ i, ρ i * p.1.1 i)
  have h1 : HasDerivAt (fun y => ∑ i, (ρ' i - ρ i) / k * Real.log (wOf k ρ c p.1.1 y - p.1.1 i))
      (coefA k ρ ρ' (wOf k ρ c p.1.1 p.2, p.1.1)) p.2 :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_mul_log (hw.sub_const _) (coef1_eq_zero_or hp k i)
  have h2 := (h1.const_add (-(∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * p.1.2 i))).add_const
    (∑ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (p.1.1 i - p.1.1 j))
  exact h2

theorem partialSndSnd_obs (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) {p : Crd ι × ℝ} (hp : p ∈ Dom k ρ ρ' c) :
    partialSndSnd (obs k ρ ρ' c) p =
      ∑ i, (ρ' i - ρ i) / k * (-(√k * √k) / (wOf k ρ c p.1.1 p.2 - p.1.1 i) ^ 2) := by
  have hline : ContinuousAt (fun y : ℝ => ((p.1, y) : Crd ι × ℝ)) p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  refine partialSndSnd_eq_of_hasDerivAt (contDiffAt_obs k ρ ρ' c hp)
    (g := fun y => coefA k ρ ρ' (wOf k ρ c p.1.1 y, p.1.1)) ?_ ?_
  · filter_upwards [hline.eventually ((isOpen_Dom k ρ ρ' c).mem_nhds hp)] with y hy
    exact partialSnd_obs k ρ ρ' c hy
  · have hw : HasDerivAt (fun y => wOf k ρ c p.1.1 y) (√k) p.2 := by
      unfold wOf
      simpa using (((hasDerivAt_id p.2).const_mul (√k)).add_const c).sub_const
        (1 / 2 * ∑ i, ρ i * p.1.1 i)
    refine HasDerivAt.fun_sum fun i _ => ?_
    rcases coef1_eq_zero_or hp k i with h | h
    · simp only [h, zero_mul]; exact hasDerivAt_const _ _
    · have := ((hasDerivAt_const p.2 (√k)).div (hw.sub_const (p.1.1 i)) h).const_mul
        ((ρ' i - ρ i) / k)
      simpa using this

theorem partialFst_obs (k : ℝ) (ρ ρ' : ι → ℝ) (c : ℝ) {p : Crd ι × ℝ} (hp : p ∈ Dom k ρ ρ' c)
    (u : Crd ι) :
    partialFst (obs k ρ ρ' c) p u =
      -(∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * u.2 i)
      + (∑ i, (ρ' i - ρ i) / k * ((-(1 / 2 * ∑ j, ρ j * u.1 j) - u.1 i) /
          (wOf k ρ c p.1.1 p.2 - p.1.1 i)))
      + ∑ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) *
          ((u.1 i - u.1 j) / (p.1.1 i - p.1.1 j)) := by
  refine partialFst_eq_of_hasDerivAt
    ((contDiffAt_obs k ρ ρ' c hp (n := 1)).differentiableAt one_ne_zero) ?_
  have hv : ∀ i, HasDerivAt (fun t : ℝ => (p.1 + t • u).1 i) (u.1 i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.1 i)).const_add (p.1.1 i)
  have hL : ∀ i, HasDerivAt (fun t : ℝ => (p.1 + t • u).2 i) (u.2 i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.2 i)).const_add (p.1.2 i)
  have hw : HasDerivAt (fun t : ℝ => wOf k ρ c (p.1 + t • u).1 p.2) (-(1 / 2 * ∑ j, ρ j * u.1 j))
      0 := by
    unfold wOf
    exact ((HasDerivAt.fun_sum fun i _ => (hv i).const_mul (ρ i)).const_mul (1 / 2)).const_sub _
  have e0 : p.1 + (0 : ℝ) • u = p.1 := by simp
  refine ((HasDerivAt.fun_sum fun i _ => (hL i).const_mul _).neg.add
    (HasDerivAt.fun_sum fun i _ => ?_)).add
      (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_)
  · have h := hasDerivAt_mul_log (a := (ρ' i - ρ i) / k) (hw.sub (hv i))
      (by simpa only [Pi.sub_apply, e0] using coef1_eq_zero_or hp k i)
    simpa only [Pi.sub_apply, e0] using h
  · rcases coef_eq_zero_or hp k i j with h | h | h
    · simp only [h, zero_mul]; exact hasDerivAt_const _ _
    · subst h
      simp only [sub_self, Real.log_zero, mul_zero, zero_div]
      exact hasDerivAt_const _ _
    · have h' := hasDerivAt_mul_log (a := (ρ' i * ρ' j - ρ i * ρ j) / (4 * k)) ((hv i).sub (hv j))
        (Or.inr (by simpa only [Pi.sub_apply, e0] using h))
      simpa only [Pi.sub_apply, e0] using h'

/-! ### The generator -/

omit [Fintype ι] in
theorem pair_term {ρ ρ' : ι → ℝ} {s : ℝ × (ι → ℝ)} (hs : s ∈ Reg ρ ρ') (h0 : ∀ i, s.1 ≠ s.2 i)
    (k : ℝ) (i j : ι) [Decidable (i = j)] :
    (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * ((2 / (s.2 i - s.1) - 2 / (s.2 j - s.1)) /
      (s.2 i - s.2 j)) =
      -((ρ' i * ρ' j - ρ i * ρ j) / (2 * k) * ((s.1 - s.2 i)⁻¹ * (s.1 - s.2 j)⁻¹)) +
        if i = j then (ρ' i * ρ' j - ρ i * ρ j) / (2 * k) * ((s.1 - s.2 i)⁻¹ * (s.1 - s.2 j)⁻¹)
          else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  rw [ite_eq_right hij, add_zero]
  rcases coef_eq_zero_or hs k i j with h | h | h
  · have h' : (ρ' i * ρ' j - ρ i * ρ j) / (2 * k) = 0 := by
      have e : (ρ' i * ρ' j - ρ i * ρ j) / (2 * k) = 2 * ((ρ' i * ρ' j - ρ i * ρ j) / (4 * k)) := by
        rcases eq_or_ne k 0 with rfl | hk
        · simp
        · field_simp; ring
      rw [e, h, mul_zero]
    rw [h, h', zero_mul, zero_mul, neg_zero]
  · exact absurd h hij
  · have hi := sub_ne_zero.2 (h0 i)
    have hj := sub_ne_zero.2 (h0 j)
    have e : (2 / (s.2 i - s.1) - 2 / (s.2 j - s.1)) / (s.2 i - s.2 j) =
        -(2 * ((s.1 - s.2 i)⁻¹ * (s.1 - s.2 j)⁻¹)) := by
      have hi' : s.2 i - s.1 ≠ 0 := sub_ne_zero.2 (h0 i).symm
      have hj' : s.2 j - s.1 ≠ 0 := sub_ne_zero.2 (h0 j).symm
      field_simp
      ring
    rw [e]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · field_simp; ring

/-- **The generator of the logarithm** is minus half the square of its noise coefficient, at every
state with the driver off the marks. -/
theorem itoGen_obs {k : ℝ} (hk : 0 < k) (ρ ρ' : ι → ℝ) (c : ℝ) {p : Crd ι × ℝ}
    (hp : p ∈ Dom k ρ ρ' c) (h0 : ∀ i, wOf k ρ c p.1.1 p.2 ≠ p.1.1 i) :
    itoGen (obs k ρ ρ' c) p (vel ρ ρ' (wOf k ρ c p.1.1 p.2, p.1.1)) =
      -(1 / 2 * coefA k ρ ρ' (wOf k ρ c p.1.1 p.2, p.1.1) ^ 2) := by
  classical
  unfold itoGen
  rw [partialFst_obs k ρ ρ' c hp, partialSndSnd_obs k ρ ρ' c hp]
  set w := wOf k ρ c p.1.1 p.2 with hw
  set u : ι → ℝ := fun i => (w - p.1.1 i)⁻¹ with hu
  have hk' : √k * √k = k := Real.mul_self_sqrt hk.le
  have hs : ((w, p.1.1) : ℝ × (ι → ℝ)) ∈ Reg ρ ρ' := hp
  have hne : ∀ i, w - p.1.1 i ≠ 0 := fun i => sub_ne_zero.2 (h0 i)
  have hv : ∀ i, 2 / (p.1.1 i - w) = -2 * u i := fun i => by
    have : p.1.1 i - w ≠ 0 := sub_ne_zero.2 (h0 i).symm
    have := hne i
    simp only [hu]; field_simp; ring
  have hv2 : ∀ i, 2 / (p.1.1 i - w) ^ 2 = 2 * u i ^ 2 := fun i => by
    have : p.1.1 i - w ≠ 0 := sub_ne_zero.2 (h0 i).symm
    have := hne i
    simp only [hu]; field_simp; ring
  have hP : ∀ i j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) *
      (((vel ρ ρ' (w, p.1.1)).1 i - (vel ρ ρ' (w, p.1.1)).1 j) / (p.1.1 i - p.1.1 j)) =
      -((ρ' i * ρ' j - ρ i * ρ j) / (2 * k) * (u i * u j)) +
        if i = j then (ρ' i * ρ' j - ρ i * ρ j) / (2 * k) * (u i * u j) else 0 :=
    fun i j => pair_term hs h0 k i j
  simp only [hP, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hR : -(1 / 2 * ∑ j, ρ j * (vel ρ ρ' (w, p.1.1)).1 j) = ∑ j, ρ j * u j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [vel, hv]; ring
  rw [hR]
  have hT : ∑ i, ∑ j, -((ρ' i * ρ' j - ρ i * ρ j) / (2 * k) * (u i * u j)) =
      -(((∑ i, ρ' i * u i) ^ 2 - (∑ i, ρ i * u i) ^ 2) / (2 * k)) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : coefA k ρ ρ' (w, p.1.1) ^ 2 = ((∑ i, ρ' i * u i) - ∑ i, ρ i * u i) ^ 2 / k := by
    have : coefA k ρ ρ' (w, p.1.1) = ((∑ i, ρ' i * u i) - ∑ i, ρ i * u i) * (√k / k) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hu]; ring
    rw [this, mul_pow, div_pow, sq (√k), hk']
    field_simp
  rw [hT, hA]
  have hS : (∑ i, (ρ' i - ρ i) / k * (((∑ j, ρ j * u j) - (vel ρ ρ' (w, p.1.1)).1 i) /
      (w - p.1.1 i))) = (∑ j, ρ j * u j) * ((∑ i, ρ' i * u i) - ∑ i, ρ i * u i) / k +
        ∑ i, 2 * (ρ' i - ρ i) / k * u i ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vel, hv, div_eq_mul_inv _ (w - p.1.1 i)]
    rw [show (w - p.1.1 i)⁻¹ = u i from rfl]
    ring
  rw [hS]
  have hD : -(∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * (vel ρ ρ' (w, p.1.1)).2 i) +
      (∑ i, 2 * (ρ' i - ρ i) / k * u i ^ 2) +
      (∑ i, (ρ' i * ρ' i - ρ i * ρ i) / (2 * k) * (u i * u i)) +
      1 / 2 * ∑ i, (ρ' i - ρ i) / k * (-(√k * √k) / (w - p.1.1 i) ^ 2) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : ρ i = ρ' i
    · simp [hi]
    · simp only [vel, ite_eq_right hi, hv2, hk']
      rw [show -k / (w - p.1.1 i) ^ 2 = -k * u i ^ 2 by simp only [hu]; rw [inv_pow]; ring]
      unfold hExponent
      field_simp
      ring
  have hfin : (∑ j, ρ j * u j) * ((∑ i, ρ' i * u i) - ∑ i, ρ i * u i) / k -
      ((∑ i, ρ' i * u i) ^ 2 - (∑ i, ρ i * u i) ^ 2) / (2 * k) =
      -(1 / 2 * (((∑ i, ρ' i * u i) - ∑ i, ρ i * u i) ^ 2 / k)) := by
    field_simp; ring
  linarith [hD, hfin]

/-- The generator of an exponential. -/
theorem itoGen_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ}
    {p : E × ℝ} (hF : ContDiffAt ℝ 2 F p) (v : E) :
    itoGen (fun q => Real.exp (F q)) p v =
      Real.exp (F p) * (itoGen F p v + 1 / 2 * partialSnd F p ^ 2) := by
  have hd := hF.differentiableAt (by norm_num)
  have hline : ContinuousAt (fun y : ℝ => ((p.1, y) : E × ℝ)) p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hev : ∀ᶠ y in 𝓝 p.2, DifferentiableAt ℝ F (p.1, y) :=
    hline.eventually ((hF.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num))
  have h1 : partialFst (fun q => Real.exp (F q)) p v = Real.exp (F p) * partialFst F p v := by
    simp only [InteractingSLE.Ito.partialFst_apply, fderiv_exp hd, _root_.smul_apply, smul_eq_mul]
  have hF1 : HasDerivAt (fun y => F (p.1, y)) (partialSnd F p) p.2 := by
    have hl : HasDerivAt (fun y : ℝ => ((p.1, y) : E × ℝ)) ((0, 1) : E × ℝ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (show HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) from hd.hasFDerivAt).comp_hasDerivAt p.2 hl
  have h2 : partialSndSnd (fun q => Real.exp (F q)) p =
      Real.exp (F p) * (partialSndSnd F p + partialSnd F p ^ 2) := by
    refine partialSndSnd_eq_of_hasDerivAt hF.exp
      (g := fun y => Real.exp (F (p.1, y)) * partialSnd F (p.1, y)) (hev.mono fun y hy => ?_) ?_
    · simp only [partialSnd, fderiv_exp hy, _root_.smul_apply, smul_eq_mul]
    · refine (hF1.exp.mul (InteractingSLE.Ito.hasDerivAt_partialSnd hF)).congr_deriv ?_
      ring
  simp only [itoGen, h1, h2]
  ring

/-- **The generator of the density vanishes.** -/
theorem itoGen_exp_obs {k : ℝ} (hk : 0 < k) (ρ ρ' : ι → ℝ) (c : ℝ) {p : Crd ι × ℝ}
    (hp : p ∈ Dom k ρ ρ' c) (h0 : ∀ i, wOf k ρ c p.1.1 p.2 ≠ p.1.1 i) :
    itoGen (fun q => Real.exp (obs k ρ ρ' c q)) p (vel ρ ρ' (wOf k ρ c p.1.1 p.2, p.1.1)) = 0 := by
  rw [itoGen_exp (contDiffAt_obs k ρ ρ' c hp), itoGen_obs hk ρ ρ' c hp h0,
    partialSnd_obs k ρ ρ' c hp]
  ring

end IGBlueprint.Lib.N7_2Fin
