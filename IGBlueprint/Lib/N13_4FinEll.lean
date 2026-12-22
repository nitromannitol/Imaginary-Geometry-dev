import IGBlueprint.Lib.N13_1FinShp
import IGBlueprint.Lib.N13_1FinSide
import IGBlueprint.Lib.N7_2FinDens

/-!
# Node 13.4: words given by their positions and weights, and the exact density

`wdA x ρ`: the word with positions `x` and weights `ρ`. `ellA`: the density of `wdA x ρ'` against `wdA x ρ`, with
its constant. `ellA_lim`: the density is continuous in the positions and in the middle path, also when marks whose
weights do not change run into each other or into the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {m : Side → ℕ}

/-- Numbers attached to the marks of both sides. -/
abbrev Arr (m : Side → ℕ) := ∀ s, Fin (m s) → ℝ

/-- The word with given positions and weights. -/
def wdA (x ρ : Arr m) : Word :=
  ⟨List.ofFn fun i => (x .left i, ρ .left i), List.ofFn fun i => (x .right i, ρ .right i)⟩

theorem wdA_side (x ρ : Arr m) (s : Side) : (wdA x ρ).atSide s = List.ofFn fun i => (x s i, ρ s i) := by
  cases s <;> rfl

theorem cum_wdA (x ρ : Arr m) (s : Side) (r : ℝ) :
    (wdA x ρ).cum s r = ∑ i, if |x s i| ≤ r then ρ s i else 0 := by
  rw [cum_list, wdA_side, List.map_ofFn, List.sum_ofFn]
  rfl

theorem same_wdA (x ρ ρ' : Arr m) : Same (wdA x ρ) (wdA x ρ') where
  left := by simp [wdA, List.map_ofFn, Function.comp_def]
  right := by simp [wdA, List.map_ofFn, Function.comp_def]

theorem get_ofFn_ex {α : Type} {n : ℕ} {f : Fin n → α} {l : List α} (h : l = List.ofFn f) (i : Fin l.length) :
    ∃ j : Fin n, j.val = i.val ∧ l.get i = f j := by
  subst h
  exact ⟨⟨i, by simpa using i.2⟩, rfl, by simp⟩

/-- Admissible positions. -/
def Pls (x : Arr m) : Prop := ∀ s, (∀ i, 0 ≤ s.sign * x s i) ∧ Monotone fun i => |x s i|

theorem ordered_wdA {x : Arr m} (hx : Pls x) (ρ : Arr m) : (wdA x ρ).ordered := by
  have hL := hx .left
  have hR := hx .right
  have gL : ∀ i : Fin (wdA x ρ).left.length, ∃ j : Fin (m .left), j.val = i.val ∧
      ((wdA x ρ).left.get i).1 = x .left j := fun i => by
    obtain ⟨j, h1, h2⟩ := get_ofFn_ex (l := (wdA x ρ).left) rfl i
    exact ⟨j, h1, by rw [h2]⟩
  have gR : ∀ i : Fin (wdA x ρ).right.length, ∃ j : Fin (m .right), j.val = i.val ∧
      ((wdA x ρ).right.get i).1 = x .right j := fun i => by
    obtain ⟨j, h1, h2⟩ := get_ofFn_ex (l := (wdA x ρ).right) rfl i
    exact ⟨j, h1, by rw [h2]⟩
  refine ⟨fun i i' h => ?_, fun i => ?_, fun i i' h => ?_, fun i => ?_⟩
  · obtain ⟨j, e, h1⟩ := gL i
    obtain ⟨j', e', h1'⟩ := gL i'
    show ((wdA x ρ).left.get i').1 ≤ ((wdA x ρ).left.get i).1
    rw [h1, h1']
    have h2 := hL.2 (show j ≤ j' by rw [Fin.le_def, e, e']; exact h)
    have h3 := hL.1 j
    have h4 := hL.1 j'
    simp only [Side.sign] at h2 h3 h4
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
    linarith
  · obtain ⟨j, e, h1⟩ := gL i
    show ((wdA x ρ).left.get i).1 ≤ 0
    rw [h1]
    have h3 := hL.1 j
    simp only [Side.sign] at h3
    linarith
  · obtain ⟨j, e, h1⟩ := gR i
    obtain ⟨j', e', h1'⟩ := gR i'
    show ((wdA x ρ).right.get i).1 ≤ ((wdA x ρ).right.get i').1
    rw [h1, h1']
    have h2 := hR.2 (show j ≤ j' by rw [Fin.le_def, e, e']; exact h)
    have h3 := hR.1 j
    have h4 := hR.1 j'
    simp only [Side.sign] at h2 h3 h4
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2
    exact h2
  · obtain ⟨j, e, h1⟩ := gR i
    show 0 ≤ ((wdA x ρ).right.get i).1
    rw [h1]
    have h3 := hR.1 j
    simp only [Side.sign] at h3
    linarith

/-! ### The density -/

/-- The marks of both sides in one family. -/
def bth (x : Arr m) : Fin (m .left) ⊕ Fin (m .right) → ℝ := Sum.elim (x .left) (x .right)

/-- The exponent of one side. -/
def ellE (k : ℝ) (x ρ ρ' : Arr m) (s : Side) (c : Curve) : ℝ :=
  blkE k (ρ s) (ρ' s) (fun i => gS c s (x s i)) fun i => deriv (gS c s) (x s i)

/-- **The density with its constant.** -/
def ellA (k : ℝ) (x ρ ρ' : Arr m) (c : Curve) : ℝ :=
  Real.exp (ellE k x ρ ρ' .left c + ellE k x ρ ρ' .right c - lg0 k (bth ρ) (bth ρ') (bth x))

theorem blkE_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (k : ℝ) (ρ ρ' y d : ι → ℝ) :
    blkE k ρ ρ' y d = blkE k (ρ ∘ e) (ρ' ∘ e) (y ∘ e) (d ∘ e) := by
  rw [blkE_eq, blkE_eq, phiE_equiv e, phiE_equiv e]

theorem lg0_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (k : ℝ) (ρ ρ' x : ι → ℝ) :
    lg0 k ρ ρ' x = lg0 k (ρ ∘ e) (ρ' ∘ e) (x ∘ e) := by
  unfold lg0 pot
  simp only [Function.comp_apply, Pi.zero_apply]
  rw [← e.sum_comp fun i => (hExponent k (ρ' i) - hExponent k (ρ i)) * 0,
    ← e.sum_comp fun i => (ρ' i - ρ i) / k * Real.log (0 - x i),
    ← e.sum_comp fun i => ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (x i - x j)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (e.sum_comp _).symm

section Rd
variable (x ρ ρ' : Arr m)

def eL : Fin (m .left) ≃ Fin (wdA x ρ).left.length := finCongr (by simp [wdA])
def eR : Fin (m .right) ≃ Fin (wdA x ρ).right.length := finCongr (by simp [wdA])

theorem rdL : (wdA x ρ).xL ∘ eL x ρ = x .left := funext fun i => by simp [Word.xL, wdA, eL]; rfl
theorem rdL1 : (wdA x ρ).ρL ∘ eL x ρ = ρ .left := funext fun i => by simp [Word.ρL, wdA, eL]; rfl
theorem rdL2 : (same_wdA x ρ ρ').ρL' ∘ eL x ρ = ρ' .left := funext fun i => by
  simp [Same.ρL', Word.ρL, wdA, eL]; rfl
theorem rdR : (wdA x ρ).xR ∘ eR x ρ = x .right := funext fun i => by simp [Word.xR, wdA, eR]; rfl
theorem rdR1 : (wdA x ρ).ρR ∘ eR x ρ = ρ .right := funext fun i => by simp [Word.ρR, wdA, eR]; rfl
theorem rdR2 : (same_wdA x ρ ρ').ρR' ∘ eR x ρ = ρ' .right := funext fun i => by
  simp [Same.ρR', Word.ρR, wdA, eR]; rfl

theorem ell_wdA (k : ℝ) (c : Curve) : ell k (same_wdA x ρ ρ') c = ellA k x ρ ρ' c := by
  unfold ell ellA ellE ellS
  rw [blkE_equiv (eL x ρ), blkE_equiv (eR x ρ), lg0_equiv (Equiv.sumCongr (eL x ρ) (eR x ρ)), rdL1, rdL2, rdR1, rdR2]
  have a1 : (fun i => (pk c .left).realInv ((wdA x ρ).xL i)) ∘ eL x ρ = fun i => gS c .left (x .left i) :=
    funext fun i => congrArg (gS c .left) (congrFun (rdL x ρ) i)
  have a2 : (fun i => deriv (pk c .left).realInv ((wdA x ρ).xL i)) ∘ eL x ρ =
      fun i => deriv (gS c .left) (x .left i) :=
    funext fun i => congrArg (deriv (gS c .left)) (congrFun (rdL x ρ) i)
  have a3 : (fun i => (pk c .right).realInv ((wdA x ρ).xR i)) ∘ eR x ρ = fun i => gS c .right (x .right i) :=
    funext fun i => congrArg (gS c .right) (congrFun (rdR x ρ) i)
  have a4 : (fun i => deriv (pk c .right).realInv ((wdA x ρ).xR i)) ∘ eR x ρ =
      fun i => deriv (gS c .right) (x .right i) :=
    funext fun i => congrArg (deriv (gS c .right)) (congrFun (rdR x ρ) i)
  have b1 : wts (wdA x ρ) ∘ Equiv.sumCongr (eL x ρ) (eR x ρ) = bth ρ := funext fun i => by
    rcases i with i | i
    · exact congrFun (rdL1 x ρ) i
    · exact congrFun (rdR1 x ρ) i
  have b2 : (same_wdA x ρ ρ').wts' ∘ Equiv.sumCongr (eL x ρ) (eR x ρ) = bth ρ' := funext fun i => by
    rcases i with i | i
    · exact congrFun (rdL2 x ρ ρ') i
    · exact congrFun (rdR2 x ρ ρ') i
  have b3 : pos (wdA x ρ) ∘ Equiv.sumCongr (eL x ρ) (eR x ρ) = bth x := funext fun i => by
    rcases i with i | i
    · exact congrFun (rdL x ρ) i
    · exact congrFun (rdR x ρ) i
  rw [a1, a2, a3, a4, b1, b2, b3]

theorem stat_wdA (h : ∀ s, Stat (x s) (ρ s) (ρ' s)) :
    Stat (wdA x ρ).xL (wdA x ρ).ρL (same_wdA x ρ ρ').ρL' ∧ Stat (wdA x ρ).xR (wdA x ρ).ρR (same_wdA x ρ ρ').ρR' := by
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {y a b : ι → ℝ},
      Stat (y ∘ e) (a ∘ e) (b ∘ e) → Stat y a b := by
    intro ι κ _ _ e y a b ⟨h1, h2⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← e.sum_comp, ← e.sum_comp a]; exact h1
    · obtain ⟨j, rfl⟩ := e.surjective i
      refine ⟨(h2 j hi).1, fun i' hi' => ?_⟩
      obtain ⟨j', rfl⟩ := e.surjective i'
      exact (h2 j hi).2 j' fun h => hi' (h ▸ rfl)
  refine ⟨key (eL x ρ) ?_, key (eR x ρ) ?_⟩
  · rw [rdL, rdL1, rdL2]; exact h _
  · rw [rdR, rdR1, rdR2]; exact h _

end Rd

/-! ### Continuity -/

/-- The readings converge also at the origin. -/
theorem gS_lim' {s : Side} {c : ℕ → Curve} {c' : Curve} (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n))
    (hM' : Middle c') {x : ℕ → ℝ} {x' : ℝ} (hx : ∀ n, x n ∈ s.ray ∨ x n = 0) (hx' : x' ∈ s.ray ∨ x' = 0)
    (hl : Tendsto x atTop (𝓝 x')) : Tendsto (fun n => gS (c n) s (x n)) atTop (𝓝 (gS c' s x')) := by
  have key : ∀ {d : Curve}, Middle d → ∀ {y : ℝ}, (y ∈ s.ray ∨ y = 0) →
      (incident d s.sign).chart (realPt (gS d s y)) = realPt y := by
    intro d hd y hy
    have hN := nrm_of_middle hd s
    rcases hy with hy | rfl
    · exact (hN.inv y hy).2
    · rw [hN.zero]; exact hN.chart0
  refine N8_1Fin.tendsto_realPt ((N9_4Fin.pocket_lim hc hM hM' s).inv (N9_4Fin.middle_opp hM' s).emb.inj
    (fun n => N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) ?_)
  rw [key hM' hx']
  refine ((N8_1Fin.continuous_realPt.tendsto x').comp hl).congr fun n => ?_
  exact (key (hM n) (hx n)).symm

/-- A difference that occurs has a nonzero limit. -/
theorem log_gap_lim {y z : ℕ → ℝ} {y' z' C : ℝ} (hy : Tendsto y atTop (𝓝 y')) (hz : Tendsto z atTop (𝓝 z'))
    (h : C ≠ 0 → y' ≠ z' ∨ ∀ n, y n = z n) :
    Tendsto (fun n => C * Real.log (y n - z n)) atTop (𝓝 (C * Real.log (y' - z'))) := by
  by_cases h0 : C = 0
  · simp [h0]
  · rcases h h0 with h1 | h1
    · exact ((Real.continuousAt_log (sub_ne_zero.2 h1)).tendsto.comp (hy.sub hz)).const_mul C
    · have h2 : y' = z' := tendsto_nhds_unique hy (hz.congr fun n => (h1 n).symm)
      simp [h1, h2]

theorem coef_ne {ι : Type} {ρ ρ' : ι → ℝ} {i j : ι} {k : ℝ} (h : (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) ≠ 0) :
    ρ i ≠ ρ' i ∨ ρ j ≠ ρ' j := by
  by_contra h'
  simp only [ne_eq, not_or, not_not] at h'
  exact h (by rw [h'.1, h'.2, sub_self, zero_div])

theorem lg0_lim {ι : Type} [Fintype ι] {k : ℝ} {ρ ρ' : ι → ℝ} {x : ℕ → ι → ℝ} {x' : ι → ℝ}
    (hl : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (x' i)))
    (hR : ∀ i, ρ i ≠ ρ' i → x' i ≠ 0 ∧ ∀ j, j ≠ i → x' i ≠ x' j) :
    Tendsto (fun n => lg0 k ρ ρ' (x n)) atTop (𝓝 (lg0 k ρ ρ' x')) := by
  unfold lg0 pot
  refine (tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)).add
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
  · refine log_gap_lim tendsto_const_nhds (hl i) fun h => .inl ?_
    refine (hR i fun e => h (by rw [e]; simp)).1.symm
  · refine log_gap_lim (hl i) (hl j) fun h => ?_
    by_cases hij : j = i
    · exact .inr fun n => by rw [hij]
    · rcases coef_ne h with h1 | h1
      · exact .inl ((hR i h1).2 j hij)
      · exact .inl (((hR j h1).2 i (Ne.symm hij)).symm)

theorem ellE_lim {k : ℝ} {ρ ρ' : Arr m} {s : Side} {x : ℕ → Arr m} {x' : Arr m}
    (hp : ∀ n i, x n s i ∈ s.ray ∨ x n s i = 0) (hp' : ∀ i, x' s i ∈ s.ray ∨ x' s i = 0)
    (hl : ∀ i, Tendsto (fun n => x n s i) atTop (𝓝 (x' s i)))
    (hR : ∀ i, ρ s i ≠ ρ' s i → x' s i ≠ 0 ∧ ∀ j, j ≠ i → x' s i ≠ x' s j)
    (hR0 : ∀ n i, ρ s i ≠ ρ' s i → x n s i ≠ 0)
    {c : ℕ → Curve} {c' : Curve} (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n)) (hM' : Middle c') :
    Tendsto (fun n => ellE k (x n) ρ ρ' s (c n)) atTop (𝓝 (ellE k x' ρ ρ' s c')) := by
  have g := fun i => gS_lim' hc hM hM' (fun n => hp n i) (hp' i) (hl i)
  have hN := nrm_of_middle hM' s
  unfold ellE blkE
  refine (tendsto_finsetSum _ fun i _ => ?_).add
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
  · by_cases h : ρ s i = ρ' s i
    · simp [h]
    · have h1 := (hp' i).resolve_right (hR i h).1
      have h2 := der_lim hc hM hM' (fun n => (hp n i).resolve_right (hR0 n i h)) h1 (hl i)
      exact ((Real.continuousAt_log (hN.der h1).ne').tendsto.comp h2).const_mul _
  · have hne : ∀ {i j}, ρ s i ≠ ρ' s i → j ≠ i → gS c' s (x' s i) ≠ gS c' s (x' s j) := fun {i j} h hij he => by
      have h1 := (hp' i).resolve_right (hR i h).1
      have h2 := (hN.inv _ h1).2
      rw [he] at h2
      have h3 : (pk c' s).chart (realPt (gS c' s (x' s j))) = realPt (x' s j) := by
        rcases hp' j with h4 | h4
        · exact (hN.inv _ h4).2
        · rw [h4, hN.zero]; exact hN.chart0
      rw [h3] at h2
      exact (hR i h).2 j hij (N14_1.isEmbedding_realPt.injective h2).symm
    refine log_gap_lim (g i) (g j) fun h => ?_
    by_cases hij : j = i
    · exact .inr fun n => by rw [hij]
    · rcases coef_ne h with h1 | h1
      · exact .inl (hne h1 hij)
      · exact .inl (hne h1 (Ne.symm hij)).symm

end IGBlueprint.Lib.N13_4Fin
