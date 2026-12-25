import MoT.S31TA

/-!
# 31.Top, part B: the plane

Infinitely many bounded components of `Kᶜ` cannot all pass from a small disk around `X` to a small disk around `Y`:
on `K` without the two disks the quotients `(z - xₙ)/(z - x₀)` have two logarithms, one good away from `X`, the other away
from `Y`. Their difference is an integer on each of finitely many connected pieces (`K` is locally connected), so some
integer combination of the differences vanishes. The two logarithms then glue, against `exponent_eq_zero`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Topology Complex QuantumZipper.CA.Topo

namespace MoT.S31T

/-- A compact part `C` of the relatively open part `K ∩ O` is met by finitely many connected pieces of `K ∩ O`. -/
theorem exists_pieces {K : Set ℂ} (hK : IsCompact K) [LocallyConnectedSpace K] {O C : Set ℂ} (hO : IsOpen O)
    (hC : IsClosed C) (hCO : C ⊆ O) :
    ∃ F : Finset ℂ, ∀ c ∈ K ∩ C, ∃ f ∈ F, ∃ S ⊆ K ∩ O, IsPreconnected S ∧ f ∈ S ∧ c ∈ S := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let W : Set K := Subtype.val ⁻¹' O
  have hW : IsOpen W := hO.preimage continuous_subtype_val
  have hC' : IsCompact (Subtype.val ⁻¹' C : Set K) := (hC.preimage continuous_subtype_val).isCompact
  obtain ⟨t, ht, hcov⟩ := hC'.elim_nhds_subcover (fun c => connectedComponentIn W c)
    fun c hc => hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hCO hc))
  refine ⟨t.image Subtype.val, fun c hc => ?_⟩
  obtain ⟨f, hf, hcf⟩ := mem_iUnion₂.1 (hcov (show (⟨c, hc.1⟩ : K) ∈ Subtype.val ⁻¹' C from hc.2))
  refine ⟨f, Finset.mem_image_of_mem _ hf, Subtype.val '' connectedComponentIn W f, ?_,
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn,
    mem_image_of_mem _ (mem_connectedComponentIn (hCO (ht f hf))), mem_image_of_mem _ hcf⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.2, (connectedComponentIn_subset W f hz : z ∈ W)⟩

/-- Two logarithms of the same function on a connected set differ by a constant. -/
theorem sub_const {S : Set ℂ} (hS : IsPreconnected S) {a b : ℂ → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (h : ∀ z ∈ S, Complex.exp (a z) = Complex.exp (b z)) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : a z - b z = a w - b w := by
  have key : ∀ u ∈ S, ∃ n : ℤ, a u = b u + n * (2 * Real.pi * I) := fun u hu => Complex.exp_eq_exp_iff_exists_int.1 (h u hu)
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) := by
    refine ⟨?_⟩
    exact (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm).isEmbedding.discreteTopology
  have hc : ContinuousOn (fun u => ((a u - b u) / (2 * Real.pi * I)).re) S :=
    Complex.continuous_re.comp_continuousOn ((ha.sub hb).div_const _)
  have hval : ∀ u ∈ S, ∀ n : ℤ, a u = b u + n * (2 * Real.pi * I) → ((a u - b u) / (2 * Real.pi * I)).re = n := by
    intro u _ n hn
    rw [hn, add_sub_cancel_left, mul_div_assoc, div_self two_pi_I_ne_zero', mul_one, Complex.intCast_re]
  have hm : MapsTo (fun u => ((a u - b u) / (2 * Real.pi * I)).re) S (range ((↑) : ℤ → ℝ)) := fun u hu => by
    obtain ⟨n, hn⟩ := key u hu
    exact ⟨n, (hval u hu n hn).symm⟩
  have := hS.constant_of_mapsTo hd hc hm hz hw
  obtain ⟨n, hn⟩ := key z hz
  obtain ⟨m, hm⟩ := key w hw
  rw [hval z hz n hn, hval w hw m hm] at this
  have hnm : n = m := by exact_mod_cast this
  rw [hn, hm, hnm]
  ring

theorem HasLogOn.mul' {f g : ℂ → ℂ} {J : Set ℂ} (hf : HasLogOn f J) (hg : HasLogOn g J) :
    HasLogOn (fun z => f z * g z) J := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  exact ⟨fun z => a z + b z, ha.add hb, fun z hz => by simp only [Complex.exp_add, ha' z hz, hb' z hz]⟩

/-- Away from a disk which contains `a` and `b`, the quotient `(z - a)/(z - b)` has a logarithm. -/
theorem hasLogOn_far {X a b : ℂ} {ρ : ℝ} (ha : dist a X < ρ) (hb : dist b X < ρ) {J : Set ℂ}
    (hJ : ∀ z ∈ J, 3 * ρ ≤ dist z X) : HasLogOn (fun z => (z - a) / (z - b)) J := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt ha
  have hza : ∀ z ∈ J, z - a ≠ 0 := fun z hz h => by
    have := hJ z hz
    rw [sub_eq_zero.1 h] at this
    linarith
  refine hasLogOn_ratio_step (b := a) (fun z hz => ?_)
    ⟨fun _ => 0, continuousOn_const, fun z hz => by simp [div_self (hza z hz)]⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  have h1 := dist_triangle_right a b X
  have h2 := dist_triangle z b X
  linarith [hJ z hz]

/-- **Core.** The components of `x n`, `n ∈ ℕ`, cannot all be different and bounded, and pass from near `X` to near `Y`. -/
theorem core {K : Set ℂ} (hK : IsCompact K) [LocallyConnectedSpace K] {X Y : ℂ} {ρ : ℝ} (hXY : 8 * ρ ≤ dist X Y)
    {x y : ℕ → ℂ} (hx : ∀ n, dist (x n) X < ρ) (hy : ∀ n, dist (y n) Y < ρ) (hxK : ∀ n, x n ∉ K)
    (hxy : ∀ n, y n ∈ connectedComponentIn Kᶜ (x n)) (hb : ∀ n, Bornology.IsBounded (connectedComponentIn Kᶜ (x n)))
    (hne : ∀ m n, m ≠ n → x m ∉ connectedComponentIn Kᶜ (x n)) : False := by
  classical
  have hρ : 0 < ρ := dist_nonneg.trans_lt (hx 0)
  have hyK : ∀ n, y n ∉ K := fun n => connectedComponentIn_subset _ _ (hxy n)
  -- the two logarithms
  have hα : ∀ n, HasLogOn (fun z => (z - x (n + 1)) / (z - x 0)) (K ∩ {z | 3 * ρ ≤ dist z X}) := fun n =>
    hasLogOn_far (hx _) (hx 0) fun z hz => hz.2
  have hβ : ∀ n, HasLogOn (fun z => (z - x (n + 1)) / (z - x 0)) (K ∩ {z | 3 * ρ ≤ dist z Y}) := fun n => by
    have h1 := hasLogOn_of_not_separates hK (hxy (n + 1))
    have h2 := hasLogOn_of_not_separates hK (show x 0 ∈ connectedComponentIn Kᶜ (y 0) by
      rw [← connectedComponentIn_eq (hxy 0)]; exact mem_connectedComponentIn (hxK 0))
    have h3 := hasLogOn_far (J := K ∩ {z | 3 * ρ ≤ dist z Y}) (hy (n + 1)) (hy 0) fun z hz => hz.2
    obtain ⟨L, hL, hL'⟩ := HasLogOn.mul' (HasLogOn.mul' (h1.imp fun _ h => ⟨h.1.mono inter_subset_left, fun z hz => h.2 z hz.1⟩)
      (h2.imp fun _ h => ⟨h.1.mono inter_subset_left, fun z hz => h.2 z hz.1⟩)) h3
    refine ⟨L, hL, fun z hz => (hL' z hz).trans ?_⟩
    have e : ∀ w ∉ K, z - w ≠ 0 := fun w hw h => hw (sub_eq_zero.1 h ▸ hz.1)
    have e1 := e _ (hyK (n + 1))
    have e2 := e _ (hyK 0)
    have e3 := e _ (hxK 0)
    field_simp
  choose α hαc hα using hα
  choose β hβc hβ using hβ
  have hle : ∀ w z : ℂ, z ∈ {z | 3 * ρ < dist z w} → z ∈ {z | 3 * ρ ≤ dist z w} := fun w z h => by
    rw [mem_ofPred_eq] at h ⊢
    exact h.le
  -- finitely many pieces
  have hcX : Continuous fun z : ℂ => dist z X := continuous_id.dist continuous_const
  have hcY : Continuous fun z : ℂ => dist z Y := continuous_id.dist continuous_const
  obtain ⟨F, hF⟩ := exists_pieces hK (O := {z | 3 * ρ < dist z X} ∩ {z | 3 * ρ < dist z Y})
    (C := {z | 4 * ρ ≤ dist z X} ∩ {z | 4 * ρ ≤ dist z Y})
    ((isOpen_lt continuous_const hcX).inter (isOpen_lt continuous_const hcY))
    ((isClosed_le continuous_const hcX).inter (isClosed_le continuous_const hcY))
    (fun z hz => ⟨by have := hz.1; simp only [mem_ofPred_eq] at this ⊢; linarith,
      by have := hz.2; simp only [mem_ofPred_eq] at this ⊢; linarith⟩)
  -- the integers
  have hint : ∀ (n : ℕ) (f : ℂ), ∃ v : ℤ, f ∈ K ∩ ({z | 3 * ρ < dist z X} ∩ {z | 3 * ρ < dist z Y}) →
      α n f - β n f = v * (2 * Real.pi * I) := fun n f => by
    by_cases hf : f ∈ K ∩ ({z | 3 * ρ < dist z X} ∩ {z | 3 * ρ < dist z Y})
    · obtain ⟨v, hv⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((hα n f ⟨hf.1, hle _ _ hf.2.1⟩).trans (hβ n f ⟨hf.1, hle _ _ hf.2.2⟩).symm)
      exact ⟨v, fun _ => by rw [hv]; ring⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose v hv using hint
  have hdep : ¬ LinearIndependent ℤ (fun (n : Fin (F.card + 1)) (f : F) => v n f) := fun h => by
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, n₀, hn₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- the combination vanishes on the overlap
  have hzero : ∀ z ∈ K, 4 * ρ ≤ dist z X → 4 * ρ ≤ dist z Y →
      ∑ n : Fin (F.card + 1), (c n : ℂ) * α n z = ∑ n : Fin (F.card + 1), (c n : ℂ) * β n z := by
    intro z hz h1 h2
    obtain ⟨f, hfF, S, hSO, hS, hfS, hzS⟩ := hF z ⟨hz, h1, h2⟩
    have e : ∀ n : Fin (F.card + 1), α n z - β n z = v n f * (2 * Real.pi * I) := fun n => by
      rw [← hv n f (hSO hfS)]
      exact sub_const hS ((hαc n).mono fun u hu => ⟨(hSO hu).1, hle _ _ (hSO hu).2.1⟩)
        ((hβc n).mono fun u hu => ⟨(hSO hu).1, hle _ _ (hSO hu).2.2⟩)
        (fun u hu => (hα n u ⟨(hSO hu).1, hle _ _ (hSO hu).2.1⟩).trans (hβ n u ⟨(hSO hu).1, hle _ _ (hSO hu).2.2⟩).symm) hzS hfS
    have h0 : ∑ n : Fin (F.card + 1), c n * v n f = 0 := by
      have := congr_fun hc ⟨f, hfF⟩
      simpa [Finset.sum_apply] using this
    have h0' : ∑ n : Fin (F.card + 1), (c n : ℂ) * v n f = 0 := by exact_mod_cast h0
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc _ = ∑ n : Fin (F.card + 1), (c n : ℂ) * v n f * (2 * Real.pi * I) :=
          Finset.sum_congr rfl fun n _ => by rw [← mul_sub, e n]; ring
      _ = 0 := by rw [← Finset.sum_mul, h0', zero_mul]
  -- the glued logarithm
  let Λ : ℂ → ℂ := fun z => if 4 * ρ ≤ dist z X then ∑ n : Fin (F.card + 1), (c n : ℂ) * α n z
    else ∑ n : Fin (F.card + 1), (c n : ℂ) * β n z
  have hΛβ : ∀ z ∈ K, 4 * ρ ≤ dist z Y → Λ z = ∑ n : Fin (F.card + 1), (c n : ℂ) * β n z := fun z hz h2 => by
    by_cases h1 : 4 * ρ ≤ dist z X
    · simp only [Λ, h1, ↓reduceIte]
      exact hzero z hz h1 h2
    · simp only [Λ, h1, ↓reduceIte]
  have hcover : ∀ z, ¬ 4 * ρ ≤ dist z X → 4 * ρ ≤ dist z Y := fun z h => by
    have := dist_triangle_left X Y z
    linarith [not_le.1 h]
  have hΛc : ContinuousOn Λ K := by
    have hAB : K = (K ∩ {z | 4 * ρ ≤ dist z X}) ∪ (K ∩ {z | 4 * ρ ≤ dist z Y}) := by
      ext z
      constructor
      · intro hz
        by_cases h1 : 4 * ρ ≤ dist z X
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, hcover z h1⟩
      · rintro (h | h) <;> exact h.1
    rw [hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.isClosed.inter (isClosed_le continuous_const hcX))
      (hK.isClosed.inter (isClosed_le continuous_const hcY))
    · refine ContinuousOn.congr (f := fun z => ∑ n : Fin (F.card + 1), (c n : ℂ) * α n z) ?_ fun z hz => ?_
      · exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul ((hαc n).mono fun z hz =>
          ⟨hz.1, by have := hz.2; simp only [mem_ofPred_eq] at this ⊢; linarith⟩)
      · have : 4 * ρ ≤ dist z X := hz.2
        simp only [Λ, this, ↓reduceIte]
    · refine ContinuousOn.congr (f := fun z => ∑ n : Fin (F.card + 1), (c n : ℂ) * β n z) ?_ fun z hz => hΛβ z hz.1 hz.2
      exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul ((hβc n).mono fun z hz =>
          ⟨hz.1, by have := hz.2; simp only [mem_ofPred_eq] at this ⊢; linarith⟩)
  have hexp : ∀ (a : ℕ → ℂ → ℂ) (z : ℂ), (∀ n, Complex.exp (a n z) = (z - x (n + 1)) / (z - x 0)) →
      Complex.exp (∑ n : Fin (F.card + 1), (c n : ℂ) * a n z) =
        ∏ n : Fin (F.card + 1), ((z - x (n + 1)) / (z - x 0)) ^ c n := fun a z h => by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun n _ => by rw [Complex.exp_int_mul, h]
  have hlog : HasLogOn (fun z => ∏ i : Fin (F.card + 2), (z - x i) ^ (Fin.cons (-∑ n, c n) c : Fin (F.card + 2) → ℤ) i) K := by
    refine ⟨Λ, hΛc, fun z hz => ?_⟩
    have h1 : Complex.exp (Λ z) = ∏ n : Fin (F.card + 1), ((z - x (n + 1)) / (z - x 0)) ^ c n := by
      by_cases h : 4 * ρ ≤ dist z X
      · simp only [Λ, h, ↓reduceIte]
        exact hexp α z fun n => hα n z ⟨hz, by simp only [mem_ofPred_eq]; linarith⟩
      · simp only [Λ, h, ↓reduceIte]
        exact hexp β z fun n => hβ n z ⟨hz, by have := hcover z h; simp only [mem_ofPred_eq]; linarith⟩
    have hz0 : z - x 0 ≠ 0 := fun h => hxK 0 (sub_eq_zero.1 h ▸ hz)
    simp only
    have hsum : ∀ (s : Finset (Fin (F.card + 1))), (z - x 0) ^ (∑ n ∈ s, c n) = ∏ n ∈ s, (z - x 0) ^ c n := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz0, ih]
    have hR : ∏ i : Fin (F.card + 2), (z - x i) ^ (Fin.cons (-∑ n, c n) c : Fin (F.card + 2) → ℤ) i =
        (z - x 0) ^ (-∑ n, c n) * ∏ n : Fin (F.card + 1), (z - x (n + 1)) ^ c n := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    rw [h1, hR]
    simp only [div_zpow, Finset.prod_div_distrib]
    rw [← hsum, zpow_neg, div_eq_inv_mul]
  have := exponent_eq_zero hK.isClosed (x := fun i : Fin (F.card + 2) => x i) (fun i => hxK i) n₀.succ
    (fun j hj => hne _ _ fun h => hj (Fin.ext h)) (hb _) _ hlog
  rw [Fin.cons_succ] at this
  exact hn₀ this

/-- **31.Top in the plane.** Only finitely many components of `Kᶜ` in a given disk have two points at distance more than `δ`. -/
theorem finite_plane {K : Set ℂ} (hK : IsCompact K) [LocallyConnectedSpace K] (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    {U | (∃ a ∈ Kᶜ, U = connectedComponentIn Kᶜ a) ∧ U ⊆ closedBall 0 R ∧ ∃ x ∈ U, ∃ y ∈ U, δ < dist x y}.Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  choose p hp q hq hpq using fun n => (f n).2.2.2
  have hcomp : ∀ n, ∀ z ∈ (f n : Set ℂ), z ∉ K ∧ (f n : Set ℂ) = connectedComponentIn Kᶜ z := fun n z hz => by
    obtain ⟨a, -, ha⟩ := (f n).2.1
    rw [ha] at hz ⊢
    exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz⟩
  have hcpt : IsCompact (closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨X, Y⟩, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => (p n, q n))
    fun n => ⟨(f n).2.2.1 (hp n), (f n).2.2.1 (hq n)⟩
  have hX := (continuous_fst.tendsto _).comp hlim
  have hY := (continuous_snd.tendsto _).comp hlim
  have hd : δ ≤ dist X Y := ge_of_tendsto' (hX.dist hY) fun n => (hpq (φ n)).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hX.eventually (ball_mem_nhds X (show 0 < δ / 8 by positivity))).and
    (hY.eventually (ball_mem_nhds Y (show 0 < δ / 8 by positivity))))
  refine core hK (X := X) (Y := Y) (ρ := δ / 8) (x := fun n => p (φ (N + n))) (y := fun n => q (φ (N + n))) (by linarith)
    (fun n => (hN _ (Nat.le_add_right _ _)).1) (fun n => (hN _ (Nat.le_add_right _ _)).2) (fun n => (hcomp _ _ (hp _)).1)
    (fun n => (hcomp _ _ (hp _)).2 ▸ hq _) (fun n => ?_) fun m n hmn h => ?_
  · rw [← (hcomp _ _ (hp _)).2]
    exact isBounded_closedBall.subset (f _).2.2.1
  · rw [← (hcomp _ _ (hp _)).2] at h
    have := f.injective (Subtype.ext ((hcomp _ _ (hp (φ (N + m)))).2.trans (hcomp _ _ h).2.symm))
    exact hmn (Nat.add_left_cancel (hφ.injective this))

end MoT.S31T
