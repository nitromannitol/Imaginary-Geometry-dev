import IGBlueprint.Lib.N77_4DeformDrop

/-! Node 77.4: the second push, the stability of the bounds under small perturbations, and the drop
of the level. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

/-- Every point of `a` on `[0, 1]` is within `δ` of a point of `b` on `[0, 1]`. -/
def Near (δ : ℝ) (a b : ℝ → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ‖a t - b s‖ < δ

theorem Near.refl {δ : ℝ} (hδ : 0 < δ) (a : ℝ → ℂ) : Near δ a a :=
  fun t ht => ⟨t, ht, by rwa [sub_self, norm_zero]⟩

theorem Near.mono {δ δ' : ℝ} {a b : ℝ → ℂ} (h : Near δ a b) (hd : δ ≤ δ') : Near δ' a b :=
  fun t ht => let ⟨s, hs, e⟩ := h t ht; ⟨s, hs, e.trans_le hd⟩

/-- The left strand misses the part of the left edge one turn below the height `f`. -/
def Base (f : ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) 1, (u t).re = 0 → (u t).im ∉ Icc (f - fullTurn) f

theorem exists_run {E : Set ℤ} (hf : E.Finite) (ho : E.OrdConnected) {M : ℕ} (h : M < E.ncard) :
    ∃ a : ℤ, ∀ i ≤ M, a + (i : ℤ) ∈ E := by
  have hne : E.Nonempty := (ncard_pos hf).1 (by omega)
  obtain ⟨a, ha, amin⟩ := exists_min_image E id hf hne
  obtain ⟨b, hb, bmax⟩ := exists_max_image E id hf hne
  have sub : E ⊆ Icc a b := fun x hx => ⟨amin x hx, bmax x hx⟩
  have card : E.ncard ≤ (b + 1 - a).toNat := by
    refine (ncard_le_ncard sub (finite_Icc _ _)).trans_eq ?_
    rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  refine ⟨a, fun i hi => ho.out ha hb ⟨by omega, by omega⟩⟩

theorem ncard_split {T : Set ℤ} (hf : T.Finite) :
    T.ncard = {j : ℤ | 2 * j ∈ T}.ncard + {j : ℤ | 2 * j + 1 ∈ T}.ncard := by
  have i0 : Function.Injective (fun j : ℤ => 2 * j) := fun a b h => by
    simp only at h
    omega
  have i1 : Function.Injective (fun j : ℤ => 2 * j + 1) := fun a b h => by
    simp only at h
    omega
  have e : T = (fun j : ℤ => 2 * j) '' {j | 2 * j ∈ T}
      ∪ (fun j : ℤ => 2 * j + 1) '' {j | 2 * j + 1 ∈ T} := by
    ext n
    constructor
    · intro hn
      obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
      · exact Or.inl ⟨j, hn, rfl⟩
      · exact Or.inr ⟨j, hn, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
  have f0 : ((fun j : ℤ => 2 * j) '' {j | 2 * j ∈ T}).Finite :=
    hf.subset (image_subset_iff.2 fun _ h => h)
  have f1 : ((fun j : ℤ => 2 * j + 1) '' {j | 2 * j + 1 ∈ T}).Finite :=
    hf.subset (image_subset_iff.2 fun _ h => h)
  have dj : Disjoint ((fun j : ℤ => 2 * j) '' {j | 2 * j ∈ T})
      ((fun j : ℤ => 2 * j + 1) '' {j | 2 * j + 1 ∈ T}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    simp only at h
    omega
  conv_lhs => rw [e]
  rw [ncard_union_eq dj f0 f1, ncard_image_of_injective _ i0, ncard_image_of_injective _ i1]

namespace Walls

variable {m d f : ℝ} {u v : ℝ → ℂ}

theorem mem_add (z : ℂ) (i j : ℤ) : i + 2 * j ∈ through u v z ↔ i ∈ through u v (z - turn j) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← ht, line_add_two, add_sub_cancel_right]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [line_add_two, ht, sub_add_cancel]⟩

theorem ordT (W : Walls m d f u v) (z : ℂ) : (through u v z).OrdConnected :=
  ⟨fun _ ha _ hb _ hc => W.between ha hb hc.1 hc.2⟩

theorem finE (W : Walls m d f u v) (z : ℂ) : {j : ℤ | 2 * j ∈ through u v z}.Finite :=
  Finite.preimage (f := fun j : ℤ => 2 * j)
    (Function.Injective.injOn fun a b h => by
      omega) (W.through_finite z)

theorem finO (W : Walls m d f u v) (z : ℂ) : {j : ℤ | 2 * j + 1 ∈ through u v z}.Finite :=
  Finite.preimage (f := fun j : ℤ => 2 * j + 1)
    (Function.Injective.injOn fun a b h => by
      omega) (W.through_finite z)

theorem ordE (W : Walls m d f u v) (z : ℂ) : {j : ℤ | 2 * j ∈ through u v z}.OrdConnected :=
  ⟨fun a ha b hb c hc => W.between ha hb (by have := hc.1; omega) (by have := hc.2; omega)⟩

theorem ordO (W : Walls m d f u v) (z : ℂ) : {j : ℤ | 2 * j + 1 ∈ through u v z}.OrdConnected :=
  ⟨fun a ha b hb c hc => W.between ha hb (by have := hc.1; omega) (by have := hc.2; omega)⟩

/-- Lines through a point, all of one parity, are at most one. -/
theorem single (W : Walls m d f u v) (z : ℂ) (p : ℤ) (h : ∀ k ∈ through u v z, k % 2 = p) :
    (through u v z).ncard ≤ 1 := by
  rw [ncard_le_one (W.through_finite z)]
  intro a ha b hb
  by_contra hab
  have key : ∀ a ∈ through u v z, ∀ b ∈ through u v z, a < b → False := by
    intro a ha b hb c
    have := h _ (W.between ha hb (n := a + 1) (by omega) (by omega))
    have := h a ha
    omega
  rcases lt_or_gt_of_ne hab with c | c
  · exact key a ha b hb c
  · exact key b hb a ha c

/-- A forbidden pattern stays forbidden under small perturbations. -/
theorem stable (W : Walls m d f u v) (F : Finset ℤ) (hF : ∀ i ∈ F, ∃ k ∈ F, k ≠ i)
    (hne : F.Nonempty) (H : ∀ (z : ℂ) (j : ℤ), ¬ ∀ i ∈ F, i + 2 * j ∈ through u v z) :
    ∃ δ > 0, ∀ u' v', Walls m d f u' v' → Near δ u' u → Near δ v' v →
      ∀ (z : ℂ) (j : ℤ), ¬ ∀ i ∈ F, i + 2 * j ∈ through u' v' z := by
  by_contra hc
  push_neg at hc
  have hc' : ∀ n : ℕ, ∃ u' v', Walls m d f u' v' ∧ Near (1 / ((n : ℝ) + 1)) u' u ∧
      Near (1 / ((n : ℝ) + 1)) v' v ∧ ∃ z, ∀ i ∈ F, i ∈ through u' v' z := by
    intro n
    obtain ⟨u', v', W', nu, nv, z, j, hz⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u', v', W', nu, nv, z - turn j, fun i hi => (mem_add z i j).1 (hz i hi)⟩
  choose U V W' nu nv z hz using hc'
  set g : ℤ → ℝ → ℂ := fun i => if i % 2 = 0 then u else v with hg
  have gcont : ∀ i, ContinuousOn (g i) (Icc 0 1) := fun i => by
    simp only [hg]
    split_ifs
    · exact W.U.cont
    · exact W.V.cont
  have near : ∀ n, ∀ i ∈ F, ∃ s ∈ Icc (0 : ℝ) 1,
      ‖z n - turn (i / 2) - g i s‖ < 1 / ((n : ℝ) + 1) := by
    intro n i hi
    obtain ⟨k, hk, hki⟩ := hF i hi
    obtain ⟨t, ht, e⟩ := (W' n).interior hki.symm (hz n i hi) (hz n k hk)
    have ht' := Ioo_subset_Icc_self ht
    rw [line_mid _ _ _ ht'] at e
    have e' := sub_eq_of_eq_add e
    by_cases c : i % 2 = 0
    · rw [if_pos c] at e'
      obtain ⟨s, hs, b⟩ := nu n t ht'
      refine ⟨s, hs, ?_⟩
      simp only [hg, if_pos c]
      rwa [e']
    · rw [if_neg c] at e'
      obtain ⟨s, hs, b⟩ := nv n t ht'
      refine ⟨s, hs, ?_⟩
      simp only [hg, if_neg c]
      rwa [e']
  obtain ⟨i0, hi0⟩ := hne
  choose s0 hs0 b0 using fun n => near n i0 hi0
  obtain ⟨a, ha, φ, φm, φt⟩ := isCompact_Icc.tendsto_subseq hs0
  have small : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp φm.tendsto_atTop
  set zs : ℂ := g i0 a + turn (i0 / 2) with hzs
  have lim : Tendsto (fun n => z (φ n)) atTop (𝓝 zs) := by
    have h1 : Tendsto (fun n => g i0 (s0 (φ n))) atTop (𝓝 (g i0 a)) :=
      (gcont i0 a ha).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨φt, Eventually.of_forall fun n => hs0 _⟩)
    have h2 : Tendsto (fun n => z (φ n) - turn (i0 / 2) - g i0 (s0 (φ n))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (b0 (φ n)).le) small
    have := (h2.add h1).add_const (turn (i0 / 2))
    rw [zero_add] at this
    exact this.congr fun n => by ring
  have all : ∀ i ∈ F, i ∈ through u v zs := by
    intro i hi
    have mem : zs - turn (i / 2) ∈ closure (g i '' Icc 0 1) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have h1 : ∀ᶠ n in atTop, dist (z (φ n)) zs < ε / 2 :=
        Metric.tendsto_nhds.1 lim _ (half_pos hε)
      have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < ε / 2 :=
        small.eventually (gt_mem_nhds (half_pos hε))
      obtain ⟨n, e1, e2⟩ := (h1.and h2).exists
      obtain ⟨s, hs, b⟩ := near (φ n) i hi
      refine ⟨g i s, mem_image_of_mem _ hs, ?_⟩
      have d1 : dist (zs - turn (i / 2)) (z (φ n) - turn (i / 2)) < ε / 2 := by
        rw [dist_sub_right, dist_comm]
        exact e1
      have d2 : dist (z (φ n) - turn (i / 2)) (g i s) < ε / 2 := by
        rw [dist_eq_norm]
        exact b.trans e2
      linarith [dist_triangle (zs - turn (i / 2)) (z (φ n) - turn (i / 2)) (g i s)]
    rw [(isCompact_Icc.image_of_continuousOn (gcont i)).isClosed.closure_eq] at mem
    obtain ⟨s, hs, e⟩ := mem
    refine ⟨s, ?_⟩
    rw [line_mid u v i hs]
    have : (if i % 2 = 0 then u s else v s) = g i s := by
      simp only [hg]
      split_ifs <;> rfl
    rw [this, e, sub_add_cancel]
  exact H zs 0 fun i hi => by
    rw [mul_zero, add_zero]
    exact all i hi

/-- A strand which stays off the left edge has neighbours which stay off it too. -/
theorem stays_right {y : ℝ → ℂ} (Y : Cross m d y) (ypos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (y t).re)
    (h1 : f - fullTurn < d) (h2 : d < f) :
    ∃ δ > 0, ∀ a : ℝ → ℂ, Cross m d a → Base f a → Near δ a y →
      ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (a t).re := by
  set ε : ℝ := min (f - d) (d - (f - fullTurn)) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have y0 : y 0 = (d : ℂ) * I := Y.zero
  set C : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ ε / 2 ≤ ‖y s - y 0‖} with hC
  have Ccl : IsClosed C := by
    have : ContinuousOn (fun s => ‖y s - y 0‖) (Icc 0 1) := (Y.cont.sub continuousOn_const).norm
    exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have Cco : IsCompact C := isCompact_Icc.of_isClosed_subset Ccl fun s hs => hs.1
  have Cpos : ∀ s ∈ C, 0 < (y s).re := by
    intro s hs
    refine ypos s ⟨?_, hs.1.2⟩
    rcases eq_or_lt_of_le hs.1.1 with h | h
    · have := hs.2
      rw [← h, sub_self, norm_zero] at this
      linarith
    · exact h
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ s ∈ C, r ≤ (y s).re := by
    rcases C.eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun s hs => by simp [e] at hs⟩
    · obtain ⟨s, hs, smin⟩ := Cco.exists_isMinOn ne
        (continuous_re.comp_continuousOn (Y.cont.mono fun s hs => hs.1))
      exact ⟨(y s).re, Cpos s hs, fun s' hs' => smin hs'⟩
  refine ⟨min r (ε / 2), lt_min r0 (half_pos ε0), fun a A Ba near t ht => ?_⟩
  by_contra hc
  have ht' := Ioc_subset_Icc_self ht
  have re0 : (a t).re = 0 := le_antisymm (not_lt.1 hc) (A.re t ht').1
  obtain ⟨s, hs, b⟩ := near t ht'
  by_cases cs : ε / 2 ≤ ‖y s - y 0‖
  · have h3 := hr s ⟨hs, cs⟩
    have h4 := (abs_re_le_norm (a t - y s)).trans_lt (b.trans_le (min_le_left _ _))
    rw [sub_re, re0, zero_sub, abs_neg] at h4
    linarith [le_abs_self (y s).re]
  · refine Ba t ht re0 ?_
    have h3 : ‖a t - y 0‖ < ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (a t) (y s) (y 0)
      have := b.trans_le (min_le_right r (ε / 2))
      linarith [not_le.1 cs]
    have h4 := (abs_im_le_norm (a t - y 0)).trans_lt h3
    have ei : (a t - y 0).im = (a t).im - d := by
      rw [sub_im, y0, im_ofReal_mul, I_im, mul_one]
    rw [ei, abs_lt] at h4
    have e1 : ε ≤ f - d := min_le_left _ _
    have e2 : ε ≤ d - (f - fullTurn) := min_le_right _ _
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- The second push: a path through the gap between two consecutive lifts of the left strand. -/
theorem second (W : Walls m d f u v) (M : ℕ)
    (hE : ∀ z, {j : ℤ | 2 * j ∈ through u v z}.ncard ≤ M) (hM : 1 ≤ M) :
    ∃ y : ℝ → ℂ, Walls m d f u y ∧ y 1 = v 1 ∧ (∀ z, (through u y z).ncard ≤ 2 * M) ∧
      (M = 1 → (∀ t ∈ Ioc (0 : ℝ) 1, 0 < (u t).re) → ∀ z, (through u y z).ncard ≤ 1) := by
  have S := W.swap
  obtain ⟨y, Sy, y1, types⟩ := S.centre
  have Wy : Walls m d f u y := Walls.unswap Sy W.U
  have lm : line v (fun t => u t + turn 1) (-1) = line u y 0 := by
    have e := line_odd v (fun t => u t + turn 1) (-1)
    rw [show 2 * (-1 : ℤ) + 1 = -1 from rfl] at e
    rw [e, line_u, extPath_add]
    funext t
    exact turn_add_neg _
  have lp : line v (fun t => u t + turn 1) 1 = line u y 2 := by
    have e := line_even u y 1
    rw [mul_one] at e
    rw [e, line_v, extPath_add]
  rw [lm, lp] at types
  have gapoff : ∀ p : ℂ, p ∈ upSet (line u y 0) ∩ downSet (line u y 2) →
      ∀ e : ℤ, 2 * e ∉ through u y p := by
    intro p hp e hz
    have hp' : p ∈ upSet (line v (fun t => u t + turn 1) (-1)) ∩
        downSet (line v (fun t => u t + turn 1) 1) := by rwa [lm, lp]
    refine S.gap_off hp' (k := 2 * (e - 1) + 1) (by omega) ?_
    obtain ⟨s, hs⟩ := hz
    refine ⟨s, ?_⟩
    rw [line_odd]
    rw [line_even] at hs
    rw [← hs, extPath_add]
    change extPath u s + turn 1 + turn (e - 1) = extPath u s + turn e
    rw [add_assoc, ← turn_add, show 1 + (e - 1) = e by ring]
  have main : ∀ z : ℂ, {j : ℤ | 2 * j ∈ through u y z}.Nonempty →
      ∀ j : ℤ, 2 * j + 1 ∈ through u y z →
        (j ∈ {j : ℤ | 2 * j ∈ through u y z} ∧ j + 1 ∈ {j : ℤ | 2 * j ∈ through u y z}) ∨
        ((j ∈ {j : ℤ | 2 * j ∈ through u y z} ∨ j + 1 ∈ {j : ℤ | 2 * j ∈ through u y z}) ∧
          z.re = 0 ∧ z.im - fullTurn * j ∈ Icc d (d + fullTurn) ∧
          ∃ t ∈ Ioo (0 : ℝ) 1, y t = z - turn j) := by
    rintro z ⟨a, ha⟩ j hj
    have ne : 2 * j + 1 ≠ 2 * a := by omega
    obtain ⟨t, ht, e⟩ := Wy.interior ne hj ha
    rw [line_mid _ _ _ (Ioo_subset_Icc_self ht), if_neg (by omega),
      show (2 * j + 1) / 2 = j by omega] at e
    have ep : z - turn j = y t := sub_eq_of_eq_add e
    have shift : ∀ k : ℤ, k ∈ through u y (y t) ↔ k + 2 * j ∈ through u y z := fun k => by
      rw [mem_add, ep]
    have onv : ∀ k : ℤ, y t ∈ range (line u y k) → k + 2 * j ∈ through u y z :=
      fun k hk => (shift k).1 hk
    have nogap : y t ∉ upSet (line u y 0) ∩ downSet (line u y 2) := fun g => by
      refine gapoff _ g (a - j) ((shift _).2 ?_)
      rwa [show 2 * (a - j) + 2 * j = 2 * a by ring]
    rcases types t ht with ⟨-, both | ⟨one, re0, hi⟩⟩ | ⟨g, -⟩
    · left
      refine ⟨?_, ?_⟩
      · show 2 * j ∈ through u y z
        have := onv 0 both.1
        rwa [zero_add] at this
      · show 2 * (j + 1) ∈ through u y z
        have := onv 2 both.2
        rwa [show 2 + 2 * j = 2 * (j + 1) by ring] at this
    · right
      have zr : z.re = 0 := by
        rw [← ep, sub_re, turn_re, sub_zero] at re0
        exact re0
      have zi : (y t).im = z.im - fullTurn * j := by rw [← ep, sub_im, turn_im]
      refine ⟨?_, zr, ?_, t, ht, ep.symm⟩
      · rcases one with h | h
        · left
          show 2 * j ∈ through u y z
          have := onv 0 h
          rwa [zero_add] at this
        · right
          show 2 * (j + 1) ∈ through u y z
          have := onv 2 h
          rwa [show 2 + 2 * j = 2 * (j + 1) by ring] at this
      · rw [← zi]
        rwa [add_sub_cancel_right] at hi
    · exact absurd g nogap
  have noE : ∀ z : ℂ, ¬ {j : ℤ | 2 * j ∈ through u y z}.Nonempty → (through u y z).ncard ≤ 1 := by
    intro z hz
    refine Wy.single z 1 fun k hk => ?_
    by_contra c
    refine hz ⟨k / 2, ?_⟩
    show 2 * (k / 2) ∈ through u y z
    rwa [show 2 * (k / 2) = k by omega]
  have sameE : ∀ z : ℂ, {j : ℤ | 2 * j ∈ through u y z} = {j : ℤ | 2 * j ∈ through u v z} := by
    intro z
    ext j
    show 2 * j ∈ through u y z ↔ 2 * j ∈ through u v z
    have : line u y (2 * j) = line u v (2 * j) := by rw [line_even, line_even]
    show z ∈ range (line u y (2 * j)) ↔ z ∈ range (line u v (2 * j))
    rw [this]
  refine ⟨y, Wy, y1, fun z => ?_, fun M1 upos z => ?_⟩
  · by_cases hne : {j : ℤ | 2 * j ∈ through u y z}.Nonempty
    swap
    · exact (noE z hne).trans (by omega)
    set E := {j : ℤ | 2 * j ∈ through u y z} with hEdef
    set O := {j : ℤ | 2 * j + 1 ∈ through u y z} with hOdef
    have Efin : E.Finite := Wy.finE z
    have EM : E.ncard ≤ M := by
      rw [hEdef, sameE]
      exact hE z
    obtain ⟨a, ha, amin⟩ := exists_min_image E id Efin hne
    obtain ⟨b, hb, bmax⟩ := exists_max_image E id Efin hne
    set B := {j : ℤ | j ∈ E ∧ j + 1 ∈ E} with hB
    set Si := {j : ℤ | j ∈ O ∧ ¬ (j ∈ E ∧ j + 1 ∈ E)} with hSi
    have Bcard : B.ncard + 1 ≤ E.ncard := by
      have sub : (fun j : ℤ => j + 1) '' B ⊆ E \ {a} := by
        rintro _ ⟨j, hj, rfl⟩
        refine ⟨hj.2, fun h => ?_⟩
        have h1 : a ≤ j := amin j hj.1
        simp only [mem_singleton_iff] at h
        omega
      have := ncard_le_ncard sub Efin.diff
      rw [ncard_image_of_injective _ (add_left_injective (1 : ℤ))] at this
      have h2 := ncard_diff_singleton_add_one ha Efin
      omega
    have edge : ∀ j ∈ Si, (j = a - 1 ∨ j = b) ∧ z.re = 0 ∧
        z.im - fullTurn * j ∈ Icc d (d + fullTurn) ∧ ∃ t ∈ Ioo (0 : ℝ) 1, y t = z - turn j := by
      intro j hj
      rcases main z hne j hj.1 with h | ⟨one, zr, zi, ex⟩
      · exact absurd h hj.2
      refine ⟨?_, zr, zi, ex⟩
      have ord := Wy.ordE z
      rcases one with h | h
      · right
        refine le_antisymm (bmax j h) (le_of_not_gt fun c => ?_)
        exact hj.2 ⟨h, ord.out h hb ⟨by omega, by omega⟩⟩
      · left
        have h1 : a ≤ j + 1 := amin _ h
        have h2 : j < a := by
          by_contra c
          exact hj.2 ⟨ord.out ha h ⟨not_lt.1 c, by omega⟩, h⟩
        omega
    have Scard : Si.ncard ≤ 1 := by
      have Sfin : Si.Finite := (Wy.finO z).subset fun j hj => hj.1
      rw [ncard_le_one Sfin]
      intro j hj k hk
      by_contra jk
      have key : ∀ j ∈ Si, ∀ k ∈ Si, j = a - 1 → k = b → False := by
        intro j hj k hk ja kb
        obtain ⟨-, zr, zj, -⟩ := edge j hj
        obtain ⟨-, -, zk, -⟩ := edge k hk
        have hT := fullTurn_pos'
        have ab : a ≤ b := amin b hb
        have abr : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.2 ab
        have jr : (j : ℝ) = (a : ℝ) - 1 := by rw [ja, Int.cast_sub, Int.cast_one]
        have h1 := zj.2
        have h2 := zk.1
        rw [jr] at h1
        rw [kb] at h2
        have h3 : fullTurn * (b : ℝ) ≤ fullTurn * (a : ℝ) := by linarith
        have ba : (b : ℝ) ≤ a := le_of_mul_le_mul_left h3 hT
        have eab : a = b := le_antisymm ab (Int.cast_le.1 ba)
        have zim : z.im = d + fullTurn * a := by
          rw [← eab] at h2
          linarith
        obtain ⟨-, -, -, t, ht, e⟩ := edge j hj
        have : y t = (d : ℂ) * I + turn 1 := by
          rw [e]
          refine Complex.ext ?_ ?_
          · rw [sub_re, add_re, turn_re, turn_re, re_ofReal_mul, I_re, zr]
            ring
          · rw [sub_im, add_im, turn_im, turn_im, im_ofReal_mul, I_im, zim, jr]
            push_cast
            ring
        have h4 := (Sy.uav t ht 0).2
        rw [turn_height, zero_add] at h4
        exact h4 this
      obtain ⟨ej, -⟩ := edge j hj
      obtain ⟨ek, -⟩ := edge k hk
      rcases ej with ej | ej <;> rcases ek with ek | ek
      · exact jk (ej.trans ek.symm)
      · exact key j hj k hk ej ek
      · exact key k hk j hj ek ej
      · exact jk (ej.trans ek.symm)
    have Osub : O ⊆ B ∪ Si := fun j hj => by
      by_cases h : j ∈ E ∧ j + 1 ∈ E
      · exact Or.inl h
      · exact Or.inr ⟨hj, h⟩
    have Ocard : O.ncard ≤ E.ncard := by
      have Bfin : B.Finite := Efin.subset fun j hj => hj.1
      have Sfin : Si.Finite := (Wy.finO z).subset fun j hj => hj.1
      have := (ncard_le_ncard Osub (Bfin.union Sfin)).trans (ncard_union_le _ _)
      omega
    have := ncard_split (Wy.through_finite z)
    rw [← hEdef, ← hOdef] at this
    omega
  · by_cases hne : {j : ℤ | 2 * j ∈ through u y z}.Nonempty
    swap
    · exact noE z hne
    have E1 : {j : ℤ | 2 * j ∈ through u y z}.ncard ≤ 1 := by
      rw [sameE]
      exact M1 ▸ hE z
    have O0 : {j : ℤ | 2 * j + 1 ∈ through u y z} = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj => ?_
      rcases main z hne j hj with h | ⟨one, zr, -, -⟩
      · have := (ncard_le_one (Wy.finE z)).1 E1 _ h.1 _ h.2
        omega
      obtain ⟨e, he⟩ : ∃ e, 2 * e ∈ through u y z := by
        rcases one with h | h
        · exact ⟨j, h⟩
        · exact ⟨j + 1, h⟩
      obtain ⟨q, hq, eq⟩ := Wy.interior (show 2 * e ≠ 2 * j + 1 by omega) he hj
      rw [line_mid _ _ _ (Ioo_subset_Icc_self hq), if_pos (by omega)] at eq
      have := congrArg Complex.re eq
      rw [zr, add_re, turn_re, add_zero] at this
      exact (upos q (Ioo_subset_Ioc_self hq)).ne this
    have := ncard_split (Wy.through_finite z)
    rw [O0, ncard_empty, add_zero] at this
    omega

end Walls

open Walls in
/-- Two pushes lower the level, and keep it lower under small perturbations. -/
theorem drop {m d f : ℝ} {u v : ℝ → ℂ} (W : Walls m d f u v) (B : Base f u) (h : 0 < lev u v) :
    ∃ u', Walls m d f u' v ∧ Base f u' ∧ u' 1 = u 1 ∧ ∃ δ > 0,
      ∀ a, Walls m d f a v → Base f a → Near δ a u' →
        ∃ v', Walls m d f a v' ∧ v' 1 = v 1 ∧ ∃ η > 0,
          ∀ b, Walls m d f a b → Near η b v' → lev a b < lev u v := by
  set n := lev u v with hn
  have n2 : 2 ≤ n := W.two_le_lev h
  obtain ⟨y, Wy, y1, types⟩ := W.centre
  have By : Base f y := by
    intro t ht re0 him
    rcases eq_or_lt_of_le ht.2 with t1 | t1
    · rw [t1, Wy.U.one] at re0
      exact Wy.hm.ne' re0
    rcases types t ⟨ht.1, t1⟩ with ⟨⟨s, hs, e⟩, -⟩ | ⟨-, hre⟩
    · rw [← e] at re0 him
      exact B s (Ioo_subset_Ioc_self hs) re0 him
    · exact hre.1.ne' re0
  set J : ℂ → Set ℤ := fun z => {j : ℤ | 2 * j + 1 ∈ through u v z} with hJ
  have Jn : ∀ z, 2 * (J z).ncard ≤ n + 1 := by
    intro z
    rcases (J z).eq_empty_or_nonempty with e | ne
    · rw [e, ncard_empty]
      omega
    have fin : (J z).Finite := W.finO z
    obtain ⟨a, ha, amin⟩ := exists_min_image (J z) id fin ne
    have i0 : Function.Injective (fun j : ℤ => 2 * j) := fun p q h => by
      simp only at h
      omega
    have sub : J z \ {a} ⊆ {j : ℤ | 2 * j ∈ through u v z} := by
      rintro j ⟨hj, hja⟩
      have h1 : a ≤ j := amin j hj
      simp only [mem_singleton_iff] at hja
      exact W.between (show 2 * a + 1 ∈ through u v z from ha)
        (show 2 * j + 1 ∈ through u v z from hj) (by omega) (by omega)
    have c1 := ncard_le_ncard sub (W.finE z)
    have c2 := ncard_diff_singleton_add_one ha fin
    have c3 := ncard_split (W.through_finite z)
    have c4 := W.ncard_le_lev z h
    change (through u v z).ncard = _ + (J z).ncard at c3
    omega
  have Jbdd : BddAbove (range fun z => (J z).ncard) := by
    refine ⟨n + 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    have := Jn z
    show (J z).ncard ≤ n + 1
    omega
  set K := sSup (range fun z => (J z).ncard) with hK
  have JK : ∀ z, (J z).ncard ≤ K := fun z => le_csSup Jbdd ⟨z, rfl⟩
  have Kn : 2 * K ≤ n + 1 := by
    obtain ⟨z, hz⟩ := Nat.sSup_mem (range_nonempty fun z => (J z).ncard) Jbdd
    change (J z).ncard = K at hz
    rw [← hz]
    exact Jn z
  set M := max 1 (K - 1) with hM
  have M1 : 1 ≤ M := le_max_left _ _
  have sameO : ∀ z, {j : ℤ | 2 * j + 1 ∈ through y v z} = J z := by
    intro z
    ext j
    have : line y v (2 * j + 1) = line u v (2 * j + 1) := by rw [line_odd, line_odd]
    show z ∈ range (line y v (2 * j + 1)) ↔ z ∈ range (line u v (2 * j + 1))
    rw [this]
  have lm : line u v (-1) = line y v (-1) := by
    have a := line_odd u v (-1)
    have b := line_odd y v (-1)
    rw [show 2 * (-1 : ℤ) + 1 = -1 from rfl] at a b
    rw [a, b]
  have lp : line u v 1 = line y v 1 := by rw [line_v, line_v]
  have gap : ∀ p : ℂ, p ∈ upSet (line u v (-1)) ∩ downSet (line u v 1) →
      ∀ k : ℤ, p ∉ range (line u v (2 * k + 1)) := fun p hp k => W.gap_off hp (by omega)
  have yE : ∀ z, {j : ℤ | 2 * j ∈ through y v z}.ncard ≤ M := by
    intro z
    rcases (J z).eq_empty_or_nonempty with e | ⟨c, hc⟩
    · have h1 : (through y v z).ncard ≤ 1 := by
        refine Wy.single z 0 fun k hk => ?_
        by_contra c
        have : k / 2 ∈ J z := by
          rw [← sameO]
          show 2 * (k / 2) + 1 ∈ through y v z
          rwa [show 2 * (k / 2) + 1 = k by omega]
        rw [e] at this
        exact this
      have := ncard_split (Wy.through_finite z)
      omega
    have sub : {j : ℤ | 2 * j ∈ through y v z} ⊆ {j : ℤ | j ∈ J z ∧ j - 1 ∈ J z} := by
      intro j hj
      have hc' : 2 * c + 1 ∈ through y v z := by
        rw [← sameO] at hc
        exact hc
      obtain ⟨t, ht, e⟩ := Wy.interior (show 2 * j ≠ 2 * c + 1 by omega) hj hc'
      rw [line_mid _ _ _ (Ioo_subset_Icc_self ht), if_pos (by omega),
        show 2 * j / 2 = j by omega] at e
      have ep : z - turn j = y t := sub_eq_of_eq_add e
      have onv : ∀ k : ℤ, y t ∈ range (line u v (2 * k + 1)) → k + j ∈ J z := by
        intro k hk
        show 2 * (k + j) + 1 ∈ through u v z
        rw [show 2 * (k + j) + 1 = (2 * k + 1) + 2 * j by ring, mem_add, ep]
        exact hk
      have nogap : y t ∉ upSet (line u v (-1)) ∩ downSet (line u v 1) := fun g => by
        refine gap _ g (c - j) ?_
        have h1 : 2 * (c - j) + 1 ∈ through y v (y t) := by
          rw [← ep, ← mem_add, show 2 * (c - j) + 1 + 2 * j = 2 * c + 1 by ring]
          exact hc'
        have h2 : line y v (2 * (c - j) + 1) = line u v (2 * (c - j) + 1) := by
          rw [line_odd, line_odd]
        show y t ∈ range (line u v (2 * (c - j) + 1))
        rw [← h2]
        exact h1
      rcases types t ht with ⟨⟨s, hs, es⟩, both | ⟨-, re0, hi⟩⟩ | ⟨g, -⟩
      · refine ⟨?_, ?_⟩
        · have := onv 0 both.2
          rwa [zero_add] at this
        · have := onv (-1) (by rw [show (2:ℤ) * -1 + 1 = -1 by norm_num]; exact both.1)
          rwa [neg_add_eq_sub] at this
      · rw [← es] at re0 hi
        exact absurd hi (B s (Ioo_subset_Ioc_self hs) re0)
      · exact absurd g nogap
    have fin : (J z).Finite := W.finO z
    obtain ⟨a, ha, amin⟩ := exists_min_image (J z) id fin ⟨c, hc⟩
    have sub' : {j : ℤ | j ∈ J z ∧ j - 1 ∈ J z} ⊆ J z \ {a} := by
      rintro j ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      have h3 : a ≤ j - 1 := amin _ h2
      simp only [mem_singleton_iff] at h
      omega
    have c1 := ncard_le_ncard (sub.trans sub') fin.diff
    have c2 := ncard_diff_singleton_add_one ha fin
    have c3 := JK z
    have c4 : K - 1 ≤ M := le_max_right _ _
    omega
  set F : Finset ℤ := (Finset.range (M + 1)).image fun i : ℕ => 2 * (i : ℤ) with hF
  have Fmem : ∀ i : ℕ, i ≤ M → 2 * (i : ℤ) ∈ F := fun i hi =>
    Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  obtain ⟨δ1, δ10, st⟩ := Wy.stable F (fun i hi => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      rcases Nat.eq_zero_or_pos k with k0 | k0
      · exact ⟨_, Fmem 1 M1, by omega⟩
      · exact ⟨_, Fmem 0 (Nat.zero_le _), by omega⟩)
    ⟨_, Fmem 0 (Nat.zero_le _)⟩ (fun z j H => by
      have sub : (fun i : ℕ => j + (i : ℤ)) '' Iio (M + 1) ⊆ {j : ℤ | 2 * j ∈ through y v z} := by
        rintro _ ⟨i, hi, rfl⟩
        have := H _ (Fmem i (Nat.le_of_lt_succ hi))
        show 2 * (j + (i : ℤ)) ∈ through y v z
        rwa [mul_add, add_comm]
      have := ncard_le_ncard sub (Wy.finE z)
      rw [ncard_image_of_injective _ (fun a b h => by
        omega), ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio] at this
      have := yE z
      omega)
  obtain ⟨δ2, δ20, right⟩ : ∃ δ2 > 0, K ≤ 1 → n = 2 →
      ∀ a, Cross m d a → Base f a → Near δ2 a y → ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (a t).re := by
    by_cases c : K ≤ 1 ∧ n = 2
    swap
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ c⟩
    have ypos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (y t).re := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with t1 | t1
      · rw [t1, Wy.U.one]
        exact Wy.hm
      rcases types t ⟨ht.1, t1⟩ with ⟨⟨s, hs, es⟩, both | ⟨-, re0, hi⟩⟩ | ⟨-, hre⟩
      · have sub : ({-1, 0} : Set ℤ) ⊆ J (y t) := by
          rintro j (rfl | rfl)
          · exact both.1
          · exact both.2
        have c1 := ncard_le_ncard sub (W.finO _)
        rw [ncard_pair (by norm_num)] at c1
        have := JK (y t)
        omega
      · rw [← es] at re0 hi
        exact absurd hi (B s (Ioo_subset_Ioc_self hs) re0)
      · exact hre.1
    obtain ⟨δ, δ0, H⟩ := stays_right Wy.U ypos (by linarith [W.hfd]) W.hdf
    exact ⟨δ, δ0, fun _ _ => H⟩
  refine ⟨y, Wy, By, y1, min δ1 δ2, lt_min δ10 δ20, fun a Wa Ba near => ?_⟩
  have aE : ∀ z, {j : ℤ | 2 * j ∈ through a v z}.ncard ≤ M := by
    intro z
    by_contra c
    obtain ⟨j, hj⟩ := exists_run (Wa.finE z) (Wa.ordE z) (not_le.1 c)
    refine st a v Wa (near.mono (min_le_left _ _)) (Near.refl δ10 v) z j fun i hi => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    have h1 : 2 * (j + (k : ℤ)) ∈ through a v z := hj k (by
      have := Finset.mem_range.1 hk
      omega)
    rwa [show 2 * (k : ℤ) + 2 * j = 2 * (j + (k : ℤ)) by ring]
  obtain ⟨v', Wv, v1, bound, small⟩ := Wa.second M aE M1
  have cnt : ∀ z, (through a v' z).ncard ≤ n - 1 := by
    intro z
    by_cases c : 2 ≤ K
    · have := bound z
      have : M = K - 1 := max_eq_right (by omega)
      omega
    have M11 : M = 1 := max_eq_left (by omega)
    by_cases c' : n = 2
    · have := small M11 (right (by omega) c' a Wa.U Ba (near.mono (min_le_right _ _))) z
      omega
    · have := bound z
      omega
  set N := n - 1 with hN
  have N1 : 1 ≤ N := by omega
  have pat : ∀ s : ℤ, ∃ η > 0, ∀ a' b, Walls m d f a' b → Near η a' a → Near η b v' →
      ∀ (z : ℂ) (j : ℤ), ¬ ∀ i ∈ Finset.Icc s (s + N), i + 2 * j ∈ through a' b z := by
    intro s
    refine Wv.stable _ (fun i hi => ?_) ⟨s, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩ fun z j H => ?_
    · by_cases c : i = s
      · exact ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨s, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, fun h => c h.symm⟩
    · have sub : Icc (s + 2 * j) (s + N + 2 * j) ⊆ through a v' z := by
        intro x hx
        have := H (x - 2 * j) (Finset.mem_Icc.2 ⟨by have := hx.1; omega, by have := hx.2; omega⟩)
        rwa [sub_add_cancel] at this
      have c1 := ncard_le_ncard sub (Wv.through_finite z)
      rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc] at c1
      have := cnt z
      omega
  obtain ⟨η0, η00, st0⟩ := pat 0
  obtain ⟨η1, η10, st1⟩ := pat 1
  refine ⟨v', Wv, v1, min η0 η1, lt_min η00 η10, fun b Wb nb => lev_lt (by omega) fun z => ?_⟩
  by_contra c
  obtain ⟨x, hx⟩ := exists_run (Wb.through_finite z) (Wb.ordT z) (M := N) (by omega)
  obtain ⟨j, rfl | rfl⟩ : ∃ j, x = 2 * j ∨ x = 2 * j + 1 := ⟨x / 2, by omega⟩
  · refine st0 a b Wb (Near.refl η00 a) (nb.mono (min_le_left _ _)) z j fun i hi => ?_
    have hi' := Finset.mem_Icc.1 hi
    have := hx i.toNat (by omega)
    rwa [show 2 * j + (i.toNat : ℤ) = i + 2 * j by omega] at this
  · refine st1 a b Wb (Near.refl η10 a) (nb.mono (min_le_right _ _)) z j fun i hi => ?_
    have hi' := Finset.mem_Icc.1 hi
    have := hx (i - 1).toNat (by omega)
    rwa [show 2 * j + 1 + ((i - 1).toNat : ℤ) = i + 2 * j by omega] at this

end IGBlueprint.Lib.N77_4
