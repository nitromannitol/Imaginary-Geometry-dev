import IGBlueprint.Lib.PrintedEscapeTurn
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The turning number of a loop which touches itself without crossing

`turning_odd_touch`: the turning number is odd for a periodic loop which is injective on short
times, passes once through a dense set of its points, and at every double point has one strand on
one side of the other in some chart. Near a double point one strand is pushed off the other, and
the chord map of the boundary extends without zeros.
-/

set_option autoImplicit false
noncomputable section

open Set Complex Real Filter Topology Metric

namespace IGBlueprint.Lib.PrintedEscape

/-- A continuous logarithm of a function on the plane without zeros. -/
theorem exists_log_plane {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = F x := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨F x, h0 x⟩, hF.subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (F 0)) (Subtype.ext (Complex.exp_log (h0 0)))
  exact ⟨L, L.continuous, fun x => congrArg Subtype.val (congrFun hL x)⟩

/-- Boundary values close to those of a function without zeros extend without zeros. -/
theorem extend_off_zero {F Φ : ℝ × ℝ → ℂ} {A : Set (ℝ × ℝ)} (hA : IsClosed A) (hF : Continuous F)
    (hΦ : Continuous Φ) (h0 : ∀ x, Φ x ≠ 0) (h : ∀ x ∈ A, ‖F x - Φ x‖ < ‖Φ x‖) :
    ∃ H : ℝ × ℝ → ℂ, Continuous H ∧ (∀ x, H x ≠ 0) ∧ ∀ x ∈ A, H x = F x := by
  obtain ⟨L, hL, hLe⟩ := exists_log_plane hΦ h0
  have hre : ∀ x ∈ A, 0 < (F x / Φ x).re := by
    intro x hx
    have h1 : ‖F x / Φ x - 1‖ < 1 := by
      rw [div_sub_one (h0 x), norm_div, div_lt_one (norm_pos_iff.2 (h0 x))]
      exact h x hx
    have h2 := (abs_re_le_norm (F x / Φ x - 1)).trans_lt h1
    rw [sub_re, one_re, abs_lt] at h2
    linarith [h2.1]
  let f : C(A, ℂ) := ⟨fun x => Complex.log (F x.1 / Φ x.1) + L x.1, by
    refine Continuous.add ?_ (hL.comp continuous_subtype_val)
    exact Continuous.clog ((hF.comp continuous_subtype_val).div (hΦ.comp continuous_subtype_val)
      fun x => h0 _) fun x => Or.inl (hre _ x.2)⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA f
  refine ⟨fun x => Complex.exp (g x), Complex.continuous_exp.comp g.continuous,
    fun x => Complex.exp_ne_zero _, fun x hx => ?_⟩
  have h1 : g x = Complex.log (F x / Φ x) + L x := DFunLike.congr_fun hg ⟨x, hx⟩
  have h2 : F x / Φ x ≠ 0 := fun h => by
    have := hre x hx
    rw [h, zero_re] at this
    exact lt_irrefl (0 : ℝ) this
  show Complex.exp (g x) = F x
  rw [h1, Complex.exp_add, Complex.exp_log h2, hLe, div_mul_cancel₀ _ (h0 x)]

/-- Two strands of `c`, at times near `s` and near `t`, do not cross: in some chart one of them
lies on the real line and the other on one side of it. -/
def NoCross (c : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ e : ℂ ≃ₜ ℂ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    (((∀ᶠ u in 𝓝 s, (e (c u)).im = 0) ∧ ∀ᶠ u in 𝓝 t, 0 ≤ σ * (e (c u)).im) ∨
      ((∀ᶠ u in 𝓝 t, (e (c u)).im = 0) ∧ ∀ᶠ u in 𝓝 s, 0 ≤ σ * (e (c u)).im))

/-- At a double point without crossing the chord map can be pushed off zero. -/
theorem push_off {c : ℝ → ℂ} {s t : ℝ} (hc : Continuous c) (h : NoCross c s t) :
    ∃ r > 0, ∃ Ψ : ℝ → ℝ × ℝ → ℂ, Continuous (fun q : ℝ × (ℝ × ℝ) => Ψ q.1 q.2) ∧
      (∀ y, Ψ 0 y = c y.2 - c y.1) ∧ ∀ l > 0, ∀ y ∈ ball (s, t) r, Ψ l y ≠ 0 := by
  obtain ⟨e, σ, hσ, h⟩ := h
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the pushed strand does not meet the straight one
  have off : ∀ (u v : ℂ) (l : ℝ), 0 < l → (e u).im = 0 → 0 ≤ σ * (e v).im →
      e.symm (e v + (σ * l : ℝ) * I) ≠ u := by
    intro u v l hl h1 h2 heq
    have h3 := congrArg (fun z => (e z).im) heq
    simp only [e.apply_symm_apply, h1, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
      mul_zero, add_zero] at h3
    have h4 := congrArg (σ * ·) h3
    simp only [mul_add, ← mul_assoc, hσ2, one_mul, mul_zero] at h4
    linarith
  have push : Continuous fun q : ℝ × ℂ => e.symm (e q.2 + (σ * q.1 : ℝ) * I) :=
    e.symm.continuous.comp ((e.continuous.comp continuous_snd).add
      ((continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul continuous_const))
  have zero : ∀ v : ℂ, e.symm (e v + (σ * 0 : ℝ) * I) = v := by
    intro v; simp
  have c1 : Continuous fun q : ℝ × (ℝ × ℝ) => c q.2.1 :=
    hc.comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous fun q : ℝ × (ℝ × ℝ) => c q.2.2 :=
    hc.comp (continuous_snd.comp continuous_snd)
  have box : ∀ {P Q : ℝ → Prop}, (∀ᶠ u in 𝓝 s, P u) → (∀ᶠ u in 𝓝 t, Q u) →
      ∃ r > 0, ∀ y ∈ ball (s, t) r, P y.1 ∧ Q y.2 := by
    intro P Q hP hQ
    have : ∀ᶠ y in 𝓝 (s, t), P y.1 ∧ Q y.2 := by
      rw [nhds_prod_eq]; exact hP.prod_mk hQ
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 this
    exact ⟨r, hr, h⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hb⟩ := box h1 h2
    refine ⟨r, hr, fun l y => e.symm (e (c y.2) + (σ * l : ℝ) * I) - c y.1,
      (push.comp (continuous_fst.prodMk c2)).sub c1, fun y => ?_, fun l hl y hy => ?_⟩
    · show e.symm (e (c y.2) + (σ * 0 : ℝ) * I) - c y.1 = _
      rw [zero]
    · exact sub_ne_zero.2 (off _ _ l hl (hb y hy).1 (hb y hy).2)
  · obtain ⟨r, hr, hb⟩ := box h2 h1
    refine ⟨r, hr, fun l y => c y.2 - e.symm (e (c y.1) + (σ * l : ℝ) * I),
      c2.sub (push.comp (continuous_fst.prodMk c1)), fun y => ?_, fun l hl y hy => ?_⟩
    · show c y.2 - e.symm (e (c y.1) + (σ * 0 : ℝ) * I) = _
      rw [zero]
    · exact sub_ne_zero.2 (off _ _ l hl (hb y hy).2 (hb y hy).1).symm

/-- A point between the ends of an increasing list lies in one of its steps. -/
theorem exists_step {σ : ℕ → ℝ} {x : ℝ} : ∀ n, 0 < n → σ 0 ≤ x → x ≤ σ n →
    ∃ i < n, x ∈ Icc (σ i) (σ (i + 1))
  | 0, h, _, _ => absurd h (lt_irrefl _)
  | n + 1, _, h0, h1 => by
    by_cases h : x ≤ σ n ∧ 0 < n
    · obtain ⟨i, hi, hx⟩ := exists_step n h.2 h0 h.1
      exact ⟨i, by omega, hx⟩
    · refine ⟨n, by omega, ?_, h1⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact h0
      · exact le_of_lt (not_le.1 fun h' => h ⟨h', hn⟩)

/-- **The turning number of a loop without crossings is odd.** -/
theorem turning_odd_touch {c : ℝ → ℂ} {θ : ℝ → ℝ} {τ δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ τ)
    (hc : Continuous c) (hp : Function.Periodic c τ)
    (hloc : ∀ s t, c s = c t → |t - s| ≤ δ → s = t)
    (h00 : ∀ t, c t = c 0 → ∃ k : ℤ, t = k * τ)
    (hdense : ∀ a b, a < b → ∃ s ∈ Ioo a b, ∀ t, c t = c s → ∃ k : ℤ, t - s = k * τ)
    (hN : ∀ s t, c s = c t → (¬∃ k : ℤ, t - s = k * τ) → NoCross c s t)
    (hθ : Continuous θ)
    (harg : ∀ u, c (u + δ) - c u = ‖c (u + δ) - c u‖ * Complex.exp (θ u * I)) :
    ∃ j : ℤ, θ τ - θ 0 = 2 * π * (2 * j + 1) := by
  have hτ : 0 < τ := by linarith
  set F : ℝ × ℝ → ℂ := fun x => c x.2 - c x.1 with hF
  have hFc : Continuous F := (hc.comp continuous_snd).sub (hc.comp continuous_fst)
  -- the region and its interior
  set R : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.2 ≤ τ ∧ δ ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ τ - δ} with hR
  set R' : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.2 < τ ∧ δ < x.2 - x.1 ∧ x.2 - x.1 < τ - δ} with hR'
  have hR'o : IsOpen R' :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
          (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)))
  have hR'R : R' ⊆ R := fun x h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hRcpt : IsCompact R := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) τ ×ˢ Icc (0 : ℝ) τ))
      |>.of_isClosed_subset ?_ fun x h => ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_snd continuous_const).inter
          ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
            (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)))
    · obtain ⟨a, b, c', d⟩ := h
      exact ⟨⟨a, by linarith⟩, ⟨by linarith, b⟩⟩
  -- no period lies in the region
  have noper : ∀ x ∈ R, ¬∃ k : ℤ, x.2 - x.1 = k * τ := by
    rintro x ⟨-, -, h3, h4⟩ ⟨k, hk⟩
    rw [hk] at h3 h4
    have hk0 : (0 : ℝ) < k := by
      by_contra hle
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hτ.le
      linarith
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk0
      exact_mod_cast this
    have := le_mul_of_one_le_left hτ.le hk1
    linarith
  set K : Set (ℝ × ℝ) := R ∩ {x | F x = 0} with hK
  have hKc : IsCompact K := hRcpt.inter_right (isClosed_eq hFc continuous_const)
  have meet : ∀ x ∈ K, c x.1 = c x.2 := fun x h => (sub_eq_zero.1 h.2).symm
  -- the zeros are inside
  have hKR' : K ⊆ R' := by
    intro x hx
    have e := meet x hx
    obtain ⟨⟨a, b, c', d⟩, -⟩ := hx
    refine ⟨a.lt_of_ne fun h => ?_, b.lt_of_ne fun h => ?_, c'.lt_of_ne fun h => ?_,
      d.lt_of_ne fun h => ?_⟩
    · obtain ⟨k, hk⟩ := h00 x.2 (by rw [← e, ← h])
      exact noper x ⟨a, b, c', d⟩ ⟨k, by rw [← h, hk, sub_zero]⟩
    · have e1 : c x.1 = c 0 := by
        rw [e, h]; simpa using hp 0
      obtain ⟨k, hk⟩ := h00 x.1 e1
      exact noper x ⟨a, b, c', d⟩ ⟨1 - k, by rw [h, hk]; push_cast; ring⟩
    · have := hloc _ _ e (by rw [← h, abs_of_pos hδ])
      linarith
    · have e1 : c (x.2 - τ) = c x.1 := by rw [hp.sub_eq, e]
      have := hloc _ _ e1 (by
        rw [show x.1 - (x.2 - τ) = δ by linarith, abs_of_pos hδ])
      linarith
  -- local push-offs
  have loc : ∀ x : K, ∃ r > 0, ball x.1 r ⊆ R' ∧ ∃ Ψ : ℝ → ℝ × ℝ → ℂ,
      Continuous (fun q : ℝ × (ℝ × ℝ) => Ψ q.1 q.2) ∧ (∀ y, Ψ 0 y = F y) ∧
      ∀ l > 0, ∀ y ∈ ball x.1 r, Ψ l y ≠ 0 := by
    intro x
    obtain ⟨r, hr, Ψ, h1, h3, h4⟩ := push_off hc (hN _ _ (meet x.1 x.2) (noper x.1 x.2.1))
    obtain ⟨r', hr', h5⟩ := Metric.isOpen_iff.1 hR'o x.1 (hKR' x.2)
    exact ⟨min r r', lt_min hr hr', (ball_subset_ball (min_le_right _ _)).trans h5, Ψ, h1, h3,
      fun l hl y hy => h4 l hl y (ball_subset_ball (min_le_left _ _) hy)⟩
  choose r hr hrR Ψ hΨc hΨ0 hΨ using loc
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun x : K => ball x.1 (r x)) hKc
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  -- a fine grid of times which the loop passes once
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * τ / η)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set m : ℝ := τ / n with hm
  have hm0 : 0 < m := div_pos hτ hnr
  have hmn : (n : ℝ) * m = τ := by rw [hm]; field_simp
  have hmη : 2 * m < η := by
    rw [div_lt_iff₀ hη] at hn
    rw [hm, ← mul_div_assoc, div_lt_iff₀ hnr]; linarith
  have pick : ∀ i : ℕ, ∃ s, i ≤ n → s ∈ Ico ((i : ℝ) * m) (i * m + m / 4) ∧
      (∀ t, c t = c s → ∃ k : ℤ, t - s = k * τ) ∧ (i = 0 → s = 0) ∧ (i = n → s = τ) := by
    intro i
    by_cases h0 : i = 0
    · refine ⟨0, fun _ => ⟨by simp [h0]; linarith, fun t ht => ?_, fun _ => rfl,
        fun h => absurd h (by omega)⟩⟩
      simpa using h00 t ht
    by_cases h1 : i = n
    · refine ⟨τ, fun _ => ⟨by rw [h1, hmn]; exact ⟨le_rfl, by linarith⟩, fun t ht => ?_,
        fun h => absurd h h0, fun _ => rfl⟩⟩
      obtain ⟨k, hk⟩ := h00 t (ht.trans (by simpa using hp 0))
      exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
    obtain ⟨s, hs, h⟩ := hdense ((i : ℝ) * m) (i * m + m / 4) (by linarith)
    exact ⟨s, fun _ => ⟨⟨hs.1.le, hs.2⟩, h, fun h => absurd h h0, fun h => absurd h h1⟩⟩
  choose σ hσ using pick
  have σ0 : σ 0 = 0 := (hσ 0 (Nat.zero_le _)).2.2.1 rfl
  have σn : σ n = τ := (hσ n le_rfl).2.2.2 rfl
  have step : ∀ i < n, σ i < σ (i + 1) ∧ σ (i + 1) - σ i < η := by
    intro i hi
    have a := (hσ i hi.le).1
    have b := (hσ (i + 1) hi).1
    have e : ((i + 1 : ℕ) : ℝ) * m = i * m + m := by push_cast; ring
    rw [e] at b
    exact ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
  have mono : ∀ i j, i < j → j ≤ n → σ (i + 1) ≤ σ j := by
    intro i j hij hj
    induction j, Nat.succ_le_of_lt hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (ih (by omega) (by omega)).trans (step k (by omega)).1.le
  -- the squares of the grid
  set I : ℕ → Set ℝ := fun i => Icc (σ i) (σ (i + 1)) with hI
  set Q : ℕ × ℕ → Set (ℝ × ℝ) := fun q => I q.1 ×ˢ I q.2 with hQ
  have hQc : ∀ q, IsClosed (Q q) := fun q => isClosed_Icc.prod isClosed_Icc
  have front : ∀ q : ℕ × ℕ, q.1 < n → q.2 < n → ∀ z,
      z ∈ frontier (Q q) ↔ z ∈ Q q ∧
        ((z.1 = σ q.1 ∨ z.1 = σ (q.1 + 1)) ∨ (z.2 = σ q.2 ∨ z.2 = σ (q.2 + 1))) := by
    intro q h1 h3 z
    have a := (step _ h1).1.le
    have b := (step _ h3).1.le
    simp only [hQ, hI, frontier_prod_eq, frontier_Icc a, frontier_Icc b, closure_Icc, mem_union,
      mem_prod, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨u, v | v⟩ | ⟨u | u, v⟩)
      · exact ⟨⟨u, by rw [v]; exact left_mem_Icc.2 b⟩, Or.inr (Or.inl v)⟩
      · exact ⟨⟨u, by rw [v]; exact right_mem_Icc.2 b⟩, Or.inr (Or.inr v)⟩
      · exact ⟨⟨by rw [u]; exact left_mem_Icc.2 a, v⟩, Or.inl (Or.inl u)⟩
      · exact ⟨⟨by rw [u]; exact right_mem_Icc.2 a, v⟩, Or.inl (Or.inr u)⟩
    · rintro ⟨⟨u, v⟩, h | h⟩
      · exact Or.inr ⟨h, v⟩
      · exact Or.inl ⟨u, h⟩
  -- two squares meet only in their boundaries
  have sep : ∀ q q' : ℕ × ℕ, q.1 < n → q.2 < n → q'.1 < n → q'.2 < n → q ≠ q' →
      ∀ z, z ∈ Q q → z ∈ Q q' → z ∈ frontier (Q q') := by
    intro q q' h1 h3 h4 h5 hne z hz hz'
    have side : ∀ (i j : ℕ) (x : ℝ), i < n → j < n → i ≠ j → x ∈ I i → x ∈ I j →
        x = σ j ∨ x = σ (j + 1) := by
      intro i j x hi hj hij hx hx'
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (le_antisymm (hx.2.trans (mono i j h hj.le)) hx'.1)
      · exact Or.inr (le_antisymm hx'.2 ((mono j i h hi.le).trans hx.1))
    refine (front q' h4 h5 z).2 ⟨hz', ?_⟩
    by_cases h : q.1 = q'.1
    · exact Or.inr (side q.2 q'.2 z.2 h3 h5 (fun e => hne (Prod.ext h e)) hz.2 hz'.2)
    · exact Or.inl (side q.1 q'.1 z.1 h1 h4 h hz.1 hz'.1)
  -- the squares which meet the zeros
  classical
  set B : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter fun q => (Q q ∩ K).Nonempty with hB
  have memB : ∀ q ∈ B, q.1 < n ∧ q.2 < n ∧ (Q q ∩ K).Nonempty := by
    intro q hq
    rw [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have sm : ∀ q ∈ B, ∃ x : K, Q q ⊆ ball x.1 (r x) := by
    intro q hq
    obtain ⟨h1, h3, y, hyQ, hyK⟩ := memB q hq
    obtain ⟨x, hx⟩ := hleb y hyK
    refine ⟨x, fun z hz => hx ?_⟩
    have d : ∀ i < n, ∀ a ∈ I i, ∀ b ∈ I i, dist a b < η := fun i hi a ha b hb =>
      (Real.dist_le_of_mem_Icc ha hb).trans_lt (step i hi).2
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (d _ h1 _ hz.1 _ hyQ.1) (d _ h3 _ hz.2 _ hyQ.2)
  have inR : ∀ q ∈ B, Q q ⊆ R' := by
    intro q hq
    obtain ⟨x, hx⟩ := sm q hq
    exact hx.trans (hrR x)
  -- on such a square the boundary values extend without zeros
  have fill : ∀ q ∈ B, ∃ H : ℝ × ℝ → ℂ, Continuous H ∧ (∀ x, H x ≠ 0) ∧
      ∀ x ∈ frontier (Q q), H x = F x := by
    intro q hq
    obtain ⟨h1, h3, -⟩ := memB q hq
    obtain ⟨x, hx⟩ := sm q hq
    have a := (step _ h1).1.le
    have b := (step _ h3).1.le
    have hQk : IsCompact (Q q) := isCompact_Icc.prod isCompact_Icc
    have hfk : IsCompact (frontier (Q q)) :=
      hQk.of_isClosed_subset isClosed_frontier (hQc q).frontier_subset
    have hne : (frontier (Q q)).Nonempty :=
      ⟨(σ q.1, σ q.2), (front q h1 h3 _).2
        ⟨⟨left_mem_Icc.2 a, left_mem_Icc.2 b⟩, Or.inl (Or.inl rfl)⟩⟩
    -- no zero on the lines of the grid
    have nz : ∀ z ∈ frontier (Q q), F z ≠ 0 := by
      intro z hz h0
      obtain ⟨hzQ, hz'⟩ := (front q h1 h3 z).1 hz
      have hzR := hR'R (inR q hq hzQ)
      have e : c z.1 = c z.2 := (sub_eq_zero.1 h0).symm
      have simple : ∀ i ≤ n, ∀ t, c t = c (σ i) → ∃ k : ℤ, t - σ i = k * τ :=
        fun i hi => (hσ i hi).2.1
      have one : ∀ i ≤ n, z.1 ≠ σ i := by
        intro i hi h
        refine noper z hzR ?_
        rw [h]; exact simple i hi _ (by rw [← h, e])
      have two : ∀ i ≤ n, z.2 ≠ σ i := by
        intro i hi h
        obtain ⟨k, hk⟩ := simple i hi z.1 (by rw [← h, e])
        exact noper z hzR ⟨-k, by rw [h]; push_cast; linarith⟩
      rcases hz' with (h | h) | (h | h)
      · exact one _ h1.le h
      · exact one _ h1 h
      · exact two _ h3.le h
      · exact two _ h3 h
    obtain ⟨z0, hz0, hmin⟩ := hfk.exists_isMinOn hne hFc.norm.continuousOn
    set μ := ‖F z0‖ with hμ
    have hμ0 : 0 < μ := norm_pos_iff.2 (nz _ hz0)
    -- a small push
    have small : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ y ∈ Q q, ‖Ψ x l y - F y‖ < μ / 2 := by
      refine hQk.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : ℝ × (ℝ × ℝ) => ‖Ψ x z.1 z.2 - F z.2‖ :=
        ((hΨc x).sub (hFc.comp continuous_snd)).norm
      refine (hcont.tendsto (0, y)).eventually_lt_const ?_
      show ‖Ψ x 0 y - F y‖ < μ / 2
      rw [hΨ0, sub_self, norm_zero]; positivity
    obtain ⟨l, hl, hl0⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
    set pr : ℝ × ℝ → ℝ × ℝ := fun y => (projIcc _ _ a y.1, projIcc _ _ b y.2) with hpr
    have hpc : Continuous pr :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    have hpQ : ∀ y, pr y ∈ Q q := fun y => ⟨Subtype.prop _, Subtype.prop _⟩
    have hpid : ∀ y ∈ Q q, pr y = y := by
      intro y hy
      exact Prod.ext (congrArg Subtype.val (projIcc_of_mem a hy.1))
        (congrArg Subtype.val (projIcc_of_mem b hy.2))
    obtain ⟨H, hHc, hH0, hHe⟩ := extend_off_zero (Φ := fun y => Ψ x l (pr y))
      (isClosed_frontier (s := Q q)) hFc ((hΨc x).comp (continuous_const.prodMk hpc))
      (fun y => hΨ x l hl0 _ (hx (hpQ y))) fun y hy => by
        have hyQ := (hQc q).frontier_subset hy
        show ‖F y - Ψ x l (pr y)‖ < ‖Ψ x l (pr y)‖
        rw [hpid y hyQ, norm_sub_rev]
        have h6 := hl y hyQ
        have h7 : μ ≤ ‖F y‖ := hmin hy
        have h8 : ‖F y‖ - ‖Ψ x l y‖ ≤ ‖Ψ x l y - F y‖ := by
          rw [← norm_neg (Ψ x l y - F y), neg_sub]; exact norm_sub_norm_le _ _
        linarith
    exact ⟨H, hHc, hH0, hHe⟩
  choose H hHc hH0 hHe using fill
  -- glue
  set D : ℕ × ℕ → ℝ × ℝ → ℂ := fun q => if h : q ∈ B then fun x => H q h x - F x else 0 with hD
  set G : ℝ × ℝ → ℂ := fun x => F x + ∑ q ∈ B, (Q q).indicator (D q) x with hG
  have Dfront : ∀ q ∈ B, ∀ x ∈ frontier (Q q), D q x = 0 := by
    intro q hq x hx
    simp only [hD, dif_pos hq, hHe q hq x hx, sub_self]
  have hGc : Continuous G := by
    refine hFc.add (continuous_finset_sum _ fun q hq => ?_)
    refine continuous_indicator (Dfront q hq) (Continuous.continuousOn ?_)
    simp only [hD, dif_pos hq]
    exact (hHc q hq).sub hFc
  have Gout : ∀ x, (∀ q ∈ B, x ∉ Q q) → G x = F x := by
    intro x hx
    simp only [hG]
    rw [Finset.sum_eq_zero fun q hq => indicator_of_notMem (hx q hq) _, add_zero]
  have Gin : ∀ q (hq : q ∈ B), ∀ x ∈ Q q, G x = H q hq x := by
    intro q hq x hx
    simp only [hG]
    rw [Finset.sum_eq_single_of_mem q hq fun q' hq' hne => ?_, indicator_of_mem hx]
    · simp only [hD, dif_pos hq]; ring
    · by_cases h : x ∈ Q q'
      · obtain ⟨h1, h3, -⟩ := memB q hq
        obtain ⟨h4, h5, -⟩ := memB q' hq'
        rw [indicator_of_mem h]
        exact Dfront q' hq' x (sep q q' h1 h3 h4 h5 (Ne.symm hne) x hx h)
      · exact indicator_of_notMem h _
  have G0 : ∀ x ∈ R, G x ≠ 0 := by
    intro x hx
    by_cases h : ∃ q ∈ B, x ∈ Q q
    · obtain ⟨q, hq, hxq⟩ := h
      rw [Gin q hq x hxq]; exact hH0 q hq x
    · rw [Gout x fun q hq hxq => h ⟨q, hq, hxq⟩]
      intro h0
      have hxK : x ∈ K := ⟨hx, h0⟩
      obtain ⟨a, b, c', d⟩ := hx
      have ex : ∀ y, 0 ≤ y → y ≤ τ → ∃ i < n, y ∈ I i := fun y h1 h3 =>
        exists_step n hn0 (σ0 ▸ h1) (σn ▸ h3)
      obtain ⟨i, hi, hx1⟩ := ex x.1 a (by linarith)
      obtain ⟨j, hj, hx2⟩ := ex x.2 (by linarith) b
      refine h ⟨(i, j), ?_, hx1, hx2⟩
      rw [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi, hj⟩, x, ⟨hx1, hx2⟩, hxK⟩
  refine turning_odd_of_ext (G := fun x => G (clamp τ δ x)) hδ h2 hp hθ harg
    (hGc.comp (continuous_clamp τ δ)) (fun x => G0 _ (clamp_mem hδ h2 x))
    fun s t h0 h1 h3 h4 hb => ?_
  show G (clamp τ δ (s, t)) = c t - c s
  rw [clamp_of_mem h0 h1 h3 h4]
  refine Gout _ fun q hq hxq => ?_
  obtain ⟨a, b, c', d⟩ := inR q hq hxq
  simp only at a b c' d
  rcases hb with h | h | h | h <;> linarith

end IGBlueprint.Lib.PrintedEscape
