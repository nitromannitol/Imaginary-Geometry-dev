import IGBlueprint.Lib.N53_2FinJnt
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_5FinDisk

/-!
# Node 53.2: the translates of the past

`Raw A P T l h`: a closed set `T` between two lines `A` and `P`, which contains exactly the tails of the lines from the times `l` and `h`; the next line
is `deck 1 ∘ A`. `Ex T`: the union of all translates of `T`; it is closed. Which points of the lines are in `Ex T` is read from the order of the contacts
(`Raw.fwd`, `Raw.bwd`: the feet cannot be exchanged along a chain of contacts).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (Below Gap lineArc lt deck_zero_comp deck_add mem_range_of_notMem)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)

theorem deck_inj (n : ℤ) {z w : ℂ} (h : deck n z = deck n w) : z = w := by
  have := congrArg (deck (-n)) h
  rwa [deck_add, deck_add, neg_add_cancel, show ∀ z, deck 0 z = z from fun z => by simp [deck], show ∀ z, deck 0 z = z from fun z => by simp [deck]] at this

theorem deck_zero' (z : ℂ) : deck 0 z = z := by simp [deck]

theorem deck_neg' (n : ℤ) (z : ℂ) : deck n (deck (-n) z) = z := by rw [deck_add, add_neg_cancel, deck_zero']

theorem below_shift {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) : Below (deck n ∘ f) (deck n ∘ g) := by
  have key : ∀ {k : ℝ → ℂ}, ProperLine k → ∀ z, (deck n z ∈ upSet (deck n ∘ k) ↔ z ∈ upSet k) ∧ (deck n z ∈ downSet (deck n ∘ k) ↔ z ∈ downSet k) :=
    fun hk z => by have := N29_5Fin.side_deck hk 0 n z; rwa [zero_add, deck_zero_comp] at this
  constructor <;> intro z hz <;> rw [← deck_neg' n z] at hz ⊢
  · exact ((key hg _).2).2 (h.1 (((key hf _).2).1 hz))
  · exact ((key hf _).1).2 (h.2 (((key hg _).1).1 hz))

theorem mid {f k g : ℝ → ℂ} (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g) (h1 : Below f k) (h2 : Below k g) {z : ℂ}
    (hz : z ∈ range f) (hz' : z ∈ range g) : ∃ t, k t = z := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, hb⟩ := hz'
  exact mem_range_of_notMem hk (h1.down hf a) (by rw [← hb]; exact h2.up hg b)

/-- Contacts have the same order on both lines. -/
theorem contact_t {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) {a a' b b' : ℝ} (h1 : f a = g a') (h2 : f b = g b') :
    a < b ↔ a' < b' := by
  obtain ⟨a, ha, rfl⟩ := N29_5Fin.exists_lt a
  obtain ⟨a', ha', rfl⟩ := N29_5Fin.exists_lt a'
  obtain ⟨b, hb, rfl⟩ := N29_5Fin.exists_lt b
  obtain ⟨b', hb', rfl⟩ := N29_5Fin.exists_lt b'
  rw [N29_5Fin.lt_strictMono.lt_iff_lt ha hb, N29_5Fin.lt_strictMono.lt_iff_lt ha' hb']
  exact N29_5Fin.contact_lt_iff hf hg h (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self ha') (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self hb')
    (by rw [N29_5Fin.lineArc_mid ha, N29_5Fin.lineArc_mid ha', h1]) (by rw [N29_5Fin.lineArc_mid hb, N29_5Fin.lineArc_mid hb', h2])

/-- The past between two lines, with the feet. -/
structure Raw (A P : ℝ → ℂ) (T : Set ℂ) (l h : ℝ) : Prop where
  hA : ProperLine A
  hP : ProperLine P
  AP : Below A P
  PB : Below P (deck 1 ∘ A)
  closed : IsClosed T
  down : ∀ z ∈ T, z ∉ downSet A
  up : ∀ z ∈ T, z ∉ upSet P
  memA : ∀ u, A u ∈ T ↔ l ≤ u
  memP : ∀ t, P t ∈ T ↔ h ≤ t
  footA : A l ∉ range P
  footP : P h ∉ range A

/-- All translates of the past. -/
def Ex (T : Set ℂ) : Set ℂ := {z | ∃ n : ℤ, deck n z ∈ T}

variable {A P : ℝ → ℂ} {T : Set ℂ} {l h : ℝ}

namespace Raw
variable (R : Raw A P T l h)
include R

theorem AA {m n : ℤ} (hmn : m ≤ n) : Below (deck m ∘ A) (deck n ∘ A) := N29_5Fin.below_deck R.hA (R.AP.trans R.PB) hmn
theorem lA (n : ℤ) : ProperLine (deck n ∘ A) := properLine_deck R.hA n
theorem lP (n : ℤ) : ProperLine (deck n ∘ P) := properLine_deck R.hP n
theorem sAP (n : ℤ) : Below (deck n ∘ A) (deck n ∘ P) := below_shift R.hA R.hP R.AP n
theorem sPA (n : ℤ) : Below (deck n ∘ P) (deck (n + 1) ∘ A) := by
  have := below_shift R.hP (R.lA 1) R.PB n
  rwa [show deck n ∘ deck 1 ∘ A = deck (n + 1) ∘ A from funext fun t => deck_add _ _ _] at this
/-- The lines `P` and `deck n ∘ A`, `n ≥ 1`. -/
theorem PA {n : ℤ} (hn : 1 ≤ n) : Below P (deck n ∘ A) := R.PB.trans (R.AA hn)
theorem AP' {n : ℤ} (hn : 0 ≤ n) : Below A (deck n ∘ P) := by
  have := (R.AA hn).trans (R.sAP n); rwa [deck_zero_comp] at this
theorem PP {n : ℤ} (hn : 1 ≤ n) : Below P (deck n ∘ P) := (R.PA hn).trans (R.sAP n)
theorem nPA {n : ℤ} (hn : n ≤ -1) : Below (deck n ∘ P) A := by
  have := (R.sPA n).trans (R.AA (show n + 1 ≤ 0 by omega)); rwa [deck_zero_comp] at this
theorem ord {u t : ℝ} (e : A u = P t) : u < l ↔ t < h := by
  rw [← not_le, ← not_le, ← R.memA, ← R.memP, e]

/-- Along a chain of contacts the first feet stay behind. -/
theorem fwd (j : ℕ) : ∀ t₀ u₁ t₁ u', P t₀ = deck 1 (A u₁) → A u₁ = P t₁ → t₁ < t₀ → u₁ < l → P t₁ = deck (j + 1) (A u') → u' < l := by
  induction j with
  | zero =>
    intro t₀ u₁ t₁ u' h1 h2 h3 h4 h5
    exact ((contact_t R.hP (R.lA 1) R.PB (by simpa using h5) h1).1 h3).trans h4
  | succ j ih =>
    intro t₀ u₁ t₁ u' h1 h2 h3 h4 h5
    obtain ⟨u₂, h6⟩ := mid R.hP (R.lA 1) (R.lA (((j + 1 : ℕ) : ℤ) + 1)) R.PB (R.AA (by push_cast; omega)) ⟨t₁, rfl⟩ ⟨u', h5.symm⟩
    have h6 : deck 1 (A u₂) = P t₁ := h6
    have h7 := (contact_t R.hP (R.lA 1) R.PB h6.symm h1).1 h3
    have h8 : A u₂ = deck (j + 1) (A u') := deck_inj 1 (by rw [h6, h5, deck_add]; congr 1; push_cast; ring)
    obtain ⟨t₂, h9⟩ := mid R.hA R.hP (R.lA (j + 1)) R.AP (R.PA (by omega)) ⟨u₂, rfl⟩ ⟨u', h8.symm⟩
    exact ih t₁ u₂ t₂ u' h6.symm h9.symm ((contact_t R.hA R.hP R.AP h9.symm h2).1 h7) (h7.trans h4) (by rw [h9, h8])

theorem fwd' {n : ℤ} (hn : 1 ≤ n) {t u' : ℝ} (e : P t = deck n (A u')) (ht : h ≤ t) (hu : l ≤ u') : ∃ u, l ≤ u ∧ P t = deck 1 (A u) := by
  obtain ⟨u₁, h1⟩ := mid R.hP (R.lA 1) (R.lA n) R.PB (R.AA hn) ⟨t, rfl⟩ ⟨u', e.symm⟩
  have h1 : deck 1 (A u₁) = P t := h1
  by_contra hc
  have h2 : u₁ < l := not_le.1 fun h => hc ⟨u₁, h, h1.symm⟩
  rcases hn.eq_or_lt with rfl | hn'
  · exact hc ⟨u', hu, e⟩
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 1 + 1 := ⟨(n - 2).toNat, by omega⟩
    have h3 : A u₁ = deck (j + 1) (A u') := deck_inj 1 (by rw [h1, e, deck_add]; congr 1; ring)
    obtain ⟨t₁, h4⟩ := mid R.hA R.hP (R.lA (j + 1)) R.AP (R.PA (by omega)) ⟨u₁, rfl⟩ ⟨u', h3.symm⟩
    exact absurd (R.fwd j t u₁ t₁ u' h1.symm h4.symm (((R.ord h4.symm).1 h2).trans_le ht) h2 (by rw [h4, h3])) (not_lt.2 hu)

theorem bwd (j : ℕ) : ∀ t₀ u₁ u₀ t, P t₀ = deck 1 (A u₁) → A u₀ = P t₀ → u₀ < u₁ → t₀ < h → P t = deck (j + 1) (A u₀) → t < h := by
  induction j with
  | zero =>
    intro t₀ u₁ u₀ t h1 h2 h3 h4 h5
    exact ((contact_t R.hP (R.lA 1) R.PB (by simpa using h5) h1).2 h3).trans h4
  | succ j ih =>
    intro t₀ u₁ u₀ t h1 h2 h3 h4 h5
    have e : ((j + 1 : ℕ) : ℤ) + 1 = (j + 1 : ℤ) + 1 := by push_cast; ring
    rw [e] at h5
    obtain ⟨t₁, h6⟩ := mid R.hP (R.lP (j + 1)) (R.lA (j + 1 + 1)) (R.PP (by omega)) (R.sPA _) ⟨t, rfl⟩ ⟨u₀, h5.symm⟩
    have h6 : deck (j + 1) (P t₁) = P t := h6
    have h7 : P t₁ = deck 1 (A u₀) := deck_inj (j + 1) (by rw [h6, h5, deck_add])
    have h8 := (contact_t R.hP (R.lA 1) R.PB h7 h1).2 h3
    obtain ⟨u, h9⟩ := mid R.hP (R.lA (j + 1)) (R.lP (j + 1)) (R.PA (by omega)) (R.sAP _) ⟨t, rfl⟩ ⟨t₁, h6⟩
    have h9 : deck (j + 1) (A u) = P t := h9
    have h10 : A u = P t₁ := deck_inj (j + 1) (by rw [h9, h6])
    exact ih t₁ u₀ u t h7 h10 ((contact_t R.hA R.hP R.AP h10 h2).2 h8) (h8.trans h4) h9.symm

theorem bwd' {n : ℤ} (hn : 1 ≤ n) {t' u : ℝ} (e : P t' = deck n (A u)) (ht : h ≤ t') (hu : l ≤ u) : ∃ t, h ≤ t ∧ P t = deck 1 (A u) := by
  rcases hn.eq_or_lt with rfl | hn'
  · exact ⟨t', ht, e⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 1 + 1 := ⟨(n - 2).toNat, by omega⟩
  obtain ⟨t₀, h1⟩ := mid R.hP (R.lP (j + 1)) (R.lA (j + 1 + 1)) (R.PP (by omega)) (R.sPA _) ⟨t', rfl⟩ ⟨u, e.symm⟩
  have h1 : deck (j + 1) (P t₀) = P t' := h1
  have h2 : P t₀ = deck 1 (A u) := deck_inj (j + 1) (by rw [h1, e, deck_add])
  refine ⟨t₀, not_lt.1 fun h3 => ?_, h2⟩
  obtain ⟨u₀, h4⟩ := mid R.hP (R.lA (j + 1)) (R.lP (j + 1)) (R.PA (by omega)) (R.sAP _) ⟨t', rfl⟩ ⟨t₀, h1⟩
  have h4 : deck (j + 1) (A u₀) = P t' := h4
  have h5 : A u₀ = P t₀ := deck_inj (j + 1) (by rw [h4, h1])
  exact absurd (R.bwd j t₀ u u₀ t' h2 h5 (((R.ord h5).2 h3).trans_le hu) h3 h4.symm) (not_lt.2 ht)

/-! ### Points of the lines in a translate -/

theorem P_pos {n : ℤ} (hn : 1 ≤ n) {t : ℝ} (e : deck n (P t) ∈ T) : P t ∈ range A := by
  obtain ⟨t', h1⟩ := mem_range_of_notMem R.hP (R.up _ e) ((R.PP hn).up (R.lP n) t)
  have h2 : deck (-n) (P t') = P t := deck_inj n (by rw [deck_neg', h1])
  obtain ⟨u, h3⟩ := mid (R.lP (-n)) R.hA R.hP (R.nPA (by omega)) R.AP ⟨t', h2⟩ ⟨t, rfl⟩
  exact ⟨u, h3⟩

theorem P_neg {n : ℤ} (hn : 1 ≤ n) {t : ℝ} (e : deck (-n) (P t) ∈ T) : ∃ u, l ≤ u ∧ P t = deck n (A u) := by
  obtain ⟨u, h1⟩ := mem_range_of_notMem R.hA ((R.nPA (by omega)).down (R.lP _) t) (R.down _ e)
  exact ⟨u, (R.memA u).1 (by rw [h1]; exact e), by rw [h1]; exact (deck_neg' n _).symm⟩

theorem B_pos {n : ℤ} (hn : 1 ≤ n) {u : ℝ} (e : deck n (A u) ∈ T) : ∃ t, h ≤ t ∧ P t = deck n (A u) := by
  obtain ⟨t, h1⟩ := mem_range_of_notMem R.hP (R.up _ e) ((R.PA hn).up (R.lA n) u)
  exact ⟨t, (R.memP t).1 (by rw [h1]; exact e), h1⟩

theorem B_neg {n : ℤ} (hn : 1 ≤ n) {u : ℝ} (e : deck (-n) (A u) ∈ T) : A u ∈ range P := by
  have h0 : Below (deck (-n) ∘ A) A := by have := R.AA (show -n ≤ 0 by omega); rwa [deck_zero_comp] at this
  obtain ⟨u', h1⟩ := mem_range_of_notMem R.hA (h0.down (R.lA _) u) (R.down _ e)
  have h2 : deck n (A u') = A u := by rw [h1]; exact deck_neg' n _
  obtain ⟨t, h3⟩ := mid R.hA R.hP (R.lA n) R.AP (R.PA hn) ⟨u, rfl⟩ ⟨u', h2⟩
  exact ⟨t, h3⟩

/-- Near a point only finitely many translates are met. -/
theorem far (z₀ : ℂ) : ∃ N : ℕ, ∀ᶠ z in 𝓝 z₀, ∀ n : ℤ, (N : ℤ) < |n| → deck n z ∉ T := by
  obtain ⟨Y₁, h1⟩ := R.hP.exists_im_bound (z₀.re - 1) (z₀.re + 1)
  obtain ⟨Y₂, h2⟩ := R.hA.exists_im_bound (z₀.re - 1) (z₀.re + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (|Y₁| + |Y₂| + |z₀.im| + 1)
  refine ⟨N, ?_⟩
  filter_upwards [ball_mem_nhds z₀ one_pos] with z hz n hn hT
  have hz' : ‖z - z₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
  have hre : |z.re - z₀.re| < 1 := by have := Complex.abs_re_le_norm (z - z₀); rw [Complex.sub_re] at this; linarith
  have him : |z.im - z₀.im| < 1 := by have := Complex.abs_im_le_norm (z - z₀); rw [Complex.sub_im] at this; linarith
  rw [abs_lt] at hre him
  have hdr : (deck n z).re = z.re := by simp [deck]
  have hdi : (deck n z).im = z.im + fullTurn * n := by simp [deck]
  have hf : (1 : ℝ) ≤ fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
  have hN' : (N : ℝ) < |(n : ℝ)| := by exact_mod_cast hn
  have a1 := neg_abs_le z₀.im; have a2 := le_abs_self z₀.im; have a3 := le_abs_self Y₁; have a4 := le_abs_self Y₂
  have a5 := abs_nonneg Y₁; have a6 := abs_nonneg Y₂; have a7 := abs_nonneg z₀.im
  rcases le_total 0 n with h0 | h0
  · have h0' : (0 : ℝ) ≤ n := by exact_mod_cast h0
    rw [abs_of_nonneg h0'] at hN'
    refine R.up _ hT (R.hP.mem_upSet_of_ray fun t ht => ?_)
    rintro ⟨s, hs⟩
    have h3 : (P s).re = z.re := by rw [hs]; simp [hdr]
    have h4 : (P s).im = z.im + fullTurn * n + t := by rw [hs]; simp [hdi]
    have h5 := h1 s ⟨by rw [h3]; linarith, by rw [h3]; linarith⟩
    rw [h4] at h5
    nlinarith [le_abs_self (z.im + fullTurn * n + t)]
  · have h0' : (n : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [abs_of_nonpos h0'] at hN'
    refine R.down _ hT (R.hA.mem_downSet_of_ray fun t ht => ?_)
    rintro ⟨s, hs⟩
    have h3 : (A s).re = z.re := by rw [hs]; simp [hdr]
    have h4 : (A s).im = z.im + fullTurn * n - t := by rw [hs]; simp [hdi]
    have h5 := h2 s ⟨by rw [h3]; linarith, by rw [h3]; linarith⟩
    rw [h4] at h5
    nlinarith [neg_abs_le (z.im + fullTurn * n - t)]

theorem loc (S : Set ℤ) {z₀ : ℂ} (h0 : ∀ n ∈ S, deck n z₀ ∉ T) : ∀ᶠ z in 𝓝 z₀, ∀ n ∈ S, deck n z ∉ T := by
  obtain ⟨N, h1⟩ := R.far z₀
  have h2 : ∀ᶠ z in 𝓝 z₀, ∀ n ∈ Icc (-(N : ℤ)) N, n ∈ S → deck n z ∉ T := by
    refine (Filter.eventually_all_finite (Set.finite_Icc _ _)).2 fun n _ => ?_
    by_cases hn : n ∈ S
    · have hc : Continuous (deck n) := by unfold deck; fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (R.closed.isOpen_compl.mem_nhds (h0 n hn))] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hn
  filter_upwards [h1, h2] with z h3 h4 n hn
  by_cases h5 : (N : ℤ) < |n|
  · exact h3 n h5
  · exact h4 n (by rw [mem_Icc, ← abs_le]; exact not_lt.1 h5) hn

theorem closed_Ex : IsClosed (Ex T) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [R.loc univ fun n _ hn => hz ⟨n, hn⟩] with w hw
  rintro ⟨n, hn⟩; exact hw n (mem_univ _) hn

/-- Above `P` only negative translates, below `deck 1 ∘ A` only nonnegative ones. -/
theorem up_off {z : ℂ} (hz : z ∈ upSet P) {n : ℤ} (hn : 0 ≤ n) : deck n z ∉ T := fun h => by
  have h1 := (N29_5Fin.side_deck R.hP 0 n z).1
  rw [zero_add, deck_zero_comp] at h1
  have h2 : Below P (deck n ∘ P) := by
    have := N29_5Fin.below_deck R.hP (R.PP le_rfl) hn; rwa [deck_zero_comp] at this
  exact R.up _ h (h2.2 (h1.2 hz))

theorem down_off {z : ℂ} (hz : z ∈ downSet (deck 1 ∘ A)) {n : ℤ} (hn : n ≤ -1) : deck n z ∉ T := fun h => by
  have h1 := (N29_5Fin.side_deck R.hA 1 n z).2
  have h2 : Below (deck (1 + n) ∘ A) A := by have := R.AA (show 1 + n ≤ 0 by omega); rwa [deck_zero_comp] at this
  exact R.down _ h (h2.1 (h1.2 hz))

theorem gap_off {z : ℂ} (hz : z ∈ Gap P (deck 1 ∘ A)) : z ∉ Ex T := by
  rintro ⟨n, hn⟩
  rcases le_or_gt 0 n with h | h
  · exact R.up_off hz.1 h hn
  · exact R.down_off hz.2 (by omega) hn

end Raw

end IGBlueprint.Lib.N53_2Fin
