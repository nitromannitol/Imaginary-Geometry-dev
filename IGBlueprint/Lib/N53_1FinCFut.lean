import IGBlueprint.Lib.N53_1FinCRun

/-!
# Node 53.1: from the current cell through the later cells to the end

`Off2 S τ`: the points of the logarithmic plane which are on no sheet of the past `S (-∞, τ]`. `pinch`: near a later contact the band lies in one connected
part of this set. `chain`: at a time in the lens `l` a connected part `V` of the lens which contains the lens near its closing end, and the half-plane to the
left of the past, are in one component. So all later contacts can be passed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {τ : ℝ}

/-- The points on no sheet of the past. -/
def Off2 (S : ℝ → ℂ) (τ : ℝ) : Set ℂ := {w | ∀ j : ℤ, w ∉ deck j '' (S '' Iic τ)}

theorem deck_im (j : ℤ) (z : ℂ) : (deck j z).im = z.im + 2 * π * j := by
  simp only [deck, fullTurn, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, sub_zero,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul]

/-- **A union of sheets of the past is closed.** -/
theorem sheets_closed (H : Run a c T B φ S) (τ : ℝ) (J : Set ℤ) : IsClosed (⋃ j : J, deck j '' (S '' Iic τ)) := by
  have hcl : IsClosed (S '' Iic τ) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have h1 : z ∈ closure (S '' Iic τ ∩ {w | w.re ≤ z.re + 1}) := by
      rw [mem_closure_iff_nhds] at hz ⊢
      intro N hN
      obtain ⟨w, ⟨h1, h2⟩, h3⟩ := hz (N ∩ {w | w.re < z.re + 1})
        (inter_mem hN ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show z.re < z.re + 1 by linarith)))
      exact ⟨w, h1, h3, (show w.re < z.re + 1 from h2).le⟩
    exact (((Run.past_cpt H) τ (z.re + 1)).isClosed.closure_eq ▸ h1).1
  refine LocallyFinite.isClosed_iUnion (fun w => ?_) fun j => ?_
  · obtain ⟨C, hC⟩ := ((Run.past_cpt H) τ (w.re + 1)).isBounded.exists_norm_le
    refine ⟨Metric.ball w 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    have hf : (Subtype.val ⁻¹' {j : ℤ | |(j:ℝ)| ≤ C + |w.im| + 1} : Set J).Finite := by
      refine Set.Finite.preimage Subtype.val_injective.injOn ((Set.finite_Icc (-⌈C + |w.im| + 1⌉) ⌈C + |w.im| + 1⌉).subset fun j hj => ?_)
      have h1 := abs_le.1 (show |(j:ℝ)| ≤ _ from hj)
      have h2 := Int.le_ceil (C + |w.im| + 1)
      constructor
      · have : (-(⌈C + |w.im| + 1⌉:ℤ) : ℝ) ≤ j := by linarith
        exact_mod_cast this
      · have : (j:ℝ) ≤ ⌈C + |w.im| + 1⌉ := by linarith
        exact_mod_cast this
    refine hf.subset ?_
    rintro j ⟨_, ⟨p, hp, rfl⟩, hq⟩
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have h1 := (Complex.abs_re_le_norm _).trans_lt hq
    have h2 := (Complex.abs_im_le_norm _).trans_lt hq
    rw [Complex.sub_re, N48_4Fin.deck_reE, abs_lt] at h1
    rw [Complex.sub_im, deck_im, abs_lt] at h2
    have h3 := (Complex.abs_im_le_norm p).trans (hC p ⟨hp, by show p.re ≤ w.re + 1; linarith⟩)
    have h4 : |(2 * π * (j:ℤ) : ℝ)| ≤ C + |w.im| + 1 := by
      rw [abs_le] at h3 ⊢
      constructor <;> linarith [neg_abs_le w.im, le_abs_self w.im, h3.1, h3.2]
    show |((j:ℤ):ℝ)| ≤ _
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h4
    nlinarith [abs_nonneg ((j:ℤ):ℝ), Real.pi_gt_three]
  · have : deck j '' (S '' Iic τ) = deck (-j) ⁻¹' (S '' Iic τ) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩; show deck (-(j:ℤ)) (deck j p) ∈ S '' Iic τ; rwa [N48_4Fin.deck_neg]
      · exact fun h => ⟨_, h, N48_4Fin.deck_neg' _ _⟩
    rw [this]; exact hcl.preimage (deck_cont _)

theorem off2_open (H : Run a c T B φ S) (τ : ℝ) : IsOpen (Off2 S τ) := by
  have h := (sheets_closed H τ univ).isOpen_compl
  convert h using 1
  ext w
  simp [Off2]

/-- A point of the open band is on no other sheet of the past. -/
theorem gap_off (H : Run a c T B φ S) {w : ℂ} (h1 : w ∈ upSet a.pos) (h2 : w ∈ downSet c.pos) (h0 : w ∉ S '' Iic τ) : w ∈ Off2 S τ := by
  rintro j ⟨_, ⟨s, hs, rfl⟩, e⟩
  obtain ⟨k1, k2⟩ := H.in_gap s
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · exact Str'.lo_a H.str k2 (by omega) e h1
  · exact h0 ⟨s, hs, by rw [← e]; simp [deck]⟩
  · exact Str'.hi_c H.str k1 (by omega) e h2

/-- **Passing a later contact.** -/
theorem pinch (H : Run a c T B φ S) {t : ℝ} (ht : S t ∈ range a.pos ∩ range c.pos) (hτ : τ < t) :
    ∃ N ∈ 𝓝 (S t), ∃ C ⊆ Off2 S τ, IsPreconnected C ∧ N ∩ (upSet a.pos ∩ downSet c.pos) ⊆ C := by
  by_cases hE : S t ∈ Off2 S τ
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (off2_open H τ) _ hE
    exact ⟨_, Metric.ball_mem_nhds _ hε, _, hb, (convex_ball _ _).isPreconnected, inter_subset_left⟩
  have hE : ∃ j : ℤ, S t ∈ deck j '' (S '' Iic τ) := by
    by_contra hn; exact hE fun j hj => hn ⟨j, hj⟩
  have h0 : S t ∉ deck 0 '' (S '' Iic τ) := by
    rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
    have := (Run.once H) ht (show S s = S t by rw [← e]; simp [deck])
    exact absurd hτ (not_lt.2 (this ▸ hs))
  have hP : ∀ p ∈ S '' Iic τ, p ∉ downSet a.pos ∧ p ∉ upSet c.pos := by rintro _ ⟨s, -, rfl⟩; exact H.in_gap s
  have hnb : ∀ {j k : ℤ}, 1 ≤ j → k ≤ -1 → S t ∈ deck j '' (S '' Iic τ) → S t ∈ deck k '' (S '' Iic τ) → False := fun hj hk =>
    Str'.not_both H.str hP ht (by rintro x x' e ⟨s, hs, e'⟩; exact ((Run.outer H) ht (lt_of_le_of_lt hs hτ)).1 x x' e e'.symm)
      (by rintro x x' e ⟨s, hs, e'⟩; exact ((Run.outer H) ht (lt_of_le_of_lt hs hτ)).2 x x' e e'.symm) hj hk
  obtain ⟨j, hj⟩ := hE
  rcases lt_trichotomy j 0 with hj0 | rfl | hj0
  · -- lower sheets: go above the lower wall
    have hO : (⋃ k : {k : ℤ | 0 ≤ k}, deck k '' (S '' Iic τ))ᶜ ∈ 𝓝 (S t) := (sheets_closed H τ _).isOpen_compl.mem_nhds (by
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨⟨k, hk⟩, h⟩
      have h : S t ∈ deck k '' (S '' Iic τ) := h
      rcases (show 0 ≤ k from hk).eq_or_lt with rfl | hk
      · exact h0 h
      · exact hnb (by omega) (by omega) h hj)
    obtain ⟨x, hx⟩ := ht.1
    rw [← hx] at hO ⊢
    obtain ⟨N, hN, C, hC, hCc, hNC⟩ := near_up H.str.la x hO
    refine ⟨N, hN, C, fun w hw k hk => ?_, hCc, fun w hw => hNC ⟨hw.1, hw.2.1⟩⟩
    rcases lt_or_ge k 0 with h | h
    · obtain ⟨p, hp, e⟩ := hk
      exact Str'.lo_a H.str (hP p hp).2 (by omega) e (hC hw).2
    · exact (hC hw).1 (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)
  · exact absurd hj h0
  · have hO : (⋃ k : {k : ℤ | k ≤ 0}, deck k '' (S '' Iic τ))ᶜ ∈ 𝓝 (S t) := (sheets_closed H τ _).isOpen_compl.mem_nhds (by
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨⟨k, hk⟩, h⟩
      have h : S t ∈ deck k '' (S '' Iic τ) := h
      rcases (show k ≤ 0 from hk).eq_or_lt with rfl | hk
      · exact h0 h
      · exact hnb (by omega) (by omega) hj h)
    obtain ⟨x, hx⟩ := ht.2
    rw [← hx] at hO ⊢
    obtain ⟨N, hN, C, hC, hCc, hNC⟩ := near_down H.str.lc x hO
    refine ⟨N, hN, C, fun w hw k hk => ?_, hCc, fun w hw => hNC ⟨hw.1, hw.2.2⟩⟩
    rcases lt_or_ge 0 k with h | h
    · obtain ⟨p, hp, e⟩ := hk
      exact Str'.hi_c H.str (hP p hp).1 (by omega) e (hC hw).2
    · exact (hC hw).1 (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)

end IGBlueprint.Lib.N53_1Fin
