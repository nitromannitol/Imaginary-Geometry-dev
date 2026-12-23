import IGBlueprint.Lib.N14_1FinTrcChnArcFam

/-!
# The pockets

`nr c j`: the cut whose foot on the bank `j` is nearer to the tip. `pk`: the pocket of the bank `j`, the near cut is the one with the nearer foot.
`Cuts.poks`: the pockets of one chord. `Cuts.mtch`: the pockets of two chords match.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (ext Cht)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases)

local notation "I" => unitInterval

/-- The nearer cut on the bank `j`. -/
def nr (c : Bool → Side → ℝ) (j : Side) : Bool := decide (|c true j| < |c false j|)

/-- The pocket of the bank `j`. -/
def pk (k : Bool → Side → ℝ → ℂ) (b c : Bool → Side → ℝ) (n : Side → Bool) (j : Side) : Pok :=
  ⟨k (n j) j, k (!n j) j, b (n j) j, c (n j) j, b (!n j) j, c (!n j) j⟩

/-- The place of the marks. -/
def Mrks (D : ChordData) (u : ℂ → ℝ) (b c : Bool → Side → ℝ) : Prop := ∀ j, ∀ m ∈ D.w.atSide j,
  (∀ i, |c i j| < |m.1| ∧ |m.1| < |b i j|) ∨ ((∀ i, |b i j| ≤ |m.1|) ∧ ∀ x ∈ j.ray, |m.1| ≤ |x| → ext u (D.f (realPt x)) = 0)

namespace Cuts
variable {s : Side} {Z : SphereMap} {S : ℝ → Sph} {κ : Bool → ℝ → ℂ} {y₁ y₀ : Bool → ℝ} {u₁ : ℝ} {τ : Bool → Side → ℝ}
  {k : Bool → Side → ℝ → ℂ} {b c : Bool → Side → ℝ} {F : SphereMap} {D : ChordData} {u v : ℂ → ℝ}

theorem near_lt (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (j : Side) : |c (nr c j) j| < |c (!nr c j) j| := by
  unfold nr
  by_cases h1 : |c true j| < |c false j|
  · rw [decide_eq_true h1]; exact h1
  · rw [decide_eq_false h1]; exact lt_of_le_of_ne (not_lt.1 h1) (h.ne false j)

theorem pok (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (hD : D.f = F ∘ Z) (hu1 : ∀ i, ∀ t ∈ I, ext u (F (pt (κ i t))) = 1)
    (hv1 : ∀ r ∈ Icc u₁ 1, ext v (F (S r)) = 1) (hv0 : ∀ i j, ∀ y ∈ j.ray, |orb s j (y₁ i) (y₀ i)| ≤ |y| → ext v (F (realPt y)) = 0)
    (hm : Mrks D u b c) (j : Side) : (pk k b c (nr c) j).Ok j D u v := by
  have hl := h.near_lt j
  refine ⟨h.sct _ j, h.sct _ j, hl, h.nested hl, h.dis _ j j, fun t ht => ?_, fun x hx hle => ?_, fun x hx hle => ?_, fun m hm' => ?_⟩
  · obtain ⟨t', ht', e, -⟩ := ori_mem s j (κ (nr c j)) (h.mem (nr c j) j ht).1
    show ext u (D.f (pt (k (nr c j) j t))) = 1
    rw [hD]; show ext u (F (Z (pt (k (nr c j) j t)))) = 1
    rw [h.val _ j t ht, e]; exact hu1 _ t' ht'
  · obtain ⟨r, hr, e⟩ := h.high (nr c j) j hx hle
    rw [hD]; show ext v (F (Z (realPt x))) = 1
    rw [e]; exact hv1 r (Ico_subset_Icc_self hr)
  · obtain ⟨y, hy, e, -, h1, -⟩ := h.low (nr c j) j hx hle
    rw [hD]; show ext v (F (Z (realPt x))) = 0
    rw [e]; exact hv0 _ j y hy h1
  · rcases hm j m hm' with h1 | ⟨h1, h2⟩
    · exact .inl (h1 _)
    · exact .inr ⟨h1 _, h2⟩

theorem disLR (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i i' : Bool) : Disjoint (k i .left '' I) (k i' .right '' I) := by
  by_cases e : i' = i
  · subst e
    cases s
    · exact h.dis' i'
    · exact (h.dis' i').symm
  · have : i' = !i := by cases i <;> cases i' <;> simp_all
    rw [this]; exact h.dis i _ _

theorem tip_uniq (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (hF : Cht F) (hD : D.f = F ∘ Z) : ∀ p ∈ closure half, D.f p = D.f (pt 0) → p = pt 0 := by
  intro p hp e
  rw [hD] at e
  have h0 : pt 0 ∈ closure half := ray_zero ▸ real_closed 0
  have e1 : Z p = Z (pt 0) := hF.inj (h.bas.slt.zp.maps hp) (h.bas.slt.zp.maps h0) e
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact absurd (e1.trans h.bas.slt.tip) fun e2 => h.bas.slt.off p h1 ⟨1, Bas.i1, e2.symm⟩
  · rw [h.bas.slt.inf, h.bas.slt.tip] at e1; exact absurd e1.symm (h.bas.slt.sub 1 Bas.i1).2
  · rcases N14_1FinTrcFwd.ray_or x .left with rfl | h2 | h2
    · exact ray_zero
    · exact absurd e1 (h.bas.slt.uniq _ x h2)
    · exact absurd e1 (h.bas.slt.uniq _ x h2)

theorem poks (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (hF : Cht F) (hD : D.f = F ∘ Z) (hu1 : ∀ i, ∀ t ∈ I, ext u (F (pt (κ i t))) = 1)
    (hv1 : ∀ r ∈ Icc u₁ 1, ext v (F (S r)) = 1) (hv0 : ∀ i j, ∀ y ∈ j.ray, |orb s j (y₁ i) (y₀ i)| ≤ |y| → ext v (F (realPt y)) = 0)
    (hm : Mrks D u b c) {N : ℕ} {B : ℝ} (hg : D.good) (hl : D.w.legal) (hb : D.bounded N B) (he : Ends D) : Poks N B D (pk k b c (nr c)) u v :=
  ⟨hg, hl, hb, he, h.tip_uniq hF hD, h.pok hD hu1 hv1 hv0 hm, by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨h.disLR _ _, h.disLR _ _⟩, h.disLR _ _, h.disLR _ _⟩⟩

theorem cum_zero (_ : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (hm : Mrks D u b c) {j : Side} {i : Bool} {r : ℝ} (hr : r < |c i j|) (hb : |c i j| < |b i j|) :
    D.w.cum j r = 0 := by
  refine Finset.sum_eq_zero fun n _ => ite_eq_right (not_le.2 ?_)
  rcases hm j _ (List.get_mem (D.w.atSide j) n) with h1 | ⟨h1, -⟩
  · exact hr.trans (h1 i).1
  · exact (hr.trans hb).trans_le (h1 i)

variable {Z' : SphereMap} {S' : ℝ → Sph} {κ' : Bool → ℝ → ℂ} {y₁' y₀' : Bool → ℝ} {u₁' : ℝ} {k' : Bool → Side → ℝ → ℂ} {b' c' : Bool → Side → ℝ}
  {F' : SphereMap} {D' : ChordData}

/-- The banks beyond the cuts are the same, with the same readings. -/
def Lnk (s : Side) (F F' : SphereMap) (Z Z' : SphereMap) (D D' : ChordData) (y₁ y₀ y₁' y₀' : Bool → ℝ) : Prop := ∀ i j, ∀ y ∈ j.ray,
  |orb s j (y₁ i) (y₀ i)| < |y| → ∃ y' ∈ j.ray, |orb s j (y₁' i) (y₀' i)| < |y'| ∧ F' (realPt y') = F (realPt y) ∧
    ∀ x ∈ j.ray, ∀ x' ∈ j.ray, Z (realPt x) = realPt y → Z' (realPt x') = realPt y' → D'.w.cum j |x'| = D.w.cum j |x|

theorem nr_eq (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (h' : Cuts s Z' S' κ' y₁' y₀' u₁' τ k' b' c') (hκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) = F' (pt (κ' i t)))
    (hA : SameArc (F ∘ S) (F' ∘ S') u₁ u₁') : nr c' = nr c := funext fun j => by
  have h1 := h.same h' hκ hA (h.near_lt j)
  have h2 := h'.near_lt j
  by_contra hne
  have e : nr c' j = !nr c j := by cases h3 : nr c j <;> cases h4 : nr c' j <;> simp_all
  rw [e, Bool.not_not] at h2
  exact lt_irrefl _ (h1.trans h2)

theorem bnk (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (h' : Cuts s Z' S' κ' y₁' y₀' u₁' τ k' b' c') (hD : D.f = F ∘ Z) (hD' : D'.f = F' ∘ Z')
    (hκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) = F' (pt (κ' i t))) (hA : SameArc (F ∘ S) (F' ∘ S') u₁ u₁') (hm : Mrks D u b c) (hm' : Mrks D' u b' c')
    (hL : Lnk s F F' Z Z' D D' y₁ y₀ y₁' y₀') (n : Side → Bool) : Bnk D D' (pk k b c n) (pk k' b' c' n) := by
  rintro j y ⟨hy, h1⟩
  rw [hD, hD']
  rcases h1 with h1 | h1
  · obtain ⟨x', hx', h2, h3⟩ := h.bank_in h' hκ hA hy h1
    refine ⟨x', ⟨hx', .inl h2⟩, iff_of_true h1 h2, h3, ?_⟩
    rw [h.cum_zero hm h1 (h.lt _ _ j), h'.cum_zero hm' h2 (h'.lt _ _ j)]
  · obtain ⟨y₂, h2, h3, h4, -, h5⟩ := h.low (!n j) j hy h1.le
    obtain ⟨y', g1, g2, g3, g4⟩ := hL (!n j) j y₂ h2 (h5 h1)
    obtain ⟨x', hx', g5, g6, -⟩ := h'.reach (!n j) j g1 g2
    refine ⟨x', ⟨hx', .inr g5⟩, iff_of_false (not_lt.2 ((h.lt (!n j) (!n j) j).trans h1).le) (not_lt.2 ((h'.lt (!n j) (!n j) j).trans g5).le), ?_,
      g4 y hy x' hx' h3 g6⟩
    show F' (Z' (realPt x')) = F (Z (realPt y))
    rw [g6, h3, g3]

theorem inj_free (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (hF : Cht F) (hD : D.f = F ∘ Z) (n : Side → Bool) (j : Side) :
    InjOn (fun y : ℝ => D.f (realPt y)) {y | (pk k b c n j).free j y} := fun x hx y hy e => by
  simp only [hD] at e
  exact h.bas.slt.inj j x y hx.1 hy.1 (hF.inj (h.bas.slt.zp.maps (real_closed x)) (h.bas.slt.zp.maps (real_closed y)) e)

/-- **The pockets match.** -/
theorem mtch (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (h' : Cuts s Z' S' κ' y₁' y₀' u₁' τ k' b' c') (hF : Cht F) (hF' : Cht F') (hD : D.f = F ∘ Z)
    (hD' : D'.f = F' ∘ Z') (hκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) = F' (pt (κ' i t))) (hA : SameArc (F ∘ S) (F' ∘ S') u₁ u₁')
    (hA' : SameArc (F' ∘ S') (F ∘ S) u₁' u₁) (hT : F (S 1) = F' (S' 1)) (hm : Mrks D u b c) (hm' : Mrks D' u b' c')
    (hL : Lnk s F F' Z Z' D D' y₁ y₀ y₁' y₀') (hL' : Lnk s F' F Z' Z D' D y₁' y₀' y₁ y₀) {C : Set Sph} (hC : IsClosed C)
    (hCS : ∀ r ∈ Icc u₁ 1, F (S r) ∈ C) (hCκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) ∈ C)
    (hCb : ∀ i j, ∀ y ∈ j.ray, |orb s j (y₁ i) (y₀ i)| < |y| → F (realPt y) ∈ half → F (realPt y) ∈ C)
    (hw : ∃ y r : ℝ, y ∈ s.ray ∧ (∀ i, |y₁ i| < |y|) ∧ F (realPt y) = realPt r ∧ realPt r ∉ C) :
    Match D D' (pk k b c (nr c)) (pk k' b' c' (nr c')) := by
  have en := h.nr_eq h' hκ hA
  rw [en]
  refine ⟨?_, ?_, fun j t ht => ?_, fun j => ?_, ?_, h.bnk h' hD hD' hκ hA hm hm' hL _, h'.bnk h hD' hD (fun i t ht => (hκ i t ht).symm) hA' hm' hm hL' _,
    h.inj_free hF hD _, h'.inj_free hF' hD' _, ?_⟩
  · rw [hD]; exact hF.up.comp h.bas.slt.zp.up
  · rw [hD']; exact hF'.up.comp h'.bas.slt.zp.up
  · show D.f (pt (k (!nr c j) j t)) = D'.f (pt (k' (!nr c j) j t))
    obtain ⟨t', ht', e2, e3⟩ := ori_mem s j (κ (!nr c j)) (h.mem (!nr c j) j ht).1
    obtain ⟨t'', ht'', e4, e5⟩ := ori_mem s j (κ' (!nr c j)) (h.mem (!nr c j) j ht).1
    rw [hD, hD']; show F (Z _) = F' (Z' _)
    rw [h.val _ j t ht, h'.val _ j t ht, e2, e4, e5, ← e3, hκ _ t' ht']
  · show D.f (realPt (b (nr c j) j)) = D'.f (realPt (b' (nr c j) j))
    have a1 := h.val (nr c j) j 0 Bas.i0
    have a2 := h'.val (nr c j) j 0 Bas.i0
    rw [(h.sct _ j).zero, mul_zero] at a1
    rw [(h'.sct _ j).zero, mul_zero] at a2
    obtain ⟨t', ht', e2, e3⟩ := ori_mem s j (κ (nr c j)) Bas.i0
    obtain ⟨t'', ht'', e4, e5⟩ := ori_mem s j (κ' (nr c j)) Bas.i0
    rw [hD, hD']; show F (Z (pt _)) = F' (Z' (pt _))
    rw [a1, a2, e2, e4, e5, ← e3, hκ _ t' ht']
  · rw [hD, hD']; show F (Z (pt 0)) = F' (Z' (pt 0)); rw [h.bas.slt.tip, h'.bas.slt.tip, hT]
  · obtain ⟨y, r, hy, h1, h2, h3⟩ := hw
    have h1' : |orb s s (y₁ (!nr c s)) (y₀ (!nr c s))| < |y| := by unfold orb; rw [ite_eq_left rfl]; exact h1 _
    obtain ⟨x, hx, h4, h5, -⟩ := h.reach (!nr c s) s hy h1'
    refine ⟨s, x, r, ⟨hx, .inr h4⟩, by rw [hD]; show F (Z _) = _; rw [h5, h2], fun hr => h3 (closure_minimal ?_ hC hr)⟩
    rintro p ⟨⟨j, hp⟩, hp'⟩
    rcases hp with ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩ | ⟨z, ⟨hz, hz'⟩, rfl⟩
    · obtain ⟨t', ht', e2, -⟩ := ori_mem s j (κ (!nr c j)) (h.mem (!nr c j) j ht).1
      show D.f (pt (k (!nr c j) j t)) ∈ C
      rw [hD]; show F (Z _) ∈ C
      rw [h.val _ j t ht, e2]; exact hCκ _ t' ht'
    · rw [hD] at hp' ⊢
      rcases hz' with h6 | h6
      · obtain ⟨w, hw, e⟩ := h.high (!nr c j) j hz (le_of_lt h6)
        show F (Z (realPt z)) ∈ C
        rw [e]; exact hCS w (Ico_subset_Icc_self hw)
      · obtain ⟨z', g1, g2, -, -, g3⟩ := h.low (!nr c j) j hz (le_of_lt h6)
        have hp2 : F (Z (realPt z)) ∈ half := hp'
        show F (Z (realPt z)) ∈ C
        rw [g2] at hp2 ⊢; exact hCb _ j z' g1 (g3 h6) hp2

end Cuts

end IGBlueprint.Lib.N14_1FinTrc
