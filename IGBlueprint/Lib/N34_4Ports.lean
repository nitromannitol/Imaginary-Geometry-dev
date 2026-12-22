import IGBlueprint.Lib.N29_7LensData
import IGBlueprint.Lib.WindSwap
import IGBlueprint.S32OrderData

/-! Pieces of the orientation of the two sides for `2 < k < 4` (34.4 `orientation_band`):
what the port value means for every sheet, the winding number from a logarithmic lift, the
constancy argument for the ports, and the identification of the two sides from dense labels. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7

lemma sheets_pos_add (p : Seed) (θ : ℝ) (γ : Ray) (n j : ℤ) :
    (sheets p θ γ (n + j)).pos = (deckBy n (sheets p θ γ j)).pos := by
  funext t
  change deck (n + j) (Ray.logPath ⊤ γ t) = deck n (deck j (Ray.logPath ⊤ γ t))
  simp only [deck]
  push_cast
  ring

lemma mem_above_sheets (p : Seed) (θ : ℝ) (γ : Ray) (n j : ℤ) (z : ℂ) :
    z ∈ (sheets p θ γ (n + j)).above ↔ z - fullTurn * n * I ∈ (sheets p θ γ j).above := by
  have h : (sheets p θ γ (n + j)).above = (deckBy n (sheets p θ γ j)).above := by
    unfold Passage.above
    rw [sheets_pos_add]
  rw [h, mem_above_deckBy]

lemma mem_below_sheets (p : Seed) (θ : ℝ) (γ : Ray) (n j : ℤ) (z : ℂ) :
    z ∈ (sheets p θ γ (n + j)).below ↔ z - fullTurn * n * I ∈ (sheets p θ γ j).below := by
  have h : (sheets p θ γ (n + j)).below = (deckBy n (sheets p θ γ j)).below := by
    unfold Passage.below
    rw [sheets_pos_add]
  rw [h, mem_below_deckBy]

lemma mem_closure_sub {A B : Set ℂ} {c z : ℂ} (h : ∀ w, w ∈ A ↔ w - c ∈ B) (hz : z ∈ closure B) :
    z + c ∈ closure A := by
  have hA : A = (Homeomorph.addRight (-c)) ⁻¹' B := by
    ext w
    rw [h w]
    simp [sub_eq_add_neg]
  rw [hA, ← Homeomorph.preimage_closure]
  simpa using hz

/-- **The meaning of the port.** A branch with port `i` has, for every `n`, a lift which starts
between the sheets `n` and `n+1`, stays in the closed strip between them and ends along the sheet
`n + i`. -/
theorem attaches_shift (c : Curve) (w : ℂ) (p : Seed) (θ : ℝ) (γ : Ray) (i : Fin 2) (n : ℤ)
    (h : c.attaches w (sheets p θ γ) i) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Ico 0 1) ∧
      l 0 ∈ (sheets p θ γ n).gapRegion (sheets p θ γ (n + 1)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l s) + w) = c.run s ∧
        l s ∈ closure (sheets p θ γ n).above ∩ closure (sheets p θ γ (n + 1)).below) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (t : ℝ) (τ : ℝ → ℝ),
        StrictMonoOn τ (Ico s 1) ∧ BijOn τ (Ico s 1) (Ici t) ∧
        ∀ v ∈ Ico s 1, l v = (sheets p θ γ (n + i.val)).pos (τ v) := by
  obtain ⟨l, hl, h0, hs, s, hs1, t, τ, hτ, hb, he⟩ := h
  set d : ℂ := fullTurn * n * I with hd
  have hA : ∀ z, z ∈ (sheets p θ γ n).above ↔ z - d ∈ (sheets p θ γ 0).above := fun z => by
    have := mem_above_sheets p θ γ n 0 z
    rwa [add_zero] at this
  have hB : ∀ z, z ∈ (sheets p θ γ (n + 1)).below ↔ z - d ∈ (sheets p θ γ 1).below :=
    fun z => mem_below_sheets p θ γ n 1 z
  refine ⟨fun v => l v + d, hl.add continuousOn_const, ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_, ?_⟩,
    s, hs1, t, τ, hτ, hb, fun v hv => ?_⟩
  · rw [hA]
    simpa using h0.1
  · rw [hB]
    simpa using h0.2
  · have hper : Complex.exp (l v + d) = Complex.exp (l v) := by
      have : d = (n : ℂ) * (2 * π * I) := by
        rw [hd]; simp only [fullTurn]; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper]
    exact (hs v hv).1
  · exact mem_closure_sub hA (hs v hv).2.1
  · exact mem_closure_sub hB (hs v hv).2.2
  · change l v + d = (sheets p θ γ (n + (i.val : ℤ))).pos (τ v)
    rw [he v hv, sheets_pos_add, hd]
    rfl

/-- A logarithmic lift of a curve about `w` gives its winding number about `w`. -/
theorem winds_of_explift (c : Curve) (w : ℂ) (N : ℤ) (W : unitInterval → ℂ) (hW : Continuous W)
    (he : ∀ u, c.rep u = pt (Complex.exp (W u) + w)) (hN : W 1 - W 0 = N * (fullTurn * I)) :
    c.winds w N := by
  rw [Lib.WindSwap.winds_iff]
  refine ⟨?_, fun u => ?_, fun u => (W u).im, Complex.continuous_im.comp hW, fun u => ?_, ?_⟩
  · have h1 : W 1 = W 0 + (N : ℂ) * (2 * π * I) := by
      have : (N : ℂ) * (2 * π * I) = N * (fullTurn * I) := by
        simp only [fullTurn]; push_cast; ring
      rw [this, ← hN]; ring
    rw [he, he, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [he]
    exact OnePoint.coe_ne_infty _
  · have hv : value (c.rep u) - w = Complex.exp (W u) := by
      rw [he]
      change Complex.exp (W u) + w - w = _
      ring
    rw [hv]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · have h := congrArg Complex.im hN
    simpa using h

/-- **Constancy of the ports.** If `a i + q i` does not depend on `i ≠ ζ` and the order is dense
without ends, then that constant is zero. -/
theorem port_eq_neg_cell {r : LeafOrder} (hr : strictDense r) (ζ : ℕ) (a q : ℕ → ℤ) (c : ℤ)
    (ha : ∀ i, i ≠ ζ → a i = 0 ∨ a i = -1) (hq : ∀ i, i ≠ ζ → q i = 0 ∨ q i = 1)
    (hb : ∀ i, i ≠ ζ → (r i ζ ↔ q i = 0)) (hc : ∀ i, i ≠ ζ → a i + q i = c) :
    ∀ i, i ≠ ζ → q i = -a i := by
  obtain ⟨hirr, htr, -, -, hends⟩ := hr
  obtain ⟨j, l, hj, hl⟩ := hends ζ
  have hjz : j ≠ ζ := by
    rintro rfl
    exact hirr _ hj
  have hlz : l ≠ ζ := by
    rintro rfl
    exact hirr _ hl
  have h1 : c = a j := by
    have := hc j hjz
    rw [(hb j hjz).1 hj] at this
    omega
  have h2 : c = a l + 1 := by
    have h0 : q l ≠ 0 := fun h => hirr ζ (htr _ _ _ hl ((hb l hlz).2 h))
    have h1 : q l = 1 := (hq l hlz).resolve_left h0
    have := hc l hlz
    omega
  intro i hi
  have := hc i hi
  rcases ha j hjz with h3 | h3 <;> rcases ha l hlz with h4 | h4 <;> omega

/-- Two disjoint open sets with the same union as two disjoint open sides, each of which has its
dense labels on the corresponding side, are the two sides. -/
theorem sides_of_dense {G₁ G₂ S₁ S₂ D : Set ℂ} (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂) (hd : Disjoint S₁ S₂)
    (hu : G₁ ∪ G₂ = S₁ ∪ S₂) (hD : Dense D) (h₁ : D ∩ G₁ ⊆ S₁) (h₂ : D ∩ G₂ ⊆ S₂) :
    G₁ = S₁ ∧ G₂ = S₂ := by
  have key : ∀ {G S T : Set ℂ}, IsOpen G → IsOpen T → Disjoint S T → G ⊆ S ∪ T →
      D ∩ G ⊆ S → G ⊆ S := by
    intro G S T hG hT hST hsub h x hx
    refine (hsub hx).resolve_right fun hxT => ?_
    obtain ⟨y, hy, hyD⟩ := hD.inter_open_nonempty _ (hG.inter hT) ⟨x, hx, hxT⟩
    exact Set.disjoint_left.1 hST (h ⟨hyD, hy.1⟩) hy.2
  have a1 : G₁ ⊆ S₁ := key hG₁ hS₂ hd (hu ▸ subset_union_left) h₁
  have a2 : G₂ ⊆ S₂ := key hG₂ hS₁ hd.symm
    (by rw [union_comm]; exact hu ▸ subset_union_right) h₂
  refine ⟨a1.antisymm fun x hx => ?_, a2.antisymm fun x hx => ?_⟩
  · have hx' : x ∈ G₁ ∪ G₂ := by rw [hu]; exact Or.inl hx
    exact hx'.resolve_right fun h => Set.disjoint_left.1 hd hx (a2 h)
  · have hx' : x ∈ G₁ ∪ G₂ := by rw [hu]; exact Or.inr hx
    exact hx'.resolve_left fun h => Set.disjoint_left.1 hd (a1 h) hx

end IGBlueprint.Lib.N34_4
