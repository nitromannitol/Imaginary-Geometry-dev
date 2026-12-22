import IGBlueprint.Lib.N47_2FinLawWrd
import IGBlueprint.Lib.N47_2FinWalWrd

/-!
# Node 47.2, step `LawStep`: the word of a cell exists

`Site`: the almost sure properties of the two walks. `exists_word`: **the data in the chart of a cell are those of a legal filling word**,
with marks at all changes. `same_outer`: the word is determined by the cell, up to marks of weight zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib

/-- **The two walks with the data on the line.** -/
structure Site (K : ℝ) (b : Steps) (L R c₀ : Curve) (OL OR : Set ℂ) (A : Side → Set (Set ℝ)) : Prop where
  valid : b.valid
  front : frontierOrder L R c₀
  arcs : ∀ s : Side, Arcs (s.select L R).finiteTrace (s.select OL OR) (A s)
  side : ∀ s : Side, ∀ a ∈ A s, ∀ x ∈ a, 0 ≤ s.sign * x
  low : ∀ s : Side, ∀ x ∈ s.ray, x ∉ b.changes → -(lam K * (crit K + 3)) < s.sign * b.value x
  high : ∀ s : Side, ∀ q : ℚ, (q : ℝ) ∈ s.ray → (q : ℝ) ∉ b.changes → ((q : ℝ) : ℂ) ∈ (s.select L R).finiteTrace →
    s.sign * b.value q ≤ -lam K

variable {K : ℝ} {b bC : Steps} {L R c₀ : Curve} {OL OR : Set ℂ} {A : Side → Set (Set ℝ)} {sp : SphereMap} {g : ℂ → ℂ}

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- The outward data of a word at an unmarked point. -/
theorem outer_of_cum (hK : 0 < K) {v : Word} (hv : v.ordered) {s : Side} {t : ℝ} (ht : t ∈ s.ray) (hm : t ∉ (v.outerSteps K).changes) {a : ℝ}
    (hc : v.cum s.opp |t|⁻¹ = crit K + 1 + s.sign * a / lam K) : (v.outerSteps K).value t = a := by
  have hl : 0 < lam K := N17_1Fin.lam_pos hK
  have h1 := N47_2Fin.outer_value (K := K) hv ht hm
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK
  rw [hc, h2] at h1
  have h3 : s.sign * (v.outerSteps K).value t = s.sign * a := by rw [h1]; field_simp; ring
  calc _ = s.sign * (s.sign * (v.outerSteps K).value t) := by rw [← mul_assoc, sign_sq, one_mul]
    _ = _ := by rw [h3, ← mul_assoc, sign_sq, one_mul]

/-- The word of the data `bC`, read at an unmarked point. -/
theorem inner_cum (hK : 0 < K) (hb : bC.valid) {s : Side} {t : ℝ} (ht : t ∈ s.ray) (hm : -t⁻¹ ∉ (N19_1Cor.retS K bC).changes) :
    (bC.innerWord K).cum s.opp |t|⁻¹ = crit K + 1 + s.sign * bC.value t / lam K := by
  have ht' : 0 < s.sign * t := ht
  have h0 : t ≠ 0 := fun h => by rw [h, mul_zero] at ht'; exact lt_irrefl _ ht'
  have e1 : s.opp.sign * |t|⁻¹ = -t⁻¹ := by
    cases s
    · have : t < 0 := by
        have : 0 < (-1 : ℝ) * t := ht
        linarith
      show 1 * |t|⁻¹ = _
      rw [abs_of_neg this, one_mul, inv_neg]
    · have : 0 < t := by
        have : 0 < (1 : ℝ) * t := ht
        linarith
      show -1 * |t|⁻¹ = _
      rw [abs_of_pos this]; ring
  have h1 := N19_1Cor.read_at hK hb s.opp (inv_pos.2 (abs_pos.2 h0)) (by rw [e1]; exact hm)
  rw [e1, show -(-t⁻¹)⁻¹ = t by rw [inv_neg, inv_inv, neg_neg]] at h1
  rw [N47_2Fin.Wal.inner_eq]
  refine Eq.trans h1 ?_
  have : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  rw [this]; ring

/-- **The bounds of a filling word** for the data in the chart of a cell. -/
theorem Site.bounds (hS : Site K b L R c₀ OL OR A) (hK : 4 < K) (hG : Geom L R sp g) (hD : Dat K b OL OR g bC) {J : Finset ℝ}
    (hJ : ∀ s : Side, ∀ p q : ℝ, p < q → Icc p q ⊆ s.ray → Disjoint (Icc p q) (J : Set ℝ) →
      (∀ x ∈ Icc p q, (g x).im = 0 ∧ (g x).re ∉ b.changes ∧ bC.value x = b.value (g x).re ∧ 0 ≤ s.sign * (g x).re) ∨
      ((∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ∃ x ∈ Ioo p' q', 0 < (g x).im) ∧ ∀ x ∈ Icc p q, bC.value x = -s.sign * lam K))
    (s : Side) {x : ℝ} (hx : x ∈ s.ray) (hxJ : x ∉ J) :
    -(lam K * (crit K + 3)) < s.sign * bC.value x ∧ s.sign * bC.value x ≤ -lam K := by
  have hl : 0 < lam K := N17_1Fin.lam_pos (by linarith)
  have hc : -2 < crit K := by unfold crit; linarith
  have hop : IsOpen (s.ray ∩ (J : Set ℝ)ᶜ) := by
    refine IsOpen.inter ?_ J.finite_toSet.isClosed.isOpen_compl
    exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop x ⟨hx, hxJ⟩
  have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ s.ray ∩ (J : Set ℝ)ᶜ := fun y hy => hb (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hxI : x ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  rcases hJ s (x - ε / 2) (x + ε / 2) (by linarith) (fun y hy => (hsub hy).1) (disjoint_left.2 fun y hy => (hsub hy).2) with h1 | ⟨-, h1⟩
  · -- a rational point of the line near the image
    have hgr : Continuous fun x : ℝ => (g x).re := Complex.continuous_re.comp (hG.gcont.comp_continuous Complex.continuous_ofReal real_cl)
    have hre : ∀ y ∈ Icc (x - ε / 2) (x + ε / 2), g y = ((g y).re : ℝ) := fun y hy => Complex.ext rfl (by simp [(h1 y hy).1])
    have hI2 : IsPreconnected ((fun x : ℝ => (g x).re) '' Icc (x - ε / 2) (x + ε / 2)) := isPreconnected_Icc.image _ hgr.continuousOn
    have hp : x - ε / 2 ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨le_rfl, by linarith⟩
    have hq : x + ε / 2 ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, le_rfl⟩
    have hne : (g (x - ε / 2 : ℝ)).re ≠ (g (x + ε / 2 : ℝ)).re := fun e => by
      have h2 := Complex.ofReal_injective (hG.ginj (real_cl (x - ε / 2)) (real_cl (x + ε / 2)) (by rw [hre _ hp, hre _ hq, e]))
      linarith
    have hrat : ∀ u v : ℝ, u < v → u ∈ (fun x : ℝ => (g x).re) '' Icc (x - ε / 2) (x + ε / 2) →
        v ∈ (fun x : ℝ => (g x).re) '' Icc (x - ε / 2) (x + ε / 2) →
        ∃ q : ℚ, (q : ℝ) ≠ 0 ∧ (q : ℝ) ∈ (fun x : ℝ => (g x).re) '' Icc (x - ε / 2) (x + ε / 2) := fun u v huv hu hv => by
      obtain ⟨q₁, h2, h3⟩ := exists_rat_btwn huv
      obtain ⟨q₂, h4, h5⟩ := exists_rat_btwn h3
      by_cases h0 : (q₁ : ℝ) = 0
      · exact ⟨q₂, by rw [h0] at h4; exact h4.ne', hI2.ordConnected.out hu hv ⟨(h2.trans h4).le, h5.le⟩⟩
      · exact ⟨q₁, h0, hI2.ordConnected.out hu hv ⟨h2.le, h3.le⟩⟩
    obtain ⟨q, hq0, y, hy, e⟩ : ∃ q : ℚ, (q : ℝ) ≠ 0 ∧ (q : ℝ) ∈ (fun x : ℝ => (g x).re) '' Icc (x - ε / 2) (x + ε / 2) := by
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact hrat _ _ h2 (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      · exact hrat _ _ h2 (mem_image_of_mem _ hq) (mem_image_of_mem _ hp)
    have e' : (g y).re = q := e
    obtain ⟨-, h3, h4, h5⟩ := h1 y hy
    have hconst : bC.value x = bC.value y := by
      have h6 := valid_const hS.valid hI2 (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩ h3; exact (h1 z hz).2.1 h3)) _ (mem_image_of_mem _ hxI) _
        (mem_image_of_mem _ hy)
      rw [(h1 x hxI).2.2.1, h4]; exact h6
    rw [e'] at h3 h4 h5
    have hqs : (q : ℝ) ∈ s.ray := by
      refine lt_of_le_of_ne h5 fun h6 => ?_
      rcases mul_eq_zero.1 h6.symm with h7 | h7
      · cases s <;> simp [Side.sign] at h7
      · exact hq0 h7
    rw [hconst, h4]
    refine ⟨hS.low s q hqs h3, hS.high s q hqs h3 ?_⟩
    rw [← e', ← hre y hy]
    exact hG.mem_wall s (le_of_lt (hsub hy).1)
  · rw [h1 x hxI, show s.sign * (-s.sign * lam K) = -(s.sign * s.sign) * lam K by ring, sign_sq]
    exact ⟨by nlinarith, by linarith⟩

/-- The inward word of the data of a cell is filling. -/
theorem Site.fill (hS : Site K b L R c₀ OL OR A) (hK : 4 < K) (hG : Geom L R sp g) (hD : Dat K b OL OR g bC) :
    (bC.innerWord K).filling K := by
  have hK0 : 0 < K := by linarith
  obtain ⟨J, hJ0, hJ⟩ := hG.split hS.front hS.valid hS.arcs hS.side hD
  have hbd := fun s x (hx : x ∈ Side.ray s) (hxJ : x ∉ J) => hS.bounds hK hG hD hJ s hx hxJ
  rw [N47_2Fin.Wal.inner_eq]
  refine N19_1Cor.fill_of_bounds hK0 hD.valid J.finite_toSet (fun ξ hξ hn => ?_) fun ξ hξ hn => ?_
  · have h1 := hbd .left ξ (by show 0 < (-1 : ℝ) * ξ; linarith) hn
    have h2 : Side.left.sign = -1 := rfl
    rw [h2] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · have h1 := hbd .right ξ (by show 0 < (1 : ℝ) * ξ; linarith) hn
    have h2 : Side.right.sign = 1 := rfl
    rw [h2, one_mul] at h1
    exact h1

/-- **The word of a cell.** -/
theorem Site.exists_word (hS : Site K b L R c₀ OL OR A) (hK : 4 < K) (hG : Geom L R sp g) (hD : Dat K b OL OR g bC) :
    ∃ v : Word, v.legal ∧ (∀ s r, 0 ≤ r → v.cum s r ≤ crit K) ∧ (∀ x ∉ (v.outerSteps K).changes, x ≠ 0 → (v.outerSteps K).value x = bC.value x) ∧
      ∀ c : Cod, (∀ z ∈ closure H, c.f z = g z) → c.v = v → WordOK K b c := by
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  obtain ⟨J, hJ0, hJ⟩ := hG.split hS.front hS.valid hS.arcs hS.side hD
  have hfill := hS.fill hK hG hD
  -- marks at all changes
  obtain ⟨v, hv, hcum, hF, hbr⟩ := exists_marks (bC.innerWord K) hfill.1.1
    ((insert 0 J).image (fun x => -x⁻¹) ∪ (N19_1Cor.retS K bC).changes)
  have hch : ∀ x, x ∉ (v.outerSteps K).changes → x ≠ 0 → x ∉ J ∧ -x⁻¹ ∉ (N19_1Cor.retS K bC).changes := fun x hx h0 => by
    have h1 : ∀ y, y ∈ v.breaks → -y⁻¹ ∈ (v.outerSteps K).changes := fun y hy => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
    refine ⟨fun h2 => hx ?_, fun h2 => hx ?_⟩
    · have h3 := h1 (-x⁻¹) (hF (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem h2))))
      rwa [inv_neg, inv_inv, neg_neg] at h3
    · have h3 := h1 (-x⁻¹) (hF (Finset.mem_union_right _ h2))
      rwa [inv_neg, inv_inv, neg_neg] at h3
  have hval : ∀ x ∉ (v.outerSteps K).changes, x ≠ 0 → (v.outerSteps K).value x = bC.value x := fun x hx h0 => by
    obtain ⟨h1, h2⟩ := hch x hx h0
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne h0 with h2 | h2
      · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
      · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩
    exact outer_of_cum hK0 hv hs hx (by rw [hcum]; exact inner_cum hK0 hD.valid hs h2)
  refine ⟨v, ⟨hv, fun s r hr => by rw [hcum]; exact hfill.1.2 s r hr⟩, fun s r hr => by rw [hcum]; exact hfill.2 s r hr, hval, ?_⟩
  rintro c hcf hcv s p q hpq hray hd
  rw [hcv] at hd ⊢
  have h0 : ∀ x ∈ Icc p q, x ≠ 0 := fun x hx h => by
    have h1 : 0 < s.sign * x := hray hx
    rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  have hv' : ∀ x ∈ Icc p q, (v.outerSteps K).value x = bC.value x := fun x hx => hval x (disjoint_left.1 hd hx) (h0 x hx)
  rcases hJ s p q hpq hray (disjoint_left.2 fun x hx => (hch x (disjoint_left.1 hd hx) (h0 x hx)).1) with h1 | ⟨h1, h2⟩
  · refine Or.inl fun x hx => ?_
    rw [hcf _ (real_cl x), hv' x hx]
    exact ⟨(h1 x hx).1, (h1 x hx).2.1, (h1 x hx).2.2.1⟩
  · refine Or.inr ⟨fun p' q' a1 a2 a3 => ?_, fun x hx => by rw [hv' x hx]; exact h2 x hx⟩
    obtain ⟨x, hx, hi⟩ := h1 p' q' a1 a2 a3
    exact ⟨x, hx, by rw [hcf _ (real_cl x)]; exact hi⟩

/-- **The outward data of a code are those of the cell**, off finitely many points. -/
theorem Site.outer_same (hS : Site K b L R c₀ OL OR A) (hG : Geom L R sp g) (hD : Dat K b OL OR g bC) {c : Cod} {β : ℝ} (hβ : 0 < β)
    (hgc : ∀ z ∈ closure H, g z = c.f (β * z)) (hw : WordOK K b c) {x : ℝ} (h0 : x ≠ 0) (hx : x ∉ bC.changes)
    (hxv : β * x ∉ (c.v.outerSteps K).changes) : (c.v.outerSteps K).value (β * x) = bC.value x := by
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases lt_or_gt_of_ne h0 with h2 | h2
    · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
    · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩
  have hop : IsOpen (s.ray ∩ ((bC.changes : Set ℝ)ᶜ ∩ (fun y => β * y) ⁻¹' ((c.v.outerSteps K).changes : Set ℝ)ᶜ)) := by
    refine IsOpen.inter ?_ (bC.changes.finite_toSet.isClosed.isOpen_compl.inter
      ((Finset.finite_toSet _).isClosed.isOpen_compl.preimage (continuous_const.mul continuous_id)))
    exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop x ⟨hs, hx, hxv⟩
  have hsub : ∀ y ∈ Icc (x - ε / 2) (x + ε / 2), y ∈ s.ray ∧ y ∉ bC.changes ∧ β * y ∉ (c.v.outerSteps K).changes := fun y hy => hb (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hxI : x ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  have hdiv : ∀ y ∈ Icc (β * (x - ε / 2)) (β * (x + ε / 2)), y / β ∈ Icc (x - ε / 2) (x + ε / 2) := fun y hy =>
    ⟨(le_div_iff₀ hβ).2 (by linarith [hy.1]), (div_le_iff₀ hβ).2 (by linarith [hy.2])⟩
  have hmul : ∀ y ∈ Icc (x - ε / 2) (x + ε / 2), β * y ∈ Icc (β * (x - ε / 2)) (β * (x + ε / 2)) := fun y hy =>
    ⟨mul_le_mul_of_nonneg_left hy.1 hβ.le, mul_le_mul_of_nonneg_left hy.2 hβ.le⟩
  have hbc : ∀ y, β * (y / β) = y := fun y => mul_div_cancel₀ _ hβ.ne'
  have hgy : ∀ y : ℝ, c.f ((β * y : ℝ) : ℂ) = g y := fun y => by rw [hgc _ (real_cl y), Complex.ofReal_mul]
  have hcC := valid_const hD.valid isPreconnected_Icc (disjoint_left.2 fun y hy => (hsub y hy).2.1)
  have hd : Disjoint (Icc (β * (x - ε / 2)) (β * (x + ε / 2))) ((c.v.outerSteps K).changes : Set ℝ) := disjoint_left.2 fun y hy h1 => by
    have h2 := (hsub _ (hdiv y hy)).2.2
    rw [hbc] at h2
    exact h2 h1
  have hcV := valid_const (N47_2Fin.outerSteps_valid K c.v) isPreconnected_Icc hd
  have hray : Icc (β * (x - ε / 2)) (β * (x + ε / 2)) ⊆ s.ray := fun y hy => by
    have h1 : 0 < s.sign * (y / β) := (hsub _ (hdiv y hy)).1
    have h2 := mul_pos hβ h1
    show 0 < s.sign * y
    calc 0 < β * (s.sign * (y / β)) := h2
      _ = s.sign * (β * (y / β)) := by ring
      _ = _ := by rw [hbc]
  rcases hw s _ _ (mul_lt_mul_of_pos_left (show x - ε / 2 < x + ε / 2 by linarith) hβ) hray hd with h1 | ⟨h1, h2⟩
  · obtain ⟨y, hy, hyO, -⟩ := hG.thin (hS.arcs s) (show x - ε / 2 < x + ε / 2 by linarith) fun y hy => by
      rw [← hgy]; exact (h1 _ (hmul y (Ioo_subset_Icc_self hy))).1
    have hy' := Ioo_subset_Icc_self hy
    rw [hcV _ (hmul x hxI) _ (hmul y hy'), (h1 _ (hmul y hy')).2.2, hgy, hcC x hxI y hy']
    exact ((hD.val s y (hsub y hy').1 (hsub y hy').2.1).2 hyO).symm
  · obtain ⟨y, hy, hi⟩ := h1 _ _ le_rfl (mul_lt_mul_of_pos_left (show x - ε / 2 < x + ε / 2 by linarith) hβ) le_rfl
    have hy' := hdiv y (Ioo_subset_Icc_self hy)
    rw [h2 _ (hmul x hxI), hcC x hxI _ hy']
    have hi' : 0 < (g ((y / β : ℝ) : ℂ)).im := by rw [← hgy, hbc]; exact hi
    exact ((hD.val s _ (hsub _ hy').1 (hsub _ hy').2.1).1 ((hS.arcs s).up _ (hG.mem_wall s (le_of_lt (hsub _ hy').1)) hi')).symm

end IGBlueprint.Lib.N47_2FinLaw
