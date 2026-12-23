import IGBlueprint.Lib.N14_1FinTrcChnArcBas
import IGBlueprint.Lib.N14_1FinTrcChnArcClk

/-!
# The four cuts

`Cuts`: the parts of the two cuts `κ i` from the ray of each side `j` to the slit, read in the chart of the slit: `k i j` from `b i j` to `c i j`.
They are disjoint, on each bank they are nested in one of the two orders, and the order is the one of the feet along the slit (`Cuts.same`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not)

local notation "I" => unitInterval

structure Cuts (s : Side) (Z : SphereMap) (S : ℝ → Sph) (κ : Bool → ℝ → ℂ) (y₁ y₀ : Bool → ℝ) (u₁ : ℝ) (τ : Bool → Side → ℝ)
    (k : Bool → Side → ℝ → ℂ) (b c : Bool → Side → ℝ) : Prop where
  bas : Bas s Z S κ y₁ y₀ u₁
  least : ∀ i j, IsLeast {t ∈ I | pt (ori s j (κ i) t) ∈ S '' I} (τ i j)
  sct : ∀ i j, Sct j (k i j) (b i j) (c i j)
  val : ∀ i j, ∀ t ∈ I, Z (pt (k i j t)) = pt (ori s j (κ i) (τ i j * t))
  vb : ∀ i j, Z (realPt (b i j)) = realPt (orb s j (y₁ i) (y₀ i))

theorem Bas.cuts {s : Side} {Z : SphereMap} {S : ℝ → Sph} {κ : Bool → ℝ → ℂ} {y₁ y₀ : Bool → ℝ} {u₁ : ℝ} (h : Bas s Z S κ y₁ y₀ u₁)
    {τ : Bool → Side → ℝ} (hτ : ∀ i j, IsLeast {t ∈ I | pt (ori s j (κ i) t) ∈ S '' I} (τ i j)) : ∃ k b c, Cuts s Z S κ y₁ y₀ u₁ τ k b c := by
  choose k b c h1 h2 h3 using fun i j => h.cut (hτ i j)
  exact ⟨k, b, c, h, hτ, h1, h2, h3⟩

namespace Cuts
variable {s : Side} {Z : SphereMap} {S : ℝ → Sph} {κ : Bool → ℝ → ℂ} {y₁ y₀ : Bool → ℝ} {u₁ : ℝ} {τ : Bool → Side → ℝ}
  {k : Bool → Side → ℝ → ℂ} {b c : Bool → Side → ℝ}

theorem vc (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) : Z (realPt (c i j)) = pt (ori s j (κ i) (τ i j)) := by
  have := h.val i j 1 Bas.i1
  rwa [(h.sct i j).one, mul_one] at this

theorem mem (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) {t : ℝ} (ht : t ∈ I) : τ i j * t ∈ I ∧ (τ i j * t = τ i j → t = 1) := by
  obtain ⟨h1, h2⟩ := h.bas.first_in (h.least i j)
  exact ⟨⟨mul_nonneg h1.le ht.1, by nlinarith [ht.1, ht.2]⟩, fun e => mul_left_cancel₀ h1.ne' (e.trans (mul_one _).symm)⟩

/-- The foot is on the part of the slit inside the half plane. -/
theorem foot (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) : ∃ u ∈ Ico u₁ 1, Z (realPt (c i j)) = S u := by
  obtain ⟨u, hu, e⟩ := (h.least i j).1.2
  obtain ⟨t', ht', e2, -⟩ := ori_mem s j (κ i) (h.least i j).1.1
  rw [e2] at e
  refine ⟨u, ⟨?_, lt_of_le_of_ne hu.2 fun e1 => ?_⟩, by rw [h.vc, e2, e]⟩
  · by_contra h1
    exact h.bas.pre u ⟨hu.1, (not_le.1 h1).le⟩ i t' ht' e
  · obtain ⟨Q, -, -, q3, -, q5⟩ := h.bas.way
    exact q5 _ q3 i t' ht' (by rw [h.bas.slt.tip, ← e1, e])

theorem vb_free (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) : Z (realPt (b i j)) ∉ S '' I := by
  rw [h.vb]; exact h.bas.free i j (h.bas.orc i j).2.1 le_rfl

theorem lt (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i i' : Bool) (j : Side) : |c i j| < |b i' j| := by
  obtain ⟨u, hu, e⟩ := h.foot i j
  exact h.bas.slt.slit_lt (h.sct i j).inn (h.sct i' j).out (by rw [e]; exact ⟨u, ⟨h.bas.mem.1.trans hu.1, hu.2.le⟩, rfl⟩) (h.vb_free i' j)

theorem dis (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j j' : Side) : Disjoint (k i j '' I) (k (!i) j' '' I) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have h1 := h.val i j t ht
  rw [← e, h.val (!i) j' t' ht'] at h1
  obtain ⟨r, hr, e1, -⟩ := ori_mem s j (κ i) (h.mem i j ht).1
  obtain ⟨r', hr', e2, -⟩ := ori_mem s j' (κ (!i)) (h.mem (!i) j' ht').1
  rw [e1, e2] at h1
  exact disjoint_left.1 (h.bas.dis i) ⟨r, hr, rfl⟩ ⟨r', hr', OnePoint.coe_injective h1⟩

/-- The two parts of one cut. -/
theorem dis' (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) : Disjoint (k i s '' I) (k i s.opp '' I) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have h1 := h.val i s t ht
  rw [← e, h.val i s.opp t' ht', ori_self, ori_opp] at h1
  obtain ⟨m1, m2⟩ := h.mem i s ht
  obtain ⟨m3, m4⟩ := h.mem i s.opp ht'
  have h2 := (h.bas.cx i).inj ⟨by linarith [m3.2], by linarith [m3.1]⟩ m1 (OnePoint.coe_injective h1)
  -- the first point from one side is before the first point from the other side
  have h3 : τ i s ≤ 1 - τ i s.opp := by
    have h4 := (h.least i s.opp).1
    rw [ori_opp] at h4
    exact (h.least i s).2 ⟨⟨by linarith [h4.1.2], by linarith [h4.1.1]⟩, by rw [ori_self]; exact h4.2⟩
  have p1 := h.bas.first_in (h.least i s)
  have p2 := h.bas.first_in (h.least i s.opp)
  have h5 : τ i s * t = τ i s := le_antisymm (by nlinarith [p1.1, ht.2]) (by nlinarith [p2.1, ht'.2])
  have h6 : τ i s.opp * t' = τ i s.opp := le_antisymm (by nlinarith [p2.1, ht'.2]) (by nlinarith [p1.1, ht.2])
  rw [m2 h5, m4 h6, (h.sct i s).one, (h.sct i s.opp).one] at e
  have h7 := N14_1FinTrcFwd.ray_mul (h.sct i s).inn (h.sct i s.opp).inn
  rw [Complex.ofReal_injective e] at h7
  nlinarith [mul_self_nonneg (c i s)]

theorem ne (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) : |c i j| ≠ |c (!i) j| := fun e => by
  have e1 := ray_abs (h.sct i j).inn (h.sct (!i) j).inn e
  exact disjoint_left.1 (h.dis i j j) ⟨1, Bas.i1, (h.sct i j).one⟩ ⟨1, Bas.i1, by rw [(h.sct (!i) j).one, e1]⟩

theorem nested (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) {i : Bool} {j : Side} (hc : |c i j| < |c (!i) j|) : |b (!i) j| < |b i j| :=
  sct_nested (h.sct i j) (h.sct (!i) j) (h.dis i j j) hc (h.lt (!i) i j)

/-- Up to a foot the bank goes to the slit. -/
theorem high (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) {x : ℝ} (hx : x ∈ j.ray) (hle : |x| ≤ |c i j|) :
    ∃ u ∈ Ico u₁ 1, Z (realPt x) = S u := by
  obtain ⟨u, hu, e⟩ := h.foot i j
  obtain ⟨v, hv, e'⟩ := h.bas.slt.ord j _ x (h.sct i j).inn hx hle u ⟨h.bas.mem.1.trans hu.1, hu.2.le⟩ e
  refine ⟨v, ⟨hu.1.trans hv.1, lt_of_le_of_ne hv.2 fun e1 => ?_⟩, e'⟩
  exact h.bas.slt.uniq j x hx (by rw [e', e1, h.bas.slt.tip])

/-- Beyond an outer end the bank goes to the free points beyond. -/
theorem low (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) {x : ℝ} (hx : x ∈ j.ray) (hle : |b i j| ≤ |x|) :
    ∃ y ∈ j.ray, Z (realPt x) = realPt y ∧ realPt y ∉ S '' I ∧ |orb s j (y₁ i) (y₀ i)| ≤ |y| ∧ (|b i j| < |x| → |orb s j (y₁ i) (y₀ i)| < |y|) := by
  have hf := h.vb_free i j
  rw [h.vb] at hf
  rcases hle.eq_or_lt with e | hl
  · rw [← ray_abs (h.sct i j).out hx e]
    exact ⟨_, (h.bas.orc i j).2.1, h.vb i j, hf, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨y, h1, h2, h3, h4⟩ := h.bas.slt.mono j _ x (h.sct i j).out hx hl _ (h.vb i j) hf
    exact ⟨y, h1, h2, h3, h4.le, fun _ => h4⟩

/-- All free points beyond are reached. -/
theorem reach (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (i : Bool) (j : Side) {y : ℝ} (hy : y ∈ j.ray) (hl : |orb s j (y₁ i) (y₀ i)| < |y|) :
    ∃ x ∈ j.ray, |b i j| < |x| ∧ Z (realPt x) = realPt y ∧ realPt y ∉ S '' I := by
  obtain ⟨x, hx, e⟩ := h.bas.slt.att j y hy fun y' hy' hle => h.bas.free i j hy' (hl.le.trans hle)
  have hf := h.vb_free i j
  rw [h.vb] at hf
  have hn := h.bas.free i j hy hl.le
  exact ⟨x, hx, (h.bas.slt.free_iff (h.sct i j).out hx (h.vb i j) hf e hn).2 hl, e, hn⟩

variable {Z' : SphereMap} {S' : ℝ → Sph} {κ' : Bool → ℝ → ℂ} {y₁' y₀' : Bool → ℝ} {u₁' : ℝ} {k' : Bool → Side → ℝ → ℂ} {b' c' : Bool → Side → ℝ}
  {F F' : SphereMap}

/-- The feet are the same points of the plane. -/
theorem feet (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (h' : Cuts s Z' S' κ' y₁' y₀' u₁' τ k' b' c') (hκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) = F' (pt (κ' i t)))
    (i : Bool) (j : Side) : F' (Z' (realPt (c' i j))) = F (Z (realPt (c i j))) := by
  obtain ⟨t', ht', e2, e3⟩ := ori_mem s j (κ i) (h.least i j).1.1
  obtain ⟨t'', ht'', e4, e5⟩ := ori_mem s j (κ' i) (h.least i j).1.1
  rw [h.vc, h'.vc, e2, e4, e5, ← e3, hκ i t' ht']

/-- **The order of the feet does not depend on the chart.** -/
theorem same (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (h' : Cuts s Z' S' κ' y₁' y₀' u₁' τ k' b' c') (hκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) = F' (pt (κ' i t)))
    (hA : SameArc (F ∘ S) (F' ∘ S') u₁ u₁') {i i' : Bool} {j : Side} (hl : |c i j| < |c i' j|) : |c' i j| < |c' i' j| := by
  obtain ⟨u, hu, e⟩ := h.foot i j
  obtain ⟨v, hv, f⟩ := h.foot i' j
  obtain ⟨u', hu', e'⟩ := h'.foot i j
  obtain ⟨v', hv', f'⟩ := h'.foot i' j
  have a1 := feet h h' hκ i j
  have a2 := feet h h' hκ i' j
  rw [e, e'] at a1
  rw [f, f'] at a2
  have m : ∀ {u}, u ∈ Ico u₁ 1 → u ∈ I := fun hu => ⟨h.bas.mem.1.trans hu.1, hu.2.le⟩
  have m' : ∀ {u}, u ∈ Ico u₁' 1 → u ∈ I := fun hu => ⟨h'.bas.mem.1.trans hu.1, hu.2.le⟩
  refine (h'.bas.slt.slit_iff (h'.sct i j).inn (h'.sct i' j).inn (m' hu') (m' hv') e' f').2 ?_
  exact hA.ord v (Ico_subset_Icc_self hv) u (Ico_subset_Icc_self hu) v' (Ico_subset_Icc_self hv') u' (Ico_subset_Icc_self hu') a2 a1
    ((h.bas.slt.slit_iff (h.sct i j).inn (h.sct i' j).inn (m hu) (m hv) e f).1 hl)

/-- **The bank of the crossing** is the same up to a foot. -/
theorem bank_in (h : Cuts s Z S κ y₁ y₀ u₁ τ k b c) (h' : Cuts s Z' S' κ' y₁' y₀' u₁' τ k' b' c') (hκ : ∀ i, ∀ t ∈ I, F (pt (κ i t)) = F' (pt (κ' i t)))
    (hA : SameArc (F ∘ S) (F' ∘ S') u₁ u₁') {i : Bool} {j : Side} {x : ℝ} (hx : x ∈ j.ray) (hl : |x| < |c i j|) :
    ∃ x' ∈ j.ray, |x'| < |c' i j| ∧ F' (Z' (realPt x')) = F (Z (realPt x)) := by
  obtain ⟨u, hu, e⟩ := h.foot i j
  obtain ⟨v, hv, f⟩ := h.high i j hx hl.le
  obtain ⟨u', hu', e'⟩ := h'.foot i j
  have a1 := feet h h' hκ i j
  rw [e, e'] at a1
  have m : ∀ {u}, u ∈ Ico u₁ 1 → u ∈ I := fun hu => ⟨h.bas.mem.1.trans hu.1, hu.2.le⟩
  have m' : ∀ {u}, u ∈ Ico u₁' 1 → u ∈ I := fun hu => ⟨h'.bas.mem.1.trans hu.1, hu.2.le⟩
  have huv := (h.bas.slt.slit_iff hx (h.sct i j).inn (m hv) (m hu) f e).1 hl
  obtain ⟨v', hv', f'⟩ := hA.pts v (Ico_subset_Icc_self hv)
  have h1 := hA.ord u (Ico_subset_Icc_self hu) v (Ico_subset_Icc_self hv) u' (Ico_subset_Icc_self hu') v' hv' a1 f' huv
  have h2 : v' < 1 := by
    obtain ⟨w', hw', f2⟩ := hA.pts 1 ⟨h.bas.mem.2, le_rfl⟩
    exact (hA.ord v (Ico_subset_Icc_self hv) 1 ⟨h.bas.mem.2, le_rfl⟩ v' hv' w' hw' f' f2 hv.2).trans_le hw'.2
  obtain ⟨x', hx', -, g⟩ := h'.bas.slt.att' (h'.sct i j).inn (m' hu') e' ⟨h1.le, h2⟩
  refine ⟨x', hx', (h'.bas.slt.slit_iff hx' (h'.sct i j).inn (m' ⟨hv'.1, h2⟩) (m' hu') g e').2 h1, ?_⟩
  rw [g, f]; exact f'

end Cuts

end IGBlueprint.Lib.N14_1FinTrc
