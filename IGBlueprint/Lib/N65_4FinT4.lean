import IGBlueprint.Lib.N65_4FinT1
import IGBlueprint.Lib.N67_1FinTsa
import IGBlueprint.Lib.N59_1FinRst

/-!
# Node 65.4: a common landing on one side

`free_flat`: near the tip of two charts with a common landing point there are free points where the arguments agree. `same_side`: two walks in fields which agree near
`y`, which land together at `y` on the same side of their roots, have the same angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (LocalRead isOpen_uh)
open IGBlueprint.Lib.N67_1Fin (bank_point read_side opp_ray)
open QuantumZipper (Hbar)

variable {A B S S' : Curve} {a b t v y r r' ρ k : ℝ} {σ : Side} {gA gB : HField} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

/-- The closed sets of two walks with a common piece agree near `y`. -/
theorem seen_same (ha : a ∈ Ico (0 : ℝ) t) (ht : t ≤ 1) (hb : b ∈ Ico (0 : ℝ) v) (hv : v ≤ 1) (h : A.part a t = B.part b v)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ pt z ∉ S'.trace ∧ pt z ∉ B.run '' Icc 0 b) :
    ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen S A t ↔ z ∈ seen S' B v := by
  intro z hz
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hfar z hz
  rw [seen_iff (ha.1.trans ha.2.le) ht, seen_iff (hb.1.trans hb.2.le) hv]
  have h1 := arc_image ha.1 ha.2.le ht hb.1 hb.2.le hv h
  rw [← Icc_union_Icc_eq_Icc ha.1 ha.2.le, ← Icc_union_Icc_eq_Icc hb.1 hb.2.le, image_union, image_union, h1]
  constructor
  · rintro (h2 | h2 | h2)
    · exact absurd h2 n1
    · exact absurd h2 n2
    · exact Or.inr (Or.inr h2)
  · rintro (h2 | h2 | h2)
    · exact absurd h2 n3
    · exact absurd h2 n4
    · exact Or.inr (Or.inr h2)

/-- **The same side.** -/
theorem same_side {a₁ b₁ : ℝ} {O : Set ℂ} (hOo : IsOpen O) (hsame : Same O gA gB) (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1)
    (ha : a ∈ Ico (0 : ℝ) t) (hb : b ∈ Ico (0 : ℝ) v) (h : A.part a t = B.part b v) (hop : ∀ s ∈ Ioo a t, A.run s ∈ half) (hy : A.run t = realPt y)
    (hρ : 0 < ρ) (hρO : ball (y : ℂ) ρ ⊆ O)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ pt z ∉ S'.trace ∧ pt z ∉ B.run '' Icc 0 b)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r) ∧ 0 < σ.sign * (w - r')) (tA : Tip r σ (seen S A t) y fA θA)
    (cA : ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k (shift gA a₁) r σ S A a t u fA θA h η Φ ϕ Z Y) (tB : Tip r' σ (seen S' B v) y fB θB)
    (cB : ∀ t₀ < v, ∃ u ∈ Ioo b v, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k (shift gB b₁) r' σ S' B b v u fB θB h η Φ ϕ Z Y) : a₁ = b₁ := by
  have hx : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have hT := seen_same ha ht hb hv h hfar
  have hrB : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r') := fun w hw => (hside w hw).2
  have hpole : ∀ s ∈ Ioc a t, A.run s ≠ pole := fun s hs => by
    rcases hs.2.eq_or_lt with e | e
    · rw [e, hy]; exact OnePoint.coe_ne_infty _
    · exact (N67_1Fin.half_ne (hop s ⟨hs.1, e⟩)).1
  have himg : A.run '' Icc a t = B.run '' Icc b v := arc_image ha.1 ha.2.le ht hb.1 hb.2.le hv h
  have hpole' : ∀ s ∈ Ioc b v, B.run s ≠ pole := fun s hs => by
    obtain ⟨c, hc, h1⟩ : B.run s ∈ A.run '' Icc a t := himg ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2⟩
    rw [← h1]
    refine hpole c ⟨lt_of_le_of_ne hc.1 fun h2 => ?_, hc.2⟩
    rw [← h2, (arc_run h).1] at h1
    exact hs.1.ne (hB ⟨hb.1, hb.2.le.trans hv⟩ ⟨hb.1.trans hs.1.le, hs.2.trans hv⟩ h1)
  set U := zone fA y ρ with hU
  have hO : Over fA fB U := over_zone tA tB hx hT
  set P := trans fA fB with hP
  have hP0 : P 0 = 0 := trans_zero tA tB hx hT hrB
  have h0U : ((0 : ℝ) : ℂ) ∈ U := by rw [Complex.ofReal_zero]; exact zone_zero (by rw [tA.tip]; exact hx)
  -- no turn at the tip
  obtain ⟨n, -, ⟨V, hV, hlim⟩, -⟩ := trans_turn tA.plate tB.plate hO h0U
  obtain ⟨δ, hδ, hb₀⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hO.isOpen.mem_nhds h0U))
  have hbr : ∀ x : ℝ, |x| < δ → (x : ℂ) ∈ V ∩ U := fun x hx => hb₀ (by rw [N67_1Fin.ball_real, sub_zero]; exact hx)
  have nz : ∀ {w : ℝ}, w ∈ σ.ray → w ≠ 0 := fun {w} h1 h2 => by
    rw [h2] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
  have hn0 : (n : ℝ) * (2 * π) = 0 := by
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = σ.sign * (δ / 2) := ⟨_, rfl⟩
    have hwr : w ∈ σ.ray := hw ▸ ray_of σ (half_pos hδ)
    obtain ⟨hwV, hwU⟩ := hbr w (by rw [hw, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul, abs_of_pos (half_pos hδ)]; linarith)
    obtain ⟨h2, h3⟩ := trans_ray tA tB hx hT hrB hwr hwU
    have := neBot_real w
    exact tendsto_nhds_unique (hlim w hwV) (flat_both tA.toSlit tB.toSlit hO hwU h2 (tA.free w hwr) (tB.free _ h3))
  -- a point on the bank side
  obtain ⟨x, hx1, hx2, s, hs, hxs⟩ := bank_point ha.2.le ha.1 ht hy tA (fun z hz => (hfar z hz).1) (fun w hw => (hside w hw).1) hδ
    fun x hx => zone_up (hbr x hx).2 (real_mem x)
  obtain ⟨hxV, hxU⟩ := hbr x hx2
  have hPx : P x = ((P x).re : ℂ) := real_of (trans_real tA.plate tB.plate hO hxU)
  have hPe : fB ((P x).re : ℝ) = fA x := by rw [← hPx]; exact trans_eq tA.plate tB.plate hO hxU (real_mem x)
  obtain ⟨s', hs', hss, -, hsa⟩ := arc_cut hB hA hb.1 hb.2 hv ha.1 ha.2 ht h.symm (c := s) ⟨hs.1.le, hs.2⟩
  replace hs' : s' ∈ Ioo b v := ⟨(hsa hs.1).1, hs'.2⟩
  have hneg : σ.sign * (P x).re < 0 := by
    have hbU : ball ((0 : ℝ) : ℂ) δ ⊆ U := fun z hz => (hb₀ hz).2
    have h1 := trans_mono tA.plate tB.plate hO hbU
    have h2 : (trans fA fB ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero]; show (P 0).re = 0; rw [hP0, Complex.zero_re]
    obtain ⟨h4, h5⟩ := abs_lt.1 hx2
    have hm0 : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hmx : x ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    cases σ <;> simp only [Side.sign] at hx1 ⊢
    · have h6 := h1 hm0 hmx (show (0 : ℝ) < x by linarith)
      simp only [h2] at h6; linarith
    · have h6 := h1 hmx hm0 (show x < (0 : ℝ) by linarith)
      simp only [h2] at h6; linarith
  -- the heights
  obtain ⟨u, hu, hsu, _, _, _, _, _, _, C₁⟩ := cA s hs.2
  obtain ⟨u', hu', hsu', _, _, _, _, _, _, C₂⟩ := cB s' hs'.2
  obtain ⟨ε₁, hε₁, R₁⟩ := read_side C₁ tA.plate hA ha.1 ht hpole hu.2.le ⟨hs.1, hsu⟩ (opp_ray.2 hx1) hxs
  obtain ⟨ε₂, hε₂, R₂⟩ := read_side C₂ tB.plate hB hb.1 hv hpole' hu'.2.le ⟨hs'.1, hsu'⟩ (opp_ray.2 hneg) (by rw [hPe, hxs, hss])
  obtain ⟨ε₃, hε₃, R₃⟩ := read_same (hsame.symm.shift hOo b₁) hOo tB.plate hε₂ (by rw [hPe]; exact hρO (zone_up hxU (real_mem x))) R₂
  obtain ⟨n', hn', -, hT'⟩ := trans_turn tA.plate tB.plate hO hxU
  have := neBot_real x
  have hn1 : (n' : ℝ) * (2 * π) = 0 := (tendsto_nhds_unique hn' (hlim x hxV)).trans hn0
  obtain ⟨ε₄, hε₄, R₄⟩ := hT' (chi k) (shift gA b₁) ε₃ (fun _ => σ.opp.sign * lam k) hε₃ R₃
  have h1 := N59_2Fin.read_unique hε₁ hε₄ (read_unshift tA.plate R₁) (read_unshift tA.plate R₄) .left
  rw [hn1] at h1
  linarith

end IGBlueprint.Lib.N65_4Fin
