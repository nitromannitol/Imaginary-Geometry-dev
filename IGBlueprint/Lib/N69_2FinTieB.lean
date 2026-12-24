import IGBlueprint.Lib.N69_2FinTie
import IGBlueprint.Lib.N67_1FinDefs

/-!
# Node 69.2: the landing integer of a ray which is a piece of a walk

`tie_side`: a walk lands together with the ray of the arrival `a` on the side `σ` of its root, and its field is `a.h` with the angle `φ`. Then the height on
the far bank of the walk is the arrival height of `a` at the corner `σ`, up to the difference of the two angles. (The proof is the one of `N65_4Fin.same_side`.)
`tie_index`: for the angle `θ` with `m` turns to the side `σ` this gives the landing integer.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N65_4Fin (read_unshift)
open IGBlueprint.Lib.N67_1Fin (bank_point read_side opp_ray LandBoth)
open QuantumZipper (Hbar)

theorem tie_side {a : Arrival} {p : ℝ} {n : ℤ} (S : N62_7Fin.Slit a.stem a.z a.x a.port p) (hm : a.marked n) {W A : Curve} {r b t c φ : ℝ} {σ : Side}
    (hA : A.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) t) (hc : c ∈ Ico (0 : ℝ) 1) (h : A.part b t = a.stem.part c 1)
    (hy : A.run t = realPt a.x) (hoff : realPt a.x ∉ W.trace) (hσ : 0 < σ.sign * (a.x - r)) (hL : LandBoth a.k (shift a.h φ) r σ W A t a.x) :
    σ.opp.sign * lam a.k - φ = arriveHeight a.k n σ - a.θ * chi a.k := by
  set k := a.k with hk
  set y := a.x with hyx
  have hrun : ∀ s ∈ Ico (0 : ℝ) 1, a.stem.run s ∈ half := fun s hs => S.run_half hs
  have himg : A.run '' Icc b t = a.stem.run '' Icc c 1 := arc_image hb.1 hb.2.le ht.2.le hc.1 hc.2.le le_rfl h
  have hop : ∀ s ∈ Ioo b t, A.run s ∈ half := fun s hs => by
    obtain ⟨q, hq, e⟩ : A.run s ∈ a.stem.run '' Icc c 1 := himg ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩
    rcases hq.2.eq_or_lt with h1 | h1
    · rw [h1, S.run_one, ← hy] at e
      exact absurd (hA ⟨ht.1.le, ht.2.le⟩ ⟨hb.1.trans hs.1.le, hs.2.le.trans ht.2.le⟩ e) hs.2.ne'
    · rw [← e]; exact hrun q ⟨hc.1.trans hq.1, h1⟩
  have hopen : (A.part b t).openTrace ⊆ half := by
    rw [arc_open hA hb.1 hb.2 ht.2.le]; rintro _ ⟨s, hs, rfl⟩; exact hop s hs
  obtain ⟨fA, θA, tA, cA⟩ := hL b hb hopen
  -- a disc which the earlier points do not meet
  obtain ⟨ρ, hρ, hρ1, hfar⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ z ∈ ball (y : ℂ) ρ, ((pt z ∉ W.trace ∧ pt z ∉ A.run '' Icc 0 b) ∧ pt z ∉ a.stem.run '' Icc 0 c) ∧
      0 < σ.sign * (z.re - r) := by
    have hcl : IsClosed ((W.trace ∪ A.run '' Icc 0 b) ∪ a.stem.run '' Icc 0 c) :=
      ((N4_1.isCompact_trace W).isClosed.union (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed).union
        (isCompact_Icc.image (N17_2Window.continuous_run a.stem)).isClosed
    have hyn : pt (y : ℂ) ∉ (W.trace ∪ A.run '' Icc 0 b) ∪ a.stem.run '' Icc 0 c := by
      rintro ((h1 | ⟨v, hv, h1⟩) | ⟨v, hv, h1⟩)
      · exact hoff h1
      · rw [show pt (y : ℂ) = A.run t from hy.symm] at h1
        have := hA ⟨hv.1, hv.2.trans (hb.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ h1
        linarith [hv.2, hb.2]
      · have h2 := hrun v ⟨hv.1, hv.2.trans_lt hc.2⟩
        rw [h1] at h2
        exact N62_7Fin.Slit.real_notMem_half y h2
    have h1 : ∀ᶠ z in 𝓝 (y : ℂ), pt z ∉ (W.trace ∪ A.run '' Icc 0 b) ∪ a.stem.run '' Icc 0 c :=
      (OnePoint.continuous_coe (X := ℂ)).continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds hyn)
    have h2 : ∀ᶠ z in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) := by
      have h3 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
      exact h3.eventually (lt_mem_nhds (by simpa using hσ))
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun z hz => ?_⟩
    obtain ⟨h4, h5⟩ := h3 z (ball_subset_ball (min_le_left _ _) hz)
    exact ⟨⟨not_or.1 (not_or.1 h4).1, (not_or.1 h4).2⟩, h5⟩
  have tA' := widen tA
  have tB := port_tip S σ
  have hx : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen W A t ∪ wall σ y ↔ z ∈ a.stem.finiteTrace ∪ wall σ y := fun z hz => by
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, -⟩ := hfar z hz
    refine or_congr ?_ Iff.rfl
    rw [seen_iff ht.1.le ht.2.le]
    show _ ↔ pt z ∈ a.stem.run '' Icc 0 1
    rw [← Icc_union_Icc_eq_Icc hb.1 hb.2.le, ← Icc_union_Icc_eq_Icc hc.1 hc.2.le, image_union, image_union, himg]
    constructor
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n1
      · exact absurd h2 n2
      · exact Or.inr h2
    · rintro (h2 | h2)
      · exact absurd h2 n3
      · exact Or.inr (Or.inr h2)
  have hrB : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - (y - σ.sign)) := fun w hw => by
    rw [N67_1Fin.ball_real, abs_lt] at hw
    cases σ <;> simp only [Side.sign] <;> linarith [hw.1, hw.2]
  have hpole : ∀ s ∈ Ioc b t, A.run s ≠ pole := fun s hs => by
    rcases hs.2.eq_or_lt with e | e
    · rw [e, hy]; exact OnePoint.coe_ne_infty _
    · exact (N67_1Fin.half_ne (hop s ⟨hs.1, e⟩)).1
  set fB : ℂ → ℂ := fun v => hf a.stem (a.port σ + v) with hfB
  set θB : ℂ → ℝ := fun v => a.stem.hydroArg (a.port σ + v) with hθB
  set U := zone fA y ρ with hU
  have hO : Over fA fB U := over_zone tA' tB hx hT
  set P := trans fA fB with hP
  have hP0 : P 0 = 0 := trans_zero tA' tB hx hT hrB
  have h0U : ((0 : ℝ) : ℂ) ∈ U := by rw [Complex.ofReal_zero]; exact zone_zero (by rw [tA.tip]; exact hx)
  obtain ⟨-, -, ε, hε, -, hbv⟩ := hm
  -- no turn at the tip
  obtain ⟨n₀, -, ⟨V, hV, hlim⟩, -⟩ := trans_turn tA.plate tB.plate hO h0U
  have hPc : P ⁻¹' ball 0 ε ∈ 𝓝 ((0 : ℝ) : ℂ) := by
    have h1 : ContinuousAt P ((0 : ℝ) : ℂ) := ((trans_diff tA.plate tB.plate hO).differentiableAt (hO.isOpen.mem_nhds h0U)).continuousAt
    refine h1.preimage_mem_nhds ?_
    rw [Complex.ofReal_zero, hP0]; exact ball_mem_nhds _ hε
  obtain ⟨δ, hδ, hb₀⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hV (hO.isOpen.mem_nhds h0U)) hPc)
  have hbr : ∀ x : ℝ, |x| < δ → ((x : ℂ) ∈ V ∩ U) ∧ (x : ℂ) ∈ P ⁻¹' ball 0 ε := fun x hx => hb₀ (by rw [N67_1Fin.ball_real, sub_zero]; exact hx)
  have hn0 : (n₀ : ℝ) * (2 * π) = 0 := by
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = σ.sign * (δ / 2) := ⟨_, rfl⟩
    have hwr : w ∈ σ.ray := hw ▸ ray_of σ (half_pos hδ)
    obtain ⟨⟨hwV, hwU⟩, -⟩ := hbr w (by rw [hw, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul, abs_of_pos (half_pos hδ)]; linarith)
    obtain ⟨h2, h3⟩ := trans_ray tA' tB hx hT hrB hwr hwU
    have := neBot_real w
    exact tendsto_nhds_unique (hlim w hwV) (flat_both tA'.toSlit tB.toSlit hO hwU h2 (tA'.free w hwr) (tB.free _ h3))
  -- a point on the bank side
  obtain ⟨x, hx1, hx2, s, hs, hxs⟩ := bank_point hb.2.le hb.1 ht.2.le hy tA (fun z hz => (hfar z hz).1.1) (fun w hw => by simpa using (hfar _ hw).2) hδ
    fun x hx => zone_up (hbr x hx).1.2 (real_mem x)
  obtain ⟨⟨hxV, hxU⟩, hxε⟩ := hbr x hx2
  have hPx : P x = ((P x).re : ℂ) := real_of (trans_real tA.plate tB.plate hO hxU)
  have hneg : σ.sign * (P x).re < 0 := by
    have hbU : ball ((0 : ℝ) : ℂ) δ ⊆ U := fun z hz => (hb₀ hz).1.2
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
  have hsm : -(σ.sign * (P x).re) ∈ Ioo 0 ε := by
    refine ⟨by linarith, ?_⟩
    have h1 : ‖P x‖ < ε := by simpa using hxε
    rw [hPx, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    cases σ <;> simp only [Side.sign] <;> linarith [h1.1, h1.2]
  -- the heights
  obtain ⟨u, hu, hsu, _, _, _, _, _, _, C₁⟩ := cA s hs.2
  obtain ⟨ε₁, hε₁, R₁⟩ := read_side C₁ tA.plate hA hb.1 ht.2.le hpole hu.2.le ⟨hs.1, hsu⟩ (opp_ray.2 hx1) hxs
  obtain ⟨ε₂, hε₂, R₂⟩ := read_local tB.plate (port_read S σ (hbv σ).2 hsm)
  obtain ⟨n', hn', -, hT'⟩ := trans_turn tA.plate tB.plate hO hxU
  have := neBot_real x
  have hn1 : (n' : ℝ) * (2 * π) = 0 := (tendsto_nhds_unique hn' (hlim x hxV)).trans hn0
  obtain ⟨ε₄, hε₄, R₄⟩ := hT' (chi k) a.angleField ε₂ (fun _ => arriveHeight a.k n σ) hε₂ R₂
  have h1 := N59_2Fin.read_unique hε₁ hε₄ (read_unshift tA.plate R₁) (read_unshift tA.plate (c := a.θ * chi a.k) R₄) .left
  rw [hn1, mul_zero, sub_zero] at h1
  exact h1

/-- **The landing integer**, for a walk with `m` turns to the side `σ`. -/
theorem tie_index {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) {n : ℤ} {m : ℕ} {σ : Side} {θ : ℝ}
    (h : σ.opp.sign * lam k - (θ + σ.sign * (2 * π * m)) * chi k = arriveHeight k n σ - θ * chi k) : n = σ.select ((m : ℤ) + 1) (-m) := by
  have hl := N4_3.lam_pos hk.1
  have hP : 0 < period k := by rw [N43_3Fin.period_dual k hk.1]; exact mul_pos (by linarith [hk.2]) hl
  have hχ : 2 * π * chi k = period k := rfl
  unfold arriveHeight at h
  cases σ
  · have h1 : ((n : ℝ) - (m + 1)) * period k = 0 := by
      simp only [Side.opp, Side.sign, Side.select, ite_true] at h
      rw [← hχ] at h ⊢; linarith
    have h2 := (mul_eq_zero.1 h1).resolve_right hP.ne'
    have h3 : (n : ℝ) = ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  · have h1 : ((n : ℝ) + m) * period k = 0 := by
      simp only [Side.opp, Side.sign, Side.select, reduceCtorEq, ite_false] at h
      rw [← hχ] at h ⊢; linarith
    have h2 := (mul_eq_zero.1 h1).resolve_right hP.ne'
    have h3 : (n : ℝ) = ((-m : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3

end IGBlueprint.Lib.N69_2Fin
