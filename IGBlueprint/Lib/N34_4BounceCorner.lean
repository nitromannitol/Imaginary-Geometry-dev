import IGBlueprint.Lib.N28_2P5Cell
import InteractingSLE.Foundations.Topology.ThetaCurve

/-!
# Node 34.4, the reading at a bounce: the corner for two arcs

At a contact `Q` of the ray with a wall the two arcs `α` (the past of the ray, from `Q` backwards) and `β` (the wall,
from `Q` on) are cut where they first leave a disc `ball Q ρ'`. They cross this disc, and `E` is one of the two sides,
the one the ray goes into. Closing them by an arc of the circle gives the Jordan curve which `N28_2P5.Corner` wants,
inside the wall `P ∪ Γ`. In a smaller disc `D = ball Q ρ` nothing is added: `D \ (P ∪ Γ) = D \ P`, so the cell and
its chart (`Corner.chart`) are those of the wall and the past alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Bornology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2P5
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

/-- A connected set off a circle which meets the disc lies in it. -/
theorem sub_ball_of_off {S : Set ℂ} {Q z : ℂ} {r : ℝ} (hS : IsPreconnected S) (hoff : Disjoint S (sphere Q r))
    (hz : z ∈ S) (hzr : z ∈ ball Q r) : S ⊆ ball Q r := by
  intro y hy
  by_contra hyr
  rw [mem_ball] at hyr hzr
  have h := hS.intermediate_value hz hy (f := fun x => dist x Q)
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨x, hx, hxr⟩ := h ⟨hzr.le, not_lt.1 hyr⟩
  exact disjoint_left.1 hoff hx hxr

/-- Two points of a circle cut it into two arcs. -/
theorem two_circle_arcs {Q a b : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ sphere Q r) (hb : b ∈ sphere Q r) (hab : a ≠ b) :
    ∃ u v : ℝ → ℂ, IsArcFrom u a b ∧ IsArcFrom v a b ∧ arc u ∩ arc v ⊆ {a, b} ∧ arc u ∪ arc v = sphere Q r := by
  rw [mem_sphere, dist_eq_norm] at ha hb
  have ha0 : a - Q ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; linarith
  set c : ℂ := (b - Q) / (a - Q) with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_div, ha, hb, div_self hr.ne']
  have hcne : c ≠ 1 := fun h => by
    rw [hc, div_eq_one_iff_eq ha0] at h
    exact hab (sub_left_injective h.symm)
  have polar : ∀ z : ℂ, ‖z‖ = 1 → ∃ ψ ∈ Ico (0 : ℝ) (2 * Real.pi), z = Complex.exp (ψ * Complex.I) := by
    intro z hz
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    have h2 := Complex.neg_pi_lt_arg z
    have h3 := Complex.arg_le_pi z
    have hpi := Real.pi_pos
    by_cases h : 0 ≤ z.arg
    · exact ⟨z.arg, ⟨h, by linarith⟩, h1.symm⟩
    · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith [not_le.1 h]⟩, ?_⟩
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one, h1]
  obtain ⟨φ, hφ, hcφ⟩ := polar c hc1
  have hφ0 : 0 < φ := lt_of_le_of_ne hφ.1 fun h => hcne (by rw [hcφ, ← h]; simp)
  have hφ2 := hφ.2
  have hpi := Real.pi_pos
  set f : ℝ → ℂ := fun t => Q + (a - Q) * Complex.exp (t * Complex.I) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  have hfeq : ∀ s t : ℝ, f s = f t → ∃ n : ℤ, s = t + n * (2 * Real.pi) := by
    intro s t h
    have h1 := mul_left_cancel₀ ha0 (add_left_cancel h)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  have small : ∀ s t : ℝ, f s = f t → |s - t| < 2 * Real.pi → s = t := by
    intro s t h hst
    obtain ⟨n, hn⟩ := hfeq s t h
    have h1 : |(n : ℝ)| < 1 := by
      have h2 : s - t = n * (2 * Real.pi) := by linarith
      rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hst
      by_contra h3
      have := mul_le_mul_of_nonneg_right (not_lt.1 h3) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    have h4 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 this
    rw [h4] at hn
    simpa using hn
  have f0 : f 0 = a := by simp [hf]
  have fφ : f φ = b := by
    simp only [hf]
    rw [← hcφ, hc, mul_div_cancel₀ _ ha0]
    ring
  have fper : f (φ - 2 * Real.pi) = b := by
    rw [← fφ]
    simp only [hf]
    congr 2
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    push_cast
    rw [Complex.exp_two_pi_mul_I, div_one]
  have fsph : ∀ t : ℝ, f t ∈ sphere Q r := by
    intro t
    rw [mem_sphere, dist_eq_norm, hf]
    simp only [add_sub_cancel_left]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ha]
  set u : ℝ → ℂ := fun x => f (x * φ) with hu
  set v : ℝ → ℂ := fun x => f (x * (φ - 2 * Real.pi)) with hv
  have huI : ∀ x ∈ Icc (0 : ℝ) 1, x * φ ∈ Icc (0 : ℝ) φ := fun x hx =>
    ⟨mul_nonneg hx.1 hφ0.le, mul_le_of_le_one_left hφ0.le hx.2⟩
  have hvI : ∀ x ∈ Icc (0 : ℝ) 1, x * (φ - 2 * Real.pi) ∈ Icc (φ - 2 * Real.pi) 0 := fun x hx => by
    have h1 : 0 ≤ x * (2 * Real.pi - φ) := mul_nonneg hx.1 (by linarith)
    have h2 : x * (2 * Real.pi - φ) ≤ 2 * Real.pi - φ := mul_le_of_le_one_left (by linarith) hx.2
    constructor <;> nlinarith
  refine ⟨u, v, ⟨(hfc.comp (by fun_prop)).continuousOn, ?_, by simp [hu, f0], by simp [hu, fφ]⟩,
    ⟨(hfc.comp (by fun_prop)).continuousOn, ?_, by simp [hv, f0], by simp [hv, fper]⟩, ?_, ?_⟩
  · intro x hx y hy h
    have h1 := huI x hx
    have h2 := huI y hy
    have h3 := small _ _ h (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    exact mul_right_cancel₀ hφ0.ne' h3
  · intro x hx y hy h
    have h1 := hvI x hx
    have h2 := hvI y hy
    have h3 := small _ _ h (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    exact mul_right_cancel₀ (by linarith : φ - 2 * Real.pi ≠ 0) h3
  · rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    have h1 := huI x hx
    have h2 := hvI y hy
    obtain ⟨n, hn⟩ := hfeq _ _ h.symm
    have hn0 : (0 : ℝ) ≤ n := by
      by_contra hcon
      have : (n : ℝ) ≤ -1 := by
        have : n ≤ -1 := by
          have : n < 0 := by exact_mod_cast not_le.1 hcon
          omega
        exact_mod_cast this
      nlinarith [h1.1, h2.2]
    have hn1 : (n : ℝ) ≤ 1 := by
      by_contra hcon
      have : (2 : ℝ) ≤ n := by
        have : (2 : ℤ) ≤ n := by
          have : (1 : ℤ) < n := by exact_mod_cast not_le.1 hcon
          omega
        exact_mod_cast this
      nlinarith [h1.2, h2.1]
    have h01 : n = 0 ∨ n = 1 := by
      have a1 : 0 ≤ n := by exact_mod_cast hn0
      have a2 : n ≤ 1 := by exact_mod_cast hn1
      omega
    rcases h01 with rfl | rfl
    · refine Or.inl ?_
      have : x * φ = 0 := by
        have := h2.2
        push_cast at hn
        linarith [h1.1]
      show f (x * φ) = a
      rw [this, f0]
    · refine Or.inr ?_
      have : x * φ = φ := by
        push_cast at hn
        linarith [h1.2, h2.1]
      show f (x * φ) = b
      rw [this, fφ]
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro z (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact fsph _
    · rw [mem_sphere, dist_eq_norm] at hz
      have h1 : ‖(z - Q) / (a - Q)‖ = 1 := by rw [norm_div, ha, hz, div_self hr.ne']
      obtain ⟨ψ, hψ, hzψ⟩ := polar _ h1
      have fψ : f ψ = z := by
        simp only [hf]
        rw [← hzψ, mul_div_cancel₀ _ ha0]
        ring
      rcases le_or_gt ψ φ with h | h
      · refine Or.inl ⟨ψ / φ, ⟨div_nonneg hψ.1 hφ0.le, (div_le_one hφ0).2 h⟩, ?_⟩
        show f (ψ / φ * φ) = z
        rw [div_mul_cancel₀ _ hφ0.ne', fψ]
      · have hd : 0 < 2 * Real.pi - φ := by linarith
        refine Or.inr ⟨(2 * Real.pi - ψ) / (2 * Real.pi - φ),
          ⟨div_nonneg (by linarith [hψ.2]) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
        have e : (2 * Real.pi - ψ) / (2 * Real.pi - φ) * (φ - 2 * Real.pi) = ψ - 2 * Real.pi := by
          rw [show φ - 2 * Real.pi = -(2 * Real.pi - φ) by ring, mul_neg, div_mul_cancel₀ _ hd.ne']
          ring
        show f (_ * (φ - 2 * Real.pi)) = z
        rw [e, ← fψ]
        simp only [hf]
        congr 2
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        push_cast
        rw [Complex.exp_two_pi_mul_I, div_one]

/-- `two_arc_corner` for any disc-like `D` inside the disc, with the length `ε` of the corner arc and the end `b` of
the path chosen by the caller. -/
theorem two_arc_corner_at {Q : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ') {α β : ℝ → ℂ}
    (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1)) (α0 : α 0 = Q)
    (αin : ∀ x ∈ Ico (0 : ℝ) 1, α x ∈ ball Q ρ') (α1 : α 1 ∈ sphere Q ρ')
    (βc : ContinuousOn β (Icc 0 1)) (βi : InjOn β (Icc 0 1)) (β0 : β 0 = Q)
    (βin : ∀ x ∈ Ico (0 : ℝ) 1, β x ∈ ball Q ρ') (β1 : β 1 ∈ sphere Q ρ')
    (meet : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, α x = β y → x = 0 ∧ y = 0)
    {P : Set ℂ} (Pcl : IsClosed P) (Pconn : IsPreconnected P) (αP : α '' Icc 0 1 ⊆ P) (βP : β '' Icc 0 1 ⊆ P)
    {u₀ : ℂ} (u₀mem : u₀ ∈ ball Q ρ' \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) {E : Set ℂ}
    (hE : E = connectedComponentIn (ball Q ρ' \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) u₀)
    {D : Set ℂ} (Dopen : IsOpen D) (Dc : IsPreconnected Dᶜ) (Dsub : D ⊆ ball Q ρ')
    {N : Set ℂ} (hfree : Disjoint N (P ∩ E)) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < 1)
    (hsm : ∀ x ∈ Icc (0 : ℝ) ε, α x ∈ interior N ∩ D ∧ β x ∈ interior N ∩ D)
    {p : ℝ → ℂ} {τ b : ℝ} (lt : τ < b) (pc : ContinuousOn p (Icc τ b)) (p0 : p τ = Q)
    (pm : ∀ v ∈ Ioc τ b, (p v ∈ E ∧ p v ∉ P) ∨ p v ∈ α '' Icc 0 1 ∪ β '' Icc 0 1)
    (hsmall : ∀ v ∈ Icc τ b, p v ∈ (interior N ∩ D) ∩ ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ)) :
    ∃ (Γ : Set ℂ) (j : ℝ → ℂ), Corner D (P ∪ Γ) Γ E j p τ b ∧ D \ (P ∪ Γ) = D \ P ∧ j 0 = Q ∧
      (∀ r ≤ 0, j r = α (-r * ε)) ∧ ∀ r, 0 < r → j r = β (r * ε) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hab : α 1 ≠ β 1 := fun h => one_ne_zero (meet 1 h11 1 h11 h).1
  -- the crosscut
  set w : ℝ → ℂ := fun x => if x ≤ 1 / 2 then α (1 - 2 * x) else β (2 * x - 1) with hw
  have wl : ∀ x : ℝ, x ≤ 1 / 2 → w x = α (1 - 2 * x) := fun x hx => ite_eq_left hx
  have wr : ∀ x : ℝ, 1 / 2 < x → w x = β (2 * x - 1) := fun x hx => ite_eq_right hx.not_ge
  have wcont : ContinuousOn w (Icc 0 1) := by
    have h1 : ContinuousOn w (Icc 0 (1 / 2)) := by
      refine (αc.comp (by fun_prop : Continuous fun x : ℝ => 1 - 2 * x).continuousOn fun x hx => ?_).congr
        fun x hx => wl x hx.2
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : ContinuousOn w (Icc (1 / 2) 1) := by
      refine (βc.comp (by fun_prop : Continuous fun x : ℝ => 2 * x - 1).continuousOn fun x hx => ?_).congr
        fun x hx => ?_
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rcases hx.1.lt_or_eq with h | h
        · exact wr x h
        · rw [wl x h.ge, ← h]
          norm_num [α0, β0]
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have wim : arc w = α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro z ⟨x, hx, rfl⟩
      rcases le_or_gt x (1 / 2) with h | h
      · rw [wl x h]
        exact Or.inl (mem_image_of_mem α ⟨by linarith, by linarith [hx.1]⟩)
      · rw [wr x h]
        exact Or.inr (mem_image_of_mem β ⟨by linarith, by linarith [hx.2]⟩)
    · rintro z ⟨x, hx, rfl⟩
      refine ⟨(1 - x) / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      rw [wl _ (by linarith [hx.1])]
      congr 1
      ring
    · rintro z ⟨x, hx, rfl⟩
      rcases hx.1.lt_or_eq with h | h
      · refine ⟨(1 + x) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
        rw [wr _ (by linarith)]
        congr 1
        ring
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [wl _ le_rfl, ← h]
        norm_num [α0, β0]
  have winj : InjOn w (Icc 0 1) := by
    intro x hx y hy h
    have left : ∀ z ∈ Icc (0 : ℝ) 1, z ≤ 1 / 2 → 1 - 2 * z ∈ Icc (0 : ℝ) 1 := fun z hz h =>
      ⟨by linarith, by linarith [hz.1]⟩
    have right : ∀ z ∈ Icc (0 : ℝ) 1, 1 / 2 < z → 2 * z - 1 ∈ Icc (0 : ℝ) 1 := fun z hz h =>
      ⟨by linarith, by linarith [hz.2]⟩
    rcases le_or_gt x (1 / 2) with h1 | h1 <;> rcases le_or_gt y (1 / 2) with h2 | h2
    · rw [wl x h1, wl y h2] at h
      have := αi (left x hx h1) (left y hy h2) h
      linarith
    · rw [wl x h1, wr y h2] at h
      have := (meet _ (left x hx h1) _ (right y hy h2) h).2
      linarith
    · rw [wr x h1, wl y h2] at h
      have := (meet _ (left y hy h2) _ (right x hx h1) h.symm).2
      linarith
    · rw [wr x h1, wr y h2] at h
      have := βi (right x hx h1) (right y hy h2) h
      linarith
  have wfrom : IsArcFrom w (α 1) (β 1) := by
    refine ⟨wcont, winj, ?_, ?_⟩
    · rw [wl 0 (by norm_num)]
      norm_num
    · rw [wr 1 (by norm_num)]
      norm_num
  have wint : arcInt w ⊆ ball Q ρ' := by
    rintro z ⟨x, hx, rfl⟩
    rcases le_or_gt x (1 / 2) with h | h
    · rw [wl x h]
      exact αin _ ⟨by linarith, by linarith [hx.1]⟩
    · rw [wr x h]
      exact βin _ ⟨by linarith, by linarith [hx.2]⟩
  -- the circle
  obtain ⟨u, v, hu, hv, huv, hsph⟩ := two_circle_arcs hρ' α1 β1 hab
  have hends : ∀ t : ℝ → ℂ, arc t ⊆ sphere Q ρ' → arc t ∩ arc w ⊆ {α 1, β 1} := by
    rintro t ht z ⟨hz, x, hx, rfl⟩
    have hs := ht hz
    rcases hx.1.lt_or_eq with h0 | h0
    · rcases hx.2.lt_or_eq with h1 | h1
      · have := wint ⟨x, ⟨h0, h1⟩, rfl⟩
        rw [mem_ball] at this
        rw [mem_sphere] at hs
        exact absurd hs this.ne
      · rw [h1, wfrom.2.2.2]
        exact Or.inr rfl
    · rw [← h0, wfrom.2.2.1]
      exact Or.inl rfl
  have usph : arc u ⊆ sphere Q ρ' := hsph ▸ subset_union_left
  have vsph : arc v ⊆ sphere Q ρ' := hsph ▸ subset_union_right
  have ballin : ∀ z ∈ ball Q ρ', z ∈ jordanIn (sphere Q ρ') := by
    intro z hz
    have hzs : z ∉ sphere Q ρ' := fun h => (mem_ball.1 hz).ne (mem_sphere.1 h)
    refine ⟨hzs, isBounded_ball.subset (sub_ball_of_off isPreconnected_connectedComponentIn ?_
      (mem_connectedComponentIn hzs) hz)⟩
    exact disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy
  have hin : arcInt w ⊆ jordanIn (arc u ∪ arc v) := hsph.symm ▸ fun z hz => ballin z (wint hz)
  obtain ⟨hdec, hd1, hd2, -⟩ := theta_curve hu hv wfrom huv (hends u usph) (hends v vsph) hin
  -- the side
  have key : ∀ t : ℝ → ℂ, IsArcFrom t (α 1) (β 1) → arc t ⊆ sphere Q ρ' → u₀ ∈ jordanIn (arc t ∪ arc w) →
      jordanIn (arc t ∪ arc w) ⊆ (arc u ∪ arc v ∪ arc w)ᶜ → jordanIn (arc t ∪ arc w) = E := by
    intro t ht tsph hu₀ hsub
    have hJ := isJordanCurve_arc_union ht wfrom (hends t tsph)
    have hball : jordanIn (arc t ∪ arc w) ⊆ ball Q ρ' := by
      refine sub_ball_of_off (isPreconnected_jordanIn hJ) (disjoint_left.2 fun y hy hys => ?_) hu₀ u₀mem.1
      exact hsub hy (Or.inl (hsph.symm ▸ hys))
    rw [hE]
    refine Subset.antisymm ((isPreconnected_jordanIn hJ).subset_connectedComponentIn hu₀ fun y hy => ?_) ?_
    · exact ⟨hball hy, fun h => hsub hy (Or.inr (wim.symm ▸ h))⟩
    · rw [← connectedComponentIn_eq_jordanIn hJ hu₀]
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn u₀mem) fun y hy => ?_
      have h1 := connectedComponentIn_subset _ _ hy
      rintro (h | h)
      · exact (mem_ball.1 h1.1).ne (mem_sphere.1 (tsph h))
      · exact h1.2 (wim ▸ h)
  have pick : ∃ t : ℝ → ℂ, IsArcFrom t (α 1) (β 1) ∧ arc t ⊆ sphere Q ρ' ∧ E = jordanIn (arc t ∪ arc w) := by
    have hu₀ : u₀ ∈ (arc u ∪ arc v ∪ arc w)ᶜ := by
      rw [hsph, wim]
      rintro (h | h)
      · exact (mem_ball.1 u₀mem.1).ne (mem_sphere.1 h)
      · exact u₀mem.2 h
    rw [hdec] at hu₀
    rcases hu₀ with (h | h) | h
    · rw [hsph] at h
      exact absurd (ballin u₀ u₀mem.1).2 h.2
    · refine ⟨u, hu, usph, (key u hu usph h ?_).symm⟩
      rw [hdec]
      exact subset_union_right.trans subset_union_left
    · refine ⟨v, hv, vsph, (key v hv vsph h ?_).symm⟩
      rw [hdec]
      exact subset_union_right
  obtain ⟨t, ht, tsph, hEt⟩ := pick
  set Γ := arc t ∪ arc w with hΓ
  have hJ : IsJordanCurve Γ := isJordanCurve_arc_union ht wfrom (hends t tsph)
  -- the arc through the corner
  set j : ℝ → ℂ := fun r => if r ≤ 0 then α (-r * ε) else β (r * ε) with hj
  have jl : ∀ r : ℝ, r ≤ 0 → j r = α (-r * ε) := fun r hr => ite_eq_left hr
  have jr : ∀ r : ℝ, 0 < r → j r = β (r * ε) := fun r hr => ite_eq_right hr.not_ge
  have pl : ∀ r ∈ Icc (-1 : ℝ) 0, -r * ε ∈ Icc (0 : ℝ) ε := fun r hr =>
    ⟨mul_nonneg (by linarith [hr.2]) ε0.le, mul_le_of_le_one_left ε0.le (by linarith [hr.1])⟩
  have pr : ∀ r ∈ Icc (0 : ℝ) 1, r * ε ∈ Icc (0 : ℝ) ε := fun r hr =>
    ⟨mul_nonneg hr.1 ε0.le, mul_le_of_le_one_left ε0.le hr.2⟩
  have eI : Icc (0 : ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc_right ε1.le
  have j0 : j 0 = Q := by rw [jl 0 le_rfl]; simpa using α0
  have jα : ∀ r ∈ Icc (-1 : ℝ) 0, j r ∈ α '' Icc 0 1 := fun r hr => by
    rw [jl r hr.2]
    exact mem_image_of_mem α (eI (pl r hr))
  have jβ : ∀ r ∈ Icc (0 : ℝ) 1, j r ∈ β '' Icc 0 1 := fun r hr => by
    rcases hr.1.lt_or_eq with h | h
    · rw [jr r h]
      exact mem_image_of_mem β (eI (pr r hr))
    · rw [← h, j0]
      exact ⟨0, h01, β0⟩
  have jS : ∀ r ∈ Icc (-1 : ℝ) 1, j r ∈ arc w := fun r hr => by
    rw [wim]
    rcases le_or_gt r 0 with h | h
    · exact Or.inl (jα r ⟨hr.1, h⟩)
    · exact Or.inr (jβ r ⟨h.le, hr.2⟩)
  have jin : ∀ r ∈ Icc (-1 : ℝ) 1, j r ∈ interior N ∩ D := fun r hr => by
    rcases le_or_gt r 0 with h | h
    · rw [jl r h]
      exact (hsm _ (pl r ⟨hr.1, h⟩)).1
    · rw [jr r h]
      exact (hsm _ (pr r ⟨h.le, hr.2⟩)).2
  have jc : ContinuousOn j (Icc (-1) 1) := by
    have h1 : ContinuousOn j (Icc (-1) 0) := by
      refine (αc.comp (by fun_prop : Continuous fun r : ℝ => -r * ε).continuousOn fun r hr => ?_).congr
        fun r hr => jl r hr.2
      exact eI (pl r hr)
    have h2 : ContinuousOn j (Icc 0 1) := by
      refine (βc.comp (by fun_prop : Continuous fun r : ℝ => r * ε).continuousOn fun r hr => ?_).congr
        fun r hr => ?_
      · exact eI (pr r hr)
      · rcases hr.1.lt_or_eq with h | h
        · exact jr r h
        · rw [← h, j0]
          simp [β0]
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have ji : InjOn j (Icc (-1) 1) := by
    intro x hx y hy h
    have mix : ∀ r ∈ Icc (-1 : ℝ) 0, ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → j r ≠ j s := by
      intro r hr s hs s0 e
      rw [jl r hr.2, jr s s0] at e
      have h1 := (meet _ (eI (pl r hr)) _ (eI (pr s hs)) e).2
      exact (mul_pos s0 ε0).ne' h1
    rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
    · rw [jl x h1, jl y h2] at h
      have := αi (eI (pl x ⟨hx.1, h1⟩)) (eI (pl y ⟨hy.1, h2⟩)) h
      have := mul_right_cancel₀ ε0.ne' this
      linarith
    · exact absurd h (mix x ⟨hx.1, h1⟩ y ⟨h2.le, hy.2⟩ h2)
    · exact absurd h.symm (mix y ⟨hy.1, h2⟩ x ⟨h1.le, hx.2⟩ h1)
    · rw [jr x h1, jr y h2] at h
      have := βi (eI (pr x ⟨h1.le, hx.2⟩)) (eI (pr y ⟨h2.le, hy.2⟩)) h
      exact mul_right_cancel₀ ε0.ne' this
  have αj : ∀ x ∈ Ico (0 : ℝ) ε, α x ∈ j '' Ioo (-1) 1 := by
    intro x hx
    have h1 : x / ε < 1 := (div_lt_one ε0).2 hx.2
    have h2 : 0 ≤ x / ε := div_nonneg hx.1 ε0.le
    refine ⟨-(x / ε), ⟨by linarith, by linarith⟩, ?_⟩
    rw [jl _ (by linarith), neg_neg, div_mul_cancel₀ _ ε0.ne']
  have βj : ∀ x ∈ Ico (0 : ℝ) ε, β x ∈ j '' Ioo (-1) 1 := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · have h1 : x / ε < 1 := (div_lt_one ε0).2 hx.2
      have h2 : 0 < x / ε := div_pos h ε0
      refine ⟨x / ε, ⟨by linarith, h1⟩, ?_⟩
      rw [jr _ h2, div_mul_cancel₀ _ ε0.ne']
    · refine ⟨0, by norm_num, ?_⟩
      rw [j0, ← h, β0]
  -- a neighbourhood which sees only the first pieces of the arcs
  have far : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) → γ 0 = Q →
      IsClosed (γ '' Icc ε 1) ∧ Q ∉ γ '' Icc ε 1 := by
    intro γ γc γi γ0
    refine ⟨(isCompact_Icc.image_of_continuousOn
      (γc.mono (Icc_subset_Icc_left ε0.le))).isClosed, ?_⟩
    rintro ⟨x, hx, e⟩
    have := γi ⟨ε0.le.trans hx.1, hx.2⟩ h01 (e.trans γ0.symm)
    linarith [hx.1]
  have hΓS : Γ ∩ D ⊆ α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    rintro z ⟨h | h, hz⟩
    · have h1 := mem_sphere.1 (tsph h)
      have h2 := mem_ball.1 (Dsub hz)
      linarith
    · exact wim ▸ h
  have hcut : D \ (P ∪ Γ) = D \ P := by
    refine Subset.antisymm (sdiff_subset_sdiff_right subset_union_left) fun z hz => ⟨hz.1, ?_⟩
    rintro (h | h)
    · exact hz.2 h
    · exact hz.2 (union_subset αP βP (hΓS ⟨h, hz.1⟩))
  have QΓ : Q ∈ Γ := j0 ▸ Or.inr (jS 0 (by norm_num))
  have QP : Q ∈ P := αP ⟨0, h01, α0⟩
  have hEΓ : Disjoint E Γ := hEt ▸ disjoint_left.2 fun z hz => hz.1
  have rest : Γ \ j '' Ioo (-1) 1 = arc t ∪ (α '' Icc ε 1 ∪ β '' Icc ε 1) := by
    have jball : j '' Ioo (-1) 1 ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      exact (jin r (Ioo_subset_Icc_self hr)).2
    have αout : ∀ x ∈ Icc ε 1, α x ∉ j '' Ioo (-1) 1 := by
      rintro x hx ⟨r, hr, e⟩
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨ε0.le.trans hx.1, hx.2⟩
      rcases le_or_gt r 0 with h | h
      · have pr' := pl r ⟨hr.1.le, h⟩
        rw [jl r h] at e
        have := αi (eI pr') xI e
        have h2 : -r * ε < 1 * ε := mul_lt_mul_of_pos_right (by linarith [hr.1]) ε0
        linarith [hx.1]
      · rw [jr r h] at e
        have := (meet x xI _ (eI (pr r ⟨h.le, hr.2.le⟩)) e.symm).1
        linarith [hx.1]
    have βout : ∀ x ∈ Icc ε 1, β x ∉ j '' Ioo (-1) 1 := by
      rintro x hx ⟨r, hr, e⟩
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨ε0.le.trans hx.1, hx.2⟩
      rcases le_or_gt r 0 with h | h
      · rw [jl r h] at e
        have := (meet _ (eI (pl r ⟨hr.1.le, h⟩)) x xI e).2
        linarith [hx.1]
      · rw [jr r h] at e
        have := βi (eI (pr r ⟨h.le, hr.2.le⟩)) xI e
        have h2 : r * ε < 1 * ε := mul_lt_mul_of_pos_right hr.2 ε0
        linarith [hx.1]
    refine Subset.antisymm ?_ (union_subset (fun z hz => ?_) (union_subset ?_ ?_))
    · rintro z ⟨h | h, hn⟩
      · exact Or.inl h
      rw [wim] at h
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases lt_or_ge x ε with h | h
        · exact absurd (αj x ⟨hx.1, h⟩) hn
        · exact Or.inr (Or.inl ⟨x, ⟨h, hx.2⟩, rfl⟩)
      · rcases lt_or_ge x ε with h | h
        · exact absurd (βj x ⟨hx.1, h⟩) hn
        · exact Or.inr (Or.inr ⟨x, ⟨h, hx.2⟩, rfl⟩)
    · refine ⟨Or.inl hz, fun h => ?_⟩
      have h1 := mem_sphere.1 (tsph hz)
      have h2 := mem_ball.1 (Dsub (jball h))
      linarith
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Or.inr (wim.symm ▸ Or.inl (mem_image_of_mem α ⟨ε0.le.trans hx.1, hx.2⟩)), αout x hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Or.inr (wim.symm ▸ Or.inr (mem_image_of_mem β ⟨ε0.le.trans hx.1, hx.2⟩)), βout x hx⟩
  refine ⟨Γ, j, ?_, hcut, j0, jl, jr⟩
  exact
    { Dopen := Dopen
      Dc := Dc
      Dbdd := isBounded_ball.subset Dsub
      Wcl := Pcl.union ((isCompact_Icc.image_of_continuousOn ht.1).isClosed.union
        (isCompact_Icc.image_of_continuousOn wcont).isClosed)
      Wconn := Pconn.union Q QP QΓ (IsPreconnected.union (α 1)
        ⟨0, h01, ht.2.2.1⟩ ⟨0, h01, wfrom.2.2.1⟩
        (isPreconnected_Icc.image t ht.1) (isPreconnected_Icc.image w wcont))
      Wout := fun h => by
        have h1 := mem_ball.1 (Dsub (h (Or.inr (Or.inr (wfrom.2.2.1 ▸ mem_image_of_mem w h01)))))
        rw [mem_sphere.1 α1] at h1
        linarith
      jor := hJ
      side := Or.inl hEt
      sub := subset_union_right
      jc := jc
      ji := ji
      jΓ := fun r hr => Or.inr (jS r hr)
      rest := rest ▸ (isCompact_Icc.image_of_continuousOn ht.1).isClosed.union
        ((far α αc αi α0).1.union (far β βc βi β0).1)
      jD := fun r hr => (jin r (Ioo_subset_Icc_self hr)).2
      free := fun r hr h => by
        have h1 : interior N ∩ (P ∪ Γ) ∩ E = ∅ := by
          refine eq_empty_of_forall_notMem fun z hz => ?_
          rcases hz.1.2 with h2 | h2
          · exact disjoint_left.1 hfree (interior_subset hz.1.1) ⟨h2, hz.2⟩
          · exact disjoint_left.1 hEΓ hz.2 h2
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h (interior N) isOpen_interior
          (jin r (Ioo_subset_Icc_self hr)).1
        exact eq_empty_iff_forall_notMem.1 h1 z ⟨⟨hz, hz'.1⟩, hz'.2⟩
      lt := lt
      pc := pc
      p0 := p0.trans j0.symm
      pm := fun v hv => by
        have h1 := hsmall v ⟨hv.1.le, hv.2⟩
        refine ⟨h1.1.2, ?_⟩
        rcases pm v hv with ⟨h2, h3⟩ | h2
        · refine Or.inl ⟨h2, ?_⟩
          rintro (h | h)
          · exact h3 h
          · exact disjoint_left.1 hEΓ h2 h
        · refine Or.inr ?_
          rcases h2 with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
          · rcases lt_or_ge x ε with h | h
            · exact e ▸ αj x ⟨hx.1, h⟩
            · exact absurd ⟨x, ⟨h, hx.2⟩, e⟩ h1.2.1
          · rcases lt_or_ge x ε with h | h
            · exact e ▸ βj x ⟨hx.1, h⟩
            · exact absurd ⟨x, ⟨h, hx.2⟩, e⟩ h1.2.2 }

/-- **The corner for two arcs.** `α` and `β` leave `Q`, meet only there and end on the circle of radius `ρ'`. `E` is a
side of the two of them in that disc. `P` is the wall and the past: closed, connected, containing both arcs, with
nothing on the side `E` near `Q` (walls and past behind the arcs are free to touch them elsewhere or from the other
side). `p` starts at `Q` and runs in `E` off `P`, or on the two arcs. Then, in the disc of radius `ρ`, the wall
`P ∪ Γ` with a closing arc of the circle has a corner at `Q` in the sense of `N28_2P5.Corner`, whose arc `j` is `α`
for negative and `β` for positive parameters, and the cells are those of `P` alone. -/
theorem two_arc_corner {Q : ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ : ρ < ρ') {α β : ℝ → ℂ}
    (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1)) (α0 : α 0 = Q)
    (αin : ∀ x ∈ Ico (0 : ℝ) 1, α x ∈ ball Q ρ') (α1 : α 1 ∈ sphere Q ρ')
    (βc : ContinuousOn β (Icc 0 1)) (βi : InjOn β (Icc 0 1)) (β0 : β 0 = Q)
    (βin : ∀ x ∈ Ico (0 : ℝ) 1, β x ∈ ball Q ρ') (β1 : β 1 ∈ sphere Q ρ')
    (meet : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, α x = β y → x = 0 ∧ y = 0)
    {P : Set ℂ} (Pcl : IsClosed P) (Pconn : IsPreconnected P) (αP : α '' Icc 0 1 ⊆ P) (βP : β '' Icc 0 1 ⊆ P)
    {u₀ : ℂ} (u₀mem : u₀ ∈ ball Q ρ' \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) {E : Set ℂ}
    (hE : E = connectedComponentIn (ball Q ρ' \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) u₀)
    (free : ∃ N ∈ 𝓝 Q, Disjoint N (P ∩ E))
    {p : ℝ → ℂ} {τ b : ℝ} (lt : τ < b) (pc : ContinuousOn p (Icc τ b)) (p0 : p τ = Q)
    (pm : ∀ v ∈ Ioc τ b, (p v ∈ E ∧ p v ∉ P) ∨ p v ∈ α '' Icc 0 1 ∪ β '' Icc 0 1) :
    ∃ (Γ : Set ℂ) (j : ℝ → ℂ) (b' : ℝ), b' ∈ Ioc τ b ∧
      Corner (ball Q ρ) (P ∪ Γ) Γ E j p τ b' ∧
      ball Q ρ \ (P ∪ Γ) = ball Q ρ \ P ∧ j 0 = Q ∧
      (∀ r ∈ Icc (-1 : ℝ) 0, j r ∈ α '' Icc 0 1) ∧ ∀ r ∈ Icc (0 : ℝ) 1, j r ∈ β '' Icc 0 1 := by
  have hρ' : 0 < ρ' := hρ.trans hρρ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨N, hN, hfree⟩ := free
  have hN' : interior N ∩ ball Q ρ ∈ 𝓝 Q :=
    inter_mem (interior_mem_nhds.2 hN) (ball_mem_nhds Q hρ)
  have near : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → γ 0 = Q →
      ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] 0, γ x ∈ interior N ∩ ball Q ρ := fun γ γc γ0 =>
    (γc 0 h01).tendsto.eventually (γ0.symm ▸ hN')
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 ((near α αc α0).and (near β βc β0))
  set ε : ℝ := min (δ / 2) (1 / 2) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have ε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsm : ∀ x ∈ Icc (0 : ℝ) ε, α x ∈ interior N ∩ ball Q ρ ∧ β x ∈ interior N ∩ ball Q ρ := by
    intro x hx
    refine hδs ⟨?_, hx.1, hx.2.trans ε1.le⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (hx.2.trans (min_le_left _ _)) (by linarith)
  -- a neighbourhood which sees only the first pieces of the arcs
  have far : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) → γ 0 = Q →
      IsClosed (γ '' Icc ε 1) ∧ Q ∉ γ '' Icc ε 1 := by
    intro γ γc γi γ0
    refine ⟨(isCompact_Icc.image_of_continuousOn
      (γc.mono (Icc_subset_Icc_left ε0.le))).isClosed, ?_⟩
    rintro ⟨x, hx, e⟩
    have := γi ⟨ε0.le.trans hx.1, hx.2⟩ h01 (e.trans γ0.symm)
    linarith [hx.1]
  have hfar := inter_mem hN' (inter_mem ((far α αc αi α0).1.isOpen_compl.mem_nhds (far α αc αi α0).2)
    ((far β βc βi β0).1.isOpen_compl.mem_nhds (far β βc βi β0).2))
  have hpτ : ∀ᶠ v in 𝓝[Icc τ b] τ, p v ∈ (interior N ∩ ball Q ρ) ∩
      ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ) :=
    (pc τ (left_mem_Icc.2 lt.le)).tendsto.eventually (p0.symm ▸ hfar)
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.1 hpτ
  set b' := min b (τ + η / 2) with hb'
  have bτ : τ < b' := lt_min lt (by linarith)
  have hsmall : ∀ v ∈ Icc τ b', p v ∈ (interior N ∩ ball Q ρ) ∩ ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ) := by
    intro v hv
    refine hηs ⟨?_, hv.1, hv.2.trans (min_le_left _ _)⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv.1)]
    have := hv.2.trans (min_le_right b (τ + η / 2))
    linarith
  have Dc : IsPreconnected (ball Q ρ)ᶜ := by
    have e : (ball Q ρ)ᶜ = (fun q : ℂ × ℝ => Q + q.2 * q.1) '' (sphere (0 : ℂ) 1 ×ˢ Ici ρ) := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · have h1 : ρ ≤ ‖z - Q‖ := by
          rw [← dist_eq_norm]
          exact not_lt.1 hz
        have h2 : 0 < ‖z - Q‖ := hρ.trans_le h1
        have h3 : (‖z - Q‖ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
        refine ⟨((z - Q) / ‖z - Q‖, ‖z - Q‖), ⟨?_, h1⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self h2.ne']
        · show Q + (‖z - Q‖ : ℂ) * ((z - Q) / ‖z - Q‖) = z
          rw [mul_div_cancel₀ _ h3]
          ring
      · rintro _ ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ h
        rw [mem_ball, dist_eq_norm] at h
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
        rw [mem_sphere_zero_iff_norm.1 ha, mul_one, abs_of_nonneg (hρ.le.trans hs)] at h
        exact absurd h (not_lt.2 hs)
    rw [e]
    have hS : IsPreconnected (sphere (0 : ℂ) 1) :=
      isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 1
    exact (hS.prod isPreconnected_Ici).image _ (by fun_prop : Continuous _).continuousOn
  obtain ⟨Γ, j, hC, hcut, j0, jl, jr⟩ := two_arc_corner_at hρ' αc αi α0 αin α1 βc βi β0 βin β1 meet Pcl Pconn αP βP
    u₀mem hE isOpen_ball Dc (ball_subset_ball hρρ.le) hfree ε0 ε1 hsm bτ
    (pc.mono (Icc_subset_Icc_right (min_le_left _ _))) p0
    (fun v hv => pm v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩) hsmall
  have eI : Icc (0 : ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc_right ε1.le
  refine ⟨Γ, j, b', ⟨bτ, min_le_left _ _⟩, hC, hcut, j0, fun r hr => ?_, fun r hr => ?_⟩
  · rw [jl r hr.2]
    exact mem_image_of_mem α (eI ⟨mul_nonneg (by linarith [hr.2]) ε0.le,
      mul_le_of_le_one_left ε0.le (by linarith [hr.1])⟩)
  · rcases hr.1.lt_or_eq with h | h
    · rw [jr r h]
      exact mem_image_of_mem β (eI ⟨mul_nonneg hr.1 ε0.le, mul_le_of_le_one_left ε0.le hr.2⟩)
    · rw [← h, j0]
      exact ⟨0, h01, β0⟩

end IGBlueprint.Lib.N34_4
