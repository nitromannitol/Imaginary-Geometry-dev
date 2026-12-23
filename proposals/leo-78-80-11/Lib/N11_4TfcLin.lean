import IGBlueprint.Lib.N11_4TfcChP

/-! # Node 11.4, the third gate: the interval of the plane chart, and the far part

`Cp.split`: the parameter over a point `k s u` of a path, `u ≥ τ s`, divides `[0, 1]`: towards the corner of `s` lies the rest of the path, on the other side `N`,
the path before and the other path. So the parameters of `k s (τ s)` and `k s (σ s)` divide the line as wanted (`line_data`).
`low`, `stray`: what lies over the far part, or over the end of a path which leads there, is joined to `∞` over the far part. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off on_line)

variable {N : Set ℂ} {k : Side → ℝ → ℂ} {τ : Side → ℝ} {R : ℝ} {b : ℂ} {f : SphereMap}

/-- The rest of a path from the time `u` on, and everything else. -/
def F1 (k : Side → ℝ → ℂ) (s : Side) (u : ℝ) : Set ℂ := k s '' Icc u 2
def F2 (N : Set ℂ) (k : Side → ℝ → ℂ) (s : Side) (u : ℝ) : Set ℂ := N ∪ k s '' Icc 0 u ∪ k s.opp '' Icc 0 2

theorem not_pole {z : ℂ} : pt z ≠ pole := OnePoint.coe_ne_infty z

namespace Pla
variable (P : Pla N k τ R b)
include P

theorem τ2 {s : Side} {u : ℝ} (hu : u ∈ Icc (τ s) 2) : u ∈ Icc (0 : ℝ) 2 := ⟨(P.τm s).1.le.trans hu.1, hu.2⟩

theorem opp (s : Side) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) (hv : v ∈ Icc (0 : ℝ) 2) (e : k s u = k s.opp v) : k s u = 0 := by
  cases s
  · exact P.only u hu v hv e
  · exact e.trans (P.only v hv u hu e.symm)

/-- After its time `τ` a path misses the other one. -/
theorem opp_off (s : Side) {u v : ℝ} (hu : u ∈ Icc (τ s) 2) (hv : v ∈ Icc (0 : ℝ) 2) : k s u ≠ k s.opp v := fun e =>
  P.off s u hu (P.opp s (P.τ2 hu) hv e ▸ P.zero)

theorem cross {s : Side} {u : ℝ} (hu : u ∈ Icc (τ s) 2) {z : ℂ} (h1 : z ∈ F1 k s u) (h2 : z ∈ F2 N k s u) : z = k s u := by
  obtain ⟨w, hw, rfl⟩ := h1
  have hw' : w ∈ Icc (τ s) 2 := ⟨hu.1.trans hw.1, hw.2⟩
  rcases h2 with (h | ⟨v, hv, e⟩) | ⟨v, hv, e⟩
  · exact absurd h (P.off s w hw')
  · rw [P.ki s v ⟨hv.1, hv.2.trans hu.2⟩ w (P.τ2 hw') u ⟨hv.2, hw.1⟩ e, e]
  · exact absurd e.symm (P.opp_off s hw' hv)

omit P in
theorem F_cover (s : Side) {u : ℝ} {z : ℂ} (hz : z ∈ Al N k) : z ∈ F1 k s u ∨ z ∈ F2 N k s u := by
  rcases hz with h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · obtain ⟨t, v, hv, rfl⟩ := mem_iUnion.1 h
    by_cases ht : t = s
    · subst ht
      rcases le_total u v with h | h
      · exact Or.inl ⟨v, ⟨h, hv.2⟩, rfl⟩
      · exact Or.inr (Or.inl (Or.inr ⟨v, ⟨hv.1, h⟩, rfl⟩))
    · have : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      subst this
      exact Or.inr (Or.inr ⟨v, hv, rfl⟩)

theorem F1_closed (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) : IsClosed (pt '' F1 k s u) :=
  ((isCompact_Icc.image_of_continuousOn ((P.kc s).mono (Icc_subset_Icc_left hu.1))).image pt_cont).isClosed

theorem F2_closed (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) : IsClosed (pt '' F2 N k s u) :=
  (((P.N_compact.union (isCompact_Icc.image_of_continuousOn ((P.kc s).mono (Icc_subset_Icc_right hu.2)))).union (P.path_compact _)).image pt_cont).isClosed

omit P in
theorem end_F2 (s : Side) (u : ℝ) : k s.opp 2 ∈ F2 N k s u := Or.inr ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
end Pla

namespace Cp
variable (P : Pla N k τ R b) (C : Cp N k R b f)
include P C

theorem co_val (s : Side) : f (realPt (co s)) = pt (k s 2) := by rw [C.at_co, P.k2]; rfl

omit P in
theorem img_conn {S : Set ℝ} (hS : IsPreconnected S) : IsPreconnected ((fun y => f (realPt y)) '' S) :=
  hS.image _ (C.ext.2.comp line_cont.continuousOn fun y _ => line_cl y)

omit P C in
theorem co_mem (s : Side) : co s ∈ Icc (0 : ℝ) 1 := by cases s <;> simp [co]

/-- Every late point of a path lies under the interval. -/
theorem param (s : Side) {u : ℝ} (hu : u ∈ Icc (τ s) 2) : ∃ y ∈ Icc (0 : ℝ) 1, f (realPt y) = pt (k s u) := by
  have hu' := P.τ2 hu
  obtain ⟨p, ⟨y, hy, rfl⟩, ⟨z, hz, e⟩, ⟨z', hz', e'⟩⟩ := isPreconnected_closed_iff.1 (img_conn C (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))) _ _
    (P.F1_closed s hu') (P.F2_closed s hu') (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, e⟩ := mid P C hy
      show f (realPt y) ∈ _
      rw [← e]
      exact (Pla.F_cover s hz).imp (mem_image_of_mem _) (mem_image_of_mem _))
    ⟨_, ⟨co s, co_mem s, rfl⟩, _, ⟨2, ⟨hu.2, le_rfl⟩, rfl⟩, (co_val P C s).symm⟩
    ⟨_, ⟨co s.opp, co_mem _, rfl⟩, _, Pla.end_F2 s u, (co_val P C _).symm⟩
  obtain rfl := OnePoint.coe_injective (e'.trans e.symm)
  exact ⟨y, hy, by rw [← P.cross hu hz hz']; exact e.symm⟩

/-- A connected part of the interval without the parameter lies over one of the two parts. -/
theorem part (s : Side) {u y : ℝ} (hu : u ∈ Icc (τ s) 2) (e : f (realPt y) = pt (k s u)) {S : Set ℝ} (hS : IsPreconnected S)
    (hS1 : S ⊆ Icc 0 1) (hy : y ∉ S) :
    (co s ∈ S → ∀ y' ∈ S, f (realPt y') ∈ pt '' F1 k s u) ∧ (co s.opp ∈ S → ∀ y' ∈ S, f (realPt y') ∈ pt '' F2 N k s u) := by
  have hu' := P.τ2 hu
  have hoff : ∀ y' ∈ S, ¬ (f (realPt y') ∈ pt '' F1 k s u ∧ f (realPt y') ∈ pt '' F2 N k s u) := by
    rintro y' hy' ⟨⟨z, hz, e1⟩, ⟨z', hz', e2⟩⟩
    obtain rfl := OnePoint.coe_injective (e2.trans e1.symm)
    rw [P.cross hu hz hz'] at e1
    have := once P C.ext (line_cl y) (line_cl y') (by
      rw [e]; rintro ⟨w, hw, h⟩; exact P.off s u hu (OnePoint.coe_injective h ▸ hw)) (e1.symm.trans e.symm)
    exact hy (Complex.ofReal_injective (OnePoint.coe_injective this) ▸ hy')
  have hor := isPreconnected_iff_subset_of_disjoint_closed.1 (img_conn C hS) _ _ (P.F1_closed s hu') (P.F2_closed s hu') (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, e⟩ := mid P C (hS1 hy)
      show f (realPt y) ∈ _
      rw [← e]
      exact (Pla.F_cover s hz).imp (mem_image_of_mem _) (mem_image_of_mem _)) (by
      rw [← disjoint_iff_inter_eq_empty, disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ h
      exact hoff y hy h)
  have m1 : f (realPt (co s)) ∈ pt '' F1 k s u := ⟨_, ⟨2, ⟨hu.2, le_rfl⟩, rfl⟩, (co_val P C s).symm⟩
  have m2 : f (realPt (co s.opp)) ∈ pt '' F2 N k s u := ⟨_, Pla.end_F2 s u, (co_val P C _).symm⟩
  constructor
  · intro h y' hy'
    exact hor.elim (fun k => k ⟨y', hy', rfl⟩) fun k => absurd ⟨m1, k ⟨_, h, rfl⟩⟩ (hoff _ h)
  · intro h y' hy'
    exact hor.elim (fun k => absurd ⟨k ⟨_, h, rfl⟩, m2⟩ (hoff _ h)) fun k => k ⟨y', hy', rfl⟩

/-- **The parameter over a late point divides the interval.** -/
theorem split (s : Side) {u y : ℝ} (hu : u ∈ Icc (τ s) 2) (hy : y ∈ Icc (0 : ℝ) 1) (e : f (realPt y) = pt (k s u)) {y' : ℝ} (hy' : y' ∈ Icc (0 : ℝ) 1) :
    (s.sign * y ≤ s.sign * y' → f (realPt y') ∈ pt '' F1 k s u) ∧ (s.sign * y' ≤ s.sign * y → f (realPt y') ∈ pt '' F2 N k s u) := by
  have hu' := P.τ2 hu
  by_cases h : y' = y
  · subst h
    rw [e]
    exact ⟨fun _ => mem_image_of_mem _ ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩, fun _ => mem_image_of_mem _ (Or.inl (Or.inr ⟨u, ⟨hu'.1, le_rfl⟩, rfl⟩))⟩
  have a1 : Ico 0 y ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.le.trans hy.2⟩
  have a2 : Ioc y 1 ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hy.1.trans hx.1.le, hx.2⟩
  have b1 := part P C s hu e isPreconnected_Ico a1 fun h => lt_irrefl _ h.2
  have b2 := part P C s hu e isPreconnected_Ioc a2 fun h => lt_irrefl _ h.1
  cases s
  · simp only [Side.sign, neg_one_mul, neg_le_neg_iff]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : y' < y := lt_of_le_of_ne h1 h
      exact b1.1 ⟨le_rfl, hy'.1.trans_lt h2⟩ _ ⟨hy'.1, h2⟩
    · have h2 : y < y' := lt_of_le_of_ne h1 (Ne.symm h)
      exact b2.2 ⟨h2.trans_le hy'.2, le_rfl⟩ _ ⟨h2, hy'.2⟩
  · simp only [Side.sign, one_mul]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : y < y' := lt_of_le_of_ne h1 (Ne.symm h)
      exact b2.1 ⟨h2.trans_le hy'.2, le_rfl⟩ _ ⟨h2, hy'.2⟩
    · have h2 : y' < y := lt_of_le_of_ne h1 h
      exact b1.2 ⟨le_rfl, hy'.1.trans_lt h2⟩ _ ⟨hy'.1, h2⟩

end Cp

/-- The line of the chart: over `y` beyond `p s` the end of the path `s` from the time `σ s` on, and the line; between `p s` and `q s` the path between the times
`τ s` and `σ s`; between the two `q` the set `N` and the first parts. -/
structure Ln (N : Set ℂ) (k : Side → ℝ → ℂ) (τ σ : Side → ℝ) (R : ℝ) (f : SphereMap) (p q : Side → ℝ) : Prop where
  mem : ∀ s, p s ∈ Icc (0 : ℝ) 1
  pq : ∀ s, s.sign * q s < s.sign * p s
  qq : q .left < q .right
  outer : ∀ s y, s.sign * p s ≤ s.sign * y → (∃ x : ℝ, R ≤ s.sign * x ∧ f (realPt y) = realPt x) ∨ f (realPt y) ∈ pt '' (k s '' Icc (σ s) 2)
  front : ∀ s y, s.sign * q s ≤ s.sign * y → s.sign * y ≤ s.sign * p s → f (realPt y) ∈ pt '' (k s '' Icc (τ s) (σ s))
  inner : ∀ y ∈ Icc (q .left) (q .right), f (realPt y) ∈ pt '' (N ∪ ⋃ s, k s '' Icc 0 (τ s))

theorem sgn_cases {s : Side} {a b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (h1 : s.sign * b ≤ s.sign * a) (h2 : s.sign * a ≤ s.sign * c) :
    a ∈ Icc (0 : ℝ) 1 := by
  cases s <;> simp only [Side.sign] at h1 h2 <;> constructor <;> linarith [hb.1, hb.2, hc.1, hc.2]

theorem line_data (P : Pla N k τ R b) (C : Cp N k R b f) {σ : Side → ℝ} (hσ : ∀ s, σ s ∈ Ioo (τ s) 1) (hne : ∀ s, k s (σ s) ≠ k s (τ s)) :
    ∃ p q : Side → ℝ, Ln N k τ σ R f p q := by
  have mσ : ∀ s, σ s ∈ Icc (τ s) 2 := fun s => ⟨(hσ s).1.le, (hσ s).2.le.trans (by norm_num)⟩
  have mτ : ∀ s, τ s ∈ Icc (τ s) 2 := fun s => ⟨le_rfl, (P.τm s).2.le.trans (by norm_num)⟩
  choose p hp ep using fun s => C.param P s (mσ s)
  choose q hq eq using fun s => C.param P s (mτ s)
  have a1 := fun s y (hy : y ∈ Icc (0 : ℝ) 1) => C.split P s (mσ s) (hp s) (ep s) hy
  have a2 := fun s y (hy : y ∈ Icc (0 : ℝ) 1) => C.split P s (mτ s) (hq s) (eq s) hy
  have inj : ∀ {z w : ℂ}, pt z = pt w → z = w := fun e => OnePoint.coe_injective e
  have hqq : q .left < q .right := by
    by_contra h
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (a2 .left _ (hq .right)).1 (by simp only [Side.sign]; linarith [not_lt.1 h])
    rw [eq] at e
    exact P.opp_off .left hw (P.τ2 (mτ .right)) (inj e)
  refine ⟨p, q, hp, fun s => ?_, hqq, fun s y hy => ?_, fun s y h1 h2 => ?_, fun y hy => ?_⟩
  · by_contra h
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (a1 s _ (hq s)).1 (not_lt.1 h)
    rw [eq] at e
    exact hne s (P.ki s (τ s) (P.τ2 (mτ s)) w ⟨(P.τ2 (mσ s)).1.trans hw.1, hw.2⟩ (σ s) ⟨(hσ s).1.le, hw.1⟩ (inj e).symm)
  · by_cases h : 0 ≤ s.sign * (y - co s)
    · exact Or.inl (C.ray P s h)
    · refine Or.inr ((a1 s y (sgn_cases (hp s) (Cp.co_mem s) hy ?_)).1 hy)
      rw [mul_sub] at h; linarith
  · have hy := sgn_cases (hq s) (hp s) h1 h2
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (a2 s y hy).1 h1
    obtain ⟨z, hz, e'⟩ := (a1 s y hy).2 h2
    obtain rfl := inj (e'.trans e.symm)
    rcases le_total w (σ s) with h | h
    · exact ⟨_, ⟨w, ⟨hw.1, h⟩, rfl⟩, e⟩
    · have := P.cross (mσ s) ⟨w, ⟨h, hw.2⟩, rfl⟩ hz
      exact ⟨_, ⟨σ s, ⟨(hσ s).1.le, le_rfl⟩, rfl⟩, by rw [← this]; exact e⟩
  · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨(hq _).1.trans hy.1, hy.2.trans (hq _).2⟩
    obtain ⟨z, hz, e⟩ := (a2 .left y hy').2 (by simp only [Side.sign]; linarith [hy.1])
    obtain ⟨z', hz', e'⟩ := (a2 .right y hy').2 (by simp only [Side.sign]; linarith [hy.2])
    obtain rfl := inj (e'.trans e.symm)
    refine ⟨z', ?_, e⟩
    rcases hz with (h | h) | ⟨w, hw, rfl⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨.left, h⟩)
    rcases hz' with (h | h) | ⟨v, hv, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨.right, h⟩)
    · exact Or.inl ((P.opp .right hw hv h.symm).symm ▸ P.zero)

/-! ### The far part -/

/-- The far part: beyond the circle of radius `ρ`, or late on a path. -/
def Fr (k : Side → ℝ → ℂ) (σ : Side → ℝ) (ρ : ℝ) (p : Sph) : Prop :=
  p = pole ∨ (∃ z, p = pt z ∧ ρ < ‖z‖) ∨ ∃ s, p ∈ pt '' (k s '' Icc (σ s) 2)

/-- `u` is joined to `∞` over the points with the property `Q`. -/
def Jn (f : SphereMap) (Q : Sph → Prop) (u : Sph) : Prop :=
  ∃ E : Set Sph, IsPreconnected E ∧ E ⊆ closure half ∧ u ∈ E ∧ pole ∈ E ∧ ∀ v ∈ E, Q (f v)

theorem Jn.trans {Q : Sph → Prop} {u v : Sph} (h : Jn f Q v) {E : Set Sph} (hE : IsPreconnected E) (hc : E ⊆ closure half) (hu : u ∈ E) (hv : v ∈ E)
    (hQ : ∀ w ∈ E, Q (f w)) : Jn f Q u := by
  obtain ⟨E', h1, h2, h3, h4, h5⟩ := h
  exact ⟨E ∪ E', hE.union v hv h3 h1, union_subset hc h2, Or.inl hu, Or.inr h4, fun w hw => hw.elim (hQ w) (h5 w)⟩

theorem norm_real (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]

section
variable {σ : Side → ℝ} {ρ : ℝ} {p q : Side → ℝ} (P : Pla N k τ R b) (C : Cp N k R b f) (L : Ln N k τ σ R f p q)
  (hτσ : ∀ s, σ s ∈ Ioo (τ s) 1) (hρ : ρ < R) (hN : ∀ z ∈ N, ‖z‖ ≤ ρ) (hk : ∀ s, ∀ u ∈ Icc 0 (σ s), ‖k s u‖ ≤ ρ)
include P C L hτσ hρ hN hk

theorem low_line {y : ℝ} {z : ℂ} (e : f (realPt y) = pt z) (hz : ρ < ‖z‖) : Jn f (Fr k σ ρ) (realPt y) := by
  have hs : ∃ s : Side, s.sign * p s ≤ s.sign * y := by
    by_contra h
    push Not at h
    have hb : ∀ w : ℂ, f (realPt y) = pt w → ‖w‖ ≤ ρ → False := fun w h1 h2 => by
      rw [OnePoint.coe_injective (e.symm.trans h1)] at hz
      exact absurd h2 (not_le.2 hz)
    have key : ∀ s : Side, ¬ s.sign * q s ≤ s.sign * y := fun s h1 => by
      obtain ⟨_, ⟨w, hw, rfl⟩, e'⟩ := L.front s y h1 (h s).le
      exact hb _ e'.symm (hk s w ⟨(P.τm s).1.le.trans hw.1, hw.2⟩)
    have k1 := key .left
    have k2 := key .right
    simp only [Side.sign] at k1 k2
    obtain ⟨w, hw, e'⟩ := L.inner y ⟨by linarith, by linarith⟩
    refine hb w e'.symm ?_
    rcases hw with hw | hw
    · exact hN w hw
    · obtain ⟨s, v, hv, rfl⟩ := mem_iUnion.1 hw
      exact hk s v ⟨hv.1, hv.2.trans (hτσ s).1.le⟩
  obtain ⟨s, hs⟩ := hs
  refine ⟨insert pole (realPt '' {y | s.sign * p s ≤ s.sign * y}), ray_conn (sgn_cvx s (Ici _) ordConnected_Ici) fun r =>
    (sgn_big (s.sign * p s) r s).imp fun _ h => ⟨h.1.le, h.2⟩, ?_, Or.inr ⟨y, hs, rfl⟩, Or.inl rfl, ?_⟩
  · rintro _ (rfl | ⟨y, -, rfl⟩)
    · exact N4_5.pole_mem_closure_half
    · exact line_cl y
  · rintro _ (rfl | ⟨y, hy, rfl⟩)
    · exact Or.inl C.at_far
    · rcases L.outer s y hy with ⟨x, hx, e⟩ | h
      · exact Or.inr (Or.inl ⟨x, e, by rw [norm_real]; exact hρ.trans_le (sgn_abs hx)⟩)
      · exact Or.inr (Or.inr ⟨s, h⟩)

omit L hτσ hN hk in
theorem low_out {u : Sph} (hu : u ∈ closure half) {z : ℂ} (hz : 0 < z.im) (hzR : R < ‖z‖) (e : f u = pt z) : Jn f (Fr k σ ρ) u := by
  have hc : IsPreconnected (insert pole (pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖})) := by
    refine ((out_conn R P.pos).image _ pt_cont.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine N15_3Acc.pole_mem_closure fun r => ?_
    have h : ‖(((|r| + R + 1 : ℝ) : ℂ) * Complex.I)‖ = |r| + R + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [abs_nonneg r, P.pos])]
    refine ⟨((|r| + R + 1 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith [abs_nonneg r, P.pos]
    · rw [h]; linarith [abs_nonneg r]
    · rw [h]; linarith [le_abs_self r, P.pos]
  refine ⟨_, lift P C.ext hc (insert_subset P.pole_cl ?_) (disjoint_left.2 ?_), inter_subset_left, ⟨hu, ?_⟩, ⟨N4_5.pole_mem_closure_half, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact subset_closure (P.outer hw.1 hw.2)
  · rintro _ (rfl | ⟨w, hw, rfl⟩) ⟨w', hw', e⟩
    · exact not_pole e
    · obtain rfl := OnePoint.coe_injective e
      exact lt_asymm hw.2 (P.near _ hw')
  · rw [mem_preimage, e]; exact Or.inr ⟨z, ⟨hz, hzR⟩, rfl⟩
  · rw [mem_preimage, C.at_far]; exact Or.inl rfl
  · rintro v ⟨-, h | ⟨w, hw, h⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨w, h.symm, hρ.trans hw.2⟩)

/-- **What lies over the far levels is joined to `∞` over the far part.** -/
theorem low {u : Sph} (hu : u ∈ closure half) (h : f u = pole ∨ ∃ z, f u = pt z ∧ ρ < ‖z‖) : Jn f (Fr k σ ρ) u := by
  rcases h with h | ⟨z, e, hz⟩
  · have := once P C.ext N4_5.pole_mem_closure_half hu (by rw [C.at_far]; exact fun ⟨z, _, e⟩ => not_pole e) (h.trans C.at_far.symm)
    subst this
    exact ⟨{pole}, isPreconnected_singleton, singleton_subset_iff.2 hu, rfl, rfl, by rintro _ rfl; exact Or.inl h⟩
  by_cases hh : u ∈ half
  swap
  · rcases on_line hu hh with rfl | ⟨y, rfl⟩
    · rw [C.at_far] at e; exact absurd e.symm not_pole
    · exact low_line P C L hτσ hρ hN hk e hz
  have hzD : pt z ∈ Do N k b := e ▸ im_in C.ext hh
  have hzi : 0 < z.im := pt_half.1 (Pla.Do_half hzD)
  by_cases hzR : R < ‖z‖
  · exact low_out P C hρ hu hzi hzR e
  have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hzi; simp at hzi
  -- outwards along the ray
  set γ : ℝ → Sph := fun t => pt ((t : ℂ) * z) with hγ
  have γc : Continuous γ := pt_cont.comp (by fun_prop)
  have γn : ∀ t : ℝ, 1 ≤ t → ‖(t : ℂ) * z‖ = t * ‖z‖ := fun t ht => by rw [norm_mul, norm_real, abs_of_nonneg (by linarith)]
  have γi : ∀ t : ℝ, 1 ≤ t → 0 < ((t : ℂ) * z).im := fun t ht => by rw [Complex.im_ofReal_mul]; exact mul_pos (by linarith) hzi
  have γ1 : γ 1 = pt z := by simp [hγ]
  set T : ℝ := 2 * R / ‖z‖ with hT
  have hT1 : 1 ≤ T := by rw [hT, le_div_iff₀ hn]; linarith [not_lt.1 hzR, P.pos]
  have hTR : R < ‖(T : ℂ) * z‖ := by rw [γn T hT1, hT, div_mul_cancel₀ _ hn.ne']; linarith [P.pos]
  have inD : ∀ S : Set ℝ, IsPreconnected S → (1 : ℝ) ∈ S → (∀ t ∈ S, 1 ≤ t ∧ (t : ℂ) * z ∉ Al N k) → γ '' S ⊆ Do N k b := fun S hS h1 h2 => by
    have h3 : γ '' S ⊆ (Kc N k)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (h | ⟨w, hw, e⟩)
      · exact h (pt_half.2 (γi t (h2 t ht).1))
      · exact (h2 t ht).2 (OnePoint.coe_injective e ▸ hw)
    have h4 := (hS.image γ γc.continuousOn).subset_connectedComponentIn (mem_image_of_mem γ h1) h3
    rw [γ1] at h4
    rwa [Do, connectedComponentIn_eq hzD]
  obtain ⟨t, ht1, htD, hte⟩ : ∃ t : ℝ, 1 ≤ t ∧ γ '' Icc 1 t ⊆ closure (Do N k b) ∧ (R < ‖(t : ℂ) * z‖ ∨ (t : ℂ) * z ∈ Al N k) := by
    set S : Set ℝ := Icc 1 T ∩ (fun t : ℝ => (t : ℂ) * z) ⁻¹' Al N k with hS
    have hSc : IsCompact S := isCompact_Icc.inter_right (P.Al_compact.isClosed.preimage (by fun_prop))
    by_cases hne : S.Nonempty
    · have hm := hSc.sInf_mem hne
      set t := sInf S with ht
      have hlt : ∀ r ∈ Ico 1 t, 1 ≤ r ∧ (r : ℂ) * z ∉ Al N k := fun r hr => ⟨hr.1, fun h =>
        absurd (csInf_le hSc.bddBelow ⟨⟨hr.1, hr.2.le.trans hm.1.2⟩, h⟩) (not_le.2 hr.2)⟩
      have h1t : 1 < t := by
        refine lt_of_le_of_ne hm.1.1 fun h => ?_
        have h2 : (t : ℂ) * z ∈ Al N k := hm.2
        rw [← h, Complex.ofReal_one, one_mul] at h2
        exact Pla.Do_sub hzD (Or.inr ⟨z, h2, rfl⟩)
      have h3 := inD (Ico 1 t) isPreconnected_Ico ⟨le_rfl, h1t⟩ hlt
      refine ⟨t, hm.1.1, ?_, Or.inr hm.2⟩
      rw [← closure_Ico h1t.ne]
      exact (image_closure_subset_closure_image γc).trans (closure_mono h3)
    · refine ⟨T, hT1, (inD (Icc 1 T) isPreconnected_Icc ⟨le_rfl, hT1⟩ fun r hr => ⟨hr.1, fun h => hne ⟨r, hr, h⟩⟩).trans subset_closure, Or.inl hTR⟩
  obtain ⟨v, hv, ev⟩ := im_ex C.ext (htD ⟨t, ⟨ht1, le_rfl⟩, rfl⟩)
  have hbig : ∀ r : ℝ, 1 ≤ r → ρ < ‖(r : ℂ) * z‖ := fun r hr => by rw [γn r hr]; nlinarith
  have hj : Jn f (Fr k σ ρ) v := by
    rcases hte with h | h
    · exact low_out P C hρ hv (γi t ht1) h ev
    · have hv' : v ∉ half := fun h' => Pla.Do_sub (im_in C.ext h') (Or.inr ⟨_, h, ev.symm⟩)
      rcases on_line hv hv' with rfl | ⟨y, rfl⟩
      · rw [C.at_far] at ev; exact absurd ev.symm not_pole
      · exact low_line P C L hτσ hρ hN hk ev (hbig t ht1)
  refine hj.trans (lift P C.ext (isPreconnected_Icc.image γ γc.continuousOn) htD (disjoint_left.2 ?_)) inter_subset_left
    ⟨hu, 1, ⟨le_rfl, ht1⟩, γ1.trans e.symm⟩ ⟨hv, t, ⟨ht1, le_rfl⟩, ev.symm⟩ ?_
  · rintro _ ⟨r, hr, rfl⟩ ⟨w, hw, e⟩
    exact absurd (hN w hw) (not_le.2 (OnePoint.coe_injective e ▸ hbig r hr.1))
  · rintro w ⟨-, r, hr, e⟩
    exact Or.inr (Or.inl ⟨_, e.symm, hbig r hr.1⟩)

/-- **What lies over the beginning of a path to the far levels, off `N` and the flanks, is joined to `∞`** over the far part and the path. -/
theorem stray {u : Sph} (hu : u ∈ closure half) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = f u)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ closure half ∧ γ r ∉ pt '' N ∧ ∀ s, γ r ∉ pt '' (k s '' Icc 0 1)) (h1 : γ 1 ∉ pt '' Metric.ball 0 R) :
    Jn f (fun p => Fr k σ ρ p ∨ p ∈ γ '' Icc 0 1) u := by
  have hO : IsOpen (pt '' Metric.ball (0 : ℂ) R) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  set S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (pt '' Metric.ball 0 R)ᶜ with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) inter_subset_left
  have hm := hSc.sInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  set t := sInf S with ht
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hm.1.2
  have hlt : ∀ r ∈ Ico 0 t, γ r ∈ pt '' Metric.ball 0 R := fun r hr => by
    by_contra h
    exact absurd (csInf_le hSc.bddBelow ⟨⟨hr.1, hr.2.le.trans hm.1.2⟩, h⟩) (not_le.2 hr.2)
  have hD : γ '' Icc 0 t ⊆ closure (Do N k b) := by
    rcases hm.1.1.eq_or_lt with h | h
    · rw [← h, Icc_self, image_singleton, singleton_subset_iff, h0]; exact im_cl C.ext hu
    have key : ∀ r ∈ Ico 0 t, γ r ∈ closure (Do N k b) → γ r ∈ Do N k b := fun r hr hcl => by
      have hr1 : r ∈ Icc (0 : ℝ) 1 := hsub (Ico_subset_Icc_self hr)
      obtain ⟨z, hz, e⟩ := hlt r hr
      obtain ⟨g1, g2, g3⟩ := hc r hr1
      have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
      have hA : z ∉ Al N k := by
        rintro (h | h)
        · exact g2 ⟨z, h, e⟩
        · obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.1 h
          rcases le_total w 1 with h | h
          · exact g3 s ⟨_, ⟨w, ⟨hw.1, h⟩, rfl⟩, e⟩
          · exact absurd (P.ke s w ⟨h, hw.2⟩) hzR.ne
      refine P.Do_cl hcl ?_
      rintro (h | ⟨w, hw, e'⟩)
      · rcases on_line g1 h with h | ⟨x, h⟩
        · exact not_pole (e.trans h)
        · obtain rfl : z = x := OnePoint.coe_injective (e.trans h)
          exact hA (P.real_shut (by rwa [norm_real] at hzR) (h ▸ hcl))
      · exact hA (OnePoint.coe_injective (e'.trans e.symm) ▸ hw)
    have hG : IsPreconnected (γ '' Ico 0 t) := isPreconnected_Ico.image _ (hγ.mono (Ico_subset_Icc_self.trans hsub))
    have hGD : γ '' Ico 0 t ⊆ Do N k b := by
      refine hG.subset_left_of_subset_union P.Do_open isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩
        by_cases h : γ r ∈ closure (Do N k b)
        · exact Or.inl (key r hr h)
        · exact Or.inr h
      · exact ⟨_, ⟨0, ⟨le_rfl, h⟩, rfl⟩, key 0 ⟨le_rfl, h⟩ (h0 ▸ im_cl C.ext hu)⟩
    have h2 := (hγ.mono (by rw [closure_Ico h.ne]; exact hsub) : ContinuousOn γ (closure (Ico 0 t))).image_closure
    rw [closure_Ico h.ne] at h2
    exact h2.trans (closure_mono hGD)
  obtain ⟨v, hv, ev⟩ := im_ex C.ext (hD ⟨t, ⟨hm.1.1, le_rfl⟩, rfl⟩)
  have hj : Jn f (Fr k σ ρ) v := by
    refine low P C L hτσ hρ hN hk hv ?_
    have h2 : f v ∉ pt '' Metric.ball 0 R := ev ▸ hm.2
    induction hfv : f v using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z =>
      refine Or.inr ⟨z, rfl, hρ.trans_le (not_lt.1 fun h => h2 ⟨z, mem_ball_zero_iff.2 h, hfv.symm⟩)⟩
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := hj
  refine Jn.trans (v := v) ⟨E, e1, e2, e3, e4, fun w hw => Or.inl (e5 w hw)⟩
    (lift P C.ext (isPreconnected_Icc.image γ (hγ.mono hsub)) hD (disjoint_left.2 ?_)) inter_subset_left
    ⟨hu, 0, ⟨le_rfl, hm.1.1⟩, h0⟩ ⟨hv, t, ⟨hm.1.1, le_rfl⟩, ev.symm⟩ fun w hw => Or.inr (image_mono hsub hw.2)
  rintro _ ⟨r, hr, rfl⟩
  exact (hc r (hsub hr)).2.1
end

end IGBlueprint.Lib.N11_4Tfc
