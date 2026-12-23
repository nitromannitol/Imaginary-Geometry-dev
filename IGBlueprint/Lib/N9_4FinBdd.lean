import IGBlueprint.Lib.N9_4FinMix2

/-!
# Node 9.4: bounds for the density in terms of the side derivatives

`dens_bdd`: the density of a profile is bounded when the side derivatives at its marks are bounded.
`eW_bdd`: the same for the weights of the changed ends, from above and from below.
`Q_real`: the signed law as a quotient of integrals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- Powers of numbers between two positive bounds are bounded. -/
theorem rpow_bdd {l : ℝ} (hl : 0 < l) (L e : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ t, l ≤ t → t ≤ L → t ^ e ≤ K := by
  refine ⟨max 1 (max (l ^ e) (L ^ e)), le_max_left _ _, fun t h1 h2 => ?_⟩
  have ht : 0 < t := hl.trans_le h1
  rcases le_total 0 e with he | he
  · exact (Real.rpow_le_rpow ht.le h2 he).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (Real.rpow_le_rpow_of_nonpos hl h1 he).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- The pair factors are bounded. -/
theorem pr_bdd (k : ℝ) (s : Side) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (d d' : ℝ × ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c, Good c → 0 ≤ pr k c (s.sign * x, d) (s.sign * y, d') ∧
      pr k c (s.sign * x, d) (s.sign * y, d') ≤ K := by
  have hq : (x / y) ^ (1 / 48 : ℝ) < 1 :=
    Real.rpow_lt_one (div_nonneg hx.le (hx.trans hxy).le) ((div_lt_one (hx.trans hxy)).2 hxy) (by norm_num)
  obtain ⟨K, hK, h⟩ := rpow_bdd (l := 1 - (x / y) ^ (1 / 48 : ℝ)) (by linarith) 1
    ((d.1 * d'.1 - d.2 * d'.2) / (2 * k))
  refine ⟨K, hK, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := ratio_le hc (s := s) hx hxy
  exact ⟨Real.rpow_nonneg (by linarith) _, h _ (by linarith) (by linarith)⟩

/-- A finite product of bounded factors. -/
theorem prod_bdd {α : Type*} (l : List α) (f : α → Curve → ℝ)
    (h : ∀ m ∈ l, ∃ K : ℝ, 1 ≤ K ∧ ∀ c, Good c → 0 ≤ f m c ∧ f m c ≤ K) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c, Good c → 0 ≤ (l.map fun m => f m c).prod ∧ (l.map fun m => f m c).prod ≤ K := by
  induction l with
  | nil => exact ⟨1, le_rfl, fun c _ => by simp⟩
  | cons m l ih =>
    obtain ⟨K, hK, h1⟩ := h m List.mem_cons_self
    obtain ⟨K', hK', h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨K * K', one_le_mul_of_one_le_of_one_le hK hK', fun c hc => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (h1 c hc).1 (h2 c hc).1, mul_le_mul (h1 c hc).2 (h2 c hc).2 (h2 c hc).1 (by linarith)⟩

theorem LF_bdd (k : ℝ) (s : Side) (L : ℝ) (l : List Dt) (hl : l.Pairwise fun m m' => m.1 * s.sign < m'.1 * s.sign)
    (hp : ∀ m ∈ l, 0 < m.1 * s.sign) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c, Good c → (∀ m ∈ l, sideD c m.1 ≤ L) →
      0 ≤ LF k c l ∧ LF k c l ≤ K := by
  induction l with
  | nil => exact ⟨1, le_rfl, fun c _ _ => by simp [LF]⟩
  | cons m l ih =>
    rw [List.pairwise_cons] at hl
    have hm := hp m List.mem_cons_self
    have hsm : ∀ m : Dt, m = (s.sign * (m.1 * s.sign), m.2) := fun m => by
      refine Prod.ext ?_ rfl
      show m.1 = _
      rw [mul_comm m.1, ← mul_assoc, sign_sq, one_mul]
    obtain ⟨K₁, h1, h1'⟩ := rpow_bdd (l := 1 / 48) (by norm_num) L (hExponent k m.2.1 - hExponent k m.2.2)
    obtain ⟨K₂, h2, h2'⟩ := prod_bdd l (fun m' c => pr k c m m') fun m' hm' => by
      rw [hsm m, hsm m']
      exact pr_bdd k s hm (hl.1 m' hm') _ _
    obtain ⟨K₃, h3, h3'⟩ := ih hl.2 fun x hx => hp x (List.mem_cons_of_mem _ hx)
    refine ⟨K₁ * K₂ * K₃, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3,
      fun c hc hD => ?_⟩
    have hray : m.1 ∈ s.ray := by show 0 < s.sign * m.1; rw [mul_comm]; exact hm
    have hge := hc.ge hray
    obtain ⟨b1, b2⟩ := h2' c hc
    obtain ⟨c1, c2⟩ := h3' c hc fun x hx => hD x (List.mem_cons_of_mem _ hx)
    have a1 : 0 ≤ pw k c m := Real.rpow_nonneg (by linarith) _
    have a2 : pw k c m ≤ K₁ := h1' _ hge (hD m List.mem_cons_self)
    rw [LF]
    exact ⟨mul_nonneg (mul_nonneg a1 b1) c1, mul_le_mul (mul_le_mul a2 b2 b1 (by linarith)) c2 c1 (by positivity)⟩

/-- The marks of a profile. -/
def mks (p : Profile) (s : Side) : List ℝ := (p.wall s).steps.map fun m => s.sign * m.1

/-- **The density is bounded when the side derivatives are.** -/
theorem dens_bdd (k : ℝ) {p : Profile} (hp : p.valid) (h1 : p.one = none) (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c, Good c → (∀ s, ∀ x ∈ mks p s, sideD c x ≤ L) → p.density k c ≤ K := by
  have key : ∀ s, ∃ K : ℝ, 1 ≤ K ∧ ∀ c, Good c → (∀ x ∈ mks p s, sideD c x ≤ L) →
      0 ≤ p.factor k s c ∧ p.factor k s c ≤ K := fun s => by
    have hu := (N7_3Fin.valid_iff _).1 (hp.1 s)
    have e : ∀ t : ℝ, s.sign * t * s.sign = t := fun t => by rw [mul_right_comm, sign_sq, one_mul]
    obtain ⟨K, hK, h⟩ := LF_bdd k s L (dat s (p.wall s))
      (by
        unfold dat; rw [List.pairwise_map]
        exact hu.1.imp fun {m m'} h => by simp only [e]; exact h)
      (fun m hm => by
        obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        simp only [e]; exact hu.2 m' hm')
    refine ⟨K, hK, fun c hc hD => ?_⟩
    rw [factor_wf h1, wf_eq]
    refine h c hc fun m hm => ?_
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact hD _ (List.mem_map.2 ⟨m', hm', rfl⟩)
  obtain ⟨K₁, h1, h1'⟩ := key .left
  obtain ⟨K₂, h2, h2'⟩ := key .right
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le h1 h2, fun c hc hD => ?_⟩
  exact mul_le_mul (h1' c hc (hD _)).2 (h2' c hc (hD _)).2 (h2' c hc (hD _)).1 (by linarith)

/-- **The weights of the changed ends are bounded when the side derivatives are.** -/
theorem eW_bdd (k : ℝ) (fb ft : Bool) (s : Side) (u : Wall) (L : ℝ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (a b : ℝ), 0 < a → 0 < b → ∀ c, Good c → sideD c (s.sign * a) ≤ L → sideD c (s.sign * b) ≤ L →
      1 / K ≤ eW k fb ft a b s u c ∧ eW k fb ft a b s u c ≤ K := by
  have two : ∀ (f : Bool) (e : ℝ), ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 / 48 ≤ t → t ≤ L →
      1 / K ≤ (if f then t ^ e else 1) ∧ (if f then t ^ e else 1) ≤ K := fun f e => by
    obtain ⟨K₁, h1, h1'⟩ := rpow_bdd (l := 1 / 48) (by norm_num) L e
    obtain ⟨K₂, h2, h2'⟩ := rpow_bdd (l := 1 / 48) (by norm_num) L (-e)
    refine ⟨max K₁ K₂, le_max_of_le_left h1, fun t ht ht' => ?_⟩
    have ht0 : 0 < t := by linarith
    have hK : 0 < max K₁ K₂ := lt_max_of_lt_left (by linarith)
    cases f
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨(div_le_one hK).2 (le_max_of_le_left h1), le_max_of_le_left h1⟩
    · simp only [ite_true]
      refine ⟨?_, (h1' t ht ht').trans (le_max_left _ _)⟩
      have h3 := (h2' t ht ht').trans (le_max_right K₁ K₂)
      rw [Real.rpow_neg ht0.le] at h3
      rw [one_div]
      exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos ht0 _) h3
  obtain ⟨K₁, h1, h1'⟩ := two fb (hExponent k (2 * u.bottom))
  obtain ⟨K₂, h2, h2'⟩ := two ft (hExponent k (-2 * u.top))
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le h1 h2, fun a b ha hb c hc hD hD' => ?_⟩
  obtain ⟨a1, a2⟩ := h1' _ (hc.ge (ray_mul ha)) hD
  obtain ⟨b1, b2⟩ := h2' _ (hc.ge (ray_mul hb)) hD'
  have p1 : 0 < 1 / K₁ := by positivity
  have p2 : 0 < 1 / K₂ := by positivity
  unfold eW
  constructor
  · calc 1 / (K₁ * K₂) = 1 / K₁ * (1 / K₂) := by rw [one_div_mul_one_div]
      _ ≤ _ := mul_le_mul a1 b1 p2.le (p1.le.trans a1)
  · exact mul_le_mul a2 b2 (p2.le.trans b1) (by linarith)

end IGBlueprint.Lib.N9_4Fin
