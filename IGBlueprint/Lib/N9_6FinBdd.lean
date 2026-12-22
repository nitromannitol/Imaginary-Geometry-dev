import IGBlueprint.Lib.N9_6FinBn

/-!
# Node 9.6: bounds of the density, and asymptotic independence, one shore

`dens_bdd`, `eW_bdd`: bounds in terms of the side derivatives on the shore `s`. `eW_ratio`, `mix_ends`: the
weights of the changed ends are asymptotically independent of the path. The proofs are those of node 9.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N9_6Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_2Fin (Nrm gS pk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The pair factors are bounded. -/
theorem pr_bdd (k : ℝ) (s : Side) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (d d' : ℝ × ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c, G1 s c → 0 ≤ pr k c (s.sign * x, d) (s.sign * y, d') ∧
      pr k c (s.sign * x, d) (s.sign * y, d') ≤ K := by
  have hq : (x / y) ^ (1 / 48 : ℝ) < 1 :=
    Real.rpow_lt_one (div_nonneg hx.le (hx.trans hxy).le) ((div_lt_one (hx.trans hxy)).2 hxy) (by norm_num)
  obtain ⟨K, hK, h⟩ := rpow_bdd (l := 1 - (x / y) ^ (1 / 48 : ℝ)) (by linarith) 1
    ((d.1 * d'.1 - d.2 * d'.2) / (2 * k))
  refine ⟨K, hK, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := ratio_le hc (s := s) hx hxy
  exact ⟨Real.rpow_nonneg (by linarith) _, h _ (by linarith) (by linarith)⟩

/-- A finite product of bounded factors. -/
theorem prod_bdd {s : Side} {α : Type*} (l : List α) (f : α → Curve → ℝ)
    (h : ∀ m ∈ l, ∃ K : ℝ, 1 ≤ K ∧ ∀ c, G1 s c → 0 ≤ f m c ∧ f m c ≤ K) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c, G1 s c → 0 ≤ (l.map fun m => f m c).prod ∧ (l.map fun m => f m c).prod ≤ K := by
  induction l with
  | nil => exact ⟨1, le_rfl, fun c _ => by simp⟩
  | cons m l ih =>
    obtain ⟨K, hK, h1⟩ := h m List.mem_cons_self
    obtain ⟨K', hK', h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨K * K', one_le_mul_of_one_le_of_one_le hK hK', fun c hc => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (h1 c hc).1 (h2 c hc).1, mul_le_mul (h1 c hc).2 (h2 c hc).2 (h2 c hc).1 (by linarith)⟩

theorem LF_bdd (k : ℝ) (s : Side) (L : ℝ) (l : List Dt) (hl : l.Pairwise fun m m' => m.1 * s.sign < m'.1 * s.sign)
    (hp : ∀ m ∈ l, 0 < m.1 * s.sign) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c, G1 s c → (∀ m ∈ l, sideD c m.1 ≤ L) →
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

/-- The factor of a wall is bounded when the side derivatives at its marks are. -/
theorem wf_bdd (k : ℝ) (s : Side) {u : Wall} (hu : u.valid) (L : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c, G1 s c →
    (∀ m ∈ u.steps, sideD c (s.sign * m.1) ≤ L) → 0 ≤ wf k s u c ∧ wf k s u c ≤ K := by
  have hu := (N7_3Fin.valid_iff _).1 hu
  have e : ∀ t : ℝ, s.sign * t * s.sign = t := fun t => by rw [mul_right_comm, sign_sq, one_mul]
  obtain ⟨K, hK, h⟩ := LF_bdd k s L (dat s u)
    (by
      unfold dat; rw [List.pairwise_map]
      exact hu.1.imp fun {m m'} h => by simp only [e]; exact h)
    (fun m hm => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
      simp only [e]; exact hu.2 m' hm')
  refine ⟨K, hK, fun c hc hD => ?_⟩
  rw [wf_eq]
  refine h c hc fun m hm => ?_
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  exact hD _ hm'

/-- **The weights of the changed ends are bounded when the side derivatives are.** -/
theorem eW_bdd (k : ℝ) (fb ft : Bool) (s : Side) (u : Wall) (L : ℝ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (a b : ℝ), 0 < a → 0 < b → ∀ c, G1 s c → sideD c (s.sign * a) ≤ L → sideD c (s.sign * b) ≤ L →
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

/-! ### Paths with the same stubs -/

theorem same_start {j : ℕ} {c c' : Curve} {s : Side} (hM : Mid s c) (hM' : Mid s c') (h : ends j c = ends j c') :
    ∀ᶠ p in 𝓝 (pt 0), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace) :=
  (near_same hM.simple hM.chord.1 (ends_pos j) (congrArg Prod.fst h)).and
    (near_same hM'.simple hM'.chord.1 (ends_pos j) (congrArg Prod.fst h).symm)

theorem same_end {j : ℕ} {c c' : Curve} {s : Side} (hM : Mid s c) (hM' : Mid s c') (h : ends j c = ends j c') :
    ∀ᶠ p in 𝓝 pole, (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace) := by
  have hs : ∀ {c : Curve}, Mid s c → c.rev.start = pole := fun hc => (N6_3.start_rev _).trans hc.chord.2.1
  have h1 := near_same (N14_1.simple_rev hM.simple) (hs hM) (ends_pos j) (congrArg Prod.snd h)
  have h2 := near_same (N14_1.simple_rev hM'.simple) (hs hM') (ends_pos j) (congrArg Prod.snd h).symm
  simp only [N14_1.trace_rev_eq] at h1 h2
  exact h1.and h2

/-- **Paths with the same end stubs have asymptotically equal weights.** -/
theorem eW_ratio {j : ℕ} {s : Side} {c c' : Curve} (hc : G1 s c) (hc' : G1 s c') (h : ends j c = ends j c') (k : ℝ)
    (fb ft : Bool) (u : Wall) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (la : Tendsto a atTop (𝓝 0)) (lb : Tendsto b atTop atTop) :
    R1 (fun n => eW k fb ft (a n) (b n) s u c) fun n => eW k fb ft (a n) (b n) s u c' := by
  have p1 : ∀ {c : Curve}, G1 s c → ∀ {t : ℝ}, 0 < t → 0 < sideD c (s.sign * t) := fun hc t ht =>
    hc.2.sideD_pos (ray_mul ht)
  have r1 : R1 (fun n => sideD c (s.sign * a n)) fun n => sideD c' (s.sign * a n) :=
    ⟨fun n => ⟨p1 hc (ha n), p1 hc' (ha n)⟩, ratio_bot hc.1 hc'.1 hc.2 hc'.2 (same_start hc.1 hc'.1 h)
      (fun n => ray_mul (ha n)) (by simpa using la.const_mul s.sign)⟩
  have r2 : R1 (fun n => sideD c (s.sign * b n)) fun n => sideD c' (s.sign * b n) :=
    ⟨fun n => ⟨p1 hc (hb n), p1 hc' (hb n)⟩, ratio_top hc.1 hc'.1 hc.2 hc'.2 (same_end hc.1 hc'.1 h)
      (fun n => ray_mul (hb n)) (lb.congr fun n => by
        rw [abs_mul, N6_5Fin.abs_sign, one_mul, abs_of_pos (hb n)])⟩
  cases fb <;> cases ft <;> simp only [eW, ite_true, ite_false, Bool.false_eq_true]
  · exact R1.one.mul R1.one
  · exact R1.one.mul (r2.rpow _)
  · exact (r1.rpow _).mul R1.one
  · exact (r1.rpow _).mul (r2.rpow _)

/-- **Under trivial end germs**, bounded functions determined by the stubs in the limit are asymptotically
independent of the path. -/
theorem mix_ends {P : Measure Curve} [IsProbabilityMeasure P] (hP : EndTrivial P) {Gd : Curve → Prop} (hG : ∀ᵐ c ∂P, Gd c)
    {F : ℕ → Curve → ℝ} (hF : ∀ n, AEMeasurable (F n) P) {C : ℝ} (hC : ∀ n, ∀ᵐ c ∂P, |F n c| ≤ C)
    (h : ∀ j c c', Gd c → Gd c' → ends j c = ends j c' →
      Tendsto (fun n => F n c - F n c') atTop (𝓝 0))
    {g : Curve → ℝ} (hg : AEMeasurable g P) {D : ℝ} (hD : ∀ᵐ c ∂P, |g c| ≤ D) :
    Tendsto (fun n => ∫ c, g c * F n c ∂P - (∫ c, g c ∂P) * ∫ c, F n c ∂P) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by obtain ⟨c, hc⟩ := (hC 0).exists; exact (abs_nonneg _).trans hc
  have hD0 : 0 ≤ D := by obtain ⟨c, hc⟩ := hD.exists; exact (abs_nonneg _).trans hc
  have hcm : ∀ C : ℝ, Measurable (clp C) := fun C => measurable_const.max (measurable_id.min measurable_const)
  set F' : ℕ → Curve → ℝ := fun n c => clp C ((hF n).mk _ c) with hF'
  set g' : Curve → ℝ := fun c => clp D (hg.mk _ c) with hg'
  have e1 : ∀ᵐ c ∂P, ∀ n, F n c = F' n c := ae_all_iff.2 fun n => by
    filter_upwards [(hF n).ae_eq_mk, hC n] with c h1 h2
    show _ = clp C _
    rw [← h1, clp_eq h2]
  have e2 : ∀ᵐ c ∂P, g c = g' c := by
    filter_upwards [hg.ae_eq_mk, hD] with c h1 h2
    show _ = clp D _
    rw [← h1, clp_eq h2]
  have key := mixing (P := P) (S := ends) measurable_ends ends_anti (fun A hA => zero_one hP hA)
    (F := F') (fun n => (hcm C).comp (hF n).measurable_mk) (C := C) (fun n c => clp_le hC0 _)
    (G := {c | Gd c ∧ ∀ n, F n c = F' n c}) (hG.and e1)
    (fun j c hc c' hc' hj => (h j c c' hc.1 hc'.1 hj).congr fun n => by rw [hc.2 n, hc'.2 n])
    (g := g') ((hcm D).comp hg.measurable_mk) (D := D) (fun c => clp_le hD0 _)
  refine key.congr fun n => ?_
  rw [integral_congr_ae (e2.mono fun c hc => hc), integral_congr_ae (e1.mono fun c hc => hc n)]
  congr 1
  exact integral_congr_ae ((e1.and e2).mono fun c hc => by
    show g' c * F' n c = g c * F n c
    rw [hc.1 n, hc.2])

end IGBlueprint.Lib.N9_6Fin
