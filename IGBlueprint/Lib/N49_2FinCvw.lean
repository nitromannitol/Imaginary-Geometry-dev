import IGBlueprint.Lib.N49_2FinLaw
import IGBlueprint.Lib.N49_1FinRst

/-!
# Node 49.2, step `CovStep`: the word of the root and the word with one mark

`km i c`: the map of radial paths which turns by `c` and keeps the mark `i`. `turns_rc`: it takes the law of the word `rc α K s` to the law of
a word with one mark. `ker_rc`: so the kernel at this word is the image of the kernel at `rc α K s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N49_1Fin (ow sum_ow ordered_ow harm_ow cq)
open IGBlueprint.Lib.N36_2Fin.Rad (live_one Turns Hst kernel_image rot meas_rot cc cis_add cis_mul_neg cis_neg_mul map_turn dom_turn chi_eq)

variable {K α c q μ β : ℝ} {s : Side} {r : Radial} {i : ℕ}

/-! ### The map of paths -/

/-- Turn by `c` and keep the mark `i`. -/
def km (i : ℕ) (c : ℝ) (r : Radial) : Radial := ⟨fun t => r.W t + c, fun j t => if j = 0 then r.V i t + (c - 2 * π) else 0, r.life⟩

theorem km_V {j : ℕ} (h : j ≠ 0) : (km i c r).V j = fun _ => 0 := funext fun _ => ite_eq_right h

theorem cont_km (h : r ∈ Cset) : km i c r ∈ Cset := by
  refine ⟨h.1.add continuous_const, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj; exact (h.2 i).add continuous_const
  · rw [km_V hj]; exact continuous_const

/-- The map with a guard. -/
def km' (i : ℕ) (c : ℝ) (r : Radial) : Radial := if r ∈ Cset then km i c r else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem km'_eq (h : r ∈ Cset) : km' i c r = km i c r := ite_eq_left h

theorem measurable_km' (i : ℕ) (c : ℝ) : Measurable (km' i c) := by
  refine N35_2Fin.measurable_of_mem (fun t => ?_) (fun j t => ?_) ?_ fun r => ?_
  · have : (fun x => (km' i c x).W t) = fun x => if x ∈ Cset then x.W t + c else 0 := by
      funext x; unfold km'; split_ifs <;> rfl
    rw [this]; exact ((N35_2Fin.measurable_W t).add_const _).ite measurableSet_Cset measurable_const
  · have : (fun x => (km' i c x).V j t) = fun x => if x ∈ Cset then (if j = 0 then x.V i t + (c - 2 * π) else 0) else 0 := by
      funext x; unfold km'; split_ifs with h h' <;> first | rfl | (subst h'; rfl) | exact congrFun (km_V h') t
    rw [this]
    refine Measurable.ite measurableSet_Cset ?_ measurable_const
    split_ifs
    · exact (N35_2Fin.measurable_V i t).add_const _
    · exact measurable_const
  · have : (fun x => (km' i c x).life) = fun x => if x ∈ Cset then x.life else ⊤ := by
      funext x; unfold km'; split_ifs <;> rfl
    rw [this]; exact OneUnique.measurable_life.ite measurableSet_Cset measurable_const
  · unfold km'
    split_ifs with h
    · exact cont_km h
    · exact ⟨continuous_const, fun _ => continuous_const⟩

/-- The map on the past. -/
def kmQ (i : ℕ) (c : ℝ) (z : Hst) : Hst := (fun t => z.1 t + c, fun j t => if j = 0 then z.2.1 i t + (c - 2 * π) else 0, z.2.2)

theorem measurable_kmQ (i : ℕ) (c : ℝ) : Measurable (kmQ i c) := by
  refine (Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_fst).add_const _).prodMk (Measurable.prodMk ?_ measurable_snd.snd)
  refine Measurable.of_eval fun j => Measurable.of_eval fun t => ?_
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    exact ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd.fst)).add_const _
  · simp only [hj, ite_false]; exact measurable_const

theorem past_km (t : ℝ≥0) : (km i c r).past t = kmQ i c (r.past t) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j u
  by_cases hj : j = 0
  · subst hj; rfl
  · show (if j = 0 then _ else _) = (if j = 0 then _ else _)
    rw [ite_eq_right hj, ite_eq_right hj]

/-! ### The words -/

/-- The start of the mark of the root. -/
def vs (s : Side) (α : ℝ) : ℝ := 2 * α + s.select (2 * π) 0

/-- The word with one mark. -/
abbrev os (s : Side) (α c K : ℝ) : CircleWord := ow (2 * α) (vs s α) c K

theorem vs_gap (s : Side) (α : ℝ) : vs s α - 2 * α ∈ Icc 0 (2 * π) := by
  have h : vs s α - 2 * α = s.select (2 * π) 0 := by unfold vs; ring
  rw [h]
  cases s
  · exact ⟨by show (0:ℝ) ≤ 2 * π; positivity, le_rfl⟩
  · exact ⟨le_rfl, by show (0:ℝ) ≤ 2 * π; positivity⟩

theorem live_cut (hK : narrow K) (r : Radial) (t : ℝ≥0) : ¬(r.atCut (rc α K s) t).killed := by
  have key : ∀ x, -2 < (r.atCut (rc α K s) t).atGap x := fun x => by
    have h1 : (r.atCut (rc α K s) t).atGap x = ∑ j : Fin 5, if (r.atCut (rc α K s) t).gap ⟨j, j.2⟩ = x then (rc α K s).ρ ⟨j, j.2⟩ else 0 := rfl
    rw [h1, Fin.sum_univ_five]
    have e0 : (rc α K s).ρ ⟨0, by simp [rc]⟩ = 0 := rfl
    have e1 : (rc α K s).ρ ⟨1, by simp [rc]⟩ = s.select 0 (K - 6) := rfl
    have e2 : (rc α K s).ρ ⟨2, by simp [rc]⟩ = 0 := rfl
    have e3 : (rc α K s).ρ ⟨3, by simp [rc]⟩ = s.select (K - 6) 0 := rfl
    have e4 : (rc α K s).ρ ⟨4, by simp [rc]⟩ = 0 := rfl
    have hK1 := hK.1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, e0, e1, e2, e3, e4,
      ite_self, zero_add, add_zero]
    cases s
    · show -2 < (if _ then (0:ℝ) else 0) + if _ then K - 6 else 0
      split_ifs <;> linarith
    · show -2 < (if _ then K - 6 else 0) + if _ then (0:ℝ) else 0
      split_ifs <;> linarith
  rintro (h | h)
  · exact absurd h (not_le.2 (key _))
  · exact absurd h (not_le.2 (key _))

theorem live_word (hK : narrow K) : ¬(rc α K s).killed := by
  have h := live_cut (s := s) (α := α) hK ⟨fun _ => 2 * α, fun j _ => ((rc α K s).data.getD j (0,0,0)).1, ⊤⟩ 0
  exact h

theorem gap_km (j : (os s α c K).Idx) : (km (ix s) c r).gap (os s α c K) j = r.gap (rc α K s) (ixr s α K) := by
  have : j = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  rw [gap_ixr]
  funext t
  show r.V (ix s) t + (c - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + c) = r.V (ix s) t - r.W t
  push_cast; ring

theorem force_km (t : ℝ≥0) : ∑ j, (os s α c K).ρ j * cotInt ((km (ix s) c r).gap (os s α c K) j) t =
    ∑ j, (rc α K s).ρ j * cotInt (r.gap (rc α K s) j) t := by
  have h1 : ∑ j, (rc α K s).ρ j * cotInt (r.gap (rc α K s) j) t = ∑ j : (rc α K s).Idx, (rc α K s).ρ j * (fun k : ℕ => cotInt (gq k r) t) j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    funext u
    show r.V j u + (rc α K s).offset j - r.W u = r.V j u - r.W u
    rw [turn_ixr, add_zero]
  refine Eq.trans ?_ (h1.trans (sum_rc s α K fun k : ℕ => cotInt (gq k r) t)).symm
  rw [sum_ow, gap_km, gap_ixr]
  rfl

theorem solves_km (hK : narrow K) {B : Angle} (h : r.solves q μ (rc α K s) B) : (km (ix s) c r).solves q μ (os s α c K) B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := cont_km (i := ix s) (c := c) (r := r) ⟨h1, h2⟩
  have hK4 := hK.1
  refine ⟨⟨hc.1, hc.2, fun j hj => km_V (by have : 1 ≤ j := hj; omega), fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + c) h6, fun j => ?_⟩
    show (if j = 0 then _ else _) = if j = 0 then _ else _
    rw [h7 (ix s)]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    have h9 : r.V (ix s) t - r.W t ∈ Icc 0 (2 * π) := by
      have h9 := h6.2 (ixr s α K)
      have e : r.V (ix s) t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V (ix s) t - r.W t := by push_cast; ring
      have h9 : r.V (ix s) t + 2 * π * ((0 : ℤ) : ℝ) - r.W t ∈ Icc 0 (2 * π) := by cases s <;> exact h9
      rwa [e] at h9
    refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩, ?_⟩
    · exact ordered_ow (c := c) h9
    · exact iff_of_false (live_one hK4 _ _) fun he => live_cut hK _ _ (h7.2 he)
    · rw [gap_km]; exact (h8 _).1
    · rw [gap_km]
      have hj : j = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst hj
      have h11 := (h8 (ixr s α K)).2
      have e : ((rc α K s).data.get (ixr s α K)).1 = vs s α := by cases s <;> simp [rc, ixr, ix, vs, Side.select]
      have h11 : r.V (ix s) t = ((rc α K s).data.get (ixr s α K)).1 + cotInt (r.gap (rc α K s) (ixr s α K)) t := h11
      show r.V (ix s) t + (c - 2 * π) = vs s α + (c - 2 * π) + _
      rw [h11, e]; ring
    · rw [force_km]
      show r.W t + c = 2 * α + c + _ + _ - _
      rw [h10]
      show 2 * α + _ + _ - _ + c = _
      ring

theorem radial_km (hq : 0 < q) (hK : narrow K) (h : (rc α K s).ordered) : radial q μ (os s α c K) = (radial q μ (rc α K s)).map (km' (ix s) c) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq h (live_word hK)
  refine N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (ordered_ow (vs_gap s α))) ⟨⟨_, _, P⟩, F, km' (ix s) c ∘ X, _, ⟨hP,
    (measurable_km' _ c).comp hX, hB, fun t => ?_, ?_⟩, ((measurable_km' _ c).comp hX).aemeasurable, ?_⟩
  · have : (fun ω => (km' (ix s) c (X ω)).past t) = kmQ (ix s) c ∘ fun ω => (X ω).past t := by
      funext ω; rw [km'_eq (hXc ω), past_km]; rfl
    show Measurable[F t] (fun ω => (km' (ix s) c (X ω)).past t)
    rw [this]; exact (measurable_kmQ _ c).comp (hA t)
  · filter_upwards [hs] with ω hω
    show (km' (ix s) c (X ω)).solves _ _ _ _
    rw [km'_eq (hXc ω)]; exact solves_km hK hω
  · rw [← hL, Measure.map_map (measurable_km' _ c) hX]

theorem poisson_km (t : ℝ≥0) (w : ℂ) : (km i c r).poisson t w = r.poisson t (cis (-c) * w) := N36_2Fin.Rad.poisson_mk t w

theorem inn_km (t : ℝ≥0) : (km (ix s) c r).innovation (os s α c K) q β t = r.innovation (rc α K s) q β t := by
  unfold Radial.innovation
  rw [force_km]
  show (r.W t + c - (2 * α + c) + _) / _ - _ = (r.W t - 2 * α + _) / _ - _
  ring

theorem turns_rc (hq : 0 < q) (hK : narrow K) (h : (rc α K s).ordered) : Turns q β c (rc α K s) (os s α c K) (km' (ix s) c) :=
  ⟨measurable_km' _ c, radial_km hq hK h, fun r hr t => by rw [km'_eq hr, inn_km], fun r hr t w => by rw [km'_eq hr, poisson_km],
    fun r hr => by rw [km'_eq hr]; rfl⟩

/-! ### The means -/

theorem harm_rc (C : ℝ) (z : ℂ) : (rc α K s).harmonic K C z = C - (2 * α + (K - 6) * vs s α / 2) / Real.sqrt K -
    2 / Real.sqrt K * (1 - z * cis (-(2 * α))).arg - (K - 6) / Real.sqrt K * (1 - z * cis (-vs s α)).arg := by
  have h1 : ∀ f : (rc α K s).Idx → ℝ, ∑ j, f j = f ⟨0, by simp [rc]⟩ + f ⟨1, by simp [rc]⟩ + f ⟨2, by simp [rc]⟩ + f ⟨3, by simp [rc]⟩ + f ⟨4, by simp [rc]⟩ :=
    fun f => Fin.sum_univ_five (M := ℝ) f
  unfold CircleWord.harmonic
  rw [h1, h1]
  cases s
  · show C - (2 * α + (0 * _ + 0 * _ + 0 * _ + (K - 6) * (2 * α + 2 * π) + 0 * _) / 2) / _ - 2 / _ * (1 - z * cis (-(2 * α))).arg -
      (0 / _ * _ + 0 / _ * _ + 0 / _ * _ + (K - 6) / _ * (1 - z * cis (-(2 * α + 2 * π))).arg + 0 / _ * _) = _
    rw [show vs Side.left α = 2 * α + 2 * π from rfl]; ring
  · show C - (2 * α + (0 * _ + (K - 6) * (2 * α) + 0 * _ + 0 * _ + 0 * _) / 2) / _ - 2 / _ * (1 - z * cis (-(2 * α))).arg -
      (0 / _ * _ + (K - 6) / _ * (1 - z * cis (-(2 * α))).arg + 0 / _ * _ + 0 / _ * _ + 0 / _ * _) = _
    rw [show vs Side.right α = 2 * α from add_zero _]; ring

/-- The constant of the branches. -/
def rK (K : ℝ) : ℝ := (K - 5) * π / Real.sqrt K - chi K * (π / 2)

/-- The constant does not depend on the target. -/
theorem rk_const (hK : narrow K) (s : Side) {v : ℂ} (hv : v ∈ H) : rk K s v = rK K := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h4 := (Real.sqrt_pos.2 hK0).ne'
  have h5 := Real.pi_pos.ne'
  show (s.rootWord K).mean K v - chi K * (π / 2) - ((s.rootWord K).circular K v).harmonic K 0 0 = _
  unfold rK
  rw [circR hK, harm_rc]
  simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero]
  have hl : lam K = π / Real.sqrt K := rfl
  cases s
  · rw [show (Side.left.rootWord K).mean K v = _ from N9_5Fin.mean_adj K (K-6) 0 hv, show vs Side.left v.arg = 2 * v.arg + 2 * π from rfl]
    unfold N9_5Fin.two
    rw [hl]; field_simp; ring
  · rw [show (Side.right.rootWord K).mean K v = _ from N9_5Fin.mean_adj K 0 (K-6) hv, show vs Side.right v.arg = 2 * v.arg from add_zero _]
    unfold N9_5Fin.two
    rw [hl]; field_simp; ring

/-- The constant of the words with one mark. -/
def oK (K : ℝ) : ℝ := rK K - (K - 6) * π / Real.sqrt K

theorem harm_os (hK : narrow K) (z : ℂ) : (os s α c K).harmonic K (oK K) z = (rc α K s).harmonic K (rK K) (cis (-c) * z) + chi K * c := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [harm_ow, harm_rc]
  have e1 : cis (-c) * z * cis (-(2 * α)) = z * cis (-(2 * α + c)) := by
    rw [show -(2 * α + c) = -c + -(2 * α) by ring, cis_add]; ring
  have e2 : cis (-c) * z * cis (-vs s α) = z * cis (-(vs s α + (c - 2 * π))) := by
    rw [show -(vs s α + (c - 2 * π)) = -c + -vs s α + 2 * π by ring, cis_add, cis_add, N49_1Fin.cis_two_pi']; ring
  rw [e1, e2, chi_eq hK0]
  unfold oK
  have h4 := (Real.sqrt_pos.2 hK0).ne'
  field_simp
  ring

/-- **The kernel at the word with one mark.** -/
theorem ker_rc (hK : narrow K) (h : (rc α K s).ordered) : diskK K 0 (oK K) (os s α c K) =
    (diskK K 0 (rK K) (rc α K s)).map fun x => (km' (ix s) c x.1, rot (-c) (chi K * c) x.2) := by
  have hK0 : 0 < K := by linarith [hK.1]
  exact kernel_image hK0 h (live_word hK) (ordered_ow (vs_gap s α)) (live_one hK.1 _ _) (turns_rc hK0 hK h) fun z _ => harm_os hK z

end IGBlueprint.Lib.N49_2Fin
