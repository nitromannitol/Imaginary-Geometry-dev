import IGBlueprint.Lib.N68_3FinFrk
import IGBlueprint.Lib.N68_3FinSid

/-!
# Node 68.3: the stop of `u` is behind the label of an earlier seed (`Sit.far`)

The point `y` of `Sit.sep` was visited while the label `q` was free for `u`, and `y` is between the start and `q`. So its lift is on the opening sheet (`sheet`), and it is on
the bank of its side (`side_pt`). The stop of this bank is its first point there, seen from `u`; so the stop is not before `y`, seen from the start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N49_3Fin (toH trace_prefix)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj strict_part)
open IGBlueprint.Lib.N51_3Fin (Lab sg bd)
open IGBlueprint.Lib.N57_2Fin (wp lc liftC)
open IGBlueprint.Lib.N67_2Fin (sh sh_mono sh_zero sh_surj toH_cis two_arg cover_real)
open IGBlueprint.Lib.N67_2Fin.Core (wp_ray)

local notation "I" => unitInterval

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve}

theorem bd_real {x : ℝ} (hx : x ≠ 0) : bd x = realPt (-x⁻¹) := by
  show exchange (pt _) = pt _
  rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 hx)]
  push_cast; rfl

theorem sg_real {y : ℝ} (hy : y ≠ 0) : sg (realPt y) = -y⁻¹ := by
  have h1 : bd (-y⁻¹) = realPt y := by
    rw [bd_real (neg_ne_zero.2 (inv_ne_zero hy)), inv_neg, inv_inv, neg_neg]
  rw [← h1, N51_3Fin.sg_bd]

theorem cis_per (θ : ℝ) : cis (θ + 2 * π) = cis θ := by
  unfold cis
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]

/-- **The sheet of a point between the start and the free point.** -/
theorem in_sheet {u : ℂ} (hu : u ∈ H) {γ θ x : ℝ} (hγ : γ ∈ Ioo (2 * u.arg - 2 * π) (2 * u.arg)) (hθ : θ ∈ Ioo 0 (2 * π)) (e : sh u θ = -x⁻¹)
    (h : x < 0 ∧ x < sg (toH u (cis γ)) ∨ 0 < x ∧ sg (toH u (cis γ)) < x) : θ ∈ Ioo γ (γ + 2 * π) := by
  have hm := sh_mono hu
  have h0 := two_arg hu
  have hz := sh_zero hu
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hY : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 h1)
    have h3 : 2 * u.arg < θ := (hm.lt_iff_lt h0 hθ).1 (by rw [hz, e]; exact hY)
    refine ⟨hγ.2.trans h3, ?_⟩
    by_contra! hle
    have h4 : γ + 2 * π ∈ Ioo 0 (2 * π) := ⟨by linarith [hγ.1, h0.1], hle.trans_lt hθ.2⟩
    have h5 : toH u (cis γ) = realPt (sh u (γ + 2 * π)) := by rw [← cis_per, toH_cis h4]
    have h6 : 0 < sh u (γ + 2 * π) := by rw [← hz]; exact hm h0 h4 (by linarith [hγ.1])
    have h7 : sh u (γ + 2 * π) ≤ -x⁻¹ := by rw [← e]; exact hm.monotoneOn h4 hθ hle
    rw [h5, sg_real h6.ne'] at h2
    have h8 := (inv_le_inv₀ hY h6).2 h7
    rw [inv_neg, inv_inv] at h8
    linarith
  · have hY : -x⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 h1)
    have h3 : θ < 2 * u.arg := (hm.lt_iff_lt hθ h0).1 (by rw [hz, e]; exact hY)
    refine ⟨?_, by linarith [hγ.1]⟩
    by_contra! hle
    have h4 : γ ∈ Ioo 0 (2 * π) := ⟨hθ.1.trans_le hle, by linarith [hγ.2, h0.2]⟩
    have h5 : toH u (cis γ) = realPt (sh u γ) := toH_cis h4
    have h6 : sh u γ < 0 := by rw [← hz]; exact hm h4 h0 hγ.2
    have h7 : -x⁻¹ ≤ sh u γ := by rw [← e]; exact hm.monotoneOn hθ h4 hle
    rw [h5, sg_real h6.ne] at h2
    have h8 : 0 < -sh u γ := by linarith
    have h9 := (inv_le_inv₀ (inv_pos.2 h1) h8).2 (by linarith)
    rw [inv_inv, inv_neg] at h9
    linarith

/-- A real point of the cover on the ray of the side `s`. -/
theorem wp_side (s : Side) {β : ℝ} (h : 0 < s.opp.sign * β) : wp (β : ℂ) = realPt (s.sign * (1 / (s.opp.sign * β))) := by
  have hσσ : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.opp, Side.sign]
  rw [wp_ray s (one_div_pos.2 h), one_div, div_inv_eq_mul, ← mul_assoc, hσσ, one_mul]

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- **The stop of the bank is not before a point of the bank on the opening sheet.** -/
theorem Foot.far {u : ℂ} (hu : u ∈ H) (hs : properShape K w u g (geometricBanks K w u g)) (h1 : First K w u g) {s : Side} {τ α X : ℝ} (hF : Foot K w u g s τ α X)
    {β Y : ℝ} (hβ : s.opp.sign * β ∈ Ioo 0 (2 * π)) (hθ : 2 * u.arg + β ∈ Ioo 0 (2 * π)) (hY : sh u (2 * u.arg + β) = Y) (hY' : 0 < s.opp.sign * Y)
    (hr : wp β ∈ (geometricBanks K w u g).rim) : s.opp.sign * Y ≤ s.opp.sign * X := by
  have hB := bks_of hu hs
  have hq := one_div_pos.2 hβ.1
  have hr' := hr
  rw [wp_side s hβ.1] at hr
  have hx : 0 < s.sign * (s.sign * (1 / (s.opp.sign * β))) := by rw [← mul_assoc, sign_sq, one_mul]; exact hq
  obtain ⟨t, ht, e⟩ := side_pt hB.occ.1.1 hB.start hB.finish (subset_union_right.trans hB.occ.1.2.2.1) hB.occ.1.2.2.2 hx hr
  have ht0 : t ≠ 0 := fun h' => by
    rw [h', show (geometricBanks K w u g s).run 0 = pt 0 from hB.run0 s, ← N7_3Fin.realPt_zero] at e
    have := Complex.ofReal_injective (OnePoint.coe_injective e)
    rw [← this, mul_zero] at hx; exact lt_irrefl _ hx
  have ht1 : t ≠ 1 := fun h' => by
    rw [h', show (geometricBanks K w u g s).run 1 = pole from hB.run1 s] at e
    exact N67_2Fin.real_pole _ e.symm
  have hval : coverIn u (wp β) = realPt Y := by rw [cover_real, toH_cis hθ, hY]
  have hle := h1 s τ hF.time hF.arm t ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩ β Y (e.trans (wp_side s hβ.1).symm) hβ hval hY'
  have hα : s.opp.sign * β ≤ s.opp.sign * α := by
    by_contra! hn
    have h2 := one_div_lt_one_div_of_lt hF.lap.1 hn
    have h3 := N67_2Fin.dir (s := s) (hB.simple s) (hB.run0 s) (hB.run1 s) (hB.sub s) (y₂ := s.sign * (1 / (s.opp.sign * α))) hx
      (by rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul]; exact h2) ht ⟨hF.time.1.le, hF.time.2.le⟩ e (hF.run.trans (wp_side s hF.lap.1))
    exact absurd h3 (not_lt.2 hle)
  obtain ⟨a1, a2⟩ := hF.angle hu
  rw [← hY, ← a2]
  have hm := (sh_mono hu).monotoneOn
  cases s <;> simp only [Side.opp, Side.sign] at hα ⊢
  · have := hm hθ a1 (by linarith); linarith
  · have := hm a1 hθ (by linarith); linarith

/-- **The stop is behind the label of an earlier seed.** -/
theorem Sit.far (h : Sit R K w g e z A) {i j : ℕ} (hij : i ≠ j) (hcol : Collar K w g (z i) (z j)) (hlt : A.visitOrder z i j) :
    ∃ (s : Side) (v : ℝ), realPt v ∉ (Fusion.past (fusedAt K w g (z j))).trace ∧ realPt v ∈ closure ((Fusion.past (fusedAt K w g (z j))).atPoint (z i)) ∧
      0 < s.opp.sign * v ∧ ∀ τ α X, Foot K w (z j) g s τ α X → s.opp.sign * v < s.opp.sign * X := by
  obtain ⟨t, ht, v, q, x, hrun, hx, v1, v2, q1, q2⟩ := h.sep hij hcol hlt
  set P := Fusion.past (fusedAt K w g (z j)) with hP
  have hu : z j ∈ H := (h.good j).pos
  have hS := h.stg j
  have hT := h.cel.tree
  have hx0 : x ≠ 0 := by rcases hx with hx | hx <;> [exact hx.1.ne; exact hx.1.ne']
  -- the time of the radial path
  have hst : (P.part 0 t).StrictPrefix P := strict_part (h.cel.cut j).len ⟨ht.1.le, ht.2⟩
  obtain ⟨s', -, e1, e2⟩ := hS.stage hst
  obtain ⟨γ, hγ, eγ⟩ := angle_of hu (hT.sub q.2.1) q.2.2
  have eγ' : toH (z j) (cis γ) = q := eγ
  obtain ⟨ε, hN⟩ := hS.near_of (γ := γ) e1 e2 (by show toH (z j) (cis γ) ∉ _; rw [eγ']; exact q1) (by show toH (z j) (cis γ) ∈ _; rw [eγ']; exact q2)
  obtain ⟨θ, hθ, eθ⟩ := sh_surj hu (-x⁻¹)
  have hmem : bd x ∈ (P.part 0 t).trace := by
    rw [← hrun, ← N51_3Fin.part_fin P ⟨ht.1.le, ht.2.le⟩]; exact run_mem _ mem1
  rw [e1] at hmem
  obtain ⟨_, ⟨r, hr, rfl⟩, er⟩ := hmem
  have etip : (Fusion.r (fusedAt K w g (z j))).tip r = cis θ := toH_inj hu (by
    show toH (z j) _ = _
    rw [toH_cis hθ, eθ, ← bd_real hx0]; exact er)
  have hsh := in_sheet hu hγ hθ eθ (by rw [eγ']; rcases hx with hx | hx <;> [exact Or.inl ⟨hx.1, hx.2.2⟩; exact Or.inr ⟨hx.1, hx.2.1⟩])
  have hlc := sheet (u := z j) (h.good j).run.whole (h.good j).run.gen (h.good j).start hγ hN hr.2 hsh etip
  have hB := bks_of hu (h.shape j)
  set β := θ - 2 * (z j).arg with hβd
  have hθβ : 2 * (z j).arg + β = θ := by rw [hβd]; ring
  -- the point is on the rim
  have hrim : wp β ∈ (geometricBanks K w (z j) g).rim := by
    have h1 : wp (β : ℂ) ∈ (geometricBanks K w (z j) g).closed := by
      rw [h.fill j]
      refine N66_3Fin.fill_sup _ ?_
      have := N67_2Fin.lift_mem (h.good j).run.whole (h.good j).run.gen r
      rwa [hlc] at this
    refine h1.resolve_left fun h2 => ?_
    have h3 : wp (β : ℂ) ∈ half := (iUnion₂_subset hB.occ.1.2.2.2) h2
    have h4 := N64_8Fin.P_half hu h3
    rw [show coverIn (z j) (wp β) = realPt (-x⁻¹) by rw [cover_real, hθβ, toH_cis hθ, eθ]] at h4
    exact N7_3Fin.realPt_not_half _ h4
  have h0 := two_arg hu
  have hz := sh_zero hu
  have hm := sh_mono hu
  have hv : (v : Sph) = bd (sg v) := (hT.bd_sg v).symm
  -- the two sides
  rcases hx with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
  · have hY : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 x1)
    have h3 : 2 * (z j).arg < θ := (hm.lt_iff_lt h0 hθ).1 (by rw [hz, eθ]; exact hY)
    have hsv : sg v < 0 := x2.trans x1
    rw [hv, bd_real hsv.ne] at v1 v2
    refine ⟨.left, _, v1, v2, ?_, fun τ α X hF => lt_of_lt_of_le ?_ (hF.far hu (h.shape j) (h.first j) (β := β) (Y := -x⁻¹) ?_ (by rw [hθβ]; exact hθ)
      (by rw [hθβ]; exact eθ) ?_ hrim)⟩ <;> simp only [Side.opp, Side.sign, one_mul]
    · exact neg_pos.2 (inv_lt_zero.2 hsv)
    · exact neg_lt_neg ((inv_lt_inv_of_neg x1 hsv).2 x2)
    · exact ⟨by linarith, by linarith [hθ.2, h0.1]⟩
    · exact hY
  · have hY : -x⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 x1)
    have h3 : θ < 2 * (z j).arg := (hm.lt_iff_lt hθ h0).1 (by rw [hz, eθ]; exact hY)
    have hsv : 0 < sg v := x1.trans x3
    rw [hv, bd_real hsv.ne'] at v1 v2
    refine ⟨.right, _, v1, v2, ?_, fun τ α X hF => lt_of_lt_of_le ?_ (hF.far hu (h.shape j) (h.first j) (β := β) (Y := -x⁻¹) ?_ (by rw [hθβ]; exact hθ)
      (by rw [hθβ]; exact eθ) ?_ hrim)⟩ <;> simp only [Side.opp, Side.sign]
    · have := inv_pos.2 hsv; linarith
    · have := (inv_lt_inv₀ hsv x1).2 x3; linarith
    · exact ⟨by linarith, by linarith [hθ.1, h0.2]⟩
    · linarith

end IGBlueprint.Lib.N68_3Fin
