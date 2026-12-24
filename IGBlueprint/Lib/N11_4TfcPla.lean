import IGBlueprint.Lib.N11_4AvcBas
import IGBlueprint.Lib.N11_4Rga
import IGBlueprint.Lib.N11_4TffGat
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.ChordLaunchSeparation

/-! # Node 11.4, the third gate: the half plane without a connected set and two paths

`Pla N k τ R b`: `N` is a closed connected set in the closed half plane which holds `0`; the paths `k s`, on `[0, 2]`, lead from `0` to the points `± R`,
and after the times `τ s` they are off `N`; `b` is a point beyond the circle of radius `R`. `Do` is the component of `b` in the half plane without them.
* `Kc_punct`: the complement stays connected without any point off `N`. So a chart of `Do` sees such a point at most once.
* `real_shut`: a point of the line inside the circle is not in the closure of `Do`, unless it lies on `N` or on the paths. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off)

structure Pla (N : Set ℂ) (k : Side → ℝ → ℂ) (τ : Side → ℝ) (R : ℝ) (b : ℂ) : Prop where
  pos : 0 < R
  closed : IsClosed N
  conn : IsPreconnected N
  loc : LocConn (pt '' N)
  im : ∀ z ∈ N, 0 ≤ z.im
  near : ∀ z ∈ N, ‖z‖ < R
  zero : (0 : ℂ) ∈ N
  kc : ∀ s, ContinuousOn (k s) (Icc 0 2)
  /-- a value which is taken twice is taken all the time between -/
  ki : ∀ s, ∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2, ∀ w ∈ Icc u v, k s u = k s v → k s w = k s u
  kim : ∀ s, ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ (k s u).im
  k0 : ∀ s, k s 0 = 0
  k2 : ∀ s, k s 2 = ((s.sign * R : ℝ) : ℂ)
  kn : ∀ s, ∀ u ∈ Icc (0 : ℝ) 2, ‖k s u‖ ≤ R
  ke : ∀ s, ∀ u ∈ Icc (1 : ℝ) 2, ‖k s u‖ = R
  only : ∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2, k .left u = k .right v → k .left u = 0
  τm : ∀ s, τ s ∈ Ioo (0 : ℝ) 1
  off : ∀ s, ∀ u ∈ Icc (τ s) 2, k s u ∉ N
  bim : 0 < b.im
  bn : R < ‖b‖

/-- The set and the paths. -/
def Al (N : Set ℂ) (k : Side → ℝ → ℂ) : Set ℂ := N ∪ ⋃ s : Side, k s '' Icc 0 2
def Kc (N : Set ℂ) (k : Side → ℝ → ℂ) : Set Sph := halfᶜ ∪ pt '' Al N k
def Do (N : Set ℂ) (k : Side → ℝ → ℂ) (b : ℂ) : Set Sph := connectedComponentIn (Kc N k)ᶜ (pt b)

theorem pt_cont : Continuous pt := OnePoint.continuous_coe

theorem pt_cl {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := ⟨im_nonneg_of_mem_closure_half, N6_1.pt_mem_closure_half'⟩

theorem pt_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im := N1_1.pt_mem_half_iff

/-- The half plane outside a disc is connected. -/
theorem out_conn (R : ℝ) (hR : 0 < R) : IsPreconnected {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
  have h : {z : ℂ | 0 < z.im ∧ R < ‖z‖} = N15_3Acc.polar '' (Ioi R ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : 0 < ‖z‖ := hR.trans h2
      have hs : 0 < Real.sin z.arg := by rw [Complex.sin_arg]; exact div_pos h1 hz
      refine ⟨(‖z‖, z.arg), ⟨h2, ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · by_contra k
        exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 k) (Complex.neg_pi_lt_arg z).le) (not_le.2 hs)
      · refine (Complex.arg_le_pi z).lt_of_ne fun e => ?_
        rw [e, Real.sin_pi] at hs; exact lt_irrefl _ hs
    · rintro ⟨⟨r, θ⟩, ⟨h1, h2⟩, rfl⟩
      have hr : 0 < r := hR.trans h1
      exact ⟨by rw [N15_3Acc.im_polar]; exact mul_pos hr (Real.sin_pos_of_mem_Ioo h2), by rw [N15_3Acc.norm_polar hr.le]; exact h1⟩
  rw [h]
  exact N15_3Acc.isPreconnected_polar R isPreconnected_Ioo

variable {N : Set ℂ} {k : Side → ℝ → ℂ} {τ : Side → ℝ} {R : ℝ} {b : ℂ}

theorem Al_k (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) : k s u ∈ Al N k := Or.inr (mem_iUnion.2 ⟨s, u, hu, rfl⟩)

namespace Pla
variable (P : Pla N k τ R b)
include P

theorem path_compact (s : Side) : IsCompact (k s '' Icc 0 2) := isCompact_Icc.image_of_continuousOn (P.kc s)

theorem N_compact : IsCompact N :=
  Metric.isCompact_of_isClosed_isBounded P.closed ((Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun z hz => mem_ball_zero_iff.2 (P.near z hz))

theorem Al_compact : IsCompact (Al N k) := P.N_compact.union (isCompact_iUnion P.path_compact)

theorem Al_im {z : ℂ} (hz : z ∈ Al N k) : 0 ≤ z.im := by
  rcases hz with h | h
  · exact P.im z h
  · obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.1 h
    exact P.kim s u hu

theorem Al_norm {z : ℂ} (hz : z ∈ Al N k) : ‖z‖ ≤ R := by
  rcases hz with h | h
  · exact (P.near z h).le
  · obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.1 h
    exact P.kn s u hu

theorem Kc_closed : IsClosed (Kc N k) := N15_3Acc.isClosed_compl_half.union (P.Al_compact.image pt_cont).isClosed

theorem Kc_loc : LocConn (Kc N k) := by
  have hc : ∀ s, IsClosed (pt '' (k s '' Icc 0 2)) := fun s => ((P.path_compact s).image pt_cont).isClosed
  have hl : ∀ s, LocConn (pt '' (k s '' Icc 0 2)) := fun s => by
    rw [← image_comp]
    exact N77_4Narrow.locConn_image (pt_cont.comp_continuousOn (P.kc s))
  have e : Kc N k = ((halfᶜ ∪ pt '' N) ∪ pt '' (k .left '' Icc 0 2)) ∪ pt '' (k .right '' Icc 0 2) := by
    have : (⋃ s : Side, k s '' Icc 0 2) = k .left '' Icc 0 2 ∪ k .right '' Icc 0 2 := by
      ext z; simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨s, h⟩ => by cases s <;> [exact Or.inl h; exact Or.inr h], fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩
    rw [Kc, Al, this, image_union, image_union]
    simp only [union_assoc]
  have hN := (P.N_compact.image pt_cont).isClosed
  have hh := N15_3Acc.isClosed_compl_half
  rw [e]
  exact HydroTrack.locConn_union ((hh.union hN).union (hc _)) (hc _)
    (HydroTrack.locConn_union (hh.union hN) (hc _) (HydroTrack.locConn_union hh hN N15_3Acc.locConn_compl_half P.loc) (hl _)) (hl _)

/-- **The complement without a point off `N` is connected.** -/
theorem Kc_punct {p : Sph} (hp : p ∈ closure half) (hN : p ∉ pt '' N) : IsPreconnected (Kc N k \ {p}) := by
  have hlow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨z, hz, rfl⟩
    exact absurd (pt_cl.1 hp) (not_le.2 hz)
  have hR : Reach p (pt '' Al N k) := by
    have h0 : (pt 0 : Sph) ∉ half := fun h => lt_irrefl (0 : ℝ) (by simpa using pt_half.1 h)
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    have m2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
    rintro _ ⟨z, hz | hz, rfl⟩ hne
    · exact ⟨pt '' N, fun q hq => ⟨image_mono subset_union_left hq, fun e => hN (e ▸ hq)⟩, P.conn.image _ pt_cont.continuousOn, mem_image_of_mem _ hz,
        pt 0, mem_image_of_mem _ P.zero, h0⟩
    · obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.1 hz
      have key : ∀ S : Set ℝ, S ⊆ Icc 0 2 → IsPreconnected S → w ∈ S → (∃ r ∈ S, r = 0 ∨ r = 2) → (∀ r ∈ S, pt (k s r) ≠ p) →
          ∃ C ⊆ pt '' Al N k \ {p}, IsPreconnected C ∧ pt (k s w) ∈ C ∧ (C \ half).Nonempty := by
        rintro S hS hc hs' ⟨r, hr, h01⟩ hp
        refine ⟨(fun r => pt (k s r)) '' S, ?_, hc.image _ ((pt_cont.comp_continuousOn (P.kc s)).mono hS), mem_image_of_mem _ hs', _,
          mem_image_of_mem _ hr, ?_⟩
        · rintro _ ⟨r, hr, rfl⟩
          exact ⟨mem_image_of_mem _ (Al_k s (hS hr)), hp r hr⟩
        · rintro h
          have := pt_half.1 h
          rcases h01 with rfl | rfl
          · rw [P.k0] at this; simp at this
          · rw [P.k2, Complex.ofReal_im] at this; exact lt_irrefl _ this
      by_cases h1 : ∀ r ∈ Icc 0 w, pt (k s r) ≠ p
      · exact key (Icc 0 w) (Icc_subset_Icc_right hw.2) isPreconnected_Icc ⟨hw.1, le_rfl⟩ ⟨0, ⟨le_rfl, hw.1⟩, Or.inl rfl⟩ h1
      · push Not at h1
        obtain ⟨r, hr, rfl⟩ := h1
        refine key (Icc w 2) (Icc_subset_Icc_left hw.1) isPreconnected_Icc ⟨le_rfl, hw.2⟩ ⟨2, ⟨hw.2, le_rfl⟩, Or.inr rfl⟩ fun r' hr' e => hne ?_
        rw [P.ki s r ⟨hr.1, hr.2.trans hw.2⟩ r' ⟨hw.1.trans hr'.1, hr'.2⟩ w ⟨hr.2, hr'.1⟩ (OnePoint.coe_injective e).symm]
  have h := punctured_preconnected hlow (fun _ : Unit => pt '' Al N k) fun _ => hR
  rwa [iUnion_const] at h

theorem base_off : pt b ∈ (Kc N k)ᶜ := by
  rintro (h | ⟨z, hz, e⟩)
  · exact h (pt_half.2 P.bim)
  · obtain rfl := OnePoint.coe_injective e
    exact absurd (P.Al_norm hz) (not_le.2 P.bn)

theorem Kc_conn : IsConnected (Kc N k) := by
  refine ⟨⟨pole, Or.inl pole_off⟩, ?_⟩
  have h : pt b ∉ Kc N k := P.base_off
  have h2 := P.Kc_punct (pt_cl.2 P.bim.le) fun h' => h (Or.inr (image_mono subset_union_left h'))
  rwa [sdiff_singleton_eq_self h] at h2

theorem Do_comp : IsComp (Kc N k)ᶜ (Do N k b) := ⟨_, P.base_off, rfl⟩

omit P in
theorem Do_sub : Do N k b ⊆ (Kc N k)ᶜ := connectedComponentIn_subset _ _

omit P in
theorem Do_half : Do N k b ⊆ half := fun _ hp => by_contra fun h => Do_sub hp (Or.inl h)

theorem Do_open : IsOpen (Do N k b) := by
  have : LocallyConnectedSpace Sph := inferInstance
  exact P.Kc_closed.isOpen_compl.connectedComponentIn

omit P in
theorem Do_conn : IsPreconnected (Do N k b) := isPreconnected_connectedComponentIn

/-- A point of the closure off the complement lies in the component. -/
theorem Do_cl {p : Sph} (hp : p ∈ closure (Do N k b)) (h : p ∉ Kc N k) : p ∈ Do N k b := N11_4Tff.comp_closed P.Kc_closed.isOpen_compl hp h

theorem outer {z : ℂ} (h1 : 0 < z.im) (h2 : R < ‖z‖) : pt z ∈ Do N k b := by
  refine ((out_conn R P.pos).image pt pt_cont.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ ⟨P.bim, P.bn⟩) ?_ (mem_image_of_mem _ ⟨h1, h2⟩)
  rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ (h | ⟨z, hz, e⟩)
  · exact h (pt_half.2 hw1)
  · obtain rfl := OnePoint.coe_injective e
    exact absurd (P.Al_norm hz) (not_le.2 hw2)

theorem pole_cl : pole ∈ closure (Do N k b) := by
  refine closure_mono (?_ : pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖} ⊆ _) (N15_3Acc.pole_mem_closure fun r => ?_)
  · rintro _ ⟨z, hz, rfl⟩; exact P.outer hz.1 hz.2
  · have h : ‖(((|r| + R + 1 : ℝ) : ℂ) * Complex.I)‖ = |r| + R + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [abs_nonneg r, P.pos])]
    refine ⟨((|r| + R + 1 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith [abs_nonneg r, P.pos]
    · rw [h]; linarith [abs_nonneg r]
    · rw [h]; linarith [le_abs_self r, P.pos]

/-- The line beyond the circle is in the closure. -/
theorem ray_cl {x : ℝ} (hx : R ≤ |x|) : realPt x ∈ closure (Do N k b) := by
  have h1 : Tendsto (fun n : ℕ => pt ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (pt ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) :=
    (pt_cont.tendsto _).comp (((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _ |>.const_add _)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
  refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set e : ℝ := 1 / ((n : ℝ) + 1)
  refine P.outer (by simpa using hn) ?_
  have h2 : ‖(x : ℂ) + (e : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + e ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h2]
  have h3 : R ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ P.pos.le hx 2
  nlinarith [sq_pos_of_pos hn]

/-- **The line inside the circle.** -/
theorem real_shut {x : ℝ} (hx : |x| < R) (h : realPt x ∈ closure (Do N k b)) : (x : ℂ) ∈ Al N k := by
  by_contra hA
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hA (Or.inl (by simpa using P.zero))
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * x := by
    rcases hx0.lt_or_gt with h | h
    · exact ⟨.left, by simpa [Side.sign] using h⟩
    · exact ⟨.right, by simpa [Side.sign] using h⟩
  have hlt := abs_lt.1 hx
  set J₀ : Set ℂ := (fun z => z - (x : ℂ)) '' (k s '' Icc 0 2) with hJ
  have hc : Continuous fun z : ℂ => z - (x : ℂ) := by fun_prop
  have hcpt : IsCompact J₀ := (P.path_compact s).image hc
  have hcon : IsPreconnected J₀ := (isPreconnected_Icc.image _ (P.kc s)).image _ hc.continuousOn
  have him : ∀ z ∈ J₀, 0 ≤ z.im := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simpa using P.kim s u hu
  have h0 : (0 : ℂ) ∉ J₀ := by
    rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
    exact hA (sub_eq_zero.1 e ▸ Al_k s hu)
  have hz : ((-x : ℝ) : ℂ) ∈ J₀ := ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, by rw [P.k0]; push_cast; ring⟩
  have hr : ((s.sign * R - x : ℝ) : ℂ) ∈ J₀ := ⟨_, ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩, by rw [P.k2]; push_cast; ring⟩
  -- a far point of the domain
  obtain ⟨M, hM⟩ := hcpt.isBounded.exists_norm_le
  set y : ℝ := |M| + |x| + R + 1 with hy
  have hy0 : 0 < y := by have := abs_nonneg M; have := abs_nonneg x; linarith [P.pos]
  have hny : ‖((y : ℂ) * Complex.I)‖ = y := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy0.le]
  have hyD : pt ((y : ℂ) * Complex.I) ∈ Do N k b := P.outer (by simpa using hy0) (by
    rw [hny]; have := abs_nonneg M; have := abs_nonneg x; linarith)
  have hby : ∀ z ∈ J₀, ‖z‖ < ‖(y : ℂ) * Complex.I - (x : ℂ)‖ := fun z hz => by
    have h1 := norm_sub_norm_le ((y : ℂ) * Complex.I) (x : ℂ)
    rw [hny, Complex.norm_real, Real.norm_eq_abs] at h1
    have := hM z hz
    linarith [le_abs_self M, P.pos]
  -- the domain with the point, moved to the plane
  have hins : IsPreconnected (insert (realPt x) (Do N k b)) :=
    Do_conn.subset_closure (subset_insert _ _) (insert_subset h subset_closure)
  have hpl : ∀ p ∈ insert (realPt x) (Do N k b), p ≠ pole := by
    rintro p (rfl | hp) e
    · exact OnePoint.coe_ne_infty _ e
    · exact pole_off (e ▸ Do_half hp)
  have hv : ContinuousOn (fun p => value p - (x : ℂ)) (insert (realPt x) (Do N k b)) := fun p hp =>
    ((N4_5.continuousAt_value (hpl p hp)).sub continuousAt_const).continuousWithinAt
  have hsub : (fun p => value p - (x : ℂ)) '' insert (realPt x) (Do N k b) ⊆ (J₀ ∪ (starRingEnd ℂ) '' J₀)ᶜ := by
    rintro _ ⟨p, rfl | hp, rfl⟩
    · show ((x : ℂ) - x) ∉ _
      rw [sub_self]
      rintro (h | ⟨w, hw, e⟩)
      · exact h0 h
      · exact h0 ((map_eq_zero _).1 e ▸ hw)
    · obtain ⟨z, hz, rfl⟩ := Do_half hp
      have hz : 0 < z.im := hz
      show (z - (x : ℂ)) ∉ _
      rintro (⟨w, ⟨u, hu, rfl⟩, e⟩ | ⟨w, hw, e⟩)
      · have e : k s u = z := sub_left_injective e
        exact Do_sub hp (Or.inr ⟨_, Al_k s hu, by rw [e]⟩)
      · have h1 := congrArg Complex.im e
        have h2 := him w hw
        simp at h1; linarith
  have hmem : (y : ℂ) * Complex.I - (x : ℂ) ∈ connectedComponentIn (J₀ ∪ (starRingEnd ℂ) '' J₀)ᶜ 0 :=
    (hins.image _ hv).subset_connectedComponentIn ⟨realPt x, mem_insert _ _, sub_self _⟩ hsub ⟨_, mem_insert_of_mem _ hyD, rfl⟩
  cases s with
  | left =>
    simp only [Side.sign] at hs hr
    exact N15_1.separates hcpt hcon him h0 (by linarith : (-1 * R - x) < 0) (by linarith : 0 < -x) hr hz hby hmem
  | right =>
    simp only [Side.sign] at hs hr
    exact N15_1.separates hcpt hcon him h0 (by linarith : (-x) < 0) (by linarith : 0 < 1 * R - x) hz hr hby hmem

end Pla
end IGBlueprint.Lib.N11_4Tfc
