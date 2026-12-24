import IGBlueprint.Lib.N51_3FinCro
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N11_4AcoChg

/-!
# Node 11.4, `LaneOrder`: logarithms on the sphere

* `rat P Q`: the function `(w - P) / (w - Q)` on the sphere, with the value 1 at infinity.
* `sep_log`: it has a continuous logarithm on a closed set, if `P` and `Q` lie in one open connected set off it.
* `pull_log`: for a chart `f` of a part of the half plane, `rat (f P₀) (f Q₀) ∘ f` is `(z - P₀) / (z - Q₀)` times a function with a continuous logarithm on
  the closed half plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Tgk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open QuantumZipper.CA.Topo

open scoped Classical in
/-- `1 / (w - q)` on the sphere. -/
def iv (q : ℂ) (w : Sph) : ℂ := if w = pole then 0 else (value w - q)⁻¹

/-- `(w - P) / (w - Q)` on the sphere. -/
def rat (P Q : ℂ) (w : Sph) : ℂ := 1 + (Q - P) * iv Q w

theorem iv_pole (q : ℂ) : iv q pole = 0 := ite_eq_left rfl

theorem iv_pt (q z : ℂ) : iv q (pt z) = (z - q)⁻¹   := ite_eq_right (OnePoint.coe_ne_infty z)

theorem rat_pole (P Q : ℂ) : rat P Q pole = 1 := by simp [rat, iv_pole]

theorem rat_pt (P : ℂ) {Q z : ℂ} (h : z ≠ Q) : rat P Q (pt z) = (z - P) / (z - Q) := by
  have : z - Q ≠ 0 := sub_ne_zero.2 h
  rw [rat, iv_pt]; field_simp; ring

theorem iv_cont {q : ℂ} {w : Sph} (h : w ≠ pt q) : ContinuousAt (iv q) w := by
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    show Tendsto (iv q ∘ pt) (coclosedCompact ℂ) (𝓝 (iv q pole))
    rw [iv_pole, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => (z - q)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded q)
    exact h1.congr fun z => (iv_pt q z).symm
  | coe z =>
    have h1 : z - q ≠ 0 := sub_ne_zero.2 fun e => h (e ▸ rfl)
    rw [OnePoint.continuousAt_coe]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ h1).congr (Eventually.of_forall fun z => (iv_pt q z).symm)

theorem rat_cont (P : ℂ) {Q : ℂ} {w : Sph} (h : w ≠ pt Q) : ContinuousAt (rat P Q) w :=
  continuousAt_const.add (continuousAt_const.mul (iv_cont h))

theorem rat_ne {P Q : ℂ} {w : Sph} (hP : w ≠ pt P) (hQ : w ≠ pt Q) : rat P Q w ≠ 0 := by
  induction w using OnePoint.rec with
  | infty => exact (rat_pole P Q).trans_ne one_ne_zero
  | coe z =>
    exact (rat_pt P (fun e => hQ (congrArg pt e))).trans_ne (div_ne_zero (sub_ne_zero.2 fun e => hP (congrArg pt e)) (sub_ne_zero.2 fun e => hQ (congrArg pt e)))

/-- A logarithm on a star shaped set, without any condition of openness (copy of `N78_Mua.star_log`, whose imports are not wanted here). -/
theorem star_log {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {a : E} (ha : a ∈ S) (hS : StarConvex ℝ a S) {q : E → ℂ}
    (hq : ContinuousOn q S) (h0 : ∀ x ∈ S, q x ≠ 0) : ∃ ℓ : E → ℂ, ContinuousOn ℓ S ∧ ∀ x ∈ S, Complex.exp (ℓ x) = q x := by
  classical
  have hm : ∀ (t : unitInterval) (x : S), a + (t : ℝ) • ((x : E) - a) ∈ S := fun t x => by
    have := hS x.2 (a := 1 - (t : ℝ)) (b := (t : ℝ)) (by linarith [t.2.2]) t.2.1 (by ring)
    convert this using 1
    rw [smul_sub, sub_smul, one_smul]; abel
  let F : C(unitInterval × S, {z : ℂ // z ≠ 0}) :=
    ⟨fun v => ⟨q (a + (v.1 : ℝ) • ((v.2 : E) - a)), h0 _ (hm _ _)⟩,
      (hq.comp_continuous (by fun_prop) fun v => hm _ _).subtype_mk _⟩
  let f : C(S, ℂ) := .const S (Complex.log (q a))
  have hF : ∀ x : S, F (0, x) = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f x) := fun x => Subtype.ext (by
    show q (a + ((0 : unitInterval) : ℝ) • ((x : E) - a)) = Complex.exp (Complex.log (q a))
    rw [Complex.exp_log (h0 a ha)]; simp)
  let L := Complex.isCoveringMap_exp.liftHomotopy F f hF
  have hL := Complex.isCoveringMap_exp.liftHomotopy_lifts F f hF
  refine ⟨fun x => if h : x ∈ S then L (1, ⟨x, h⟩) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict (fun x => if h : x ∈ S then L (1, ⟨x, h⟩) else 0) = fun x : S => L (1, x) := by
      funext x; exact dite_eq_left x.2
    rw [this]; fun_prop
  · have h1 := congrArg Subtype.val (congrFun hL (1, ⟨x, hx⟩))
    refine (congrArg Complex.exp (dite_eq_left hx)).trans (h1.trans ?_)
    show q (a + ((1 : unitInterval) : ℝ) • (x - a)) = q x
    simp

/-- An open connected set of the sphere stays connected without a finite point. -/
theorem open_punct {O : Set Sph} (hO : IsOpen O) (hc : IsPreconnected O) (z₀ : ℂ) : IsPreconnected (O \ {pt z₀}) := by
  by_cases hz : pt z₀ ∈ O
  swap
  · rwa [sdiff_singleton_eq_self hz]
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (OnePoint.continuous_coe : Continuous pt)) z₀ hz
  set N : Set Sph := (fun v : ℝ × ℝ => pt (z₀ + v.1 * Complex.exp (v.2 * Complex.I))) '' (Ioo 0 r ×ˢ univ) with hN
  have Nc : IsPreconnected N := (isPreconnected_Ioo.prod isPreconnected_univ).image _
    ((OnePoint.continuous_coe : Continuous pt).comp (by fun_prop)).continuousOn
  have Nm : ∀ z ∈ ball z₀ r, z ≠ z₀ → pt z ∈ N := fun z hz hne => by
    refine ⟨(‖z - z₀‖, (z - z₀).arg), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hne), by rwa [← dist_eq_norm]⟩, mem_univ _⟩, ?_⟩
    show pt (z₀ + ‖z - z₀‖ * Complex.exp ((z - z₀).arg * Complex.I)) = pt z
    rw [Complex.norm_mul_exp_arg_mul_I]; congr 1; ring
  have Ns : N ⊆ O \ {pt z₀} := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    have h1 : ‖(s : ℂ) * Complex.exp (t * Complex.I)‖ = s := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    refine ⟨hb (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, h1]; exact hs.2), fun k => ?_⟩
    have h2 := OnePoint.coe_injective (mem_singleton_iff.1 k)
    have h3 : (s : ℂ) * Complex.exp (t * Complex.I) = 0 := by linear_combination h2
    rw [h3, norm_zero] at h1; exact hs.1.ne h1
  have oB : IsOpen (pt '' ball z₀ r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have key : ∀ u v : Set Sph, IsOpen u → IsOpen v → O \ {pt z₀} ⊆ u ∪ v → O \ {pt z₀} ∩ (u ∩ v) = ∅ → N ⊆ u → O \ {pt z₀} ⊆ u := by
    intro u v hu hv hs hd hNu
    have h1 : O ⊆ (u ∪ pt '' ball z₀ r) ∪ (v ∩ {pt z₀}ᶜ) := fun x hx => by
      by_cases e : x = pt z₀
      · exact Or.inl (Or.inr (e ▸ ⟨z₀, mem_ball_self hr, rfl⟩))
      · exact (hs ⟨hx, e⟩).imp Or.inl fun k => ⟨k, e⟩
    have h2 : O ∩ ((u ∪ pt '' ball z₀ r) ∩ (v ∩ {pt z₀}ᶜ)) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro x ⟨hx, h1, h2, h3⟩
      have h4 : x ∈ u := by
        rcases h1 with k | ⟨z, hz', rfl⟩
        · exact k
        · exact hNu (Nm z hz' fun e => h3 (e ▸ rfl))
      exact notMem_empty x (hd ▸ ⟨⟨hx, h3⟩, h4, h2⟩)
    rcases isPreconnected_iff_subset_of_disjoint.1 hc _ _ (hu.union oB) (hv.inter isOpen_compl_singleton) h1 h2 with h | h
    · rintro x ⟨hx, hne⟩
      rcases h hx with k | ⟨z, hz', rfl⟩
      · exact k
      · exact hNu (Nm z hz' fun e => hne (e ▸ rfl))
    · exact absurd rfl (h hz).2
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hs hd => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 Nc u v hu hv (Ns.trans hs) (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ Ns)) with h | h
  · exact Or.inl (key u v hu hv hs hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

/-- **Two points which are not separated by a closed set: the logarithm.** -/
theorem sep_log {X O : Set Sph} (hX : IsClosed X) (hO : IsOpen O) (hc : IsPreconnected O) (hd : Disjoint O X) {P Q : ℂ} (hP : pt P ∈ O) (hQ : pt Q ∈ O) :
    ∃ l : Sph → ℂ, ContinuousOn l X ∧ ∀ w ∈ X, Complex.exp (l w) = rat P Q w := by
  -- a third point
  obtain ⟨z₀, hz, hzP, hzQ⟩ : ∃ z₀ : ℂ, pt z₀ ∈ O ∧ z₀ ≠ P ∧ z₀ ≠ Q := by
    have h1 : pt ⁻¹' O ∈ 𝓝[≠] P := nhdsWithin_le_nhds ((hO.preimage (OnePoint.continuous_coe : Continuous pt)).mem_nhds hP)
    have h2 : ∀ᶠ z in 𝓝[≠] P, z ≠ Q := by
      by_cases e : P = Q
      · subst e; exact eventually_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds e)
    obtain ⟨z, h3, h4, h5⟩ := ((eventually_mem_set.2 h1).and (h2.and eventually_mem_nhdsWithin)).exists
    exact ⟨z, h3, h5, h4⟩
  have offX : ∀ w ∈ X, w ≠ pt z₀ := fun w hw e => disjoint_left.1 hd hz (e ▸ hw)
  have cT : ContinuousOn (iv z₀) X := fun w hw => (iv_cont (offX w hw)).continuousWithinAt
  have cO : ContinuousOn (iv z₀) (O \ {pt z₀}) := fun w hw => (iv_cont hw.2).continuousWithinAt
  have inj : ∀ w w' : Sph, w ≠ pt z₀ → w' ≠ pt z₀ → iv z₀ w = iv z₀ w' → w = w' := by
    intro w w' h h' e
    induction w using OnePoint.rec with
    | infty =>
      induction w' using OnePoint.rec with
      | infty => rfl
      | coe y =>
        have e : iv z₀ pole = iv z₀ (pt y) := e
        rw [iv_pole, iv_pt] at e
        exact absurd (inv_eq_zero.1 e.symm) (sub_ne_zero.2 fun k => h' (k ▸ rfl))
    | coe x =>
      induction w' using OnePoint.rec with
      | infty =>
        have e : iv z₀ (pt x) = iv z₀ pole := e
        rw [iv_pole, iv_pt] at e
        exact absurd (inv_eq_zero.1 e) (sub_ne_zero.2 fun k => h (k ▸ rfl))
      | coe y =>
        have e : iv z₀ (pt x) = iv z₀ (pt y) := e
        rw [iv_pt, iv_pt] at e
        exact congrArg pt (sub_left_inj.1 (inv_injective e))
  have hPz : pt P ≠ pt z₀ := fun e => hzP (OnePoint.coe_injective e).symm
  have hQz : pt Q ≠ pt z₀ := fun e => hzQ (OnePoint.coe_injective e).symm
  have hsub : iv z₀ '' (O \ {pt z₀}) ⊆ (iv z₀ '' X)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact disjoint_left.1 hd hw.1 (inj _ _ (offX _ hw') hw.2 e ▸ hw')
  have hcon := ((open_punct hO hc z₀).image _ cO).subset_connectedComponentIn ⟨pt P, ⟨hP, hPz⟩, rfl⟩ hsub ⟨pt Q, ⟨hQ, hQz⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := hasLogOn_of_not_separates (hX.isCompact.image_of_continuousOn cT) hcon
  have hP0 : P - z₀ ≠ 0 := sub_ne_zero.2 hzP.symm
  have hQ0 : Q - z₀ ≠ 0 := sub_ne_zero.2 hzQ.symm
  refine ⟨fun w => g (iv z₀ w) + Complex.log ((P - z₀) / (Q - z₀)), (g1.comp cT (mapsTo_image _ _)).add continuousOn_const, fun w hw => ?_⟩
  rw [Complex.exp_add, g2 _ (mem_image_of_mem _ hw), Complex.exp_log (div_ne_zero hP0 hQ0)]
  have hwQ : w ≠ pt Q := fun e => disjoint_left.1 hd hQ (e ▸ hw)
  have hwz := offX w hw
  induction w using OnePoint.rec with
  | infty =>
    show (iv z₀ pole - iv z₀ (pt P)) / (iv z₀ pole - iv z₀ (pt Q)) * _ = rat P Q pole
    rw [iv_pole, iv_pt, iv_pt, rat_pole]; field_simp; simp
  | coe z =>
    have h1 : z ≠ Q := fun e => hwQ (e ▸ rfl)
    have h2 : z - z₀ ≠ 0 := sub_ne_zero.2 fun e => hwz (e ▸ rfl)
    have h3 : z - Q ≠ 0 := sub_ne_zero.2 h1
    have h4 : (z - z₀)⁻¹ - (Q - z₀)⁻¹ ≠ 0 := fun e => h1 (sub_left_inj.1 (inv_injective (sub_eq_zero.1 e)))
    show (iv z₀ (pt z) - iv z₀ (pt P)) / (iv z₀ (pt z) - iv z₀ (pt Q)) * _ = rat P Q (pt z)
    rw [iv_pt, iv_pt, iv_pt, rat_pt P h1, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h4 hQ0) h3]
    field_simp
    ring

end IGBlueprint.Lib.N11_4Tgk
