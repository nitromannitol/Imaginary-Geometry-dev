import IGBlueprint.Lib.N11_4GeoFamily
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N74_1Full

/-!
# Node 11.4, the room clause for the labels: the way out of a box

`exists_ways`: a simple arc `μ` of the open half plane, straight in the chart `H`, starts deep and keeps the gate `-4L`.  Then the two points
`1 ± 2i` of the chart are joined to the levels beyond `35L` in the half plane, off the levels below `-7L`, off the closed first patch of the
box and at a positive distance from `μ`.  Janiszewski's theorem twice: the part of `μ` after its last deep time is an arc which hangs on the rest, and the
closed patch meets `μ` in one segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib
open N11_4Md N11_4Ar N11_4Fam

local notation "I" => unitInterval

theorem isOpen_half : IsOpen half := N17_2Far.isOpen_half

theorem pt_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨_, hw, e⟩ => (OnePoint.coe_injective e) ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- The half plane beyond a level is connected. -/
theorem half_high_conn (c : ℝ) : IsPreconnected (half ∩ {q | high c q}) := by
  have e : half ∩ {q | high c q} = (fun w : ℂ => pt (Complex.exp w)) '' ({w | c < w.re} ∩ ({w | 0 < w.im} ∩ {w | w.im < Real.pi})) := by
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hq⟩
      change 0 < z.im at hz
      have z0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
      rcases hq with hq | ⟨-, hq⟩
      · exact absurd hq (OnePoint.coe_ne_infty z)
      refine ⟨Complex.log z, ⟨?_, ?_, ?_⟩, congrArg pt (Complex.exp_log z0)⟩
      · change c < (Complex.log z).re
        rw [Complex.log_re]; exact hq
      · change 0 < (Complex.log z).im
        rw [Complex.log_im]
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        exact hz.ne' this
      · change (Complex.log z).im < Real.pi
        rw [Complex.log_im]
        refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_
        exact hz.ne' (Complex.arg_eq_pi_iff.1 h).2
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨pt_half.2 ?_, Or.inr ⟨fun h => Complex.exp_ne_zero w (OnePoint.coe_injective h), ?_⟩⟩
      · rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2 h3)
      · change c < Real.log ‖Complex.exp w‖
        rw [Complex.norm_exp, Real.log_exp]; exact h1
  rw [e]
  refine IsPreconnected.image ?_ _ (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn
  exact ((convex_halfSpace_re_gt c).inter ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi))).isPreconnected

/-- A closed rectangle does not separate the plane. -/
theorem rect_compl_conn {a b c d : ℝ} : IsPreconnected {z : ℂ | ¬ (z.re ∈ Icc a b ∧ z.im ∈ Icc c d)} := by
  have e : {z : ℂ | ¬ (z.re ∈ Icc a b ∧ z.im ∈ Icc c d)} = (({z | z.re < a} ∪ {z | d < z.im}) ∪ {z | b < z.re}) ∪ {z : ℂ | z.im < c} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_Icc, not_and_or, not_le]
    tauto
  rw [e]
  refine IsPreconnected.union (⟨a - 1, c - 1⟩ : ℂ) (Or.inl (Or.inl (by change a - 1 < a; linarith))) (by change c - 1 < c; linarith) ?_
    (convex_halfSpace_im_lt c).isPreconnected
  refine IsPreconnected.union (⟨b + 1, d + 1⟩ : ℂ) (Or.inr (by change d < d + 1; linarith)) (by change b < b + 1; linarith) ?_
    (convex_halfSpace_re_gt b).isPreconnected
  exact IsPreconnected.union (⟨a - 1, d + 1⟩ : ℂ) (by change a - 1 < a; linarith) (by change d < d + 1; linarith)
    (convex_halfSpace_re_lt a).isPreconnected (convex_halfSpace_im_gt d).isPreconnected

/-- A connecting set in the half plane off a closed set may be taken compact. -/
theorem compact_way {Z E : Set Sph} (hZ : IsClosed Z) (hE : IsPreconnected E) (hEh : E ⊆ half) (hd : Disjoint E Z) {p f : Sph} (hp : p ∈ E)
    (hf : f ∈ E) : ∃ Q, IsCompact Q ∧ IsPreconnected Q ∧ Q ⊆ half ∧ Disjoint Q Z ∧ p ∈ Q ∧ f ∈ Q := by
  have cpt : Continuous pt := OnePoint.continuous_coe
  set U : Set ℂ := pt ⁻¹' (half ∩ Zᶜ) with hU
  have oU : IsOpen U := (isOpen_half.inter hZ.isOpen_compl).preimage cpt
  have rng : pt '' (pt ⁻¹' E) = E := image_preimage_eq_of_subset fun q hq => let ⟨z, _, h⟩ := hEh hq; ⟨z, h⟩
  have hE' : IsPreconnected (pt ⁻¹' E) := (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 (rng.symm ▸ hE)
  obtain ⟨z, hz, rfl⟩ := hEh hp
  obtain ⟨w, hw, rfl⟩ := hEh hf
  have hsub : pt ⁻¹' E ⊆ connectedComponentIn U z :=
    hE'.subset_connectedComponentIn hp fun x hx => ⟨hEh hx, disjoint_left.1 hd hx⟩
  have hzU : z ∈ U := ⟨hEh hp, disjoint_left.1 hd hp⟩
  have hpath : IsPathConnected (connectedComponentIn U z) :=
    (oU.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 hzU)
  have hj := hpath.joinedIn z (hsub hp) w (hsub hf)
  refine ⟨pt '' range hj.somePath, ((isCompact_range hj.somePath.continuous).image cpt),
    (isPreconnected_range hj.somePath.continuous).image _ cpt.continuousOn, ?_, ?_, ⟨z, ⟨0, hj.somePath.source⟩, rfl⟩,
    ⟨w, ⟨1, hj.somePath.target⟩, rfl⟩⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact (connectedComponentIn_subset _ _ (hj.somePath_mem t)).1
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ h
    exact (connectedComponentIn_subset _ _ (hj.somePath_mem t)).2 h

/-- The closed first patch in the chart. -/
def patchRect : Set ℂ := {z | z.re ∈ Icc (-2) (1 / 2) ∧ z.im ∈ Icc (-2) 2}

theorem rect_ball {z : ℂ} (hz : z ∈ patchRect) : z ∈ closedBall (0 : ℂ) 10 := by
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  have h1 : |z.re| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |z.im| ≤ 2 := abs_le.2 ⟨c, d⟩
  linarith

theorem rect_closed : IsCompact patchRect := by
  refine (isCompact_closedBall (0 : ℂ) 10).of_isClosed_subset ?_ fun z hz => rect_ball hz
  exact (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

/-- The exit of the box on the face `im = 2 σ`. -/
def door (σ : ℝ) : ℂ := ⟨1, 2 * σ⟩

theorem door_ball {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : door σ ∈ closedBall (0 : ℂ) 10 := by
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rcases hσ with rfl | rfl <;> norm_num [door, abs_of_pos, abs_of_neg]

/-- What a way from the face `σ` of the chart is. -/
structure Way (L : ℝ) (H : ℂ ≃ₜ ℂ) (σ : ℝ) (Q : Set Sph) : Prop where
  compact : IsCompact Q
  conn : IsPreconnected Q
  half : Q ⊆ half
  start : pt (H (door σ)) ∈ Q
  far : ∃ f ∈ Q, high (35 * L) f
  deep : ∀ q ∈ Q, high (-(7 * L)) q
  patch : Disjoint Q ((fun z => pt (H z)) '' patchRect)

theorem exists_way {μ : Curve} (hμ : μ.Simple) (hh : μ.trace ⊆ half) {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} (hC : Charted μ H θ) {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) (h0 : low (-(30 * L)) (μ.run 0))
    (h1 : high (30 * L) (μ.run 1)) (hret : noReturn (-(4 * L)) (L / 10) μ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ Q, Way L H σ Q ∧ Disjoint Q μ.trace := by
  have cH : Continuous fun z => pt (H z) := OnePoint.continuous_coe.comp H.continuous
  have crun := N11_3Fin.run_cont μ
  -- the deep levels
  set N : Set Sph := {q | ¬ high (-(7 * L)) q} with hN
  have cN : IsClosed N := (N14_1.isOpen_high _).isClosed_compl
  -- the levels of the chart
  have hz : ∀ z ∈ closedBall (0 : ℂ) 10, high (-(L / 2)) (pt (H z)) ∧ low (L / 2) (pt (H z)) := fun z hz => by
    obtain ⟨a, b⟩ := hlev z hz
    obtain ⟨c, d⟩ := abs_lt.1 a
    exact ⟨Or.inr ⟨b, c⟩, Or.inr ⟨OnePoint.coe_ne_infty _, d⟩⟩
  -- the last deep time
  set A : Set ℝ := I ∩ μ.run ⁻¹' N with hA
  have cA : IsCompact A := isCompact_Icc.of_isClosed_subset (crun.preimage_isClosed_of_isClosed isClosed_Icc cN) inter_subset_left
  have hhl : ∀ {a b : ℝ} {q : Sph}, b ≤ a → high a q → ¬ low b q := fun {a b q} hab hq hl => by
    have := not_low_high (p := q) (a := a) (d := 0) le_rfl (by rwa [add_zero])
    rw [sub_zero] at this
    exact this (low_mono hab hl)
  have A0 : (0 : ℝ) ∈ A := ⟨N11_3Fin.I0, fun h => hhl (by linarith) h h0⟩
  set t := sSup A with ht
  have tA : t ∈ A := cA.sSup_mem ⟨0, A0⟩
  have after : ∀ s ∈ I, t < s → high (-(7 * L)) (μ.run s) := fun s hs hts => by
    by_contra hn
    exact absurd (le_csSup cA.bddAbove ⟨hs, hn⟩) (not_le.2 hts)
  have t1 : t < 1 := lt_of_le_of_ne tA.1.2 fun h => tA.2 (by rw [h]; exact high_mono (by linarith) h1)
  have before : ∀ s ∈ Icc 0 t, ¬ high (-(4 * L) + L / 10) (μ.run s) := by
    intro s hs hn
    rcases hs.2.lt_or_eq with hlt | rfl
    · exact hret s t hs.1 hlt tA.1.2 hn (low_of_not_high (by linarith) tA.2)
    · exact tA.2 (high_mono (by linarith) hn)
  -- the two points
  have hpt := hz _ (door_ball hσ)
  have phalf : pt (H (door σ)) ∈ half := pt_half.2 (hC.im _ (door_ball hσ))
  have pμ : pt (H (door σ)) ∉ μ.trace := by
    rintro ⟨s, hs, e⟩
    obtain ⟨x, -, -, hx⟩ := hC.only s hs _ (door_ball hσ) e
    have := congrArg Complex.im hx
    rcases hσ with rfl | rfl <;> norm_num [door] at this
  obtain ⟨f, ⟨fhalf, ffar⟩, fμ⟩ : ∃ f ∈ half ∩ {q | high (35 * L) q}, f ∉ μ.trace := by
    by_contra hn
    push Not at hn
    have h2 : half ∩ {q | high (35 * L) q} ⊆ interior μ.trace :=
      interior_maximal hn (isOpen_half.inter (N14_1.isOpen_high _))
    rw [N74_1Full.interior_trace hμ] at h2
    have h3 : pt ((Real.exp (35 * L + 1) : ℂ) * Complex.I) ∈ half ∩ {q | high (35 * L) q} := by
      refine ⟨pt_half.2 ?_, Or.inr ⟨fun h => ?_, ?_⟩⟩
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
        have := Real.exp_pos (35 * L + 1); linarith
      · have h4 := OnePoint.coe_injective h
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') Complex.I_ne_zero h4
      · change 35 * L < Real.log ‖(Real.exp (35 * L + 1) : ℂ) * Complex.I‖
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
        linarith
    exact h2 h3
  -- first set: the outside, the deep levels and the curve up to its last deep time
  set X₁ : Set Sph := (halfᶜ ∪ N) ∪ μ.run '' Icc 0 t with hX₁
  have cX₁ : IsClosed X₁ := (isOpen_half.isClosed_compl.union cN).union
    ((isCompact_Icc.image_of_continuousOn (crun.mono fun s hs => ⟨hs.1, hs.2.trans tA.1.2⟩)).isClosed)
  have d₁ : Disjoint (half ∩ {q | high (-(4 * L) + L / 10) q}) X₁ := by
    rw [disjoint_left]
    rintro q ⟨q1, q2⟩ ((q3 | q3) | ⟨s, hs, rfl⟩)
    · exact q3 q1
    · exact q3 (high_mono (by linarith) q2)
    · exact before s hs q2
  -- second set: the rest of the curve
  have hμ' := N4_5B.simple_part hμ tA.1.1 t1 le_rfl
  have tr : (μ.part t 1).trace = μ.run '' Icc t 1 := N15_1.trace_part μ tA.1.1 t1.le le_rfl
  have sub : (μ.part t 1).trace ⊆ μ.trace := by
    rw [tr]; exact image_mono (Icc_subset_Icc tA.1.1 le_rfl)
  have int₁ : X₁ ∩ (μ.part t 1).trace ⊆ {μ.run t} := by
    rintro q ⟨q1, q2⟩
    have q3 := sub q2
    rw [tr] at q2
    obtain ⟨s, hs, rfl⟩ := q2
    have sI : s ∈ I := ⟨tA.1.1.trans hs.1, hs.2⟩
    rcases hs.1.eq_or_lt with rfl | hts
    · rfl
    rcases q1 with (q1 | q1) | ⟨u, hu, e⟩
    · exact absurd (hh q3) q1
    · exact absurd (after s sI hts) q1
    · have := hμ ⟨hu.1, hu.2.trans tA.1.2⟩ sI e
      exact absurd hts (not_lt.2 (this ▸ hu.2))
  obtain ⟨E₁, cE₁, pE₁, fE₁, dE₁⟩ := N11_4Rba.jan_join cX₁ (N19_2.isCompact_trace _).isClosed
    (Set.Subsingleton.isPreconnected (subsingleton_singleton.anti int₁)) (half_high_conn _)
    (N74_1Full.isConnected_compl_trace hμ').isPreconnected d₁ disjoint_compl_left
    ⟨phalf, high_mono (by linarith) hpt.1⟩ ⟨fhalf, high_mono (by linarith) ffar⟩ (fun h => pμ (sub h)) (fun h => fμ (sub h))
  -- both together
  have hU : X₁ ∪ (μ.part t 1).trace = (halfᶜ ∪ N) ∪ μ.trace := by
    rw [hX₁, tr, union_assoc, ← image_union, Icc_union_Icc_eq_Icc tA.1.1 t1.le]; rfl
  rw [hU] at dE₁
  -- the patch
  set R : Set Sph := (fun z => pt (H z)) '' patchRect with hR
  have cR : IsCompact R := rect_closed.image cH
  have injH : ∀ {z w : ℂ}, pt (H z) = pt (H w) → z = w := fun h => H.injective (OnePoint.coe_injective h)
  have int₂ : ((halfᶜ ∪ N) ∪ μ.trace) ∩ R = (fun x : ℝ => pt (H (x : ℂ))) '' Icc (-2) (1 / 2) := by
    ext q
    constructor
    · rintro ⟨q1, ⟨z, hzr, rfl⟩⟩
      rcases q1 with (q1 | q1) | ⟨s, hs, e⟩
      · exact absurd (pt_half.2 (hC.im _ (rect_ball hzr))) q1
      · exact absurd (high_mono (by linarith) (hz _ (rect_ball hzr)).1) q1
      · obtain ⟨x, -, -, rfl⟩ := hC.only s hs _ (rect_ball hzr) e
        exact ⟨x, hzr.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h10 : x ∈ Icc (-10 : ℝ) 10 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨Or.inr ⟨θ x, Ioo_subset_Icc_self (hC.maps h10), hC.on x h10⟩, _, ⟨hx, by norm_num, by norm_num⟩, rfl⟩
  have conn₂ : IsPreconnected (((halfᶜ ∪ N) ∪ μ.trace) ∩ R) := by
    rw [int₂]
    exact isPreconnected_Icc.image _ (cH.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨w, hw, hwf⟩ := fhalf
  have pR : door σ ∉ patchRect := fun h => by have := h.1.2; norm_num [door] at this
  have fR : H.symm w ∉ patchRect := fun h => by
    have h2 := (hz _ (rect_ball h)).2
    rw [H.apply_symm_apply, hwf] at h2
    exact hhl (by linarith) ffar h2
  have dQ : Disjoint ((fun z => pt (H z)) '' {z : ℂ | ¬ (z.re ∈ Icc (-2 : ℝ) (1 / 2) ∧ z.im ∈ Icc (-2 : ℝ) 2)}) R := by
    rw [disjoint_left]
    rintro _ ⟨z, hz1, rfl⟩ ⟨z', hz2, e⟩
    exact hz1 (injH e ▸ hz2)
  obtain ⟨E₂, cE₂, pE₂, fE₂, dE₂⟩ := N11_4Rba.jan_join ((isOpen_half.isClosed_compl.union cN).union (N19_2.isCompact_trace μ).isClosed)
    cR.isClosed conn₂ cE₁ (rect_compl_conn.image _ cH.continuousOn) dE₁ dQ pE₁ fE₁ ⟨_, pR, rfl⟩
    ⟨_, fR, by change pt (H (H.symm w)) = f; rw [H.apply_symm_apply, hwf]⟩
  have hE₂ : E₂ ⊆ half := fun q hq => by
    by_contra hn
    exact disjoint_left.1 dE₂ hq (Or.inl (Or.inl (Or.inl hn)))
  obtain ⟨Q, cQ, kQ, hQ, dQ', pQ, fQ⟩ := compact_way ((cN.union (N19_2.isCompact_trace μ).isClosed).union cR.isClosed) cE₂ hE₂
    (dE₂.mono_right (union_subset_union_left _ (union_subset_union_left _ subset_union_right))) pE₂ fE₂
  refine ⟨Q, ⟨cQ, kQ, hQ, pQ, ⟨f, fQ, ffar⟩, fun q hq => ?_, dQ'.mono_right subset_union_right⟩,
    dQ'.mono_right (subset_union_right.trans subset_union_left)⟩
  by_contra hn
  exact disjoint_left.1 dQ' hq (Or.inl (Or.inl hn))

/-- **The ways out of both faces, with their distance from the curve.** -/
theorem exists_ways {μ : Curve} (hμ : μ.Simple) (hh : μ.trace ⊆ half) {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} (hC : Charted μ H θ) {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) (h0 : low (-(30 * L)) (μ.run 0))
    (h1 : high (30 * L) (μ.run 1)) (hret : noReturn (-(4 * L)) (L / 10) μ) :
    ∃ r > 0, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ Q, Way L H σ Q ∧ ∀ q ∈ Q, ∀ m ∈ μ.trace, r ≤ sdist q m := by
  have one : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ r > 0, ∃ Q, Way L H σ Q ∧ ∀ q ∈ Q, ∀ m ∈ μ.trace, r ≤ sdist q m := by
    intro σ hσ
    obtain ⟨Q, hQ, hd⟩ := exists_way hμ hh hC hL hlev h0 h1 hret hσ
    obtain ⟨r, hr, hrQ⟩ := N11_4D.collar hQ.compact (N19_2.isCompact_trace μ).isClosed.isOpen_compl
      (disjoint_left.1 hd)
    exact ⟨r, hr, Q, hQ, fun q hq m hm => not_lt.1 fun hlt => hrQ q hq m hlt hm⟩
  obtain ⟨r, hr, Q, hQ, hd⟩ := one 1 (Or.inl rfl)
  obtain ⟨r', hr', Q', hQ', hd'⟩ := one (-1) (Or.inr rfl)
  refine ⟨min r r', lt_min hr hr', ?_⟩
  rintro σ (rfl | rfl)
  · exact ⟨Q, hQ, fun q hq m hm => (min_le_left _ _).trans (hd q hq m hm)⟩
  · exact ⟨Q', hQ', fun q hq m hm => (min_le_right _ _).trans (hd' q hq m hm)⟩

end IGBlueprint.Lib.N11_4Lrs
