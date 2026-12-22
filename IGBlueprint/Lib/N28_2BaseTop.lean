import IGBlueprint.Lib.N27_5BankSame
import IGBlueprint.Lib.N27_5BankOpen
import InteractingSLE.WangWu.ChamberJordan

/-! Plane topology for the common windows of node 28.2: complements of compact
sets seen through continuous logarithms, arcs, slit Jordan domains and filled
finite unions of rational discs. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex Filter Bornology
open scoped Topology

namespace IGBlueprint.Lib.N28_2.BaseTop

/-- A frontier point of a component of the complement of a closed set lies in
the set. -/
theorem mem_of_mem_closure_comp {F : Set ℂ} (hF : IsClosed F) {x z : ℂ}
    (hz : z ∈ closure (connectedComponentIn Fᶜ x)) (hzF : z ∉ F) :
    z ∈ connectedComponentIn Fᶜ x := by
  have ho : IsOpen (connectedComponentIn Fᶜ z) := hF.isOpen_compl.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ ho (mem_connectedComponentIn hzF)
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn hzF

private theorem same_comp_aux {F : Set ℂ} (hF : IsCompact F) {x y : ℂ} (hx : x ∉ F) (hy : y ∉ F)
    {g : ℂ → ℂ} (hg : ContinuousOn g F) (he : ∀ z ∈ F, exp (g z) = (z - x) / (z - y))
    (hb : IsBounded (connectedComponentIn Fᶜ x)) (hne : y ∉ connectedComponentIn Fᶜ x) :
    False := by
  have hFc := hF.isClosed
  set D := connectedComponentIn Fᶜ x with hD
  have hxD : x ∈ D := mem_connectedComponentIn hx
  have hyD : y ∉ closure D := fun h => hne (mem_of_mem_closure_comp hFc h hy)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hFc
    (⟨F.restrict g, hg.restrict⟩ : C(F, ℂ))
  have hGF : ∀ z ∈ F, G z = g z := fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩
  classical
  let h : ℂ → ℂ := fun z => if z ∈ closure D then exp (G z) * (z - y) else z - x
  have hfr : ∀ z ∈ frontier (closure D), exp (G z) * (z - y) = z - x := by
    intro z hz
    have hzD : z ∈ frontier D := frontier_closure_subset hz
    have hzF : z ∈ F := by
      by_contra hn
      have := mem_of_mem_closure_comp hFc (frontier_subset_closure hzD) hn
      exact hzD.2 ((hFc.isOpen_compl.connectedComponentIn).interior_eq.symm ▸ this)
    have hzy : z - y ≠ 0 := sub_ne_zero.2 fun h => hy (h ▸ hzF)
    rw [hGF z hzF, he z hzF, div_mul_cancel₀ _ hzy]
  have hhc : Continuous h :=
    Continuous.if hfr (by fun_prop) (by fun_prop)
  have hh0 : ∀ z, h z ≠ 0 := by
    intro z
    by_cases hz : z ∈ closure D
    · simp only [h, if_pos hz]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun h => hyD (h ▸ hz))
    · simp only [h, if_neg hz]
      exact sub_ne_zero.2 fun h => hz (h ▸ subset_closure hxD)
  obtain ⟨l, hl, hle⟩ := IGBlueprint.Lib.N27_5.exists_continuous_log h hhc hh0
  obtain ⟨R, hR0, hR⟩ := (hb.closure.union (isBounded_singleton (x := x))).subset_ball_lt 0 0
  have hxR : ‖x‖ < R := by simpa using hR (Or.inr rfl)
  let c : ℝ → ℂ := fun θ => (R : ℂ) * exp ((θ : ℂ) * I)
  have hcn : ∀ θ, ‖c θ‖ = R := fun θ => by
    simp [c, norm_exp_ofReal_mul_I, abs_of_pos hR0]
  have hc0 : ∀ θ, c θ ≠ 0 := fun θ h => by
    have := hcn θ
    rw [h, norm_zero] at this
    exact hR0.ne this
  have hcc : Continuous c := by unfold c; fun_prop
  have hsl : ∀ θ, 1 - x / c θ ∈ slitPlane := by
    intro θ
    refine Or.inl ?_
    have h1 : ‖x / c θ‖ < 1 := by
      rw [norm_div, hcn, div_lt_one hR0]; exact hxR
    have h2 := (re_le_norm (x / c θ)).trans_lt h1
    rw [sub_re, one_re]; linarith
  let m : ℝ → ℂ := fun θ => (Real.log R : ℂ) + (θ : ℂ) * I + log (1 - x / c θ)
  have hmc : Continuous m := by
    have : Continuous fun θ => log (1 - x / c θ) :=
      (continuous_const.sub (continuous_const.div hcc hc0)).clog hsl
    unfold m; fun_prop
  have hme : ∀ θ, exp (l (c θ)) = exp (m θ) := by
    intro θ
    have hout : c θ ∉ closure D := fun h => by
      have h1 := hR (Or.inl h)
      rw [mem_ball_zero_iff, hcn] at h1
      exact lt_irrefl _ h1
    rw [hle]
    simp only [h, if_neg hout, m]
    rw [exp_add, exp_add, ← ofReal_exp, Real.exp_log hR0, exp_log (slitPlane_ne_zero (hsl θ))]
    change c θ - x = c θ * (1 - x / c θ)
    have := hc0 θ
    field_simp
  have hk := IGBlueprint.Lib.N27_5.log_sub_const (fun θ => l (c θ)) m (hl.comp hcc) hmc hme
    (2 * Real.pi) 0
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp [c, exp_two_pi_mul_I]
  have : m (2 * Real.pi) = m 0 := by
    have h3 : l (c (2 * Real.pi)) = l (c 0) := by rw [hc2]
    rw [h3] at hk
    linear_combination -hk
  simp only [m, hc2] at this
  have h4 : ((2 * Real.pi : ℝ) : ℂ) * I = 0 := by
    have h5 : ((0 : ℝ) : ℂ) * I = 0 := by simp
    linear_combination this + h5
  rcases mul_eq_zero.1 h4 with h6 | h6
  · exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ofReal_eq_zero.1 h6)
  · exact I_ne_zero h6

/-- Eilenberg: a logarithm of `(z - x) / (z - y)` on a compact set puts `x` and
`y` in one component of the complement. -/
theorem same_comp_of_log {F : Set ℂ} (hF : IsCompact F) {x y : ℂ} (hx : x ∉ F) (hy : y ∉ F)
    {g : ℂ → ℂ} (hg : ContinuousOn g F) (he : ∀ z ∈ F, exp (g z) = (z - x) / (z - y)) :
    y ∈ connectedComponentIn Fᶜ x := by
  by_contra hne
  obtain ⟨R, hR0, hR⟩ := hF.isBounded.subset_ball_lt 0 0
  have hext : (ball (0 : ℂ) R)ᶜ ⊆ Fᶜ := compl_subset_compl.2 hR
  have hpc := IGBlueprint.Lib.N27_5.isPreconnected_compl_ball (0 : ℂ) hR0
  have key : ∀ a : ℂ, ¬ IsBounded (connectedComponentIn Fᶜ a) →
      ∀ w ∈ (ball (0 : ℂ) R)ᶜ, w ∈ connectedComponentIn Fᶜ a := by
    intro a ha w hw
    have : ¬ connectedComponentIn Fᶜ a ⊆ ball (0 : ℂ) R := fun h => ha (isBounded_ball.subset h)
    obtain ⟨v, hv, hvR⟩ := not_subset.1 this
    rw [connectedComponentIn_eq hv]
    exact hpc.subset_connectedComponentIn hvR hext hw
  by_cases hbx : IsBounded (connectedComponentIn Fᶜ x)
  · exact same_comp_aux hF hx hy hg he hbx hne
  have hne' : x ∉ connectedComponentIn Fᶜ y := fun h =>
    hne (connectedComponentIn_eq h ▸ mem_connectedComponentIn hy)
  by_cases hby : IsBounded (connectedComponentIn Fᶜ y)
  · refine same_comp_aux hF hy hx (g := fun z => -g z) hg.neg (fun z hz => ?_) hby hne'
    rw [exp_neg, he z hz, inv_div]
  have hw : (R : ℂ) ∈ (ball (0 : ℂ) R)ᶜ := by simp [abs_of_pos hR0]
  refine hne ?_
  rw [connectedComponentIn_eq (key x hbx _ hw), ← connectedComponentIn_eq (key y hby _ hw)]
  exact mem_connectedComponentIn hy

/-- The converse: in one component of the complement the logarithm exists. -/
theorem log_of_same_comp {F : Set ℂ} (hF : IsClosed F) {x y : ℂ}
    (hy : y ∈ connectedComponentIn Fᶜ x) :
    ∃ g : ℂ → ℂ, ContinuousOn g F ∧ ∀ z ∈ F, exp (g z) = (z - x) / (z - y) := by
  have hxF : x ∉ F := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  set D := connectedComponentIn Fᶜ x with hD
  have hDF : D ⊆ Fᶜ := connectedComponentIn_subset _ _
  let P : ℂ → Prop := fun w => w ∉ F ∧
    ∃ g : ℂ → ℂ, ContinuousOn g F ∧ ∀ z ∈ F, exp (g z) = (z - x) / (z - w)
  have step : ∀ w w' : ℂ, P w' → w ∉ F → (∀ z ∈ F, ‖w - w'‖ < ‖z - w'‖) → P w := by
    rintro w w' ⟨hw', g, hg, he⟩ hw h
    have h0 : ∀ z ∈ F, z - w' ≠ 0 := fun z hz => sub_ne_zero.2 fun e => hw' (e ▸ hz)
    have h1 : ∀ z ∈ F, (z - w) / (z - w') ∈ slitPlane := by
      intro z hz
      refine Or.inl ?_
      have e : (z - w) / (z - w') = 1 - (w - w') / (z - w') := by
        have := h0 z hz
        field_simp
        ring
      have h2 : ‖(w - w') / (z - w')‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 z hz))]; exact h z hz
      have h3 := (re_le_norm ((w - w') / (z - w'))).trans_lt h2
      rw [e, sub_re, one_re]; linarith
    refine ⟨hw, fun z => g z - log ((z - w) / (z - w')), ?_, fun z hz => ?_⟩
    · exact hg.sub (ContinuousOn.clog (ContinuousOn.div (by fun_prop) (by fun_prop) h0) h1)
    · have h4 := h0 z hz
      have h5 : z - w ≠ 0 := sub_ne_zero.2 fun e => hw (e ▸ hz)
      rw [exp_sub, he z hz, exp_log (slitPlane_ne_zero (h1 z hz))]
      field_simp
  have hr : ∀ w ∈ D, ∃ r > 0, ball w r ⊆ Fᶜ := fun w hw =>
    Metric.isOpen_iff.1 hF.isOpen_compl w (hDF hw)
  choose! r hr0 hr using hr
  have far : ∀ w ∈ D, ∀ z ∈ F, r w ≤ ‖z - w‖ := by
    intro w hw z hz
    rw [← dist_eq_norm]
    exact not_lt.1 fun h => hr w hw h hz
  have half : ∀ w ∈ D, ∀ v ∈ ball w (r w / 2), v ∉ F ∧ (P w → P v) ∧ (P v → P w) := by
    intro w hw v hv
    have hv' : ‖v - w‖ < r w / 2 := by rwa [mem_ball, dist_eq_norm] at hv
    have hvF : v ∉ F := hr w hw (ball_subset_ball (by linarith [hr0 w hw]) hv)
    refine ⟨hvF, fun h => step v w h hvF fun z hz => ?_, fun h => step w v h (hDF hw) fun z hz => ?_⟩
    · have := far w hw z hz
      linarith [hr0 w hw]
    · have h1 := far w hw z hz
      have h2 : ‖z - w‖ ≤ ‖z - v‖ + ‖v - w‖ := by
        simpa using norm_add_le (z - v) (v - w)
      rw [norm_sub_rev w v]
      linarith
  let U : Set ℂ := ⋃ w ∈ {w | w ∈ D ∧ P w}, ball w (r w / 2)
  let V : Set ℂ := ⋃ w ∈ {w | w ∈ D ∧ ¬ P w}, ball w (r w / 2)
  have hU : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hV : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hcov : D ⊆ U ∪ V := by
    intro w hw
    have hm : w ∈ ball w (r w / 2) := mem_ball_self (by linarith [hr0 w hw])
    by_cases h : P w
    · exact Or.inl (mem_biUnion ⟨hw, h⟩ hm)
    · exact Or.inr (mem_biUnion ⟨hw, h⟩ hm)
  have hxD : x ∈ D := mem_connectedComponentIn hxF
  have hPx : P x := ⟨hxF, fun _ => 0, continuousOn_const, fun z hz => by
    rw [exp_zero, div_self (sub_ne_zero.2 fun e => hxF (by exact e ▸ hz))]⟩
  have hPy : P y := by
    by_contra hn
    have h1 : (D ∩ U).Nonempty := ⟨x, hxD, mem_biUnion ⟨hxD, hPx⟩
      (mem_ball_self (by linarith [hr0 x hxD]))⟩
    have h2 : (D ∩ V).Nonempty := ⟨y, hy, mem_biUnion ⟨hy, hn⟩
      (mem_ball_self (by linarith [hr0 y hy]))⟩
    obtain ⟨v, -, hvU, hvV⟩ := isPreconnected_connectedComponentIn U V hU hV hcov h1 h2
    obtain ⟨w₁, ⟨hw₁, hP₁⟩, hv₁⟩ := mem_iUnion₂.1 hvU
    obtain ⟨w₂, ⟨hw₂, hP₂⟩, hv₂⟩ := mem_iUnion₂.1 hvV
    exact hP₂ ((half w₂ hw₂ v hv₂).2.2 ((half w₁ hw₁ v hv₁).2.1 hP₁))
  exact hPy.2

/-- Two compacta meeting in at most one point, neither separating `x` from
`y`, do not separate them together. -/
theorem same_comp_union {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) {p x y : ℂ}
    (hAB : A ∩ B ⊆ {p}) (h1 : y ∈ connectedComponentIn Aᶜ x)
    (h2 : y ∈ connectedComponentIn Bᶜ x) : y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  obtain ⟨g, hg, he⟩ := log_of_same_comp hA.isClosed h1
  obtain ⟨k, hk, hke⟩ := log_of_same_comp hB.isClosed h2
  have hxA : x ∉ A := connectedComponentIn_nonempty_iff.1 ⟨y, h1⟩
  have hxB : x ∉ B := connectedComponentIn_nonempty_iff.1 ⟨y, h2⟩
  have hyA : y ∉ A := connectedComponentIn_subset _ _ h1
  have hyB : y ∉ B := connectedComponentIn_subset _ _ h2
  classical
  set c : ℂ := if p ∈ A ∧ p ∈ B then g p - k p else 0 with hc
  have hec : exp c = 1 := by
    rw [hc]
    split_ifs with h
    · rw [exp_sub, he p h.1, hke p h.2, div_self]
      exact div_ne_zero (sub_ne_zero.2 fun e => hxA (e ▸ h.1))
        (sub_ne_zero.2 fun e => hyA (e ▸ h.1))
    · exact exp_zero
  set f : ℂ → ℂ := fun z => if z ∈ A then g z else k z + c with hf
  have hfA : EqOn f g A := fun z hz => if_pos hz
  have hfB : EqOn f (fun z => k z + c) B := by
    intro z hz
    by_cases hzA : z ∈ A
    · have hzp : z = p := hAB ⟨hzA, hz⟩
      subst hzp
      have : c = g z - k z := if_pos ⟨hzA, hz⟩
      simp only [hf, if_pos hzA, this]
      ring
    · exact if_neg hzA
  refine same_comp_of_log (g := f) (hA.union hB) (not_or.2 ⟨hxA, hxB⟩) (not_or.2 ⟨hyA, hyB⟩)
    (ContinuousOn.union_of_isClosed (hg.congr hfA) ((hk.add continuousOn_const).congr hfB)
      hA.isClosed hB.isClosed) ?_
  rintro z (hz | hz)
  · rw [hfA hz]; exact he z hz
  · rw [hfB hz, exp_add, hec, mul_one]; exact hke z hz

/-- A simple arc does not separate the plane. -/
theorem same_comp_arc {η : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn η (Icc a b))
    (hi : InjOn η (Icc a b)) {x y : ℂ} (hx : x ∉ η '' Icc a b) (hy : y ∉ η '' Icc a b) :
    y ∈ connectedComponentIn (η '' Icc a b)ᶜ x := by
  set F := η '' Icc a b with hF
  have hFc : IsCompact F := isCompact_Icc.image_of_continuousOn hc
  let e : Icc a b → F := fun t => ⟨η t, mem_image_of_mem _ t.2⟩
  have hec : Continuous e := hc.restrict.subtype_mk _
  have heb : Function.Bijective e := by
    constructor
    · intro s t h
      exact Subtype.ext (hi s.2 t.2 (congrArg Subtype.val h))
    · rintro ⟨z, t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  let H : Icc a b ≃ₜ F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e heb) hec
  have hmem : ∀ t : ℝ, η (projIcc a b hab t) ∈ F := fun t =>
    mem_image_of_mem _ (projIcc a b hab t).2
  let h : ℝ → ℂ := fun t => (η (projIcc a b hab t) - x) / (η (projIcc a b hab t) - y)
  have hp : Continuous fun t => η (projIcc a b hab t) :=
    hc.restrict.comp (continuous_projIcc (h := hab))
  have hy0 : ∀ t, η (projIcc a b hab t) - y ≠ 0 := fun t =>
    sub_ne_zero.2 fun e => hy (e ▸ hmem t)
  have hh : Continuous h := (hp.sub continuous_const).div (hp.sub continuous_const) hy0
  have hh0 : ∀ t, h t ≠ 0 := fun t =>
    div_ne_zero (sub_ne_zero.2 fun e => hx (e ▸ hmem t)) (hy0 t)
  obtain ⟨l, hl, hle⟩ := IGBlueprint.Lib.N27_5.exists_continuous_log h hh hh0
  classical
  let g : ℂ → ℂ := fun z => if hz : z ∈ F then l (H.symm ⟨z, hz⟩ : ℝ) else 0
  have hg : ContinuousOn g F := by
    rw [continuousOn_iff_continuous_restrict]
    refine (hl.comp (continuous_subtype_val.comp H.symm.continuous)).congr fun z => ?_
    change l (H.symm z : ℝ) = g (z : ℂ)
    simp only [g, dif_pos z.2, Subtype.coe_eta]
  refine same_comp_of_log hFc hx hy hg fun z hz => ?_
  have hz' : η (H.symm ⟨z, hz⟩ : ℝ) = z :=
    congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩)
  simp only [g, dif_pos hz]
  rw [hle]
  simp only [h, projIcc_val, hz']

/-- A Jordan domain slit along an arc ending on its boundary stays connected. -/
theorem same_comp_slit {C : Set ℂ} (hC : LQGMetric.JordanMap.IsJordanCurve C)
    {η : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn η (Icc a b))
    (hi : InjOn η (Icc a b)) (hb : η b ∈ C)
    (hin : ∀ t ∈ Ico a b, η t ∈ InteractingSLE.WangWu.jordanIn C) {x y : ℂ}
    (hx : x ∈ InteractingSLE.WangWu.jordanIn C \ η '' Icc a b)
    (hy : y ∈ InteractingSLE.WangWu.jordanIn C \ η '' Icc a b) :
    y ∈ connectedComponentIn (InteractingSLE.WangWu.jordanIn C \ η '' Icc a b) x := by
  set J := InteractingSLE.WangWu.jordanIn C with hJ
  have hJo : IsOpen J := InteractingSLE.WangWu.isOpen_jordanIn hC
  obtain ⟨R, hR⟩ := (InteractingSLE.WangWu.isBounded_jordanIn hC).subset_closedBall 0
  set A := closedBall (0 : ℂ) R \ J with hAd
  set B := η '' Icc a b with hBd
  have hA : IsCompact A := (isCompact_closedBall _ _).diff hJo
  have hB : IsCompact B := isCompact_Icc.image_of_continuousOn hc
  have hAB : A ∩ B ⊆ {η b} := by
    rintro z ⟨⟨-, hzJ⟩, t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | h
    · exact absurd (hin t ⟨ht.1, h⟩) hzJ
    · rw [h]; rfl
  have hJA : J ⊆ Aᶜ := fun z hz h => h.2 hz
  have h1 : y ∈ connectedComponentIn Aᶜ x :=
    (InteractingSLE.WangWu.isPreconnected_jordanIn hC).subset_connectedComponentIn hx.1 hJA hy.1
  have h2 : y ∈ connectedComponentIn Bᶜ x := same_comp_arc hab hc hi hx.2 hy.2
  have h3 := same_comp_union hA hB hAB h1 h2
  have hxAB : x ∈ (A ∪ B)ᶜ := not_or.2 ⟨hJA hx.1, hx.2⟩
  have hsub : connectedComponentIn (A ∪ B)ᶜ x ⊆ J := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (closedBall 0 R)ᶜ)
      hJo isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left hR) (fun z hz => ?_)
      ⟨x, mem_connectedComponentIn hxAB, hx.1⟩
    by_cases h : z ∈ closedBall (0 : ℂ) R
    · refine Or.inl (by_contra fun hzJ => ?_)
      exact connectedComponentIn_subset _ _ hz (Or.inl ⟨h, hzJ⟩)
    · exact Or.inr h
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxAB) (fun z hz => ?_) h3
  exact ⟨hsub hz, fun h => connectedComponentIn_subset _ _ hz (Or.inr h)⟩

/-- Points of one component of an open complement are joined by a compact path. -/
theorem exists_compact_path {K : Set ℂ} (hK : IsClosed K) {x y : ℂ}
    (hy : y ∈ connectedComponentIn Kᶜ x) :
    ∃ L : Set ℂ, IsCompact L ∧ IsPreconnected L ∧ x ∈ L ∧ y ∈ L ∧ Disjoint L K := by
  have hx : x ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have ho : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  have hc : IsConnected (connectedComponentIn Kᶜ x) :=
    isConnected_connectedComponentIn_iff.2 hx
  have hj := (ho.isConnected_iff_isPathConnected.1 hc).joinedIn x (mem_connectedComponentIn hx) y hy
  refine ⟨range hj.somePath, isCompact_range hj.somePath.continuous,
    isPreconnected_range hj.somePath.continuous, ⟨0, hj.somePath.source⟩,
    ⟨1, hj.somePath.target⟩, ?_⟩
  rw [disjoint_left]
  rintro z ⟨t, rfl⟩
  exact connectedComponentIn_subset _ _ (hj.somePath_mem t)

/-- A finite union of closed rational discs. -/
def hull (s : Finset (ℚ × ℚ × ℚ)) : Set ℂ :=
  ⋃ p ∈ s, closedBall ((p.1 : ℂ) + (p.2.1 : ℂ) * I) (p.2.2 : ℝ)

theorem isClosed_hull (s : Finset (ℚ × ℚ × ℚ)) : IsClosed (hull s) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closedBall

/-- The complement of the closed outer component of `h` seen from `z`. -/
def filled (h : Set ℂ) (z : ℂ) : Set ℂ := (closure (connectedComponentIn hᶜ z))ᶜ

theorem isOpen_filled (h : Set ℂ) (z : ℂ) : IsOpen (filled h z) := isClosed_closure.isOpen_compl

theorem filled_subset {h : Set ℂ} {c z : ℂ} {r : ℝ} (hr : 0 < r) (hh : h ⊆ ball c r)
    (hz : z ∉ ball c r) : filled h z ⊆ ball c r := by
  intro w hw
  by_contra hn
  exact hw (subset_closure
    ((IGBlueprint.Lib.N27_5.isPreconnected_compl_ball c hr).subset_connectedComponentIn
      (show z ∈ (ball c r)ᶜ from hz) (compl_subset_compl.2 hh) hn))

theorem isConnected_compl_filled {h : Set ℂ} {z : ℂ} (hz : z ∉ h) :
    IsConnected (filled h z)ᶜ := by
  rw [filled, compl_compl]
  exact (isConnected_connectedComponentIn_iff.2 hz).closure

private theorem exists_rat_disc (k : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℚ × ℚ × ℚ, k ∈ ball ((p.1 : ℂ) + (p.2.1 : ℂ) * I) (p.2.2 : ℝ) ∧
      closedBall ((p.1 : ℂ) + (p.2.1 : ℂ) * I) (p.2.2 : ℝ) ⊆ closedBall k δ := by
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show k.re - δ / 8 < k.re + δ / 8 by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show k.im - δ / 8 < k.im + δ / 8 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  have hd : dist k ((u : ℂ) + (v : ℂ) * I) ≤ δ / 4 := by
    rw [dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (k - ((u : ℂ) + (v : ℂ) * I)).re = k.re - u := by simp
    have e2 : (k - ((u : ℂ) + (v : ℂ) * I)).im = k.im - v := by simp
    rw [e1, e2]
    have h1 : |k.re - u| ≤ δ / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |k.im - v| ≤ δ / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨(u, v, q), hd.trans_lt hq1, fun w hw => ?_⟩
  rw [mem_closedBall] at hw ⊢
  have := dist_triangle_right w k ((u : ℂ) + (v : ℂ) * I)
  linarith

/-- Filled rational hulls inside a disc hold every compact set of the disc and
miss the given points of the outer component. -/
theorem exists_hull {c z p q : ℂ} {r : ℝ} {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball c r)
    (hz : z ∉ ball c r) (hp : p ∈ connectedComponentIn Kᶜ z)
    (hq : q ∈ connectedComponentIn Kᶜ z) :
    ∃ s : Finset (ℚ × ℚ × ℚ), hull s ⊆ ball c r ∧ K ⊆ filled (hull s) z ∧
      p ∉ filled (hull s) z ∧ q ∉ filled (hull s) z := by
  obtain ⟨L, hL, hLp, hzL, hpL, hLK⟩ := exists_compact_path hK.isClosed hp
  obtain ⟨M, hM, hMp, hzM, hqM, hMK⟩ := exists_compact_path hK.isClosed hq
  have hcl : IsClosed (L ∪ M ∪ (ball c r)ᶜ) :=
    (hL.isClosed.union hM.isClosed).union isOpen_ball.isClosed_compl
  have hdis : Disjoint K (L ∪ M ∪ (ball c r)ᶜ) :=
    disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hLK.symm, hMK.symm⟩,
      disjoint_compl_right.mono_left hKr⟩
  obtain ⟨δ, hδ, hsep⟩ := hdis.exists_cthickenings hK hcl
  have hchoose : ∀ k : ℂ, ∃ d : ℚ × ℚ × ℚ,
      k ∈ ball ((d.1 : ℂ) + (d.2.1 : ℂ) * I) (d.2.2 : ℝ) ∧
      closedBall ((d.1 : ℂ) + (d.2.1 : ℂ) * I) (d.2.2 : ℝ) ⊆ closedBall k δ := fun k =>
    exists_rat_disc k hδ
  choose d hd1 hd2 using hchoose
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover
    (fun k => ball (((d k).1 : ℂ) + ((d k).2.1 : ℂ) * I) ((d k).2.2 : ℝ))
    (fun k _ => isOpen_ball.mem_nhds (hd1 k))
  classical
  refine ⟨t.image d, ?_⟩
  have hsub : hull (t.image d) ⊆ cthickening δ K := by
    intro w hw
    obtain ⟨e, he, hwe⟩ := mem_iUnion₂.1 hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    exact closedBall_subset_cthickening (htK k hk) δ (hd2 k hwe)
  have hfar : Disjoint (hull (t.image d)) (L ∪ M ∪ (ball c r)ᶜ) :=
    hsep.mono hsub (self_subset_cthickening _)
  have hint : K ⊆ interior (hull (t.image d)) := by
    intro w hw
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 (hcov hw)
    refine mem_interior.2 ⟨_, ?_, isOpen_ball, hwk⟩
    intro v hv
    exact mem_biUnion (Finset.mem_image_of_mem d hk) (ball_subset_closedBall hv)
  have hLh : L ⊆ (hull (t.image d))ᶜ := fun w hw h =>
    disjoint_left.1 hfar h (Or.inl (Or.inl hw))
  have hMh : M ⊆ (hull (t.image d))ᶜ := fun w hw h =>
    disjoint_left.1 hfar h (Or.inl (Or.inr hw))
  refine ⟨fun w hw => by_contra fun h => disjoint_left.1 hfar hw (Or.inr h), ?_, ?_, ?_⟩
  · intro w hw h
    have h1 : w ∈ closure (hull (t.image d))ᶜ := closure_mono (connectedComponentIn_subset _ _) h
    rw [closure_compl] at h1
    exact h1 (hint hw)
  · exact fun h => h (subset_closure (hLp.subset_connectedComponentIn hzL hLh hpL))
  · exact fun h => h (subset_closure (hMp.subset_connectedComponentIn hzM hMh hqM))

end IGBlueprint.Lib.N28_2.BaseTop
