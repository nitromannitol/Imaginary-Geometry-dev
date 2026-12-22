import IGBlueprint.Lib.N8_1FinTip

/-!
# Node 8.1: the retained region and the remaining wall move continuously

`turn`: when the states converge and the passes end with the same curve, the charts of the retained
regions converge and the remaining walls are moved by homeomorphisms close to the identity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Trav Last Emb realPt_mem sign_ne sign_sq sign_opp realPt_zero
  pass_end passWord_heights lam_pos aff_realPt)

/-- The affine homeomorphism of the line. -/
def affO (a b : ℝ) (ha : 0 < a) : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)

theorem affO_apply (a b : ℝ) (ha : 0 < a) (y : ℝ) : affO a b ha y = a * y + b := rfl

theorem affO_symm (a b : ℝ) (ha : 0 < a) (y : ℝ) : (affO a b ha).symm y = (y - b) / a := by
  rw [OrderIso.symm_apply_eq, affO_apply, mul_div_cancel₀ _ ha.ne', sub_add_cancel]

/-- The reflection of a motion. -/
def reO (s : Side) (T : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun r := s.sign * T (s.sign * r)
  invFun r := s.sign * T.symm (s.sign * r)
  left_inv r := by simp [← mul_assoc, sign_sq]
  right_inv r := by simp [← mul_assoc, sign_sq]
  map_rel_iff' := by
    intro x y
    show s.sign * T (s.sign * x) ≤ s.sign * T (s.sign * y) ↔ x ≤ y
    rw [sign_mv, ← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul]

theorem reO_apply (s : Side) (T : ℝ ≃o ℝ) (r : ℝ) : reO s T r = s.sign * T (s.sign * r) := rfl

/-- Walls whose heights are moved off a finite set are moved. -/
theorem wall_of_heights {k : ℝ} (hk : 0 < k) {s : Side} {u v : Wall} (hu : u.valid) (hv : v.valid)
    (hu0 : ∀ i, u.diff i ≠ 0) (hv0 : ∀ i, v.diff i ≠ 0) {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {S : Set ℝ}
    (hS : S.Finite) (h : ∀ y ∉ S, (passWord k s v).heights k (T y) = (passWord k s u).heights k y) :
    v = mvU (reO s T) u := by
  have hr0 : reO s T 0 = 0 := by rw [reO_apply, mul_zero, h0, mul_zero]
  have hla : s.sign * lam k ≠ 0 := mul_ne_zero (sign_ne _) (lam_pos hk).ne'
  have habs : ∀ y : ℝ, 0 < s.sign * y → |y| = s.sign * y := fun y hy => by
    rw [← abs_of_pos hy, abs_mul]
    have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]
  -- the values agree off a finite set
  set Su : Set ℝ := {r | s.sign * r ∈ S} ∪ {r | r ∈ u.steps.map Prod.fst} ∪
    {r | reO s T r ∈ v.steps.map Prod.fst} with hSu
  have hSuf : Su.Finite := by
    refine (Finite.union ?_ ?_).union ?_
    · exact hS.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    · exact List.finite_toSet _
    · exact (List.finite_toSet (v.steps.map Prod.fst)).preimage (reO s T).injective.injOn
  have hoff : ∀ r, 0 < r → r ∉ Su → v.val (reO s T r) = u.val r := by
    intro r hr hn
    simp only [hSu, mem_union, mem_ofPred_eq, not_or] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have h4 := h _ h1
    have hy : 0 < s.sign * (s.sign * r) := by rw [← mul_assoc, sign_sq, one_mul]; exact hr
    have hy' : 0 < s.sign * T (s.sign * r) := by
      have := (reO s T).strictMono hr
      rwa [hr0] at this
    have e1 : |s.sign * r| = r := by rw [habs _ hy, ← mul_assoc, sign_sq, one_mul]
    have e2 : |T (s.sign * r)| = reO s T r := habs _ hy'
    have hne : ∀ y : ℝ, 0 < s.sign * y → y ≠ 0 := by rintro y hy rfl; simp at hy
    rw [(passWord_heights hu (hne _ hy) (by
        rw [e1]
        exact fun m hm e => h2 (List.mem_map.2 ⟨m, hm, e⟩))).1 hy, e1,
      (passWord_heights hv (hne _ hy') (by
        rw [e2]
        exact fun m hm e => h3 (List.mem_map.2 ⟨m, hm, e⟩))).1 hy', e2] at h4
    linarith [mul_left_cancel₀ hla h4]
  refine wall_mv hr0 hu hv hu0 hv0 fun r hr => ?_
  have h1 : ∀ᶠ z in 𝓝[>] r, z ∉ Su := by
    have h2 : (Su \ {r})ᶜ ∈ 𝓝 r :=
      (hSuf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with z hz hzr hzS
    exact hz ⟨hzS, (show r < z from hzr).ne'⟩
  have h2 : ∀ᶠ z in 𝓝[>] r, v.val (reO s T z) = v.val (reO s T r) := by
    have h3 := N7_3Fin.val_right v (reO s T r)
    rw [← map_nhdsGT] at h3
    exact h3
  obtain ⟨z, h4, h5, h6, h7⟩ := (h1.and (h2.and ((N7_3Fin.val_right u r).and
    self_mem_nhdsWithin))).exists
  rw [← h5, ← h6]
  exact hoff z (hr.trans_lt h7) h4

variable {k : ℝ} {s : Side}

theorem turn (hk : ordinary k) {us : ℕ → Wall} {u : Wall} {X : ℕ → St} {x : St} {c : Curve}
    {θ : SphereMap} {Θ : ℝ ≃o ℝ} {B : Word → ℝ → ℝ} (hT : Tip s c θ Θ B) (hC : Cv s X x)
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) (oX : ∀ j, Ok k s (us j) θ B (X j))
    (ox : Ok k s u θ B x) {ps : ℕ → Pass} {p : Pass}
    (hp : p.k = k ∧ p.side = s ∧ p.data = u ∧ p.arc = arcOf x c)
    (hps : ∀ j, (ps j).k = k ∧ (ps j).side = s ∧ (ps j).data = us j ∧ (ps j).arc = arcOf (X j) c) :
    p.remaining.valid ∧ (∀ j, ((ps j).remaining).valid) ∧
      (∀ r, 0 ≤ r → p.remaining.val r ≤ 0) ∧ (∀ j r, 0 ≤ r → (ps j).remaining.val r ≤ 0) ∧
      Emb p.retained.chart ∧ (∀ j, Emb (ps j).retained.chart) ∧
      CC (fun j => (ps j).retained.chart) p.retained.chart ∧
      ∃ T : ℕ → ℝ ≃o ℝ, Near T ∧ ∀ᶠ j in atTop, (ps j).remaining = mvU (T j) p.remaining := by
  -- the ends of the passes
  have hend : ∀ (q : Pass) (v : Wall) (y : St), q.k = k ∧ q.side = s ∧ q.data = v ∧
      q.arc = arcOf y c → Inv k s v y → Ok k s v θ B y → q.remaining.valid ∧
        (∀ i, q.remaining.diff i ≠ 0) ∧ (∀ r, 0 ≤ r → q.remaining.val r ≤ 0) ∧
        Emb q.retained.chart ∧ q.retained.chart (pt 0) = pt 0 ∧
        q.retained.chart (realPt s.opp.sign) = realPt s.opp.sign ∧
        ∃ a b : ℝ, 0 < a ∧ s.sign * b ≤ 0 ∧
          EqOn q.retained.chart (ch y ∘ θ ∘ aff a b) (closure half) ∧
          ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
            (passWord k s q.remaining).heights k z = B y.2.1 (a * z + b) := by
    intro q v y hq hy oy
    obtain ⟨rfl, rfl, rfl, h4⟩ := hq
    obtain ⟨J, hJ⟩ := oy.jump
    obtain ⟨-, -, -, -, -, g6, g7, g8, g9, a, b, ha, hb, he, hS⟩ :=
      pass_end hk.1 hy.trav hT.last h4 hJ oy.hgt oy.low
    refine ⟨g6.1, g6.2.1, g7, g9.emb, g9.ends.1, ?_, a, b, ha, hb, he, hS⟩
    have := g8.2.2.1
    rwa [g9.side] at this
  obtain ⟨r1, r2, r3, r4, r5, r6, a, b, ha, hb, he, S, hS, hSv⟩ := hend p u x hp hx ox
  have H := fun j => hend (ps j) (us j) (X j) (hps j) (hX j) (oX j)
  choose q1 q2 q3 q4 q5 q6 a' b' ha' hb' he' S' hS' hSv' using H
  obtain ⟨T, hTn, hw, y, hy, hy0, hyT⟩ := id hC.word
  have hob : ∀ {t : ℝ}, s.sign * t ≤ 0 → 0 ≤ s.opp.sign * t := fun {t} h => by
    rw [sign_opp]; linarith
  have hθm := hT.last.emb.maps
  -- the start of the arcs
  have hΘb : Θ b = y := by
    have h1 := he (realPt_mem 0)
    rw [realPt_zero, r5, Function.comp_apply, Function.comp_apply, ← realPt_zero, aff_realPt, mul_zero,
      zero_add, hT.real b (hob hb), realPt_zero, ← hy0] at h1
    exact (N7_3Fin.realPt_inj (hx.trav.emb.inj (realPt_mem y) (realPt_mem _) h1)).symm
  have hΘb' : ∀ᶠ j in atTop, Θ (b' j) = T j y := by
    filter_upwards [hyT] with j hj
    have h1 := he' j (realPt_mem 0)
    rw [realPt_zero, q5 j, Function.comp_apply, Function.comp_apply, ← realPt_zero, aff_realPt, mul_zero,
      zero_add, hT.real (b' j) (hob (hb' j)), realPt_zero, ← hj] at h1
    exact (N7_3Fin.realPt_inj ((hX j).trav.emb.inj (realPt_mem _) (realPt_mem _) h1)).symm
  let U : ℕ → ℝ ≃o ℝ := fun j => (Θ.trans (T j)).trans Θ.symm
  have hU : ∀ j z, U j z = Θ.symm (T j (Θ z)) := fun j z => rfl
  have hUl : ∀ z, Tendsto (fun j => U j z) atTop (𝓝 z) := fun z => by
    have := (Θ.symm.continuous.tendsto (Θ z)).comp (hTn.1 (Θ z))
    rwa [Θ.symm_apply_apply] at this
  have hbU : ∀ᶠ j in atTop, b' j = U j b := by
    filter_upwards [hΘb'] with j hj
    rw [hU, hΘb, ← hj, Θ.symm_apply_apply]
  have hbl : Tendsto b' atTop (𝓝 b) := (hUl b).congr' (hbU.mono fun j hj => hj.symm)
  -- the scales
  have hFc : CC (fun j => ch (X j) ∘ θ) (ch x ∘ θ) :=
    hC.chart.comp (CC.const hT.last.emb.cont) (fun _ => hθm) hθm
  have hlin : Tendsto (fun j => a' j * s.opp.sign + b' j) atTop (𝓝 (a * s.opp.sign + b)) := by
    refine tendsto_realPt (hFc.inv (hx.trav.emb.comp hT.last.emb).inj (fun j => realPt_mem _)
      (realPt_mem _) ?_)
    have e : ∀ j, (ch (X j) ∘ θ) (realPt (a' j * s.opp.sign + b' j)) = realPt s.opp.sign := fun j => by
      rw [← q6 j, he' j (realPt_mem _)]
      show _ = (ch (X j) ∘ θ) (aff _ _ (realPt _))
      rw [aff_realPt]
    have e' : (ch x ∘ θ) (realPt (a * s.opp.sign + b)) = realPt s.opp.sign := by
      conv_rhs => rw [← r6, he (realPt_mem _)]
      show _ = (ch x ∘ θ) (aff _ _ (realPt _))
      rw [aff_realPt]
    simp only [e, e']
    exact tendsto_const_nhds
  have hal : Tendsto a' atTop (𝓝 a) := by
    have h1 := (hlin.sub hbl).mul_const s.opp.sign
    simpa [mul_assoc, sign_sq] using h1
  have hRc : CC (fun j => (ps j).retained.chart) p.retained.chart :=
    (hFc.comp (cc_aff hal hbl ha) (fun j => (Emb.aff (ha' j) (b' j)).maps) (Emb.aff ha b).maps).congr
      (.of_forall he') he
  refine ⟨r1, q1, r3, q3, r4, q4, hRc, fun j => reO s (((affO a b ha).trans (U j)).trans
    (affO (a' j) (b' j) (ha' j)).symm), ⟨fun r => ?_, ?_⟩, ?_⟩
  · have h1 : ∀ j, reO s (((affO a b ha).trans (U j)).trans (affO (a' j) (b' j) (ha' j)).symm) r =
        s.sign * ((U j (a * (s.sign * r) + b) - b' j) / a' j) := fun j => by
      rw [reO_apply, OrderIso.trans_apply, OrderIso.trans_apply, affO_symm, affO_apply]
    simp only [h1]
    have h2 := (((hUl (a * (s.sign * r) + b)).sub hbl).div hal ha.ne').const_mul s.sign
    have h3 : s.sign * ((a * (s.sign * r) + b - b) / a) = r := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne', ← mul_assoc, sign_sq, one_mul]
    rwa [h3] at h2
  · filter_upwards [hbU] with j hj
    rw [reO_apply, OrderIso.trans_apply, OrderIso.trans_apply, affO_symm, affO_apply, mul_zero, mul_zero,
      zero_add, ← hj, sub_self, zero_div, mul_zero]
  · filter_upwards [hbU, hw, hTn.2] with j hj h1 h2
    refine wall_of_heights hk.1 r1 (q1 j) r2 (q2 j) (S := S ∪
      (((affO a b ha).trans (U j)).trans (affO (a' j) (b' j) (ha' j)).symm) ⁻¹' S' j) ?_
      (hS.union ((hS' j).preimage (OrderIso.injective _).injOn)) fun z hz => ?_
    · rw [OrderIso.trans_apply, OrderIso.trans_apply, affO_symm, affO_apply, mul_zero, zero_add, ← hj,
        sub_self, zero_div]
    · rw [mem_union, not_or] at hz
      rw [hSv z hz.1, hSv' j _ hz.2, OrderIso.trans_apply, OrderIso.trans_apply, affO_symm, affO_apply,
        mul_div_cancel₀ _ (ha' j).ne', sub_add_cancel, h1, hU, hT.move (T j) h2]

end IGBlueprint.Lib.N8_1Fin
