import IGBlueprint.Lib.N8_2FinOne

/-!
# Node 8.2: the remaining wall after a last piece from a remote mark, conclusion

`one_data`: the values of the remaining wall after a last piece from the remote mark `Y`, and the chart
of its retained region. `cmp_iso`: the homeomorphism that compares it with the wall after the last piece
along the boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ}

theorem one_data (hk : ordinary k) {u : Wall} {x : St} (hI : Inv k .left u x) {w : Word} (hw : w.ordered)
    {Y c : ℝ} (hY : Y < 0) (ho : (ext w Y c).ordered) (hx : x.2.1 = (ext w Y c).atNewRoot k Y)
    {a : Stage} (ha : Fit .left x.2.1 a) (hl : a.life = ⊤)
    (hA : ∃ h, (upPass k .left u h).arc = arcOf x a.path) :
    ∃ (r : Pocket) (Θ : ℝ ≃o ℝ) (α b : ℝ), Side1 .left a.path r ∧ Θ 0 = 0 ∧
      (∀ y, 0 ≤ y → r.chart (realPt y) = realPt (Θ y)) ∧ 0 < α ∧ 0 ≤ b ∧
      (remOf .left u (arcOf x a.path)).valid ∧ (∀ i, (remOf .left u (arcOf x a.path)).diff i ≠ 0) ∧
      Emb (ret .left (arcOf x a.path)) ∧ ret .left (arcOf x a.path) (pt 0) = pt 0 ∧
      ret .left (arcOf x a.path) (realPt 1) = realPt 1 ∧
      EqOn (ret .left (arcOf x a.path)) (ch x ∘ r.chart ∘ aff α b) (closure half) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ r, 0 < r → r ∉ S → (remOf .left u (arcOf x a.path)).val r =
        if 0 < b - α * r then 1 - w.heights k (Θ (b - α * r) + Y) / lam k else 0 := by
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' ha.gen hl
  obtain ⟨-, h1⟩ := side1_incident ha.walk ha.simple hfin
  set r := incident a.path Side.left.opp.sign with hr
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h1
  have hΘ' : ∀ y, 0 ≤ y → r.chart (realPt y) = realPt (Θ y) := fun y hy =>
    hΘ y (by show 0 ≤ Side.right.sign * y; simpa [Side.sign] using hy)
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℝ, ∀ y ∉ J, ∀ᶠ z in 𝓝 y, r.pocketHeights x.2.1 k z = r.pocketHeights x.2.1 k y :=
    ⟨_, N4_5PointMean.piecewiseConstant_heights h1.chord k x.2.1⟩
  obtain ⟨v1, v2, e1, e2, e3, α, b, hα, hb, he, S, hS, hSv⟩ := fin_data hk hI h1.last (J := J) hJ
    (hgt_pocket hI.trav hI.hgt h1 ha.thin) (low_pocket hI.trav hI.hgt h1 ha.thin) hA
  refine ⟨r, Θ, α, b, h1, h0, hΘ', hα, hb, v1, v2, e1, e2, e3, he, ?_⟩
  obtain ⟨S₁, f1, g1⟩ := N8_4Fin.heights_root hk.1 (ext w Y c) Y
  obtain ⟨S₂, f2, g2⟩ := ext_heights (k := k) (c := c) hw ho hY
  have hinj : Function.Injective fun t : ℝ => b - α * t := fun s t h => by
    have : α * s = α * t := by simpa using h
    exact mul_left_cancel₀ hα.ne' this
  have hinj1 : Function.Injective fun t : ℝ => Θ (b - α * t) := fun s t h => hinj (Θ.injective h)
  have hinj2 : Function.Injective fun t : ℝ => Θ (b - α * t) + Y := fun s t h =>
    hinj1 (add_left_injective Y h)
  refine ⟨S ∪ (((fun t : ℝ => Θ (b - α * t)) ⁻¹' S₁) ∪ ((fun t : ℝ => Θ (b - α * t) + Y) ⁻¹' S₂)),
    hS.union ((f1.preimage hinj1.injOn).union (f2.preimage hinj2.injOn)), fun t ht hn => ?_⟩
  simp only [mem_union, not_or, mem_preimage] at hn
  rw [hSv t ht hn.1, show α * -t + b = b - α * t by ring]
  have hl := (lam_pos hk.1).ne'
  unfold Pocket.pocketHeights
  rw [h1.side]
  by_cases hp : 0 < b - α * t
  · have hm : b - α * t ∈ Side.left.opp.ray := by
      show 0 < Side.right.sign * (b - α * t)
      simpa [Side.sign] using hp
    have hat : r.atReal (b - α * t) = Θ (b - α * t) := by
      show (value (r.chart (realPt (b - α * t)))).re = _
      rw [hΘ' _ hp.le]
      rfl
    have hpos : 0 < Θ (b - α * t) := by rw [← h0]; exact Θ.strictMono hp
    rw [ite_eq_left hm, ite_eq_left hp, hat, hx, g1 _ hn.2.1, g2 _ hn.2.2,
      ite_eq_right (by linarith), sub_zero]
  · have hm : b - α * t ∉ Side.left.opp.ray := fun h => hp (by
      have h2 : 0 < Side.right.sign * (b - α * t) := h
      simpa [Side.sign] using h2)
    rw [ite_eq_right hm, ite_eq_right hp]
    show 1 - Side.right.sign * lam k / lam k = 0
    simp only [Side.sign, one_mul]
    rw [div_self hl, sub_self]

/-- The homeomorphism `T` with `b₀ - a₀ t = Θ (b - α T t) + Y`. -/
def cmpIso (Θ : ℝ ≃o ℝ) {α a₀ : ℝ} (hα : 0 < α) (ha : 0 < a₀) (b b₀ Y : ℝ) : ℝ ≃o ℝ where
  toFun t := (b - Θ.symm (b₀ - a₀ * t - Y)) / α
  invFun r := (b₀ - Y - Θ (b - α * r)) / a₀
  left_inv t := by
    show (b₀ - Y - Θ (b - α * ((b - Θ.symm (b₀ - a₀ * t - Y)) / α))) / a₀ = t
    rw [mul_div_cancel₀ _ hα.ne', sub_sub_cancel, Θ.apply_symm_apply]
    field_simp
    ring
  right_inv r := by
    show (b - Θ.symm (b₀ - a₀ * ((b₀ - Y - Θ (b - α * r)) / a₀) - Y)) / α = r
    rw [mul_div_cancel₀ _ ha.ne', show b₀ - (b₀ - Y - Θ (b - α * r)) - Y = Θ (b - α * r) by ring,
      Θ.symm_apply_apply]
    field_simp
    ring
  map_rel_iff' := by
    intro s t
    show (b - Θ.symm (b₀ - a₀ * s - Y)) / α ≤ (b - Θ.symm (b₀ - a₀ * t - Y)) / α ↔ s ≤ t
    rw [div_le_div_iff_of_pos_right hα, sub_le_sub_iff_left, Θ.symm.le_iff_le, sub_le_sub_iff_right,
      sub_le_sub_iff_left, mul_le_mul_iff_right₀ ha]

theorem cmpIso_eq (Θ : ℝ ≃o ℝ) {α a₀ : ℝ} (hα : 0 < α) (ha : 0 < a₀) (b b₀ Y t : ℝ) :
    b - α * cmpIso Θ hα ha b b₀ Y t = Θ.symm (b₀ - a₀ * t - Y) := by
  show b - α * ((b - Θ.symm (b₀ - a₀ * t - Y)) / α) = _
  rw [mul_div_cancel₀ _ hα.ne', sub_sub_cancel]

theorem top_of_total (hk : 0 < k) {w : Word} (hw : w.ordered) {P : Wall} {a₀ b₀ : ℝ} (ha : 0 < a₀)
    (h : ∃ S : Set ℝ, S.Finite ∧ ∀ r, 0 < r → r ∉ S → P.val r = 1 - w.heights k (a₀ * -r + b₀) / lam k) :
    P.top = 2 + w.total .left := by
  obtain ⟨S, hS, h⟩ := h
  have h1 : Tendsto (fun r : ℝ => a₀ * r - b₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ m ∈ P.steps, m.1 ≤ M := by
    obtain ⟨M, hM⟩ := (List.finite_toSet (P.steps.map Prod.fst)).bddAbove
    exact ⟨M, fun m hm => hM (List.mem_map.2 ⟨m, hm, rfl⟩)⟩
  have h2 := N8_4Fin.off_large .right hS
  obtain ⟨r, h3, h4, h5, h6, h7, h8⟩ := (h2.and ((eventually_ge_atTop M).and ((eventually_gt_atTop 0).and
    ((h1.eventually (N8_4Fin.off_large .left (Finset.finite_toSet (spots w .left)))).and
    ((h1.eventually (N8_4Fin.cum_total w .left)).and (h1.eventually_gt_atTop 0)))))).exists
  have e : Side.left.sign * (a₀ * r - b₀) = a₀ * -r + b₀ := by simp only [Side.sign]; ring
  simp only [Side.sign, one_mul] at h3
  have h9 := h r h5 h3
  rw [val_top fun m hm => (hM m hm).trans h4, ← e, heights_cum hw .left (by rw [N8_4Fin.ss]; exact h8)
    (not_spot h6), N8_4Fin.ss, h7] at h9
  rw [h9]
  have hl := (lam_pos hk).ne'
  simp only [Side.sign]
  field_simp
  ring

/-- **The end of the first pass.** The last piece along the boundary against last pieces from remote marks. -/
theorem end_conv (hk : ordinary k) {u : Wall} {x : St} (hI : Inv k .left u x) (hr : ¬ x.2.1.ready)
    (hE : sit .left x.2.1 = ∅) {w₀ : ℝ} (hw : 0 < w₀) (ht : x.2.1.total .left = -2 - w₀)
    (hA : ∃ h, (upPass k .left u h).arc = arcOf x (alongRay .left)) {us : ℕ → Wall} {X : ℕ → St}
    (hX : ∀ j, Inv k .left (us j) (X j)) {Y : ℕ → ℝ} (hY : ∀ j, Y j < 0) (hYt : Tendsto Y atTop atBot) {c : ℝ}
    (ho : ∀ j, (ext x.2.1 (Y j) c).ordered) (hXw : ∀ j, (X j).2.1 = (ext x.2.1 (Y j) c).atNewRoot k (Y j))
    (hXc : ∀ j, EqOn (ch (X j)) (ch x ∘ translate (Y j : ℂ)) (closure half)) {a : ℕ → Stage}
    (ha : ∀ j, Fit .left (X j).2.1 (a j)) (hl : ∀ j, (a j).life = ⊤)
    (hAj : ∀ j, ∃ h, (upPass k .left (us j) h).arc = arcOf (X j) (a j).path) {R : ℕ → ℝ}
    (hR0 : ∀ j, 0 < R j) (hR : Tendsto R atTop atTop)
    (hRa : ∀ j, ∀ z ∈ (a j).path.finiteTrace, R j ≤ ‖z + (Y j : ℂ)‖) :
    Emb (ret .left (arcOf x (alongRay .left))) ∧ (∀ j, Emb (ret .left (arcOf (X j) (a j).path))) ∧
    CC (fun j => ret .left (arcOf (X j) (a j).path)) (ret .left (arcOf x (alongRay .left))) ∧
      ∃ (m : ℕ) (d y : Fin m → ℝ) (ys : ℕ → Fin m → ℝ) (e : ℕ → ℝ), (∀ i, d i ≠ 0) ∧ (∀ i, 0 < y i) ∧
        StrictMono y ∧ Tendsto ys atTop (𝓝 y) ∧ Tendsto e atTop (𝓝 0) ∧
        (remOf .left u (arcOf x (alongRay .left))).flip = ⟨w₀, mk d y⟩ ∧
        ∀ᶠ j in atTop, (remOf .left (us j) (arcOf (X j) (a j).path)).flip = ax w₀ (e j) d (ys j) ∧
          (ax w₀ (e j) d (ys j)).valid := by
  obtain ⟨p1, p2, p3, p4, p5, a₀, b₀, ha₀, hb₀, p6, p7⟩ := end_lim hk hI hr hE hA
  choose r Θ α b q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 SQ q12 q13 using fun j =>
    one_data hk (hX j) hI.ord (hY j) (ho j) (hXw j) (ha j) (hl j) (hAj j)
  have hcx := hI.trav.emb
  set f : ℕ → SphereMap := fun j => translate (Y j : ℂ) ∘ (r j).chart ∘ aff (α j) (b j) with hf
  have hfe : ∀ j, Emb (f j) := fun j =>
    (emb_translate (Y j)).comp ((q1 j).emb.comp (Emb.aff (q4 j) (b j)))
  have hfr : ∀ j, EqOn (ret .left (arcOf (X j) (a j).path)) (ch x ∘ f j) (closure half) := fun j p hp => by
    rw [q11 j hp]
    exact hXc j (((q1 j).emb.comp (Emb.aff (q4 j) (b j))).maps hp)
  have hafr : ∀ t, aff a₀ b₀ (realPt t) = realPt (a₀ * t + b₀) := fun t => aff_realPt _ _ _
  -- the normalization
  have g0 : ∀ j, f j (pt 0) = realPt b₀ := fun j => by
    refine hcx.inj ((hfe j).maps zero_mem) (realPt_mem _) ?_
    rw [show ch x (f j (pt 0)) = _ from (hfr j zero_mem).symm, q9 j, ← p4, p6 zero_mem]
    show ch x (aff a₀ b₀ (realPt 0)) = _
    rw [hafr, mul_zero, zero_add]
  have g1 : ∀ j, f j (realPt 1) = realPt (a₀ + b₀) := fun j => by
    refine hcx.inj ((hfe j).maps (realPt_mem _)) (realPt_mem _) ?_
    rw [show ch x (f j (realPt 1)) = _ from (hfr j (realPt_mem 1)).symm, q10 j, ← p5, p6 (realPt_mem 1)]
    show ch x (aff a₀ b₀ (realPt 1)) = _
    rw [hafr, mul_one]
  have hcc : CC f (aff a₀ b₀) := cc_affine hfe ha₀ g0 g1 hR fun j =>
    covers_one (q1 j) (q4 j) (hY j) (hR0 j) (hRa j)
  have hcc' := ((CC.const (ch_cont x)).comp hcc (fun j => (hfe j).maps) (Emb.aff ha₀ b₀).maps).congr
    (.of_forall hfr) p6
  refine ⟨p3, q8, hcc', ?_⟩
  -- the comparison of the boundary
  have hΘb : ∀ j, Θ j (b j) + Y j = b₀ := fun j => by
    have h1 := g0 j
    simp only [hf, Function.comp_apply] at h1
    rw [show pt 0 = realPt 0 from rfl, aff_realPt, mul_zero, zero_add, q3 j _ (q5 j),
      N7_3Fin.translate_realPt] at h1
    exact N7_3Fin.realPt_inj h1
  set T : ℕ → ℝ ≃o ℝ := fun j => cmpIso (Θ j) (q4 j) ha₀ (b j) b₀ (Y j) with hT
  have hTe : ∀ j t, b j - α j * T j t = (Θ j).symm (b₀ - a₀ * t - Y j) := fun j t => cmpIso_eq _ _ _ _ _ _ _
  have hT0 : ∀ j, T j 0 = 0 := fun j => by
    have h1 := hTe j 0
    rw [mul_zero, sub_zero, show b₀ - Y j = Θ j (b j) by linarith [hΘb j], (Θ j).symm_apply_apply] at h1
    have h2 : α j * T j 0 = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (q4 j).ne'
  have hpos : ∀ j t, 0 < b j - α j * T j t ↔ Y j < b₀ - a₀ * t := fun j t => by
    rw [hTe, (Θ j).lt_symm_apply, q2 j, sub_pos]
  have hev : ∀ t : ℝ, ∀ᶠ j in atTop, Y j < b₀ - a₀ * t := fun t => hYt.eventually_lt_atBot _
  have hTt : ∀ t, Tendsto (fun j => T j t) atTop (𝓝 t) := fun t => by
    have h1 : Tendsto (fun j => f j (realPt (-T j t))) atTop (𝓝 (aff a₀ b₀ (realPt (-t)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev t] with j hj
      show aff a₀ b₀ (realPt (-t)) = translate (Y j : ℂ) ((r j).chart (aff (α j) (b j) (realPt (-T j t))))
      rw [aff_realPt, aff_realPt (α j), show α j * -T j t + b j = b j - α j * T j t by ring, q3 j _ ((hpos j t).2 hj).le,
        N7_3Fin.translate_realPt, hTe, (Θ j).apply_symm_apply]
      congr 1
      ring
    have h2 := hcc.inv (Emb.aff ha₀ b₀).inj (fun j => realPt_mem _) (realPt_mem _) h1
    have h3 : Tendsto (fun j => (value (realPt (-T j t))).re) atTop (𝓝 (value (realPt (-t))).re) :=
      (Complex.continuous_re.tendsto _).comp ((continuousAt_value_WS (OnePoint.coe_ne_infty _)).tendsto.comp h2)
    have h4 : Tendsto (fun j => -T j t) atTop (𝓝 (-t)) := h3
    simpa using h4.neg
  -- the position of the new step
  have hb0 : ∀ j, Y j < b₀ → 0 < b j / α j := fun j hj => by
    refine div_pos ?_ (q4 j)
    have := (hpos j 0).2 (by linarith)
    rwa [hT0, mul_zero, sub_zero] at this
  have hlt : ∀ j t, T j t < b j / α j ↔ Y j < b₀ - a₀ * t := fun j t => by
    rw [← hpos, lt_div_iff₀ (q4 j), sub_pos, mul_comm]
  have hrt : Tendsto (fun j => b j / α j) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hev (M + 1), (hTt (M + 1)).eventually (lt_mem_nhds (lt_add_one M))] with j h1 h2
    exact (h2.trans ((hlt j _).2 h1)).le
  have htop : (remOf .left u (arcOf x (alongRay .left))).top = -w₀ := by
    rw [top_of_total hk.1 hI.ord ha₀ p7, ht]
    ring
  obtain ⟨m, d, y, h1, h2, h3, h4, h5, h6⟩ := flip_one p1 p2 htop
  obtain ⟨SP, hSP, p8⟩ := p7
  refine ⟨m, d, y, fun j i => (T j (y i)⁻¹)⁻¹, fun j => (b j / α j)⁻¹, h1, h2, h3, ?_,
    tendsto_inv_atTop_zero.comp hrt, h5, ?_⟩
  · refine tendsto_pi_nhds.2 fun i => ?_
    have := (hTt (y i)⁻¹).inv₀ (inv_ne_zero (h2 i).ne')
    rwa [inv_inv] at this
  · have hst : ∀ᶠ j in atTop, ∀ n ∈ (remOf .left u (arcOf x (alongRay .left))).steps, Y j < b₀ - a₀ * n.1 :=
      (List.finite_toSet (remOf .left u (arcOf x (alongRay .left))).steps).eventually_all.2 fun n _ => hev n.1
    filter_upwards [hst, hev 0] with j hj hj0
    have hw1 := wall_one p1 p2 (q6 j) (q7 j) (hT0 j) (hb0 j (by linarith)) (fun n hn => (hlt j _).2 (hj n hn))
      (by rw [htop]; exact neg_ne_zero.2 hw.ne') (S := SP ∪ (T j ⁻¹' SQ j ∪ SQ j))
      (hSP.union (((q12 j).preimage (T j).injective.injOn).union (q12 j))) (fun t ht0 htS htl => ?_)
      fun t ht1 htS => ?_
    · have hv := q6 j
      rw [htop, neg_neg] at hw1
      rw [hw1] at hv ⊢
      have h7 := h6 (T j) (b j / α j) hv
      exact ⟨h7, h7 ▸ flip_valid hv⟩
    · simp only [mem_union, mem_preimage, not_or] at htS
      have h7 : 0 < T j t := by rw [← hT0 j]; exact (T j).strictMono ht0
      rw [q13 j _ h7 htS.2.1, ite_eq_left ((hpos j t).2 ((hlt j t).1 htl)), hTe, (Θ j).apply_symm_apply,
        p8 t ht0 htS.1]
      congr 3
      ring
    · simp only [mem_union, mem_preimage, not_or] at htS
      have h7 := hb0 j (by linarith)
      refine (q13 j t (h7.trans ht1) htS.2.2).trans (ite_eq_right ?_)
      rw [not_lt, sub_nonpos]
      exact ((div_lt_iff₀' (q4 j)).1 ht1).le

end IGBlueprint.Lib.N8_2Fin
