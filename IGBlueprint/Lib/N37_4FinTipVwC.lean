import IGBlueprint.Lib.N37_4FinTipVwB
import IGBlueprint.Lib.N37_4FinTipPas
import IGBlueprint.Lib.N29_6Fin

/-!
# Node 37.4: the view at a free tip of the second ray

`ae_vb_can`: almost surely the boundary arcs of the charts of the second ray at all fresh times are its own parts (node 29.6). `free_fresh`: a
free tip of a part in the face `C` is fresh. `tip_view`: at a free tip there is a view.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)
open IGBlueprint.Lib.N29_6Fin (face outerArc_eq)

variable {p : Seed} {U C : Window} {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)} {q : Ray} {T w : ℝ}

/-- The charts of the stages and their boundary arcs. -/
def Vb (U : Window) (q : Ray) : Prop := ∀ n, ∀ t ≤ Ray.endTime U q n, (q n).atTip t ∧ ((q n).freshTip t → (q n).banksAt t)

/-- **The boundary arcs of the second ray.** -/
theorem ae_vb_can (hd : (can U p θ).valid Q m) : ∀ᵐ z ∂Q, Vb U z.2.1 := by
  have hs := N37_2Fin.samples_sv hd
  have hp := hs.1
  have hU := N37_2Fin.ne_top hd
  obtain ⟨hz, h1, h2⟩ := hs.2.2.2.2.2.2.1 1
  have h3 := (ite_eq_right hU ▸ h2 : HasLawOn Q _ _)
  have hD : properData (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1))
      (fun w => (N37_2Fin.sv (can U p θ) m).b.m (w + (N37_2Fin.sv (can U p θ) m).z 1) + (N37_2Fin.sv (can U p θ) m).θ 1 * (N37_2Fin.sv (can U p θ) m).p.σ) := by
    rcases N25_1Fin.bg_cases hs.2.2.2.1 with ⟨hU', U', m', he, k1, k2, k3⟩ | ⟨h, -⟩
    · have e1 : U = U' := congrArg Background.U he
      subst e1
      have e2 : m = m' := congrArg Background.m he
      subst e2
      exact N30_2Around.properData_around _ k1 hU k3 k2 hz
    · exact absurd h hU
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hD
  have h4 : ∀ᵐ z ∂Q, ∀ n, ∀ t ≤ (z.2.1 n).exitTime (exhauster (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) n),
      (z.2.1 n).freshTip t → (z.2.1 n).banksAt t := by
    refine ae_all_iff.2 fun n => ?_
    have k1 := N29_6Fin.ae_banksAt_exit hp hd.2.1.2 hD (hE.ex.1 n).1 (N22_1Fin.uniqueExit _ hp _ _ hD _ (hE.ex.1 n).1)
    rw [← (hE.max.2.2 n).2] at k1
    have k2 := ae_of_ae_map (hE.max.2.2 n).1 k1
    rw [← h3.2] at k2
    exact ae_of_ae_map h3.1 k2
  rw [N37_2Fin.around_z] at h4
  filter_upwards [h4, (N37_2Fin.ae_rg hd).2] with z h5 h6 n t ht
  exact ⟨(((h6 1).adm n).2.1.1.2.2.2 t ht).2.1, h5 n t ht⟩

/-! ### Ends of the ray -/

/-- The ray from the time `T` back to the time `w`. -/
def nf (U : Window) (q : Ray) (T w : ℝ) : Curve := Curve.ofFun fun x => pt (posAt U q (T + (w - T) * x))

theorem bk_mid {a : ℝ} (ha : a < T) (w : ℝ) : bk (midF U q a T) ((w - a) / (T - a)) = nf U q T w := by
  have h : T - a ≠ 0 := by linarith
  unfold bk midF nf; congr 1; funext x; congr 2; field_simp; ring

theorem bk_head (h : Fine U q) (hT : T ∈ Alive U q) (hw : w ≤ T) : bk (headF U q T) (Real.exp (w - T)) = nf U q T w := by
  have h0 := Real.exp_pos (w - T)
  have h1 : Real.exp (w - T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rcases hw.eq_or_lt with rfl | hw'
  · unfold bk nf headF; simp [not_le.2 (one_pos : (0 : ℝ) < 1)]
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + (Real.exp (w - T) - 1) * x := fun x hx => by nlinarith [hx.1, hx.2]
  have hd : w - T ≠ 0 := by linarith
  unfold bk nf
  rw [← N11_1FinFin.upTo_one, ← N11_1FinFin.upTo_one (F := fun x => pt (posAt U q (T + (w - T) * x)))]
  refine N11_1FinFin.upTo_clock (φ := fun x => Real.log (1 + (Real.exp (w - T) - 1) * x) / (w - T)) zero_le_one (by simp) (by simp [hd]) ?_ ?_ ?_ fun x hx => ?_
  · intro x hx y hy hxy
    exact div_le_div_of_nonpos_of_le (by linarith) (Real.log_le_log (hpos y hy) (by nlinarith))
  · exact (ContinuousOn.log (by fun_prop) fun x hx => (hpos x hx).ne').div_const _
  · exact ((mid_cont h hT hw).comp (f := fun x : ℝ => 1 - x) (by fun_prop) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr fun x _ => by
      simp only [Function.comp_apply]; unfold midF; congr 2; ring
  · show headF U q T (1 + (Real.exp (w - T) - 1) * x) = _
    unfold headF
    rw [ite_eq_right (not_le.2 (hpos x hx)), mul_div_cancel₀ _ hd]

/-- The ray does not stand still at a fresh time. -/
theorem mid_nc (hf : ∀ u < T, posAt U q u ≠ posAt U q T) {a r : ℝ} (ha : a < T) (hr : r < 1) :
    ¬ ∀ x ∈ Icc r 1, midF U q a T x = midF U q a T 1 := fun h => by
  have h1 := h r ⟨le_rfl, hr.le⟩
  unfold midF at h1
  rw [mul_one, add_sub_cancel] at h1
  exact hf _ (by nlinarith) (OnePoint.coe_injective h1)

theorem head_nc (hf : ∀ u < T, posAt U q u ≠ posAt U q T) {r : ℝ} (h0 : 0 < r) (hr : r < 1) :
    ¬ ∀ x ∈ Icc r 1, headF U q T x = headF U q T 1 := fun h => by
  have h1 := h r ⟨le_rfl, hr.le⟩
  unfold headF at h1
  rw [ite_eq_right (not_le.2 h0), ite_eq_right (not_le.2 one_pos), Real.log_one, add_zero] at h1
  exact hf _ (by linarith [Real.log_neg h0 hr]) (OnePoint.coe_injective h1)

/-- **A late piece of the ray is an end of the part.** -/
theorem nf_part (h : Fine U q) (hf : ∀ u < T, posAt U q u ≠ posAt U q T) (hT : T ∈ Alive U q) {o : Option ℝ} (ho : ∀ s, o = some s → s < w) (hw : w < T) :
    ∃ t ∈ Ico (0 : ℝ) 1, nf U q T w = (Ray.betweenCuts U q o T).part 1 t := by
  cases o with
  | none =>
    rw [← bk_head h hT hw.le, cut_none h hT (head_cont h hT)]
    exact bk_part (head_cont h hT) (exp_mem hw.le) (head_nc hf (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)))
  | some a =>
    have ha := ho a rfl
    have h0 : 0 < T - a := by linarith
    rw [← bk_mid (ha.trans hw) w, cut_some h hT (ha.trans hw).le]
    exact bk_part (mid_cont h hT (ha.trans hw).le) ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩
      (mid_nc hf (ha.trans hw) ((div_lt_one h0).2 (by linarith)))

/-- **A free tip is fresh.** -/
theorem free_fresh (h : Fine U q) (hT : T ∈ Ray.inFace U q C) (hf : atFreeTip C (Bt U C q T)) : ∀ u < T, posAt U q u ≠ posAt U q T := by
  intro u hu he
  have huC : u ∈ Ray.inFace U q C := mem_inFace.2 ⟨low_alive hT.1 hu.le, by rw [he]; exact (mem_inFace.1 hT).2⟩
  have ho := entry_lt h huC
  have hfin := cut_finish h hT.1 fun s hs => (entry_lt h hT s hs).le
  obtain ⟨F, x, hx, hx1, hF, hm, hF1, hFx⟩ : ∃ (F : ℝ → Sph) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧ x < 1 ∧ ContinuousOn F (Icc 0 1) ∧ Moves F ∧
      Bt U C q T = Curve.ofFun F ∧ F x = pt (posAt U q u) := by
    unfold Bt
    cases hent : entry U q C with
    | none => exact ⟨headF U q T, Real.exp (u - T), exp_mem hu.le, by rw [Real.exp_lt_one_iff]; linarith, head_cont h hT.1, head_moves h hT.1,
        cut_none h hT.1 (head_cont h hT.1), head_exp⟩
    | some s =>
      have hs := ho s hent
      have h0 : 0 < T - s := by linarith
      refine ⟨midF U q s T, (u - s) / (T - s), ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩, (div_lt_one h0).2 (by linarith),
        mid_cont h hT.1 (hs.trans hu).le, mid_moves h hT.1 (hs.trans hu), cut_some h hT.1 (hs.trans hu).le, ?_⟩
      unfold midF
      congr 2
      field_simp [h0.ne']; ring
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have h1 : φ x ∈ (Bt U C q T).times (Bt U C q T).finish := ⟨hφ.maps hx, by rw [hfin, hF1, hφ.run x hx, hFx, he]⟩
  rw [hf.2.2.1, mem_singleton_iff] at h1
  have h2 := hφ.strict hm hx ⟨zero_le_one, le_rfl⟩ hx1
  rw [h1] at h2
  exact absurd (hφ.maps (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)).2 (not_le.2 h2)

/-- **The view at a free tip.** -/
theorem tip_view (h : Fine U q) (hb : Vb U q) (hT : T ∈ Ray.inFace U q C) (hf : atFreeTip C (Bt U C q T)) :
    ∃ v : SlitView, v.atTip (Rm C (Bt U C q T)) (Bt U C q T) := by
  have hfr := free_fresh h hT hf
  obtain ⟨n, hn, -, hpos⟩ := h.at_live hT.1
  have hηT := hpos T le_rfl
  obtain ⟨hat, hbk⟩ := hb n T hn
  have hB := hbk ⟨by rw [← hηT]; exact h.ne_zero hT.1, by
    rintro ⟨u, hu, he⟩
    exact hfr u hu (by rw [hpos u (le_of_lt hu), hηT]; exact he)⟩
  have hfin := cut_finish h hT.1 fun s hs => (entry_lt h hT s hs).le
  refine exists_tip_view (e := q n) (T := T) hat hB.1 (hfin.trans (by rw [hηT])) (by rw [← hηT]; exact (mem_inFace.1 hT).2) (fun z hz hzc => ?_) fun s => ?_
  · by_cases h0 : z = 0
    · exact Or.inl h0
    · obtain ⟨t, ht, he⟩ := (bt_iff h hT h0 hz).1 hzc
      exact Or.inr ⟨t, ht, by rw [← hpos t ht]; exact he⟩
  · -- the late piece
    have key : ∀ a : Option ℝ, (∀ s, a = some s → s < T) → ∃ w < T, (∀ s, entry U q C = some s → s < w) ∧ ∀ s, a = some s → s < w := by
      intro a ha
      obtain ⟨w₁, h1, h2⟩ : ∃ w < T, ∀ s, entry U q C = some s → s < w := by
        cases he : entry U q C with
        | none => exact ⟨T - 1, by linarith, by simp⟩
        | some s => obtain ⟨w, h1, h2⟩ := exists_between (entry_lt h hT s he); exact ⟨w, h2, fun s' hs' => by cases hs'; exact h1⟩
      cases a with
      | none => exact ⟨w₁, h1, h2, by simp⟩
      | some b =>
        obtain ⟨w₂, h3, h4⟩ := exists_between (ha b rfl)
        exact ⟨max w₁ w₂, max_lt h1 h4, fun s hs => (h2 s hs).trans_le (le_max_left _ _), fun s hs => by cases hs; exact h3.trans_le (le_max_right _ _)⟩
    have hcase : (q n).outerArc T s = Curve.ofFun (headF U q T) ∨ ∃ a < T, (q n).outerArc T s = Curve.ofFun (midF U q a T) := by
      have e1 : (q n).prefixTo T = Curve.ofFun (headF U q T) := N5_2.ofFun_congr fun x hx => by
        unfold headF
        split_ifs with h1
        · rfl
        · rw [hpos _ (by linarith [log_nonpos' hx.2 (not_le.1 h1)])]
      have e2 : ∀ a < T, (q n).portion a T = Curve.ofFun (midF U q a T) := fun a ha => N5_2.ofFun_congr fun x hx => by
        unfold midF; rw [hpos _ (by nlinarith [hx.1, hx.2])]
      rcases hB.2 with ⟨-, h1⟩ | ⟨v, u, s', hv, hu, -, h1, h2⟩
      · exact Or.inl ((h1 s).trans e1)
      · have hvT : v < T := hv.1.1
        have huv : u < v := hu.1.1
        rcases (by cases s <;> cases s' <;> simp [Side.opp] : s = s' ∨ s = s'.opp) with rfl | rfl
        · exact Or.inr ⟨u, huv.trans hvT, h1.trans (e2 u (huv.trans hvT))⟩
        · exact Or.inr ⟨v, hvT, h2.trans (e2 v hvT)⟩
    rw [outerArc_eq] at hcase
    have hG := (face_contT hat s).continuousOn (s := unitInterval)
    rcases hcase with h1 | ⟨a, ha, h1⟩
    · obtain ⟨w, hw, h2, -⟩ := key none (by simp)
      have h3 := bk_head h hT.1 hw.le
      refine bk_match (head_cont h hT.1) hG h1.symm (exp_mem hw.le) (head_nc hfr (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith))) ?_ (face_nconst hat hB.1 s)
      rw [h3]; exact nf_part h hfr hT.1 h2 hw
    · obtain ⟨w, hw, h2, h4⟩ := key (some a) (fun s hs => by cases hs; exact ha)
      have h5 := h4 a rfl
      have h6 : 0 < T - a := by linarith
      refine bk_match (mid_cont h hT.1 ha.le) hG h1.symm (r := (w - a) / (T - a)) ⟨div_nonneg (by linarith) h6.le, (div_le_one h6).2 (by linarith)⟩
        (mid_nc hfr ha ((div_lt_one h6).2 (by linarith))) ?_ (face_nconst hat hB.1 s)
      rw [bk_mid ha w]; exact nf_part h hfr hT.1 h2 hw

end IGBlueprint.Lib.N37_4Fin
