import IGBlueprint.Lib.N43_3FinRstLan
import IGBlueprint.Lib.N43_3FinCho

/-!
# Node 43.3, the restart: the boundary values in the slit chart

`arc_lim`: off the switches of the slit, the mean of the field given the first arc, carried to the half-plane and corrected by the
argument of the chart, tends to the values of the outgoing steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Cho
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge)
open IGBlueprint.Lib.N25_6Fin (Alive)
local notation "QH" => QuantumZipper.H

variable {a : ArmInput} {l : ArmSlit} {m : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ}

/-- The gap of the first landing. -/
def GapAt (a : ArmInput) : Prop :=
  (Passage.ray hWin a.z (a.incoming .left) a.k (Side.θ .left)).wallGap a.k a.x (a.b.value a.x) .right (a.contactGap .left)

theorem half_chi (hK : 0 < a.K) : π / 2 * chi a.k = lam a.k - lam a.K ∧ 2 * π * chi a.k = (4 - a.k) * lam a.k ∧
    a.k * lam a.k / 4 = lam a.K := by
  have hk : 0 < dual a.K := by unfold dual; positivity
  have h1 := period_dual (dual a.K) hk
  have h2 := lam_K hK
  have h3 : period (dual a.K) = 2 * π * chi (dual a.K) := rfl
  have h4 : a.k = dual a.K := rfl
  rw [h4]
  refine ⟨?_, by rw [← h3, h1], by rw [h2]; ring⟩
  rw [h2]; linarith

/-- **The terminal index of the first arc is one.** -/
theorem index_one (hK : 8 ≤ a.K) (hw : a.w.twoEnded a.K) (h : Arc a) (hneg : a.w.cum .right a.x < 0) (hg : GapAt a) :
    (Passage.ray hWin a.z (a.incoming .left) a.k (Side.θ .left)).terminalIndex a.x 1 := by
  obtain ⟨j, hj, he⟩ := hg
  have hk := (dual_flowing hK).1
  obtain ⟨c1, c2, c3⟩ := half_chi (a := a) (by linarith)
  have hx : a.x ∈ Side.right.ray := by show 0 < (1 : ℝ) * a.x; linarith [h.pos]
  have hxl : a.land .left ∉ Side.left.ray := fun h' => by
    have h1 : 0 < (-1 : ℝ) * a.x := h'
    linarith [h.pos]
  have h1 : a.contactGap .left = (2 + a.w.cum .right |a.x|) * lam a.K - 0 := by
    unfold ArmInput.contactGap
    simp only
    rw [ite_eq_right hxl]
    show (2 + a.w.cum .right |a.x|) * lam a.K - (if a.w.cum .right |a.x| < 0 then 0 else period a.k) = _
    rw [abs_of_pos h.pos, ite_eq_left hneg]
  have h2 : a.b.value a.x = -(1 * lam a.K * (1 + a.w.cum .right |a.x|)) := value_unsigned (s := .right) hw.1.1 hx h.off
  have h3 : (Passage.ray hWin a.z (a.incoming .left) a.k (Side.θ .left)).offset = -(π / 2 * chi a.k) := by
    show -(-(-1 : ℝ) * π / 2) * chi a.k - ((0 : ℤ) : ℝ) * _ = _
    push_cast; ring
  have h4 : period a.k = 2 * π * chi a.k := rfl
  rw [h1, h2, h3] at he
  change _ = -(π / 2 * chi a.k) + j * period a.k + (lam a.k - period a.k) - _ at he
  have h5 : ((j : ℝ) - 1) * period a.k = 0 := by linarith
  have h6 : (0 : ℝ) < period a.k := by rw [h4]; have := N43_1Fin.chi_pos hk; have := Real.pi_pos; positivity
  have h7 : (j : ℝ) = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right h6.ne')
  have h8 : j = 1 := by exact_mod_cast h7
  rwa [h8] at hj

/-- The argument of `y - o` at the line. -/
theorem arg_line {o t : ℝ} (h : t ≠ o) :
    Tendsto (fun y : ℂ => (y - o).arg) (𝓝[QH] (t : ℂ)) (𝓝 (if t < o then π else 0)) := by
  have h1 : Tendsto (fun y : ℂ => y - o) (𝓝[QH] (t : ℂ)) (𝓝[{w : ℂ | 0 ≤ w.im}] ((t : ℂ) - o)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : 0 < y.im := hy
    show 0 ≤ (y - (o : ℂ)).im
    simpa using this.le
  split_ifs with h2
  · exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using h2) (by simp)).comp h1
  · have h3 : 0 < t - o := sub_pos.2 (lt_of_le_of_ne (not_lt.1 h2) h.symm)
    have h4 : ((t : ℂ) - o).arg = 0 := by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg h3.le
    have h5 := (Complex.continuousAt_arg (x := (t : ℂ) - o) (Or.inl (by simpa using h3))).tendsto
    rw [h4] at h5
    exact h5.comp (h1.mono_right nhdsWithin_le_nhds)

theorem pre_M (t : ℝ) : pre l (l.M t) = t := by
  unfold pre ArmSlit.M
  rw [sub_sub_cancel, inv_inv]; ring

theorem switch_marks (l : ArmSlit) (a : ArmInput) {t : ℝ} (h : t ∉ l.switches a) :
    t ≠ 0 ∧ t ≠ l.M l.seed ∧ t ≠ l.M l.other ∧ t ≠ l.q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (Finset.mem_union_left _ (by simp))

/-- **The boundary values in the slit chart**, off the switches. -/
theorem arc_lim (hK : 8 ≤ a.K) (hw : a.w.twoEnded a.K) (h : Arc a) (hneg : a.w.cum .right a.x < 0) (hl : l.valid a) (hg : GapAt a)
    (hr : Run a.z (a.incoming .left) a.first a.x) (hP : Post a.k a.b a.z (a.incoming .left) a.first m) {t : ℝ}
    (ht : l.M t ∉ l.switches a) :
    Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi a.k - chi a.k * l.arg y - 2 * chi a.k * (y - l.opening).arg)
      (𝓝[QH] (t : ℂ)) (𝓝 ((l.steps a).value (l.M t))) := by
  have hk := (dual_flowing hK).1
  obtain ⟨c1, c2, c3⟩ := half_chi (a := a) (by linarith)
  obtain ⟨Φ, τ', P, hf⟩ := pln_of_valid h hl
  have hFΦ : ∀ y : ℂ, 0 ≤ y.im → localCoord l.f y = Φ y := fun y hy => by
    show value (l.f (pt y)) = _
    rw [hf y hy]; rfl
  have hΦv : ∀ r : ℝ, localCoord l.f r = Φ r := fun r => hFΦ r (by simp)
  obtain ⟨m0, m1, m2, m3⟩ := switch_marks l a ht
  have hto : t ≠ l.opening := fun h => m3 (by rw [h]; unfold ArmSlit.M; simp)
  have ht0 : t ≠ 0 := fun h => m0 (by rw [h]; exact M_zero)
  have hts : t ≠ l.seed := fun h => m1 (by rw [h])
  have htt : t ≠ l.other := fun h => m2 (by rw [h])
  have o1 := P.opn
  have o2 := P.sdp
  have o3 := P.otp
  have hval : (l.steps a).value (l.M t) = (if l.M t < 0 then (-1 : ℝ) else 1) * (1 + l.cum a (l.M t)) * lam a.k := rfl
  have harg := arg_line hto
  -- the frame data
  have hpl : ∀ q : ℚ, Ray.live (around hWin a.z) (a.incoming .left) q → ∃ e : PlaneRay, Fine e ∧ N27_1Fin.Reads hWin a.z (a.incoming .left) e q ∧
      BankAt a.k a.z a.first m e q := hP.bank
  have hpl' : ∀ q : ℚ, Ray.live (around hWin a.z) (a.incoming .left) q → ∃ e : PlaneRay, Fine e ∧ N27_1Fin.Reads hWin a.z (a.incoming .left) e q :=
    fun q hq => by obtain ⟨e, h1, h2, -⟩ := hpl q hq; exact ⟨e, h1, h2⟩
  have hpath := path_of_fine hr.fine
  obtain ⟨s₁, hs₁⟩ := hpath.ne
  obtain ⟨q₁, hq₁, -⟩ := exists_rat hr hs₁ hs₁
  obtain ⟨⟨τ, hC⟩, hconf⟩ := exists_cut (l := l) hl hr h.seed (by
    obtain ⟨e, h1, h2⟩ := hpl' q₁ hq₁; exact ⟨q₁, e, h1, h2⟩)
  obtain ⟨Λ, hΛ⟩ := hC.near.exists_secArg
  have hdiag := diag_eq hΛ hl.2.2.2.1 hl.2.2.2.2.1
  have hup : MapsTo (localCoord l.f) QH QH := fun y hy => (hconf.2.mapsTo hy).1
  -- the outer intervals
  have houter : ∀ A B : ℝ, t ∈ Ioo A B → (∀ u ∈ Ioo A B, (Φ u).im = 0) → (pre l (l.M t) < 0 ∨ l.other < pre l (l.M t)) →
      Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi a.k - chi a.k * l.arg y - 2 * chi a.k * (y - l.opening).arg)
        (𝓝[QH] (t : ℂ)) (𝓝 (a.b.value (l.realAt (l.M t)) + π / 2 * chi a.k - chi a.k * 0 -
          2 * chi a.k * (if t < l.opening then π else 0))) := fun A B htAB him hside => by
    have hre : l.realAt (l.M t) = (Φ t).re := by rw [realAt_eq hf m3, pre_M]
    have hΦt : (Φ t).im = 0 := him t htAB
    have hΦe : Φ t = ((Φ t).re : ℂ) := Complex.ext (by simp) (by simpa using hΦt)
    have h0 : (Φ (pre l (l.M t))).re ≠ 0 := fun h0 => by
      rw [pre_M] at h0
      refine hto (P.injO 0 rfl (by exact_mod_cast h.pos.ne) t _ ?_ P.atO)
      rw [hΦe, h0]; simp
    have hbr := off_break P h hf m3 ht hside h0
    rw [hre] at hbr ⊢
    rw [pre_M] at hside
    have hnx : (Φ t).re ≠ a.x := by
      rcases hside with h1 | h1
      · exact (P.ltL t h1).ne
      · exact (P.ltR t h1).ne'
    have hoff : (((Φ t).re : ℝ) : ℂ) ∉ a.first.finiteTrace := fun h1 => by
      rcases (hr.mem_trace _).1 h1 with h2 | h2 | ⟨s, hs, h2⟩
      · have h3 : 0 < a.z.im := h.seed
        rw [← h2] at h3; simp at h3
      · exact hnx (by exact_mod_cast h2)
      · have h3 : 0 < (N43_1Fin.pos hWin a.z (a.incoming .left) s).im := hpath.maps hs
        rw [← h2] at h3; simp at h3
    have hl1 := hP.line _ (by exact_mod_cast hbr) hoff
    have hF : Tendsto (localCoord l.f) (𝓝[QH] (t : ℂ)) (𝓝[H] (((Φ t).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hΦe, ← hΦv t]
        exact (hC.near.cont t (by simp)).mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => le_of_lt hw)
      · filter_upwards [self_mem_nhdsWithin] with y hy using hup hy
    have hΛ0 := (outer hC.near hup hΛ (fun u hu => by rw [hΦv]; exact him u hu)).2 t htAB
    have hl2 : Tendsto l.arg (𝓝[QH] (t : ℂ)) (𝓝 0) := hΛ0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using hdiag y hy)
    exact (((hl1.comp hF).add_const _).sub (hl2.const_mul _)).sub (harg.const_mul _)
  -- the sides
  have hside : ∀ d : Side, t ∈ sideInt l d →
      Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi a.k - chi a.k * l.arg y - 2 * chi a.k * (y - l.opening).arg)
        (𝓝[QH] (t : ℂ)) (𝓝 (d.select (-lam a.k) (lam a.k) - ((d.select (-1) (1 - 1) : ℤ) : ℝ) * (2 * π * chi a.k))) := fun d htd => by
    obtain ⟨n, hn⟩ := side_all (m := m) hk hC hr hΛ hconf.2.mapsTo hpl d (Side.θ .left)
    have h1 := side_index hC hr h.seed hΛ hpl' (fun t₀ ht₀ => (hn t₀ ht₀).1) (index_one hK hw h hneg hg)
    have h2 := (hn t htd).2
    rw [h1] at h2
    have h3 : ¬ t < l.opening := not_lt.2 (o1.le.trans (hC.side_sub htd).1.1.le)
    rw [ite_eq_right h3] at harg
    have h4 := h2.sub (harg.const_mul (2 * chi a.k))
    rw [mul_zero, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hdiag y hy]; rfl
  have hM : ∀ x y : ℝ, l.opening < x → x < y → l.M x < l.M y := fun x y => M_lt
  rcases lt_or_gt_of_ne hto with h1 | h1
  · -- beyond `q`
    have h2 : l.q < l.M t := by
      unfold ArmSlit.M; linarith [inv_lt_zero.2 (sub_neg.2 h1)]
    have hq := q_pos P
    have h3 := houter (t - 1) 0 ⟨by linarith, by linarith⟩ (fun u hu => (P.realL u hu.2.le).1) (Or.inl (by rw [pre_M]; linarith))
    convert h3 using 2
    rw [hval, ite_eq_right (not_lt.2 (hq.trans h2).le), cum5 P h2, ite_eq_left h1]
    have hr1 : l.realAt (l.M t) = (Φ t).re := by rw [realAt_eq hf m3, pre_M]
    have hneg' : (Φ t).re < 0 := re_top P h.pos h1
    have h4 : l.realAt (l.M t) ∈ Side.left.ray := by rw [hr1]; show 0 < (-1 : ℝ) * _; linarith
    have h5 := off_break P h hf m3 ht (Or.inl (by rw [pre_M]; linarith)) (by rw [pre_M]; exact hneg'.ne)
    have h6 : a.b.value (l.realAt (l.M t)) = -(-1 * lam a.K * (1 + a.w.cum .left |l.realAt (l.M t)|)) :=
      value_unsigned (s := .left) hw.1.1 h4 h5
    rw [h6]
    linear_combination -c1 + c2 + a.w.cum .left |l.realAt (l.M t)| * c3
  rcases lt_or_gt_of_ne ht0 with h2 | h2
  · -- before the landing point
    have h3 : l.M t < 0 := by rw [← M_zero (l := l)]; exact hM _ _ h1 h2
    have h4 := houter (t - 1) 0 ⟨by linarith, h2⟩ (fun u hu => (P.realL u hu.2.le).1) (Or.inl (by rw [pre_M]; linarith))
    convert h4 using 2
    rw [hval, ite_eq_left h3, cum1 P h3, ite_eq_right (not_lt.2 h1.le)]
    have hr1 : l.realAt (l.M t) = (Φ t).re := by rw [realAt_eq hf m3, pre_M]
    have hpos' : 0 < (Φ t).re := re_low P h.pos h1 h2
    have h5 : l.realAt (l.M t) ∈ Side.right.ray := by rw [hr1]; show 0 < (1 : ℝ) * _; linarith
    have h6 := off_break P h hf m3 ht (Or.inl (by rw [pre_M]; linarith)) (by rw [pre_M]; exact hpos'.ne')
    have h7 : a.b.value (l.realAt (l.M t)) = -(1 * lam a.K * (1 + a.w.cum .right |l.realAt (l.M t)|)) :=
      value_unsigned (s := .right) hw.1.1 h5 h6
    rw [h7]
    linear_combination - c1 - (2 + a.w.cum .right |l.realAt (l.M t)|) * c3
  rcases lt_or_gt_of_ne hts with h3 | h3
  · -- the right side
    have h4 : 0 < l.M t := by rw [← M_zero (l := l)]; exact hM _ _ o1 h2
    have h5 := hside .right ⟨h2, h3⟩
    convert h5 using 2
    rw [hval, ite_eq_right (not_lt.2 h4.le), cum2 h4 (hM _ _ h1 h3)]
    show _ = lam a.k - (((1 : ℤ) - 1 : ℤ) : ℝ) * _
    push_cast; ring
  rcases lt_or_gt_of_ne htt with h4 | h4
  · -- the left side
    have h5 : 0 < l.M t := by rw [← M_zero (l := l)]; exact hM _ _ o1 h2
    have h6 := hside .left ⟨h3, h4⟩
    convert h6 using 2
    rw [hval, ite_eq_right (not_lt.2 h5.le), cum3 P (hM _ _ (by linarith) h3) (hM _ _ h1 h4)]
    show _ = -lam a.k - ((-1 : ℤ) : ℝ) * _
    push_cast
    linear_combination -c2
  · -- behind the landing point
    have h5 : 0 < l.M t := by rw [← M_zero (l := l)]; exact hM _ _ o1 h2
    have h6 : l.M t < l.q := by unfold ArmSlit.M; linarith [inv_pos.2 (sub_pos.2 h1)]
    have h7 := houter l.other (t + 1) ⟨h4, by linarith⟩ (fun u hu => (P.realR u hu.1.le).1) (Or.inr (by rw [pre_M]; exact h4))
    convert h7 using 2
    rw [hval, ite_eq_right (not_lt.2 h5.le), cum4 P (hM _ _ (by linarith) h4) h6, ite_eq_right (not_lt.2 h1.le)]
    have hr1 : l.realAt (l.M t) = (Φ t).re := by rw [realAt_eq hf m3, pre_M]
    have hpos' : 0 < (Φ t).re := h.pos.trans (P.ltR t h4)
    have h8 : l.realAt (l.M t) ∈ Side.right.ray := by rw [hr1]; show 0 < (1 : ℝ) * _; linarith
    have h9 := off_break P h hf m3 ht (Or.inr (by rw [pre_M]; exact h4)) (by rw [pre_M]; exact hpos'.ne')
    have h10 : a.b.value (l.realAt (l.M t)) = -(1 * lam a.K * (1 + a.w.cum .right |l.realAt (l.M t)|)) :=
      value_unsigned (s := .right) hw.1.1 h8 h9
    rw [h10]
    linear_combination - c1 - (2 + a.w.cum .right |l.realAt (l.M t)|) * c3

end IGBlueprint.Lib.N43_3Fin.Rst
