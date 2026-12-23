import IGBlueprint.Lib.N72_7FinFstCht
import IGBlueprint.Lib.N72_3FinRooTrn
import IGBlueprint.Lib.N72_0FinJrd
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N28_1FinSide

/-!
# Node 72.7, `StartStep`: the path

`start_path`: the clause `path` of `Start`. The radial path up to its exit from the opening is, in the coordinate of the opening, the first part of the chord `c`; the chord `d` runs
like `c` near the start, in the chart `G`. While the lifted path stays below `R / 200`, the path is far from its exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_5Fin hiding cv
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (part_of map_ofFun)

local notation "I" => unitInterval

variable {x R : ℝ} {r u : Radial} {c d : Curve}

theorem geo0 (hR : 0 < R) (hR1 : 8 * R < 1) : Geo (op U0 x R) :=
  ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, hR, by rw [op_im]; exact hR1, fun i => i.elim0⟩

/-- The tip rests on no interval of times. -/
theorem moves {o : Opening} (h : Reg o r) {s t : ℝ≥0} (hst : s < t) : ∃ y ∈ Icc s t, radialTip r.W y ≠ radialTip r.W s := by
  by_contra hno
  push Not at hno
  have h1 : r.tip '' Icc 0 t = r.tip '' Icc 0 s := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rcases le_total y s with h2 | h2
      · exact ⟨y, ⟨hy.1, h2⟩, rfl⟩
      · exact ⟨s, ⟨zero_le, le_rfl⟩, (hno y ⟨h2, hy.2⟩).symm⟩
    · exact image_mono (Icc_subset_Icc_right hst.le)
  have h2 : radialDomain r.W t = radialDomain r.W s := by
    rw [(h.gen t).2.2.2.2.2, (h.gen s).2.2.2.2.2]
    show connectedComponentIn (D \ r.tip '' Icc 0 t) 0 = connectedComponentIn (D \ r.tip '' Icc 0 s) 0
    rw [h1]
  refine N20_1.radialDomain_ne_D (RadSew.continuous_shiftW h.cont s) (tsub_pos_of_lt hst) ?_
  apply Subset.antisymm
  · exact fun z hz => RadSew.radialDomain_subset_D hz
  · intro z hz
    have h3 := (h.gen s).2.2.1.mapsTo hz
    have h4 := (h.gen s).2.2.2.1.1 hz
    rw [← h2, show t = s + (t - s) from (add_tsub_cancel_of_le hst.le).symm, RadSew.mem_radialDomain_add_iff] at h3
    rw [← h4]; exact h3.2

/-- The lifted path sees only the past of the driver, and not its start. -/
theorem cv_congr (hA : AllGen r.W) {b : ℝ} {t : ℝ≥0} (h : ∀ s ≤ t, u.W s = b + r.W s) : cv u t = cv r t := by
  set v : Radial := ⟨fun t => b + r.W t, r.V, r.life⟩ with hv
  have h1 := (N30_1PastRadial.radial_congr_past (W := u.W) (W' := v.W) (t := t) fun s hs => h s hs.2).2.2.1
  rw [← N72_3Fin.Roo.cv_add (s := v) hA (N68_3Fin.allGen_turn hA b) rfl]
  unfold cv N23_1.radialCoverTip
  rw [N28_1Fin.radialCoverInv_congr h1, h t le_rfl, h 0 zero_le]

theorem cv_exp (h : Reg (op U0 x R) r) (t : ℝ≥0) : Complex.exp (2 * π * Complex.I * cv r t) = radialTip r.W t := by
  have h0 : r.W 0 = 0 := h.zero
  have hp : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← N23_1.radialCoverTip_exp h.cont (h.gen t)]
  congr 1
  unfold cv fullTurn
  rw [h0]
  push_cast
  field_simp
  ring

theorem cv_im (h : Reg (op U0 x R) r) (t : ℝ≥0) : 0 ≤ (cv r t).im := by
  have h1 : ‖radialTip r.W t‖ ≤ 1 := by
    have h2 : radialTip r.W t ∈ closure D := by
      have h3 := (h.gen t).1.image_closure
      have h4 : cis (r.W t) ∈ closure D := by
        rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact (N72_0Fin.Loj.nc _).le
      refine closure_mono (fun z hz => ?_) (h3 ⟨_, h4, rfl⟩)
      rw [(h.gen t).2.2.1.image_eq] at hz
      exact RadSew.radialDomain_subset_D hz
    rwa [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h2
  rw [← cv_exp h, Complex.norm_exp, Real.exp_le_one_iff] at h1
  have h2 : (2 * π * Complex.I * cv r t).re = -(2 * π * (cv r t).im) := by simp [Complex.mul_re, Complex.mul_im]
  rw [h2] at h1
  nlinarith [Real.pi_pos]

/-- The chart from the coordinate of the opening to the chord `d`. -/
def Gc (R : ℝ) : SphereMap := fun y => pt (sE (value y / R))

section
variable (hR : 0 < R) (hR1 : 8 * R < 1)
include hR hR1

omit hR1 in
theorem Gc_eq (ζ : ℂ) : Gc R (pt (R * ζ)) = pt (sE ζ) := by
  unfold Gc
  rw [show value (pt (R * ζ)) = R * ζ from rfl, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]

/-- **The clause `path` of `Start`.** -/
theorem start_path (hx : x ∈ Icc (0 : ℝ) 1) (h : Reg (op U0 x R) r) (hA : AllGen r.W) {b : ℝ}
    (hu : ∀ s ≤ (op U0 x R).time r, u.W s = b + r.W s)
    {A : Set Sph} (h1 : (op U0 x R).cut r = c.through A) (hd : d.finish = pole)
    (h2 : ∀ T ∈ I, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (1 / 2), c.run t = pt (R * z)) → ((c.part 0 T).map (Gc R)).Prefix d)
    {t : ℝ≥0} (ht : 0 < t) (hs : ∀ s ≤ t, ‖cv u s‖ < R / 200) :
    ∃ α : ℝ≥0 → ℝ, ContinuousOn α (Icc 0 t) ∧ StrictMonoOn α (Icc 0 t) ∧ α 0 = 0 ∧ α t < 1 ∧ ∀ s ∈ Icc 0 t, mm x R (d.run (α s)) = pt (cv u s) := by
  set o := op U0 x R with ho
  have g : Geo o := geo0 hR hR1
  obtain ⟨hE, -, e2, e3⟩ := h.exit_spec g.z_big g.R_pos
  set E := o.time r with hEd
  have hcv : ∀ s ≤ E, cv u s = cv r s := fun s hs => cv_congr hA fun v hv => hu v (hv.trans hs)
  have tE : t < E := by
    by_contra hc
    rw [not_lt] at hc
    have h3 := hs E hc
    rw [hcv E le_rfl] at h3
    have h4 := (tT_inv (U := U0) rfl hx hR hR1 h3 (cv_im h E)).1
    rw [cv_exp h, e2] at h4
    have : o.R = R := rfl
    linarith
  have key : ∀ s ≤ t, ∃ ζ ∈ cdisk 1, ‖ζ‖ < 1 / 4 ∧ (R * ζ : ℂ) = o.inv (radialTip r.W s) ∧ mm x R (pt (sE ζ)) = pt (cv u s) := fun s hst => by
    have h3 := hs s hst
    have h4 := hcv s (hst.trans tE.le)
    rw [h4] at h3 ⊢
    obtain ⟨ζ, a1, a2, a3, a4⟩ := mm_pull hR hR1 hx h3 (cv_im h s)
    exact ⟨ζ, a1, a2, by rw [a3, cv_exp h], a4⟩
  choose! ζ z1 z2 z3 z4 using key
  have hE' : (0 : ℝ) < E := hE
  have ht' : (0 : ℝ) < t := ht
  -- the opened path
  set P : ℝ → Sph := fun v => pt (o.inv (r.tip ((E : ℝ) * v).toNNReal)) with hP
  have ac : ContinuousOn (fun s : ℝ≥0 => o.inv (radialTip r.W s)) (Iic E) := by
    unfold Opening.inv
    exact ((h.tip_cont.continuousOn.mul continuousOn_const).sub continuousOn_const).div (h.tip_cont.continuousOn.sub continuousOn_const)
      fun s hs => sub_ne_zero.2 (e3 s hs)
  have hmE : ∀ v ∈ I, ((E : ℝ) * v).toNNReal ≤ E := fun v hv => by
    rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hE'.le hv.2
  have Pc : ContinuousOn P I := OnePoint.continuous_coe.comp_continuousOn (ac.comp (by fun_prop) hmE)
  have a0 : o.inv (radialTip r.W 0) = 0 := by
    rw [h.tip_zero, ← f_zero g.z_pos]; exact inv_f g.z_pos (by simp)
  have P0 : P 0 = pt 0 := by rw [hP]; simp only [mul_zero, Real.toNNReal_zero]; exact congrArg pt a0
  have P1 : P 1 ≠ pt 0 := fun h3 => by
    have h4 : o.inv (radialTip r.W E) = 0 := by
      have := OnePoint.coe_injective h3
      rwa [mul_one, Real.toNNReal_coe] at this
    rw [h4, norm_zero] at e2
    exact hR.ne e2
  obtain ⟨β, hβ⟩ := N43_4Fin.exists_clock Pc ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [P0]; exact P1⟩
  set σ := c.firstTime A with hσd
  have hσ : σ ∈ I := N4_1.firstTime_mem c A
  have hcut : Curve.ofFun P = c.part 0 σ := h1
  have hβI : ∀ v ∈ I, β v ∈ I := fun v hv => ⟨hβ.zero ▸ hβ.mono hv.1, hβ.one ▸ hβ.mono hv.2⟩
  have hrun : ∀ v ∈ I, c.run (σ * β v) = P v := fun v hv => by
    rw [← N17_1Fin.part_run c hσ (hβI v hv), ← hcut]; exact hβ.run v hv
  set φ : ℝ → ℝ := fun s => σ * β (s / E) with hφ
  have φc : Continuous φ := continuous_const.mul (hβ.cont.comp (continuous_id.div_const _))
  have φm : Monotone φ := fun a b hab => mul_le_mul_of_nonneg_left (hβ.mono (div_le_div_of_nonneg_right hab hE'.le)) hσ.1
  have φ0 : φ 0 = 0 := by rw [hφ]; simp only [zero_div, hβ.zero, mul_zero]
  have hsE : ∀ s ∈ Icc (0 : ℝ) t, s / E ∈ I := fun s hs => ⟨div_nonneg hs.1 hE'.le, (div_le_one hE').2 (hs.2.trans (NNReal.coe_le_coe.2 tE.le))⟩
  have hsn : ∀ s ∈ Icc (0 : ℝ) t, s.toNNReal ≤ t := fun s hs => Real.toNNReal_le_iff_le_coe.2 hs.2
  have φr : ∀ s ∈ Icc (0 : ℝ) t, c.run (φ s) = pt (R * ζ s.toNNReal) := fun s hs => by
    rw [hφ, hrun _ (hsE s hs), z3 _ (hsn s hs), hP]
    simp only
    rw [mul_div_cancel₀ _ hE'.ne']; rfl
  have hT : φ t ∈ I := ⟨φ0 ▸ φm ht'.le, by
    have h3 := hβI _ (hsE t ⟨ht'.le, le_rfl⟩)
    exact (mul_le_of_le_one_left h3.1 hσ.2).trans h3.2⟩
  obtain ⟨τ, hτ, hτe⟩ := h2 (φ t) hT fun s hs => by
    rw [← φ0] at hs
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc ht'.le φc.continuousOn hs
    exact ⟨ζ v.toNNReal, mem_ball_zero_iff.2 ((z2 _ (hsn v hv)).trans (by norm_num)), φr v hv⟩
  -- the path in the chart of `d`
  set Q : ℝ → Sph := fun s => pt (o.inv (radialTip r.W s.toNNReal)) with hQ
  have hmt : ∀ v ∈ I, 0 + ((t : ℝ) - 0) * v ∈ Icc (0 : ℝ) t := fun v hv => by
    rw [zero_add, sub_zero]; exact ⟨mul_nonneg ht'.le hv.1, mul_le_of_le_one_right ht'.le hv.2⟩
  have hpart : c.part 0 (φ t) = Curve.ofFun fun v => Q (0 + ((t : ℝ) - 0) * v) := by
    have h3 := part_of (d := c) (G := Q) (σ := φ) ht'.le φc.continuousOn (φm.monotoneOn _) fun s hs => by
      rw [φr s hs, z3 _ (hsn s hs)]
    rwa [φ0] at h3
  set F : ℝ → Sph := fun v => pt (sE (o.inv (radialTip r.W (0 + ((t : ℝ) - 0) * v).toNNReal) / R)) with hF
  have hFz : ∀ v ∈ I, F v = pt (sE (ζ (0 + ((t : ℝ) - 0) * v).toNNReal)) := fun v hv => by
    rw [hF]; simp only
    rw [← z3 _ (hsn _ (hmt v hv)), mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
  have ic : ContinuousOn (fun v : ℝ => o.inv (radialTip r.W (0 + ((t : ℝ) - 0) * v).toNNReal)) I :=
    ac.comp (by fun_prop) fun v hv => (hsn _ (hmt v hv)).trans tE.le
  have Fc : ContinuousOn F I := by
    refine OnePoint.continuous_coe.comp_continuousOn (sym_sE.diff.continuousOn.comp (ic.div_const _) fun v hv => ?_)
    show o.inv _ / R ∈ _
    rw [← z3 _ (hsn _ (hmt v hv)), mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne'), mem_ball_zero_iff]
    exact (z2 _ (hsn _ (hmt v hv))).trans (by norm_num)
  have hG : ContinuousOn (Gc R) ((fun v => Q (0 + ((t : ℝ) - 0) * v)) '' I) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h3 : value (Q (0 + ((t : ℝ) - 0) * v)) / R = ζ (0 + ((t : ℝ) - 0) * v).toNNReal := by
      show o.inv _ / R = _
      rw [← z3 _ (hsn _ (hmt v hv)), mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
    have h4 : ContinuousAt sE (value (Q (0 + ((t : ℝ) - 0) * v)) / R) := by
      rw [h3]
      exact (sym_sE.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ((z2 _ (hsn _ (hmt v hv))).trans (by norm_num))))).continuousAt
    exact OnePoint.continuous_coe.continuousAt.comp (h4.comp (f := fun y => value y / R) ((N64_7Fin.cont_value (OnePoint.coe_ne_infty _)).div_const _))
  have hmap : d.part 0 τ = Curve.ofFun F := by
    rw [hτe, hpart]
    exact map_ofFun (F := fun v => Q (0 + ((t : ℝ) - 0) * v)) (OnePoint.continuous_coe.comp_continuousOn ic) hG
  -- the clock
  have hinj : ∀ v ∈ Icc (0 : ℝ) t, ∀ w ∈ Icc (0 : ℝ) t, F (v / t) = F (w / t) → radialTip r.W v.toNNReal = radialTip r.W w.toNNReal := fun v hv w hw h3 => by
    have k : ∀ v ∈ Icc (0 : ℝ) t, F (v / t) = pt (sE (ζ v.toNNReal)) := fun v hv => by
      rw [hFz _ ⟨div_nonneg hv.1 ht'.le, (div_le_one ht').2 hv.2⟩, zero_add, sub_zero, mul_div_cancel₀ _ ht'.ne']
    rw [k v hv, k w hw] at h3
    have h4 := (z4 _ (hsn v hv)).symm.trans ((congrArg (mm x R) h3).trans (z4 _ (hsn w hw)))
    have h5 := OnePoint.coe_injective h4
    rw [hcv _ ((hsn v hv).trans tE.le), hcv _ ((hsn w hw).trans tE.le)] at h5
    rw [← cv_exp h, ← cv_exp h, h5]
  have hne : ∀ a b : ℝ≥0, a < b → b ≤ t → ∃ y ∈ Icc a b, F ((y : ℝ) / t) ≠ F ((a : ℝ) / t) := fun a b hab hb => by
    obtain ⟨y, hy, hy'⟩ := moves h hab
    refine ⟨y, hy, fun h3 => hy' ?_⟩
    have := hinj y ⟨y.2, NNReal.coe_le_coe.2 (hy.2.trans hb)⟩ a ⟨a.2, NNReal.coe_le_coe.2 (hab.le.trans hb)⟩ h3
    simpa using this
  have hI : ∀ s ≤ t, ((s : ℝ) / t) ∈ I := fun s hs => ⟨div_nonneg s.2 ht'.le, (div_le_one ht').2 (NNReal.coe_le_coe.2 hs)⟩
  obtain ⟨γ, hγ⟩ := N43_4Fin.exists_clock Fc (by
    obtain ⟨y, hy, h3⟩ := hne 0 t ht le_rfl
    exact ⟨_, hI y hy.2, _, hI 0 zero_le, h3⟩)
  have hγI : ∀ v ∈ I, γ v ∈ I := fun v hv => ⟨hγ.zero ▸ hγ.mono hv.1, hγ.one ▸ hγ.mono hv.2⟩
  have hdr : ∀ s ≤ t, d.run (τ * γ ((s : ℝ) / t)) = F ((s : ℝ) / t) := fun s hs => by
    rw [← N17_1Fin.part_run d hτ (hγI _ (hI s hs)), hmap]; exact hγ.run _ (hI s hs)
  have αm : Monotone fun s : ℝ≥0 => τ * γ ((s : ℝ) / t) := fun a b hab =>
    mul_le_mul_of_nonneg_left (hγ.mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hab) ht'.le)) hτ.1
  refine ⟨fun s => τ * γ ((s : ℝ) / t), ?_, fun a ha b hb hab => ?_, ?_, ?_, fun s hs => ?_⟩
  · exact (continuous_const.mul (hγ.cont.comp (NNReal.continuous_coe.div_const _))).continuousOn
  · refine lt_of_le_of_ne (αm hab.le) fun he => ?_
    obtain ⟨y, hy, h3⟩ := hne a b hab hb.2
    refine h3 ?_
    have h4 : τ * γ ((y : ℝ) / t) = τ * γ ((a : ℝ) / t) := le_antisymm ((αm hy.2).trans he.ge) (αm hy.1)
    rw [← hdr y (hy.2.trans hb.2), h4, hdr a ha.2]
  · simp only [NNReal.coe_zero, zero_div, hγ.zero, mul_zero]
  · dsimp only
    rw [div_self ht'.ne', hγ.one, mul_one]
    refine lt_of_le_of_ne hτ.2 fun he => ?_
    have h3 := hdr t le_rfl
    rw [div_self ht'.ne', hγ.one, mul_one, he] at h3
    exact OnePoint.coe_ne_infty _ (h3.symm.trans hd)
  · dsimp only
    rw [hdr s hs.2, hFz _ (hI s hs.2), zero_add, sub_zero, mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe]
    exact z4 s hs.2

end

end IGBlueprint.Lib.N72_7Fin.Fst
