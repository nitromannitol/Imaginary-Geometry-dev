import IGBlueprint.Lib.N64_2FinWnd

/-!
# Node 64.2: the force side

`Amb.past_fun`: the past of the fusion, its clock and its continuous logarithm. `sideStep`: the step `SideStep`. The closing loop of the inner
fusion is mapped to the closing loop of the fusion in the half-plane, and a chart keeps the change of the angle of a loop (`disc_log`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (toD toH toH_toD toD_toH norm_toD toH_mem continuous_toH continuousOn_toD)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N47_2Fin (arcF)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {e : Sph} {u : ℂ} {g : HField} {T : Curve}

/-- The past of the fusion as a function of the capacity. -/
def pf (d : Fusion) (v : ℝ) : Sph := toH d.u ((Fusion.r d).tip ((Fusion.time d : ℝ) * v).toNNReal)

/-- Its logarithm. -/
def pl (d : Fusion) (v : ℝ) : ℂ := radialCoverTip (Fusion.r d).W ((Fusion.time d : ℝ) * v).toNNReal

theorem Amb.norm (h : Amb K w e u g T) (t : ℝ≥0) : ‖(radialTarget K w u g).tip t‖ ≤ 1 := N49_3Fin.norm_tip h.run.gen t

theorem Amb.exp (h : Amb K w e u g T) (t : ℝ≥0) :
    Complex.exp (Complex.I * radialCoverTip (radialTarget K w u g).W t) = (radialTarget K w u g).tip t :=
  N23_1.radialCoverTip_exp h.run.gen.cont (h.run.gen.gen0 t)

/-- The past of the fusion, its clock and its logarithm. -/
theorem Amb.past_fun (h : Amb K w e u g T) : let d := fusedAt K w g u
    Fusion.past d = Curve.ofFun (pf d) ∧ (∃ φ, Clocked (pf d) φ) ∧ ContinuousOn (pl d) I ∧
      (∀ s ∈ I, Complex.exp (Complex.I * pl d s) = toD u (pf d s)) ∧ (Fusion.past d).trace ⊆ closure half ∧ pt u ∉ (Fusion.past d).trace := by
  intro d
  have h1 : Fusion.past d = Curve.ofFun (pf d) := N49_3Fin.cut_eq h.run.whole h.hu _
  have hc : ContinuousOn (pf d) I := N49_3Fin.cut_cont h.run.whole h.hu _
  have hT : (Fusion.past d).trace = pf d '' I := by rw [h1]; exact N5_2.trace_ofFun hc
  have h2 : ∀ s, Complex.exp (Complex.I * pl d s) = toD u (pf d s) := fun s => by
    show _ = toD u (toH u _)
    exact (h.exp _).trans (toD_toH h.hu (h.norm _)).symm
  refine ⟨h1, exists_clocked hc, ?_, fun s _ => h2 s, ?_, ?_⟩
  · exact ((N23_1Fin.continuous_coverTip h.run.gen).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousOn
  · rw [hT]; rintro _ ⟨s, -, rfl⟩; exact toH_mem h.hu (h.norm _)
  · rw [hT]; rintro ⟨s, -, hs⟩
    have h3 := h2 s
    rw [hs, ← toH_zero, toD_toH h.hu (by simp)] at h3
    exact Complex.exp_ne_zero _ h3

theorem side_of_sign {s s' : Side} (h : s.sign = s'.sign) : s = s' := by
  cases s <;> cases s' <;> first | rfl | (exfalso; simp [Side.sign] at h; norm_num at h)

/-- **The step `SideStep`.** -/
theorem sideStep : SideStep := fun d C D₀ u h _ => by
  obtain ⟨a, b, θ, L, h1, t, ht, h2, h3⟩ := h.lay
  have hq := h.frm.target (target_pt h.frm h.sur)
  have hu : u ∈ H := h.out.hu
  have hE := h.inn.1
  have hD := h.out
  set q := d.relative D₀ u with hqdef
  set F := d.toCell D₀ with hFdef
  obtain ⟨e1, ⟨φE, cE⟩, e2, e3, e4, e5⟩ := hE.past_fun
  obtain ⟨d1, ⟨φD, cD⟩, d2, d3, d4, d5⟩ := hD.past_fun
  set E := fusedAt d.K (D₀.b.innerWord d.K) (d.gapField D₀) q with hEdef
  set D := fusedAt d.K d.w d.g u with hDdef
  change (chord d D₀).part 0 t = Fusion.past E at h2
  -- the two charts
  have hdiff : ∀ z ∈ H, DifferentiableAt ℂ (localCoord F) z := fun z hz =>
    h.frm.cell_strip.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun hp => by
      obtain ⟨y, -, hy⟩ := L.hf (⟨z, hz, rfl⟩ : pt z ∈ half)
      exact OnePoint.coe_ne_infty y (hy.trans hp)
  obtain ⟨G, hG, hGe⟩ := disc_log hq.1 hu L.cont L.inj L.hf L.cl hdiff hq.2
  -- the clock of the curves in the cell
  have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
  obtain ⟨ψ, cψ⟩ := exists_clocked (F := fun s => (chord d D₀).run (0 + (t - 0) * s))
    ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn
  obtain ⟨χ, cχ⟩ := exists_clocked (F := fun s => (X d).run (0 + (θ t - 0) * s))
    ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn
  have rE : ∀ s ∈ I, (Fusion.past E).run (ψ s) = (chord d D₀).run (t * s) := fun s hs => by
    rw [← h2]; exact (cψ.run s hs).trans (by simp)
  have rD : ∀ s ∈ I, (Fusion.past D).run (χ s) = (X d).run (θ t * s) := fun s hs => by
    rw [h3]; exact (cχ.run s hs).trans (by simp)
  have hab := L.hab
  have hθc : ContinuousOn θ I := by
    have hk : Clk fun s => (θ s - a) / (b - a) := by
      have hba : 0 < b - a := sub_pos.2 hab
      refine ⟨fun s hs s' hs' hss => div_le_div_of_nonneg_right (sub_le_sub_right (L.mono.monotoneOn hs hs' hss) _) hba.le, fun s hs => ?_, fun r hr => ?_⟩
      · have := L.mem hs
        exact ⟨div_nonneg (sub_nonneg.2 this.1) hba.le, (div_le_one hba).2 (sub_le_sub_right this.2 _)⟩
      · obtain ⟨s, hs, he⟩ := L.surj (a + r * (b - a)) ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
        exact ⟨s, hs, by simp only [he]; field_simp; ring⟩
    refine ((hk.cont.mul continuousOn_const).add continuousOn_const).congr (f := fun s => (θ s - a) / (b - a) * (b - a) + a) fun s _ => ?_
    show θ s = (θ s - a) / (b - a) * (b - a) + a
    rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne']; ring
  have hts : ∀ s ∈ I, t * s ∈ I := fun s hs => ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_right ht.1 hs.2).trans ht.2.le⟩
  set κ : ℝ → ℝ := fun s => θ (t * s) / θ t with hκ
  have hθt := L.mem htI
  have hθ0 : 0 ≤ θ t := L.ha.trans hθt.1
  have hle : ∀ s ∈ I, 0 ≤ θ (t * s) ∧ θ (t * s) ≤ θ t := fun s hs =>
    ⟨L.ha.trans (L.mem (hts s hs)).1, L.mono.monotoneOn (hts s hs) htI (mul_le_of_le_one_right ht.1 hs.2)⟩
  have hκI : MapsTo κ I I := fun s hs => ⟨div_nonneg (hle s hs).1 hθ0, div_le_one_of_le₀ (hle s hs).2 hθ0⟩
  have hκθ : ∀ s ∈ I, θ t * κ s = θ (t * s) := fun s hs => by
    simp only [hκ]
    rcases hθ0.eq_or_lt with h0 | h0
    · have := hle s hs
      rw [← h0] at this ⊢; rw [zero_mul]; exact le_antisymm this.1 this.2
    · exact mul_div_cancel₀ _ h0.ne'
  have hκc : ContinuousOn κ I := (hθc.comp (by fun_prop) hts).div_const _
  have rel : ∀ s ∈ I, (Fusion.past D).run (χ (κ s)) = F ((Fusion.past E).run (ψ s)) := fun s hs => by
    rw [rD _ (hκI hs), hκθ s hs, L.run _ (hts s hs), rE s hs]
  -- the two logarithms
  obtain ⟨M, hM⟩ := exists_wound hq.1 e4 e5
  obtain ⟨N, hN⟩ := exists_wound hu d4 d5
  have eM : ∀ s ∈ I, ∀ s' ∈ I, pl E s - pl E s' = M (φE s) - M (φE s') := fun s hs s' hs' =>
    clocked_diff cE (e1 ▸ hM) e2 e3 hs hs'
  have eN : ∀ s ∈ I, ∀ s' ∈ I, pl D s - pl D s' = N (φD s) - N (φD s') := fun s hs s' hs' =>
    clocked_diff cD (d1 ▸ hN) d2 d3 hs hs'
  have mE : ∀ s ∈ I, (Fusion.past E).run (ψ s) ∈ closure half := fun s hs => e4 ⟨_, cψ.maps hs, rfl⟩
  have zE : ∀ s ∈ I, toD q ((Fusion.past E).run (ψ s)) ∈ closedBall (0:ℂ) 1 := fun s hs => mem_closedBall_zero_iff.2 (norm_toD hq.1 (mE s hs))
  have hcE : ContinuousOn (fun s => toD q ((Fusion.past E).run (ψ s))) I :=
    (continuousOn_toD hq.1).comp ((N59_2Fin.continuous_run _).comp_continuousOn cψ.cont) mE
  have key : ∀ s ∈ I, ∀ s' ∈ I, N (χ (κ s)) - N (χ (κ s')) = (M (ψ s) + G (toD q ((Fusion.past E).run (ψ s)))) -
      (M (ψ s') + G (toD q ((Fusion.past E).run (ψ s')))) := fun s hs s' hs' => by
    refine log_diff (f := fun s => toD u ((Fusion.past D).run (χ (κ s)))) (L := fun s => N (χ (κ s)))
      (M := fun s => M (ψ s) + G (toD q ((Fusion.past E).run (ψ s))))
      (hN.1.comp (cχ.cont.comp hκc hκI) fun s hs => cχ.maps (hκI hs))
      ((hM.1.comp cψ.cont cψ.maps).add (hG.comp hcE zE)) (fun s hs => hN.2 _ (cχ.maps (hκI hs))) (fun s hs => ?_) hs hs'
    rw [mul_add, Complex.exp_add, hM.2 _ (cψ.maps hs), rel s hs, ← hGe _ (zE s hs), toH_toD hq.1 (mE s hs)]
  -- the closing time of the inner fusion
  obtain ⟨p, hp, hpe⟩ := hE.dbl
  have h01 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hTE : (0:ℝ) < Fusion.time E := lt_of_le_of_lt p.2 (NNReal.coe_lt_coe.2 hp)
  set v : ℝ := p / Fusion.time E with hv
  have hvI : v ∈ I := ⟨div_nonneg p.2 hTE.le, (div_le_one hTE).2 (NNReal.coe_le_coe.2 hp.le)⟩
  have hvT : ((Fusion.time E : ℝ) * v).toNNReal = p := by
    rw [hv, mul_div_cancel₀ _ hTE.ne', Real.toNNReal_coe]
  have h1T : ∀ d : Fusion, ((Fusion.time d : ℝ) * 1).toNNReal = Fusion.time d := fun d => by rw [mul_one, Real.toNNReal_coe]
  have hturn := hE.turn p hp hpe
  have lE : pl E 1 - pl E v = (Fusion.side E).sign * (2 * π) := by
    show radialCoverTip _ _ - radialCoverTip _ _ = _
    rw [h1T, hvT]
    exact sub_eq_iff_eq_add'.2 hturn
  obtain ⟨s, hs, hse⟩ := cψ.surj (cE.maps hvI)
  have hloop : (Fusion.past E).run (ψ s) = (Fusion.past E).run (ψ 1) := by
    have h5 : (Fusion.past E).run (φE v) = (Fusion.past E).run (φE 1) := by
      rw [e1, cE.run v hvI, cE.run 1 h01]
      show toH _ _ = toH _ _
      rw [h1T, hvT]; exact congrArg _ hpe
    rw [hse, h5, cE.one, cψ.one]
  have hκ1 : κ 1 = 1 ∨ θ t = 0 := by
    rcases eq_or_ne (θ t) 0 with h0 | h0
    · exact Or.inr h0
    · left; simp only [hκ]; rw [mul_one, div_self h0]
  have lN : N (χ (κ 1)) - N (χ (κ s)) = (Fusion.side E).sign * (2 * π) := by
    rw [key 1 h01 s hs, hloop, hse, ← lE, eM 1 h01 v hvI, cE.one, cψ.one]; ring
  have hne : ((Fusion.side E).sign : ℂ) * (2 * π) ≠ 0 := by
    have : (Fusion.side E).sign ≠ 0 := by cases Fusion.side E <;> simp [Side.sign]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 this) (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  have hκ1' : κ 1 = 1 := hκ1.resolve_right fun h0 => hne (by
    rw [← lN]
    have : ∀ s, κ s = 0 := fun s => by simp only [hκ]; rw [h0, div_zero]
    rw [this, this, sub_self])
  -- the closing time of the fusion in the half-plane
  obtain ⟨v', hv', hve⟩ := cD.surj (cχ.maps (hκI hs))
  have lD : pl D 1 - pl D v' = (Fusion.side E).sign * (2 * π) := by
    rw [eN 1 h01 v' hv', cD.one, hve, ← lN, hκ1', cχ.one]
  have hv1 : v' < 1 := lt_of_le_of_ne hv'.2 fun h0 => hne (by rw [← lD, h0, sub_self])
  have hTD : (0:ℝ) < Fusion.time D := by
    refine lt_of_le_of_ne (Fusion.time D).2 fun h0 => hne ?_
    rw [← lD]
    show radialCoverTip _ _ - radialCoverTip _ _ = _
    rw [← h0, zero_mul, zero_mul, sub_self]
  set p' : ℝ≥0 := ((Fusion.time D : ℝ) * v').toNNReal with hp'
  have hp'T : p' < Fusion.time D := by
    rw [← NNReal.coe_lt_coe, hp', Real.coe_toNNReal _ (mul_nonneg hTD.le hv'.1)]
    exact mul_lt_of_lt_one_right hTD hv1
  have htip : (radialTarget d.K d.w u d.g).tip p' = (radialTarget d.K d.w u d.g).tip (Fusion.time D) := by
    have h5 : pf D v' = pf D 1 := by
      have a1 := cD.run v' hv'
      have a2 := cD.run 1 h01
      rw [← d1] at a1 a2
      rw [← a1, ← a2, hve, rel s hs, hloop, ← rel 1 h01, hκ1', cχ.one, cD.one]
    have h6 := congrArg (toD u) h5
    have h8 := (toD_toH hu (hD.norm _)).symm.trans (h6.trans (toD_toH hu (hD.norm _)))
    rw [h1T] at h8
    exact h8
  have hturnD := hD.turn p' hp'T htip
  have lD' : pl D 1 - pl D v' = (Fusion.side D).sign * (2 * π) := by
    show radialCoverTip _ _ - radialCoverTip _ _ = _
    rw [h1T]
    exact sub_eq_iff_eq_add'.2 hturnD
  refine side_of_sign ?_
  have h7 := lD'.symm.trans lD
  exact Complex.ofReal_injective (mul_right_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) h7)

end IGBlueprint.Lib.N64_2Fin
