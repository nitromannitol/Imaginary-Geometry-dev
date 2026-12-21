import IGBlueprint.Lib.N28_2OpeningShrink
import IGBlueprint.Lib.N28_2OpeningEarlyFlank

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2

/-- Increasing the countable imaginary target in the normalized
opening makes every fixed off-tip, off-pole radial point leave
the unit-radius cap. This gives an exact upper bound for the
actual first opening time. -/
theorem opening_high_target_time {r : Radial} {t : ℝ≥0} {w v ρ b : ℝ}
    (hTip : r.tip t≠cis w) (hPole : r.tip t≠ -cis w) :
    ∀ᶠ n : ℕ in atTop,
      (PlaneTurn.before w v ρ ((((n:ℝ)+9):ℂ)*Complex.I) 1 b).time r≤t := by
  let c := ‖cis w-r.tip t‖/‖r.tip t+cis w‖
  have hc : 0<c := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hTip.symm))
    (norm_pos_iff.2 (fun he=>hPole (eq_neg_of_add_eq_zero_left he)))
  obtain ⟨M,hM⟩ := exists_nat_gt (1/c)
  filter_upwards [eventually_ge_atTop M] with n hn
  let L : ℝ := n+9
  let o := PlaneTurn.before w v ρ ((L:ℂ)*Complex.I) 1 b
  have hL : 0<L := by dsimp [L];positivity
  have hz : (L:ℂ)*Complex.I≠0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hL.ne') Complex.I_ne_zero
  have hPoleRead : o.poleImage= -cis w := by
    change cis w*star ((L:ℂ)*Complex.I)/((L:ℂ)*Complex.I)=_
    rw [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    field_simp [hz,Complex.ofReal_ne_zero.2 hL.ne',Complex.I_ne_zero]
    ring
  have hInv : o.inv (r.tip t)=((L:ℂ)*Complex.I*(cis w-r.tip t))/(r.tip t+cis w) := by
    unfold Opening.inv
    change (r.tip t*star ((L:ℂ)*Complex.I)-o.poleImage*((L:ℂ)*Complex.I))/(r.tip t-o.poleImage)=_
    rw [hPoleRead,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,sub_neg_eq_add]
    congr 1
    ring
  have hNorm : ‖o.inv (r.tip t)‖=L*c := by
    rw [hInv,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,abs_of_pos hL]
    unfold c
    ring
  have hLbig : 1/c<L := by
    have hMN : (M:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    dsimp [L]
    linarith
  have hBound : o.R≤‖o.inv (r.tip t)‖ := by
    change 1≤‖o.inv (r.tip t)‖
    rw [hNorm]
    exact ((div_lt_iff₀ hc).1 hLbig).le
  exact csInf_le (OrderBot.bddBelow _) hBound

/-- For any actual local live passage and any later positive
capacity horizon, the opening time at the countable high-target
mesh is eventually bounded by that horizon. In particular it
reads an actual compact exit, even at a repeatedly visited
physical tip. -/
theorem actual_opening_high_target_time {a : PlaneRay} {s T : ℝ}
    (hg : a.geometricTo T) (hsT : s<T)
    {A : Passage} (hA : A.localArc s) (hPos : EqOn A.pos a.η (Icc s T))
    {w v ρ b : ℝ} (hw : cis w=cis (a.w s)) :
    ∀ᶠ n : ℕ in atTop,
      ((PlaneTurn.before w v ρ ((((n:ℝ)+9):ℂ)*Complex.I) 1 b).time (a.inward s):ℝ)≤T-s := by
  let r := a.inward s
  have hD := ((hg.2.2.2 s hsT.le).2.2.2 0 (by simpa using hsT.le)).1
  have h0 : r.tip 0=cis w := by
    rw [hw]
    unfold r Radial.tip
    rw [N20_2.radialTip_time_zero hD]
    simp [PlaneRay.inward]
  have hpole : r.tip 0≠ -cis w := by rw [h0];intro he;have h:=Complex.exp_ne_zero ((w:ℂ)*Complex.I);change cis w≠0 at h;apply h;linear_combination he/2
  have hTipC : ContinuousOn r.tip (Icc 0 (T-s).toNNReal) := by
    apply (hg.2.2.2 s hsT.le).2.2.1.mono
    intro t ht
    have h := (Real.le_toNNReal_iff_coe_le (by linarith)).1 ht.2
    linarith
  have hNear := (hTipC 0 ⟨le_rfl,zero_le _⟩).eventually
    (isOpen_ne.mem_nhds hpole)
  obtain ⟨δ,hδ,hδC⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hNear)
  obtain ⟨d,hd,_,_,hAi,_⟩ := hA
  let t : ℝ≥0 := (min (δ/2) (min (d/2) ((T-s)/2))).toNNReal
  have htPos : 0<t := Real.toNNReal_pos.2 (by positivity)
  have htco : (t:ℝ)=min (δ/2) (min (d/2) ((T-s)/2)) := Real.coe_toNNReal _ (by positivity)
  have htδ : (t:ℝ)<δ := by rw [htco];exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have htd : (t:ℝ)<d := by rw [htco];exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hd)
  have htT : (t:ℝ)≤T-s := by rw [htco];exact ((min_le_right _ _).trans (min_le_right _ _)).trans (half_le_self (by linarith))
  have htT' : t≤(T-s).toNNReal := (Real.le_toNNReal_iff_coe_le (by linarith)).2 htT
  have hp : r.tip t≠ -cis w := hδC t (by simpa [dist_zero_right] using htδ) ⟨zero_le,htT'⟩
  have htip : r.tip t≠cis w := by
    intro he
    have hStep := (hg.2.2.2 s hsT.le).2.2.2 t (by linarith)
    have hStep0 := (hg.2.2.2 s hsT.le).2.2.2 0 (by simpa using hsT.le)
    rw [←h0] at he
    have hSame := congrArg (fun z=>a.inv s (pt z)) he
    rw [show a.inv s (pt (r.tip t))=pt (a.η (s+t)) from hStep.2.1,
      show a.inv s (pt (r.tip 0))=pt (a.η s) from by simpa using hStep0.2.1] at hSame
    have hEq : A.pos (s+(t:ℝ))=A.pos s := by
      rw [hPos ⟨by positivity,by linarith⟩,hPos ⟨le_rfl,hsT.le⟩,OnePoint.coe_injective hSame]
    have h := hAi (show s+(t:ℝ)∈Icc (s-d) (s+d) from ⟨by linarith [show 0≤(t:ℝ) by positivity],by linarith⟩)
      (show s∈Icc (s-d) (s+d) from ⟨by linarith,by linarith⟩) hEq
    have ht' : (t:ℝ)>0 := by exact_mod_cast htPos
    linarith
  filter_upwards [opening_high_target_time (r:=r) (v:=v) (ρ:=ρ) (b:=b) htip hp] with n hn
  exact (show ((PlaneTurn.before w v ρ ((((n:ℝ)+9):ℂ)*Complex.I) 1 b).time r:ℝ)≤(t:ℝ) from by exact_mod_cast hn).trans htT

end IGBlueprint.Lib.N28_2
