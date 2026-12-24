import IGBlueprint.Lib.N69_2FinBnkGrz

/-!
# Node 69.2, `BankStep`: field, side and readings of a copy at a free real point

At a real point `y` of a copy which is sent off the slit, in the lap `τ`: `seen_out`: the turned field of the walk is the turned outward field seen through the chart; `side_lap`: `y` is on
the positive side exactly if `τ < 0`; `read_out`, `chg_out`: the readings and the jumps of the data are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value clean_valid clean_jump upWin)
open IGBlueprint.Lib.N59_2Fin (hf isOpen_uh)
open IGBlueprint.Lib.N65_4Fin (turnAngle)
open IGBlueprint.Lib.N69_3Fin (toO)
open QuantumZipper (Hbar)

variable {a : Arrival} {i : ℕ} {y y₀ ρ τ l : ℝ} {M : ℂ → ℂ} {η : ℂ → ℝ} {s σ : Side} {m : ℕ} {u : ℂ} {S : Curve} {Ψ : SphereMap}

/-- The outward field of a copy without the angle is the field in the outward chart. -/
theorem ofV_out (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) :
    ofV a i = coordField hWin (localCoord (toO a i)) (fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z) (chi a.k) a.h :=
  (out_plain (i := i) hz hg).trans (N42_1Fin.pullAdd_congr (fun z hz' => (toO_pt hz hg hz').2.symm) (fun z _ => rfl) _)

/-- **The field at a free real point.** -/
theorem seen_out (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hM : Mov M η y₀ ρ)
    (hb : ∀ z ∈ ball (y₀ : ℂ) ρ, z ∈ Hbar → toO a i (pt (M z)) = pt z) {c : ℝ}
    (hη : ∀ z ∈ ball (y₀ : ℂ) ρ ∩ H, η z = c - (a.stem.hydroArg (localCoord (Rm a i) (M z)) + alp a i (M z))) {p q : ℝ} (hpq : p = q - c) :
    Seen a.k M η y₀ ρ (shift a.h (p * chi a.k)) (shift (ofV a i) (q * chi a.k)) := by
  set W := upWin (isOpen_ball (x := (y₀ : ℂ)) (ε := ρ)) with hW
  have hle : W ≤ hWin := fun z hz => hz.2
  have c2 := toO_conf (i := i) hz hg
  have e3 : EqOn (localCoord (toO a i)) (N59_2Fin.hf a.stem ∘ localCoord (Rm a i)) H := fun z hz' => (toO_pt hz hg hz').2
  have hd : DifferentiableOn ℂ (localCoord (toO a i)) H := c2.hol.congr e3
  have hj : InjOn (localCoord (toO a i)) H := c2.inj.congr e3.symm
  have hu : MapsTo (localCoord (toO a i)) H H := fun z hz' => by rw [e3 hz']; exact c2.maps hz'
  have hβ := (slit_arg (i := i) hz hg).1
  have hMW : DifferentiableOn ℂ M (points W) := hM.diff.mono fun z hz => hz.1
  have hMj : InjOn M (points W) := hM.inj.mono fun z hz => hz.1
  have hMu : MapsTo M (points W) (points hWin) := fun z hz => hM.up z hz.1 hz.2
  have hηc : ContinuousOn η (points W) := hM.lift.1
  unfold Seen
  rw [N29_12Fin.restrict_shift hle]
  have h1 : coordField W M η (chi a.k) (shift (ofV a i) (q * chi a.k)) = shift (coordField W M η (chi a.k) (ofV a i)) (q * chi a.k) := by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := W) (f := M) hMW hMj hMu (g := fun z => -chi a.k * η z) (g' := fun z => -chi a.k * η z)
      (continuousOn_const.mul hηc) (q * chi a.k) 0 (fun z _ => by simp) (ofV a i)
    rw [sub_zero] at this; exact this
  have h2 : coordField W M η (chi a.k) (ofV a i) = coordField W (fun z => z) (fun _ => c) (chi a.k) a.h := by
    rw [ofV_out hz hg]
    refine (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := W) (chi a.k) hd hj hu hβ hMW hMj hMu hηc (fun z hz' => ?_) (fun z hz' => ?_) a.h)
    · have h3 := hb z hz'.1 (N59_1Fin.H_sub hz'.2)
      show value (toO a i (pt (M z))) = z
      rw [h3]; rfl
    · show _ + η z = c
      rw [hη z hz']; ring
  have h3 : coordField W (fun z => z) (fun _ => c) (chi a.k) a.h = shift (restrictField W a.h) (-(c * chi a.k)) := by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := W) (f := fun z => z) differentiableOn_id (injOn_id _) hle (g := fun _ => 0) (g' := fun _ => -chi a.k * c)
      continuousOn_const 0 (chi a.k * c) (fun z _ => by ring) a.h
    rw [N25_2Pin.shift_zero, N4_6.pullAdd_id hle _ (fun _ => rfl), zero_sub, mul_comm (chi a.k)] at this; exact this
  rw [h1, h2, h3, N25_2Pin.shift_shift, hpq]
  congr 1; ring

/-- The source is between the ports. -/
theorem src_mem (hm : a.port .left < a.seam ∧ a.seam < a.port .right) : srcV a i ∈ Icc (a.port .left) (a.port .right) := by
  unfold srcV; split_ifs
  · exact ⟨hm.1.le, hm.2.le⟩
  · exact ⟨(hm.1.trans hm.2).le, le_rfl⟩
  · exact ⟨le_rfl, (hm.1.trans hm.2).le⟩

/-- **The side of a free real point.** -/
theorem side_lap (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hi : i ≤ a.index.natAbs) (hf : fin a i y) (hout : imR a i y ∉ Icc (a.port .left) (a.port .right)) (hy : y ≠ 0)
    (hτ : τ ∈ Ioo (lapV a l i) (lapV a l i + 1)) (hF : outF a i Ψ (realPt y) = lapAt τ) : if τ < 0 then 0 < y else y < 0 := by
  have hz := hS.slit
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hg := gap_ne (i := i) hz.mid
  have hl := hS.lap
  have hT := turnV_eq (a := a) (i := i)
  set sh := shfV a i with hs
  have ht' : τ - sh ∈ Ioo l (l+1) := by unfold lapV at hτ; rw [← hs] at hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h1 : Ψ (realPt (imR a i y)) = lapAt (τ - sh) := by
    have h2 : coverShift sh (Ψ (Rm a i (exchange (exchange (realPt y))))) = lapAt τ := hF
    rw [N3_2.exchange_exchange, Rm_real hf] at h2
    refine (mob_shift sh).bij.1 ?_
    rw [h2, shift_lap]; congr 1; ring
  have hsrc := src_mem (i := i) hm
  have hcls : clsV a ∈ Icc (a.port .left) (a.port .right) := by
    unfold clsV; split_ifs
    · exact ⟨le_rfl, (hm.1.trans hm.2).le⟩
    · exact ⟨(hm.1.trans hm.2).le, le_rfl⟩
  have hsg := gap_sign (i := i) hm
  have hcg : clsV a = srcV a i + gapV a i := by unfold gapV; ring
  have hlo : (lapV a l i) = l + sh := rfl
  by_cases hlast : i = a.index.natAbs
  · have e : y = imR a i y - srcV a i := by unfold imR; rw [ite_eq_left hlast]; ring
    have h5 : turnV a i = 0 := by unfold turnV; split_ifs <;> omega
    have h6 : (a.index : ℝ) + sh = 0 := by have := hT ▸ h5; exact_mod_cast this
    rcases not_and_or.1 hout with h | h
    · have h := not_le.1 h
      have := hU.after _ h _ ht' h1
      rw [ite_eq_right (by linarith)]; linarith [hsrc.1]
    · have h := not_le.1 h
      have := hU.before _ h _ ht' h1
      rw [ite_eq_left (by linarith)]; linarith [hsrc.2]
  · have h0' : gapV a i + y ≠ 0 := fun h => hf.resolve_left hlast (by linarith)
    have e1 : imR a i y = gapV a i * y / (gapV a i + y) + srcV a i := by unfold imR; rw [ite_eq_right hlast]
    have e2 : imR a i y - clsV a = -(gapV a i * gapV a i) / (gapV a i + y) := by rw [e1, hcg]; field_simp; ring
    have hgg : 0 < gapV a i * gapV a i := mul_self_pos.2 hg
    by_cases h4 : a.index < 0
    · have h5 : turnV a i ≤ -1 := by unfold turnV; rw [ite_eq_left h4]; omega
      have h6 : (a.index : ℝ) + sh ≤ -1 := by have := hT ▸ h5; exact_mod_cast this
      rw [ite_eq_left (by linarith [hτ.2, hl.2])]
      by_contra hn
      have hy' : y < 0 := lt_of_le_of_ne (not_lt.1 hn) hy
      have g0 := hsg.1 h4
      have g1 : gapV a i + y < 0 := by linarith
      have g2 : gapV a i * y / (gapV a i + y) < 0 := div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg g0 hy') g1
      have g3 : 0 < -(gapV a i * gapV a i) / (gapV a i + y) := div_pos_of_neg_of_neg (by linarith) g1
      exact hout ⟨by linarith [hcls.1], by linarith [hsrc.2]⟩
    · have h5 : 1 ≤ turnV a i := by unfold turnV; rw [ite_eq_right h4]; omega
      have h6 : 1 ≤ (a.index : ℝ) + sh := by have := hT ▸ h5; exact_mod_cast this
      rw [ite_eq_right (by linarith [hτ.1, hl.1])]
      by_contra hn
      have hy' : 0 < y := lt_of_le_of_ne (not_lt.1 hn) hy.symm
      have g0 := hsg.2 h4
      have g1 : 0 < gapV a i + y := by linarith
      have g2 : 0 < gapV a i * y / (gapV a i + y) := div_pos (mul_pos g0 hy') g1
      have g3 : -(gapV a i * gapV a i) / (gapV a i + y) < 0 := div_neg_of_neg_of_pos (by linarith) g1
      exact hout ⟨by linarith [hsrc.1], by linarith [hcls.2]⟩

/-- Off the slit the data of the copy are the data of the word with the turns. -/
theorem stp_out (hg : gapV a i ≠ 0) (hf : fin a i y) (hout : imR a i y ∉ Icc (a.port .left) (a.port .right)) {x : ℝ} (hx : toO a i (realPt y) = realPt x) :
    (stp a i).value y = a.b.value x - turnN a i y * period a.k := by
  have h1 : a.stem.hydroChart (realPt (imR a i y)) = realPt x := by rw [← hx]; show _ = a.stem.hydroChart (Rm a i (realPt y)); rw [Rm_real hf]
  have h2 : a.slitData.value (imR a i y) = a.angleData.value (value (a.stem.hydroChart (realPt (imR a i y)))).re := ite_eq_left (by
    rcases not_and_or.1 hout with h | h
    · exact Or.inl (not_le.1 h)
    · exact Or.inr (not_le.1 h))
  rw [stp_val hg hf, h2, h1]
  show a.b.value ((x : ℝ) : ℂ).re + a.θ * chi a.k - _ - _ = _
  rw [Complex.ofReal_re]; ring

/-- What is used of the chart near a free point. -/
structure Fre (a : Arrival) (i : ℕ) (M : ℂ → ℂ) (y₀ ρ : ℝ) (n : ℤ) : Prop where
  gap : gapV a i ≠ 0
  back : ∀ z ∈ ball (y₀ : ℂ) ρ, z ∈ Hbar → toO a i (pt (M z)) = pt z
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (y₀ : ℂ) ρ → fin a i (M x).re ∧ imR a i (M x).re ∉ Icc (a.port .left) (a.port .right) ∧ turnN a i (M x).re = n

variable {n : ℤ}

/-- Near the point, off the point itself, the clean data differ by the turns. -/
theorem clean_out (hbv : a.b.valid) (hsv : (stp a i).valid) (hρ : 0 < ρ) (hM : Mov M η y₀ ρ) (hF : Fre a i M y₀ ρ n) :
    ∀ᶠ x : ℝ in 𝓝[≠] y₀, (clean (stp a i)).value (M x).re = (clean a.b).value x - n * period a.k := by
  have hyb : (y₀ : ℂ) ∈ ball (y₀ : ℂ) ρ := mem_ball_self hρ
  have hc := hM.rcont hyb
  have h1 : ∀ (b : Finset ℝ) (x : ℝ), ((b : Set ℝ) \ {x})ᶜ ∈ 𝓝 x := fun b x => ((b.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds (h1 a.b.changes y₀), nhdsWithin_le_nhds (hc.eventually (h1 (stp a i).changes (M y₀).re)), nhdsWithin_le_nhds (Metric.ball_mem_nhds y₀ hρ),
    self_mem_nhdsWithin] with x h2 h3 h4 h5
  have hxb : (x : ℂ) ∈ ball (y₀ : ℂ) ρ := real_ball h4
  have h5 : x ≠ y₀ := h5
  have h6 : x ∉ a.b.changes := fun h => h2 ⟨h, h5⟩
  have h7 : (M x).re ∉ (stp a i).changes := fun h => h3 ⟨h, fun e => by
    have e : (M x).re = (M y₀).re := e
    rcases lt_or_gt_of_ne h5 with h9 | h9
    · exact (hM.mono _ _ hxb hyb h9).ne e
    · exact (hM.mono _ _ hyb hxb h9).ne e.symm⟩
  obtain ⟨g1, g2, g3⟩ := hF.real x hxb
  rw [clean_value hsv h7, clean_value hbv h6, stp_out (x := x) hF.gap g1 g2 (by
    have := hF.back x hxb (N59_1Fin.real_mem x); rw [hM.eq hxb] at this; exact this), g3]

/-- **The jumps correspond.** -/
theorem chg_out (hbv : a.b.valid) (hsv : (stp a i).valid) (hρ : 0 < ρ) (hM : Mov M η y₀ ρ) (hF : Fre a i M y₀ ρ n) :
    y₀ ∈ (clean a.b).changes ↔ (M y₀).re ∈ (clean (stp a i)).changes := by
  have hyb : (y₀ : ℂ) ∈ ball (y₀ : ℂ) ρ := mem_ball_self hρ
  have hc := hM.rcont hyb
  have h1 := clean_out hbv hsv hρ hM hF
  constructor <;> intro h <;> by_contra hn
  · have h2 := (clean_valid hsv) _ hn
    refine clean_jump (c := (clean (stp a i)).value (M y₀).re + n * period a.k) hbv h ?_
    filter_upwards [h1, nhdsWithin_le_nhds (hc.eventually h2)] with x h3 h4
    have h4 : (clean (stp a i)).value (M x).re = (clean (stp a i)).value (M y₀).re := h4
    rw [← h4, h3]; ring
  · have h2 := (clean_valid hbv) _ hn
    refine clean_jump (c := (clean a.b).value y₀ - n * period a.k) hsv h ?_
    have h3 : ∀ᶠ x : ℝ in 𝓝 y₀, x ≠ y₀ → (clean (stp a i)).value (M x).re = (clean a.b).value y₀ - n * period a.k := by
      filter_upwards [eventually_nhdsWithin_iff.1 h1, h2] with x h3 h4 h5
      rw [h3 h5, h4]
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    set d := min δ ρ / 2 with hd
    have hmin : 0 < min δ ρ := lt_min hδ hρ
    have hd0 : 0 < d := by positivity
    have hin : ∀ x ∈ Icc (y₀ - d) (y₀ + d), |x - y₀| < min δ ρ := fun x hx => by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hb : ∀ x ∈ Icc (y₀ - d) (y₀ + d), (x : ℂ) ∈ ball (y₀ : ℂ) ρ := fun x hx => real_ball ((hin x hx).trans_le (min_le_right _ _))
    have e1 := hM.mono _ _ (hb _ ⟨le_rfl, by linarith⟩) hyb (show y₀ - d < y₀ by linarith)
    have e2 := hM.mono _ _ hyb (hb _ ⟨by linarith, le_rfl⟩) (show y₀ < y₀ + d by linarith)
    have hcc : ContinuousOn (fun x : ℝ => (M x).re) (Icc (y₀ - d) (y₀ + d)) := fun x hx => (hM.rcont (hb x hx)).continuousWithinAt
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds e1 e2), self_mem_nhdsWithin] with z hz hz'
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by linarith) hcc ⟨hz.1.le, hz.2.le⟩
    refine h4 x ?_ fun e => hz' (by rw [e]; rfl)
    rw [mem_ball, Real.dist_eq]; exact (hin x hx).trans_le (min_le_left _ _)

/-- **The readings are the same.** -/
theorem read_out (hbv : a.b.valid) (hsv : (stp a i).valid) (hρ : 0 < ρ) (hM : Mov M η y₀ ρ) (hF : Fre a i M y₀ ρ n) (hn : (n : ℝ) = -(σ.sign * m)) :
    ∀ᶠ x : ℝ in 𝓝[{x : ℝ | 0 < σ.sign * (x - y₀)}] y₀, (clean a.b).reading a.k (turnAngle s σ m) σ x = (clean (stp a i)).reading a.k s.θ σ (M x).re := by
  have hsub : {x : ℝ | 0 < σ.sign * (x - y₀)} ⊆ {y₀}ᶜ := fun x hx e => by
    have hx : 0 < σ.sign * (x - y₀) := hx
    rw [show x = y₀ from e, sub_self, mul_zero] at hx; exact lt_irrefl _ hx
  filter_upwards [(clean_out hbv hsv hρ hM hF).filter_mono (nhdsWithin_mono _ hsub)] with x hx
  unfold Steps.reading turnAngle
  rw [hx, hn]; unfold period; congr 2; ring

end IGBlueprint.Lib.N69_2Fin
