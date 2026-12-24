import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N79_1FedTafRel
import IGBlueprint.Lib.N79_1FedRwcRfl
import IGBlueprint.Lib.PlaneFieldChartCore

/-!
# `DoorTurn` of node 79.1: the field in the door

The chart `ζ ↦ stubMap I (-i Θ ζ)` of the open door is also `ζ ↦ r.inv s (exp (i f ζ))`. So there are two continuous arguments of its derivative on the half disc:
`refTurn - π/2 + α` and `im log (r.inv s)' + Re f + π/2 + a`. They differ by a constant number `n` of whole turns (`turn_diff`). The terms with the weight `strength`
agree without a turn, since `After` fixes the branch of `refArg`. So the two fields differ by the constant `2πn χ` (`doorTurn`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPdt

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Fed.Cha (mem_hd disk_pts strip_open)
open IGBlueprint.Lib.N79_1Fed.Taf (exp_disc)
open IGBlueprint.Lib.N79_1FedRwc (half_convex half_nonempty)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverLog)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2FinLaw (argMul)

variable {p : PairParameters} {I : AnnularCut} {r : Radial} {s : ℝ≥0} {d : Door} {f : ℂ → ℂ} {a : ℂ → ℝ} {K : Set ℂ} {o ρ c ε : ℝ}

theorem disc_ball {c t : ℝ} {ζ : ℂ} (h : ζ ∈ points (halfDisc c t)) : ζ ∈ ball ((-c : ℝ) : ℂ) t := by
  rw [mem_ball, dist_eq_norm, show ζ - ((-c : ℝ) : ℂ) = ζ + c by push_cast; ring]
  exact (mem_hd.1 h).2

theorem argOf_I : ArgOf (π / 2) Complex.I := by
  have h := N27_1Fin.argOf_im (L := ((π / 2 : ℝ) : ℂ) * Complex.I) (w := Complex.I) (by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I])
  rwa [show (((π / 2 : ℝ) : ℂ) * Complex.I).im = π / 2 by simp] at h

theorem argOf_neg_I : ArgOf (-(π / 2)) (-Complex.I) := by
  have h := N47_2FinLaw.argInv argOf_I
  rwa [Complex.inv_I] at h

/-- The argument of the derivative of the chart, read through the strip. -/
def lowArg (I : AnnularCut) (d : Door) (ζ : ℂ) : ℝ := refTurn I (-Complex.I * d.Θ ζ) - π / 2 + d.α ζ

/-- The argument of the derivative of the chart, read through the cover after the time `s`. -/
def topArg (r : Radial) (s : ℝ≥0) (f : ℂ → ℂ) (a : ℂ → ℝ) (ζ : ℂ) : ℝ :=
  (logDeriv D (r.inv s) (-(s : ℝ)) (Complex.exp (Complex.I * f ζ))).im + ((f ζ).re + π / 2 + a ζ)

theorem low_lift (hI : I.marked) (ht : TipRead I) (hd : d.On K o ρ) (hA : After I r s d f a) :
    Lift (points (halfDisc d.c (2 * (d.ε : ℝ)))) (fun ζ => stubMap I (-Complex.I * d.Θ ζ)) (lowArg I d) := by
  obtain ⟨α, -, -, -, -, -, -, -, ⟨hbl, -⟩⟩ := ref_data hI ht
  have hm : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), -Complex.I * d.Θ ζ ∈ I.openStrip := fun ζ hζ => (hA.eq ζ hζ).1
  have hc : ContinuousOn (fun ζ => -Complex.I * d.Θ ζ) (points (halfDisc d.c (2 * (d.ε : ℝ)))) := continuousOn_const.mul hd.diff.continuousOn
  refine ⟨((hbl.1.comp hc hm).sub continuousOn_const).add hd.lift.1, fun ζ hζ => ?_⟩
  have h1 := ((hd.diff.differentiableAt ((halfDisc d.c (2 * (d.ε : ℝ))).isOpen.mem_nhds hζ)).hasDerivAt).const_mul (-Complex.I)
  have h2 := HasDerivAt.comp ζ (h₂ := stubMap I) (((ref_read I hI ht).1.differentiableAt ((strip_open I).mem_nhds (hm ζ hζ))).hasDerivAt) h1
  have h3 : deriv (fun ζ => stubMap I (-Complex.I * d.Θ ζ)) ζ = deriv (stubMap I) (-Complex.I * d.Θ ζ) * (-Complex.I * deriv d.Θ ζ) := h2.deriv
  rw [h3]
  have h4 := argMul (hbl.2 _ (hm ζ hζ)) (argMul argOf_neg_I (hd.lift.2 ζ hζ))
  rwa [show refTurn I (-Complex.I * d.Θ ζ) + (-(π / 2) + d.α ζ) = lowArg I d ζ by unfold lowArg; ring] at h4

theorem top_lift (hG : AllGen r.W) (hA : After I r s d f a) :
    Lift (points (halfDisc d.c (2 * (d.ε : ℝ)))) (fun ζ => r.inv s (Complex.exp (Complex.I * f ζ))) (topArg r s f a) := by
  obtain ⟨l1, -, l3⟩ := N21_1Pair.radialInv_logDeriv_spec (RadSew.contW hG.cont s)
  have hf : DifferentiableOn ℂ f (points (halfDisc d.c (2 * (d.ε : ℝ)))) := hA.into.good.cht.diff.mono fun _ h => disc_ball h
  have hE : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), Complex.exp (Complex.I * f ζ) ∈ D := fun ζ hζ =>
    exp_disc (hA.into.good.cht.up ζ (disc_ball hζ) (mem_hd.1 hζ).1)
  have hEc : ContinuousOn (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfDisc d.c (2 * (d.ε : ℝ)))) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  refine ⟨(Complex.continuous_im.comp_continuousOn (l1.continuousOn.comp hEc hE)).add
    (((Complex.continuous_re.comp_continuousOn hf.continuousOn).add continuousOn_const).add (hA.into.cont.mono fun _ h => disc_ball h)), fun ζ hζ => ?_⟩
  have h1 := (((hf.differentiableAt ((halfDisc d.c (2 * (d.ε : ℝ))).isOpen.mem_nhds hζ)).hasDerivAt).const_mul Complex.I).cexp
  have h2 := HasDerivAt.comp ζ (h₂ := radialInv r.W s) (((hG.gen0 s).2.1.differentiableAt (isOpen_ball.mem_nhds (hE ζ hζ))).hasDerivAt) h1
  have h3 : deriv (fun ζ => r.inv s (Complex.exp (Complex.I * f ζ))) ζ =
      deriv (r.inv s) (Complex.exp (Complex.I * f ζ)) * (Complex.exp (Complex.I * f ζ) * (Complex.I * deriv f ζ)) := h2.deriv
  rw [h3]
  have h4 := N27_1Fin.argOf_im (L := Complex.I * f ζ) (w := Complex.exp (Complex.I * f ζ)) rfl
  rw [show (Complex.I * f ζ).im = (f ζ).re by simp] at h4
  have h5 := argMul (N27_1Fin.argOf_im (l3 _ (hE ζ hζ))) (argMul h4 (argMul argOf_I (hA.into.arg ζ (disc_ball hζ))))
  rwa [show (logDeriv D (radialInv r.W s) (-(s : ℝ)) (Complex.exp (Complex.I * f ζ))).im + ((f ζ).re + (π / 2 + a ζ)) = topArg r s f a ζ by
    unfold topArg Radial.inv; ring] at h5

/-- **The two arguments differ by a constant number of whole turns.** -/
theorem turn_diff (hI : I.marked) (ht : TipRead I) (hG : AllGen r.W) (hd : d.On K o ρ) (hA : After I r s d f a) :
    ∃ n : ℤ, ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), lowArg I d ζ - topArg r s f a ζ = n * (2 * π) := by
  have h1 := low_lift hI ht hd hA
  have h2 := top_lift hG hA
  have hpos : (0:ℝ) < 2 * (d.ε : ℝ) := by have : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
                                          linarith
  have hd' : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), ∃ n : ℤ, lowArg I d ζ - topArg r s f a ζ = n * fullTurn := fun ζ hζ => by
    refine N27_1Fin.argOf_diff (h1.2 ζ hζ) ?_
    have e : (fun ζ => stubMap I (-Complex.I * d.Θ ζ)) =ᶠ[𝓝 ζ] fun ζ => r.inv s (Complex.exp (Complex.I * f ζ)) := by
      filter_upwards [(halfDisc d.c (2 * (d.ε : ℝ))).isOpen.mem_nhds hζ] with u hu using (hA.eq u hu).2.1
    rw [e.deriv_eq]; exact h2.2 ζ hζ
  obtain ⟨ζ₀, h₀⟩ := half_nonempty (d.c : ℝ) hpos
  obtain ⟨n, hn⟩ := hd' ζ₀ h₀
  exact ⟨n, fun ζ hζ => (N29_1.connected_turn_constant (half_convex _ _).isPreconnected (h1.1.sub h2.1) hd' hζ h₀).trans hn⟩

/-- **`DoorTurn`.** -/
theorem doorTurn : DoorTurn := by
  intro p I hp hI hs ht r hr s c ε hε K o ρ hb d f a hd hA
  have hG : AllGen r.W := hr.run.gen
  obtain ⟨n, hn⟩ := turn_diff hI ht hG hd hA
  refine ⟨n, fun φ => ?_⟩
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hle : points (halfDisc d.c d.ε) ⊆ points (halfDisc d.c (2 * (d.ε : ℝ))) := fun ζ hζ => by
    rw [mem_hd] at hζ ⊢; exact ⟨hζ.1, by linarith [hζ.2]⟩
  have hW := RadSew.contW hG.cont s
  -- the field of the edge
  obtain ⟨hsd, hsn, -, hsi, -⟩ := ref_read I hI ht
  obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, -, -⟩, ⟨hbl, -⟩⟩ := ref_data hI ht
  have hm : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (points (halfDisc c ε)) I.openStrip := fun ζ hζ => disc_strip hε hζ
  have e1 : DifferentiableOn ℂ (fun ζ => stubMap I (-Complex.I * ζ)) (points (halfDisc c ε)) :=
    hsd.comp (differentiable_id.const_mul _).differentiableOn hm
  have e2 : InjOn (fun ζ => stubMap I (-Complex.I * ζ)) (points (halfDisc c ε)) := fun ζ hζ ζ' hζ' e => by
    refine N79_1PosSta.edge_inj (c := c) hI hε (disc_sub hζ) (disc_sub hζ') ?_
    obtain ⟨j, hj⟩ := hsi _ (hm hζ) _ (hm hζ') e
    show value (I.logPoint (-Complex.I * ζ)) = value (I.logPoint (-Complex.I * ζ'))
    rw [show -Complex.I * ζ' = _ from hj, log_period]
  have e3 : MapsTo (fun ζ => stubMap I (-Complex.I * ζ)) (points (halfDisc c ε)) (points dWin) := fun ζ hζ => by
    rw [disk_pts]; exact mem_ball_zero_iff.2 (hsn _ (hm hζ))
  have e4 : ContinuousOn (fun ζ : ℂ => (refWord p I).strength p.q * refArg I (-Complex.I * ζ) - chi p.q * refTurn I (-Complex.I * ζ) + π * chi p.q / 2)
      (points (halfDisc c ε)) :=
    ((continuousOn_const.mul (hac.comp (by fun_prop) hm)).sub (continuousOn_const.mul (hbl.1.comp (by fun_prop) hm))).add continuousOn_const
  -- the door
  have t1 : DifferentiableOn ℂ d.Θ (points (halfDisc d.c d.ε)) := hd.diff.mono hle
  have t2 : InjOn d.Θ (points (halfDisc d.c d.ε)) := hd.inj.mono fun ζ hζ => by
    have := mem_hd.1 (hle hζ); exact ⟨this.1.le, this.2⟩
  have t3 : MapsTo d.Θ (points (halfDisc d.c d.ε)) (points (halfDisc c ε)) := fun ζ hζ => by
    have h1 := mem_hd.1 (hle hζ)
    obtain ⟨-, h2, h3⟩ := hd.room ζ ⟨h1.1.le, h1.2⟩ h1.1
    refine mem_hd.2 ⟨h2, ?_⟩
    have h4 : d.Θ ζ + (c : ℂ) = (d.Θ ζ - o) + ((o + c : ℝ) : ℂ) := by push_cast; ring
    rw [h4]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have t4 : ContinuousOn (fun ζ => -chi p.q * d.α ζ) (points (halfDisc d.c d.ε)) := continuousOn_const.mul (hd.lift.1.mono hle)
  -- the inverse radial map
  obtain ⟨l1, -, -⟩ := N21_1Pair.radialInv_logDeriv_spec hW
  obtain ⟨m1, -, -⟩ := logRatio_radialInv hW
  have h1 : DifferentiableOn ℂ (r.inv s) (points dWin) := by rw [disk_pts]; exact radialInv_differentiableOn hW
  have h2 : InjOn (r.inv s) (points dWin) := by rw [disk_pts]; exact RadGen.injOn_radialInv hW
  have h3 : MapsTo (r.inv s) (points dWin) (points dWin) := by
    rw [disk_pts]
    intro z hz
    have h5 := (hG.gen0 s).2.2.1.mapsTo hz
    rw [(hG.gen0 s).2.2.2.2.2] at h5
    exact (connectedComponentIn_subset _ _ h5).1
  have h4 : ContinuousOn (fun z => (refWord p I).strength p.q * (logRatio D (r.inv s) (-(s : ℝ)) z).im -
      chi p.q * (logDeriv D (r.inv s) (-(s : ℝ)) z).im + 0 * (logRatio D (r.inv s) (-(s : ℝ)) z).re) (points dWin) := by
    rw [disk_pts]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn m1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn m1.continuousOn))
  -- the chart of the cover
  have hf : DifferentiableOn ℂ f (points (halfDisc d.c d.ε)) := hA.into.good.cht.diff.mono fun _ h => disc_ball (hle h)
  have g1 : DifferentiableOn ℂ (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfDisc d.c d.ε)) := (hf.const_mul Complex.I).cexp
  have g2 : InjOn (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfDisc d.c d.ε)) := hA.into.one.mono hle
  have hup : ∀ ζ ∈ points (halfDisc d.c d.ε), 0 < (f ζ).im := fun ζ hζ => hA.into.good.cht.up ζ (disc_ball (hle hζ)) (mem_hd.1 hζ).1
  have g3 : MapsTo (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfDisc d.c d.ε)) (points dWin) := fun ζ hζ => by
    rw [disk_pts]; exact exp_disc (hup ζ hζ)
  have g4 : ContinuousOn (fun ζ => (refWord p I).strength p.q * (f ζ).re - chi p.q * ((f ζ).re + π / 2 + a ζ)) (points (halfDisc d.c d.ε)) :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hf.continuousOn)).sub
      (continuousOn_const.mul (((Complex.continuous_re.comp_continuousOn hf.continuousOn).add continuousOn_const).add
        (hA.into.cont.mono fun _ h => disc_ball (hle h))))
  have c1 := N4_6FieldCompose.pullAdd_comp e1 e2 e3 e4 t1 t2 t3 t4 φ
  have c2 := N4_6FieldCompose.pullAdd_comp h1 h2 h3 h4 g1 g2 g3 g4 φ
  have c3 := PlaneTurn.pullAdd_shift (e1.comp t1 t3) (e2.comp t2 t3) (e3.comp t3) ((e4.comp t1.continuousOn t3).add t4) 0 (-(n * (2 * π * chi p.q)))
    (fun _ _ => rfl) φ
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at c3
  unfold Door.read discRead coordField readHalf Radial.rechart
  simp only at c1 c2 ⊢
  rw [c1, c2]
  refine c3.symm.trans (N79_1PosSta.pull_congr (fun ζ hζ => (hA.eq ζ (hle hζ)).2.1) (fun ζ hζ => ?_) φ)
  have h7 : (radialCoverInv r.W s (f ζ)).re = (f ζ).re + (logRatio D (r.inv s) (-(s : ℝ)) (Complex.exp (Complex.I * f ζ))).im := by
    have h8 : logRatio D (r.inv s) (-(s : ℝ)) (Complex.exp (Complex.I * f ζ)) = radialCoverLog r.W s (Complex.exp (Complex.I * f ζ)) :=
      N45_1Fin.logRatio_cover hG s (exp_disc (hup ζ hζ))
    rw [h8]
    unfold radialCoverInv
    simp
  have h9 := hn ζ (hle hζ)
  have h10 := (hA.eq ζ (hle hζ)).2.2
  rw [h7] at h10
  unfold lowArg topArg at h9
  show (refWord p I).strength p.q * refArg I (-Complex.I * d.Θ ζ) - chi p.q * refTurn I (-Complex.I * d.Θ ζ) + π * chi p.q / 2 + -chi p.q * d.α ζ -
      -(n * (2 * π * chi p.q)) = _
  rw [h10]
  linear_combination (-chi p.q) * h9

end IGBlueprint.Lib.N79_1FedPdt
