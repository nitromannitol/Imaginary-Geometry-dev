import IGBlueprint.Lib.N79_1FedPdt
import IGBlueprint.Lib.N79_1PdvStp
import IGBlueprint.Lib.N79_1TrwPul

/-!
# `DoorTurnT` of node 79.1: the field in the door, second line

`turn_ref` is `N79_1FedPdt.doorTurn` for any path with a good driver. The constant `pathAngle p true * χ` goes through the door unchanged (`read_shift`), and the strength of the
word of the first line is `stT p` (`ref_strength`). **`doorTurnT : DoorTurnT`**.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pmt

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPdt
open IGBlueprint.Lib.N79_1Pdv IGBlueprint.Lib.N79_1Sty
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Fed.Cha (mem_hd disk_pts strip_open)
open IGBlueprint.Lib.N79_1Fed.Taf (exp_disc)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverLog)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {I : AnnularCut} {r : Radial} {s : ℝ≥0} {d : Door} {f : ℂ → ℂ} {a : ℂ → ℝ} {K : Set ℂ} {o ρ : ℝ}

/-- The first-line identity for any path with a good driver, with the strength of the word of the first line. -/
theorem turn_ref (p : PairParameters) (hI : I.marked) (ht : TipRead I) (hG : AllGen r.W) {c ε : ℝ} (hε : 2 * ε < min π I.modulus) (hb : |o + c| + ρ < ε)
    (hd : d.On K o ρ) (hA : After I r s d f a) : ∃ n : ℤ, ∀ φ : DiskField, shift (d.read (chi p.q) (readHalf p I c ε φ)) (n * (2 * π * chi p.q)) =
      discRead p.q ((refWord p I).strength p.q) d.c d.ε f a (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ) := by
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

theorem ref_strength (p : PairParameters) (I : AnnularCut) : (refWord p I).strength p.q = stT p := by
  have h : (refWord p I).total = p.ρ := Fin.sum_univ_one _
  unfold CircleWord.strength stT
  rw [h]

/-- A constant goes through the door unchanged. -/
theorem door_shift {c ε : ℝ} (hb : |o + c| + ρ < ε) (hd : d.On K o ρ) (χ u : ℝ) (g : Fld (halfDisc c ε)) : d.read χ (shift g u) = shift (d.read χ g) u := by
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hle : points (halfDisc d.c d.ε) ⊆ points (halfDisc d.c (2 * (d.ε : ℝ))) := fun ζ hζ => by
    rw [mem_hd] at hζ ⊢; exact ⟨hζ.1, by linarith [hζ.2]⟩
  refine N79_1Trw.pull_shift (hd.diff.mono hle) (hd.inj.mono fun ζ hζ => ?_) (fun ζ hζ => ?_) (continuousOn_const.mul (hd.lift.1.mono hle)) u g
  · have := mem_hd.1 (hle hζ); exact ⟨this.1.le, this.2⟩
  · have h1 := mem_hd.1 (hle hζ)
    obtain ⟨-, h2, h3⟩ := hd.room ζ ⟨h1.1.le, h1.2⟩ h1.1
    refine mem_hd.2 ⟨h2, ?_⟩
    have h4 : d.Θ ζ + (c : ℂ) = (d.Θ ζ - o) + ((o + c : ℝ) : ℂ) := by push_cast; ring
    rw [h4]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith

theorem shift_swap {U : Window} (g : Fld U) (u v : ℝ) : shift (shift g u) v = shift (shift g v) u :=
  N25_2.fld_ext fun φ => by simp only [N25_2Pin.shift_apply]; ring

/-- **`DoorTurnT`.** -/
theorem doorTurnT : DoorTurnT := by
  intro p I _ hI _ ht r hG s c ε hε K o ρ hb d f a hd hA
  obtain ⟨n, hn⟩ := turn_ref p hI ht hG hε hb hd hA
  refine ⟨n, fun φ => ?_⟩
  unfold readAt readT
  rw [door_shift hb hd, shift_swap, hn φ, ref_strength]

end IGBlueprint.Lib.N79_1Pmt
