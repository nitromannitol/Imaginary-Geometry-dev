import IGBlueprint.Lib.CoverDeck
import IGBlueprint.Lib.N69_2FinAsm
import IGBlueprint.Lib.N69_2FinLog
import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N63_6FinTpg
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N5_2L

/-!
# Node 69.2: the charts of the copies

`Rm_mob`: the coordinate change of a copy is a Möbius map of the half-plane; `alp_lift`: `alp` is a lift of the argument of its derivative. `cht_strip`: the chart
of a copy is a strip chart of its region. `cht_out`: behind the cover it is the slit chart in the coordinate of the copy. `argV`, `argV_lift`: the explicit lift of
the argument of the derivative of the inward chart. `region_inj`, `region_laps`: the cover is injective on the region, and the laps are on its boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob mob_exchange mob_translate)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ}

theorem coverOut_shift (u : ℂ) (n : ℤ) (x : Sph) : coverOut u (coverShift n x) = coverOut u x :=
  congrArg (toOut u) (CoverDeck.coverDisk_shift u n x)

theorem mob_shift (n : ℤ) : Mob (coverShift n) := by
  have h := mob_exchange.comp ((mob_translate (fullTurn * n)).comp mob_exchange)
  have e : coverShift n = exchange ∘ (translate ((fullTurn * n : ℝ) : ℂ) ∘ exchange) := by
    unfold coverShift; push_cast; rfl
  rwa [e]

theorem mob_conf {R : SphereMap} (h : Mob R) : Conf (localCoord R) :=
  ⟨fun z hz => (h.hol z hz).differentiableWithinAt, fun z hz z' hz' he => OnePoint.coe_injective (h.bij.1 (by
    show R (pt z) = R (pt z')
    rw [(h.at hz).1, (h.at hz').1, he])), fun z hz => (h.at hz).2⟩

section Rm

variable (hg : gapV a i ≠ 0)
include hg

theorem Rm_mob : Mob (Rm a i) := by
  unfold Rm
  refine (mob_translate _).comp ?_
  split_ifs
  · exact N11_1FinSta.mob_id
  · exact N33_1FinBd.mob_target hg

/-- The coordinate change on the half-plane. -/
theorem Rm_coord {z : ℂ} (hz : z ∈ H) : localCoord (Rm a i) z = (if i = a.index.natAbs then z else localCoord (targetMap (gapV a i)) z) + srcV a i := by
  show value (translate _ ((if i = a.index.natAbs then id else targetMap (gapV a i)) (pt z))) = _
  split_ifs
  · rfl
  · rw [((N33_1FinBd.mob_target hg).at hz).1]; rfl

theorem alp_lift : Lift H (localCoord (Rm a i)) (alp a i) := by
  have hn : ∀ (α : ℂ → ℝ) (f : ℂ → ℂ), Lift H f α → Lift H f fun z => α z + fullTurn * turnV a i := fun α f h =>
    ⟨h.1.add continuousOn_const, fun z hz => by rw [mul_comm]; exact WindSwap.argOf_add_turn (h.2 z hz) _⟩
  have hs : ∀ (α : ℂ → ℝ) (f : ℂ → ℂ), Lift H f α → Lift H (fun z => f z + srcV a i) α := fun α f h =>
    ⟨h.1, fun z hz => by rw [deriv_add_const]; exact h.2 z hz⟩
  unfold alp
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]
    refine hn _ _ (N6_4Fin.lift_congr (hs (fun _ => 0) (fun z => z) ⟨continuousOn_const, fun z hz => ?_⟩) fun z hz => ?_)
    · rw [deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩
    · rw [Rm_coord hg hz, ite_eq_left hi]
  · simp only [ite_eq_right hi]
    refine hn _ _ (N6_4Fin.lift_congr (hs _ _ (N44_2Fin.targ_lift hg)) fun z hz => ?_)
    rw [Rm_coord hg hz, ite_eq_right hi]; rfl

end Rm

/-! ### The chart -/

section Chart

variable (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ)
include hg hU

/-- **The chart of a copy is a strip chart.** -/
theorem cht_strip : StripChart (chtV a i Ψ) (coverShift (shfV a i) '' (Ψ '' half)) (chtV a i Ψ (pt 0)) (chtV a i Ψ pole) := by
  have hm : Mob (Rm a i ∘ exchange) := (Rm_mob hg).comp mob_exchange
  have h1 : Extended (Ψ ∘ (Rm a i ∘ exchange)) half (Ψ '' half) := hm.pre hU.chart
  refine ⟨⟨(mob_shift (shfV a i)).post hU.sub h1, rfl, rfl⟩, ?_⟩
  exact (mob_shift _).bij.1.comp_injOn (hU.inj.comp hm.bij.1.injOn hm.closed)

omit hg in
theorem region_sub : coverShift (shfV a i) '' (Ψ '' half) ⊆ half := by
  rintro _ ⟨q, hq, rfl⟩
  exact (mob_shift _).half.mapsTo (hU.sub hq)

/-- **Behind the cover the chart of a copy is the slit chart.** -/
theorem cht_out {q : Sph} (hq : q ∈ closure half) : coverOut u (chtV a i Ψ (exchange q)) = a.stem.hydroChart (Rm a i q) := by
  show coverOut u (coverShift _ (Ψ (Rm a i (exchange (exchange q))))) = _
  rw [N3_2.exchange_exchange, coverOut_shift]
  exact hU.cover ((Rm_mob hg).closed hq)

theorem cht_in {q : Sph} (hq : q ∈ closure half) : coverIn u (chtV a i Ψ q) = exchange (a.stem.hydroChart (Rm a i (exchange q))) := by
  have h := cht_out hg hU (N17_2Raw.mapsTo_exchange hq)
  rw [N3_2.exchange_exchange] at h
  rw [← h]
  show _ = exchange (exchange (diskToHalf u (coverDisk u _)))
  rw [N3_2.exchange_exchange]; rfl

end Chart

/-! ### The argument -/

/-- The lift of the argument of the derivative of the inward chart. -/
def argV (a : Arrival) (i : ℕ) (z : ℂ) : ℝ :=
  2 * π - 2 * z.arg - 2 * (hf a.stem (localCoord (Rm a i) (-z⁻¹))).arg + a.stem.hydroArg (localCoord (Rm a i) (-z⁻¹)) + alp a i (-z⁻¹)

section Arg

variable (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
include hz

theorem hf_conf : Conf (hf a.stem) :=
  ⟨(N59_2Fin.conf_at hz.hy).1, hz.bij.injOn, fun _ hv => (hz.ext_sub_H (hz.bij.mapsTo hv)).1⟩

/-- **The lift of the slit chart in the coordinate of the copy.** -/
theorem slit_arg (hg : gapV a i ≠ 0) : Lift H (hf a.stem ∘ localCoord (Rm a i)) fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z :=
  N6_4Fin.lift_comp QuantumZipper.isOpen_H (hf_conf hz).hol (mob_conf (Rm_mob hg)).hol (mob_conf (Rm_mob hg)).maps (N63_6Fin.slit_lift hz).1 (alp_lift hg)

omit hz in
theorem lift_J : Lift H (fun z : ℂ => -z⁻¹) fun z => -(2 * z.arg) := by
  refine ⟨(continuousOn_const.mul fun z hz => (Complex.continuousAt_arg (.inr ?_)).continuousWithinAt).neg, fun z hz => ?_⟩
  · exact (show 0 < z.im from hz).ne'
  · exact N9_5Fin.argOf_J' fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz

/-- The inward chart in coordinates. -/
theorem cht_coord (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) {z : ℂ} (hz' : z ∈ H) :
    localCoord (coverIn u ∘ chtV a i Ψ) z = -(hf a.stem (localCoord (Rm a i) (-z⁻¹)))⁻¹ := by
    have hJ := N43_3Fin.conf_J
    show value (coverIn u (chtV a i Ψ (pt z))) = -(hf a.stem (localCoord (Rm a i) (-z⁻¹)))⁻¹
    have hne : z ≠ 0 := fun h => by rw [h] at hz'; exact lt_irrefl (0:ℝ) hz'
    have hz1 : -z⁻¹ ∈ H := hJ.maps hz'
    have hz2 := ((Rm_mob hg).at hz1)
    have hz3 := (hf_conf hz).maps hz2.2
    rw [cht_in hg hU (subset_closure ⟨z, hz', rfl⟩), N59_2Fin.exchange_of_ne hne, hz2.1, hz.f_pt (le_of_lt hz2.2), N59_2Fin.exchange_of_ne fun h => ?_]
    · rfl
    · rw [h] at hz3; exact lt_irrefl (0:ℝ) hz3

/-- **The lift of the inward chart.** -/
theorem argV_lift (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) : Lift H (localCoord (coverIn u ∘ chtV a i Ψ)) (argV a i) := by
  have hJ := N43_3Fin.conf_J
  have h1 := slit_arg hz hg
  have c1 : Conf (hf a.stem ∘ localCoord (Rm a i)) :=
    ⟨(hf_conf hz).hol.comp (mob_conf (Rm_mob hg)).hol (mob_conf (Rm_mob hg)).maps, (hf_conf hz).inj.comp (mob_conf (Rm_mob hg)).inj (mob_conf (Rm_mob hg)).maps,
      (hf_conf hz).maps.comp (mob_conf (Rm_mob hg)).maps⟩
  have h2 := N6_4Fin.lift_comp QuantumZipper.isOpen_H c1.hol hJ.hol hJ.maps h1 lift_J
  have c2 := c1.hol.comp hJ.hol hJ.maps
  have m2 : MapsTo ((hf a.stem ∘ localCoord (Rm a i)) ∘ fun z : ℂ => -z⁻¹) H H := c1.maps.comp hJ.maps
  have h3 := N6_4Fin.lift_comp QuantumZipper.isOpen_H hJ.hol c2 m2 lift_J h2
  have h4 : Lift H (localCoord (coverIn u ∘ chtV a i Ψ)) fun z => -(2 * (hf a.stem (localCoord (Rm a i) (-z⁻¹))).arg) +
      (a.stem.hydroArg (localCoord (Rm a i) (-z⁻¹)) + alp a i (-z⁻¹) + -(2 * z.arg)) := N6_4Fin.lift_congr h3 fun z hz' => cht_coord hz hg hU hz'
  refine ⟨?_, fun z hz' => ?_⟩
  · refine (h4.1.add (continuousOn_const (c := 2 * π))).congr fun z _ => ?_
    simp only [Pi.add_apply]; unfold argV; ring
  · have h5 := WindSwap.argOf_add_turn (h4.2 z hz') 1
    refine (congrArg (fun t => ArgOf t _) ?_).mp h5
    unfold argV fullTurn; push_cast; ring

end Arg

/-! ### The region -/

/-- **The cover is injective on the region of a copy.** -/
theorem region_inj (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hU : Unfold u a S l Ψ) : InjOn (coverIn u) (coverShift (shfV a i) '' (Ψ '' half)) := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ _ ⟨_, ⟨q', hq', rfl⟩, rfl⟩ he
  have h : ∀ q ∈ half, coverOut u (coverShift (shfV a i) (Ψ q)) = a.stem.hydroChart q := fun q hq => by
    rw [coverOut_shift]; exact hU.cover (subset_closure hq)
  have h1 : a.stem.hydroChart q = a.stem.hydroChart q' := by
    rw [← h q hq, ← h q' hq']
    exact congrArg exchange he
  obtain ⟨v, hv, rfl⟩ := hq
  obtain ⟨v', hv', rfl⟩ := hq'
  have h2 : pt (hf a.stem v) = pt (hf a.stem v') := by
    rw [← hz.f_pt (le_of_lt hv), ← hz.f_pt (le_of_lt hv')]; exact h1
  rw [hz.bij.injOn hv hv' (OnePoint.coe_injective h2)]

/-- **The laps are on the boundary of the region.** -/
theorem region_laps (hU : Unfold u a S l Ψ) : lapAt '' Ioo (lapV a l i) (lapV a l i + 1) ⊆ frontier (coverShift (shfV a i) '' (Ψ '' half)) := by
  have h1 : frontier (coverShift (shfV a i) '' (Ψ '' half)) = coverShift (shfV a i) '' frontier (Ψ '' half) :=
    ((mob_shift (shfV a i)).homeo.image_frontier _).symm
  rw [h1, front_img hU]
  rintro _ ⟨t, ht, rfl⟩
  have h2 : lapAt (t - shfV a i) ∈ Ψ '' insert pole (realPt '' (Icc (a.port .left) (a.port .right))ᶜ) := by
    rw [hU.free]; unfold lapV at ht; exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  obtain ⟨q, hq, h3⟩ := h2
  refine ⟨Ψ q, ⟨q, ?_, rfl⟩, ?_⟩
  · rcases hq with rfl | ⟨v, -, rfl⟩
    · exact N17_2Far.pole_mem_frontier
    · exact N47_2Fin.realPt_front _
  · rw [h3, shift_lap]; congr 1; ring

end IGBlueprint.Lib.N69_2Fin
