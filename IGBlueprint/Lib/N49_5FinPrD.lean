import IGBlueprint.Lib.N49_5FinPrC
import IGBlueprint.Lib.N57_2FinFld

/-!
# Node 49.5, `ProdStep`: the moved chart is a valid chart of the cell

`Tr.chart`: the projected chart is the dilated old one. `Tr.arg_eq`: so is its angle. `Tr.valid`: the moved chart is valid. `Tr.field`: its field is the
dilated old field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N42_1Fin (Conf)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K : ℝ} {w : Word} {u v : ℂ} {η ρ : ℝ} {Z Z' : BankPair} {C : Chamber} {d : RoundCell}

/-- The projected chart of a cell on which the cover is injective stays injective in the half-plane. -/
theorem cht_cover (hv : v ∈ H) {U : Region} (hU : U ⊆ half) (hi : InjOn (coverDisk v) U) (hm : ∀ z ∈ H, d.f (pt z) ∈ U)
    (hd : DifferentiableOn ℂ (localCoord d.f) H) (hj : InjOn (localCoord d.f) H) : N57_2Fin.Cht v d (localCoord d.f) := by
  have he : ∀ z ∈ H, d.f (pt z) = pt (localCoord d.f z) ∧ localCoord d.f z ∈ H := fun z hz => by
    obtain ⟨y, hy, e⟩ := hU (hm z hz)
    have : localCoord d.f z = y := by show value (d.f (pt z)) = y; rw [← e]; exact N59_2Fin.value_pt y
    rw [this]; exact ⟨e.symm, hy⟩
  refine ⟨fun z hz => (he z hz).1, fun z hz => (he z hz).2, hd, fun z hz y hy e => ?_⟩
  have e2 : coverDisk v (d.f (pt z)) = coverDisk v (d.f (pt y)) := by
    have hz' := N57_2Fin.cq_mem (v := v) (N57_2Fin.neg_inv_mem (he z hz).2)
    have hy' := N57_2Fin.cq_mem (v := v) (N57_2Fin.neg_inv_mem (he y hy).2)
    have k : ∀ q ∈ H, coverDisk v (pt q) = pt (N57_2Fin.cq v (-q⁻¹)) := fun q hq => by
      have h0 := N57_2Fin.H_ne hq
      have e : pt q = N57_2Fin.wp (-q⁻¹) := by
        unfold N57_2Fin.wp; rw [N59_2Fin.exchange_of_ne (neg_ne_zero.2 (inv_ne_zero h0)), N57_2Fin.neg_inv_inv]
      rw [e, N57_2Fin.cover_wp]; rfl
    have e4 : N33_1Fin.dh v (N57_2Fin.cq v (-(localCoord d.f z)⁻¹)) = N33_1Fin.dh v (N57_2Fin.cq v (-(localCoord d.f y)⁻¹)) := e
    rw [(he z hz).1, (he y hy).1, k _ (he z hz).2, k _ (he y hy).2, ← N33_1Fin.hd_dh hv (N33_1Fin.one_sub_ne hz'), e4, N33_1Fin.hd_dh hv (N33_1Fin.one_sub_ne hy')]
  have e3 := hi (hm z hz) (hm y hy) e2
  rw [(he z hz).1, (he y hy).1] at e3
  exact hj hz hy (OnePoint.coe_injective e3)

/-- The projected chart of a cell on which the cover is injective is conformal. -/
theorem conf_cover (hv : v ∈ H) {U : Region} (hU : U ⊆ half) (hi : InjOn (coverDisk v) U) (hm : ∀ z ∈ H, d.f (pt z) ∈ U)
    (hd : DifferentiableOn ℂ (localCoord d.f) H) (hj : InjOn (localCoord d.f) H) : Conf (localCoord ((d.projected v).chart v)) := by
  have hc := cht_cover hv hU hi hm hd hj
  have h1 := hc.conf hv
  have hn := N47_2FinLaw.conf_neginv
  have e1 : EqOn (localCoord ((d.projected v).chart v)) (fun z => -(N57_2Fin.gi v (localCoord d.f z))⁻¹) H := fun z hz => by
    show value (coverOut v (d.f (pt z))) = _
    rw [hc.eq z hz, N57_2Fin.coverOut_pt hv (hc.maps hz)]; rfl
  exact ⟨(hn.hol.comp h1.hol h1.maps).congr e1, fun z hz y hy e => h1.inj hz hy (by
    rw [e1 hz, e1 hy] at e; exact inv_injective (neg_injective e)), fun z hz => by rw [e1 hz]; exact hn.maps (h1.maps hz)⟩

theorem dil_real (ρ x : ℝ) : dilation ρ (realPt x) = realPt (ρ * x) := by
  show pt ((ρ : ℂ) * (x : ℂ)) = pt ((ρ * x : ℝ) : ℂ); rw [Complex.ofReal_mul]

/-- The comparison of the lifted secants, a part of `Link`. -/
def Sec (u v : ℂ) (Z Z' : BankPair) (C : Chamber) : Prop := ∀ s a', startingSecants (Z' s) a' → ∃ a, startingSecants (Z s) a ∧
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ioo t 1, (Z s).run t ∈ (Z.across C s).openTrace → (Z s).run r ∈ (Z.across C s).openTrace →
    ∃ t' ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ioo t' 1, (Z' s).run t' = mv u v ((Z s).run t) ∧ (Z' s).run r' = mv u v ((Z s).run r) ∧
      a' t' r' = a t r + ddArg (mv u v) ((Z s).run t) ((Z s).run r)

namespace Tr

variable (h : Tr K w u v η ρ Z Z' C d)
include h

/-- **The projected chart is the dilated old one.** -/
theorem chart {x : Sph} (hx : x ∈ closure IGBlueprint.half) :
    ((trc u v ρ d).projected u).chart u x = (d.projected v).chart v (dilation ρ x) := by
  show coverOut u ((trc u v ρ d).f x) = coverOut v (d.f (dilation ρ x))
  rw [← h.lift_back hx, cover_mv h.cmp.hu h.cmp.hv h.cmp.near (h.reg' (h.fmem hx))]

theorem chart_pt {z : ℂ} (hz : z ∈ closure H) :
    localCoord (((trc u v ρ d).projected u).chart u) z = localCoord ((d.projected v).chart v) (ρ * z) :=
  congrArg value (h.chart (N47_2FinLaw.pt_cl hz))

/-- **The angle of the projected chart is the dilated old one.** -/
theorem arg_eq {z : ℂ} (hz : z ∈ H) : ((trc u v ρ d).projected u).arg z = (d.projected v).arg (ρ * z) := by
  have hz' := N47_2FinLaw.dil_memH h.pos hz
  have a1 : ((trc u v ρ d).projected u).arg z = (trc u v ρ d).arg z + coverArgument (localCoord (trc u v ρ d).f z) :=
    Tendsto.limUnder_eq (((h.arg_lim).2 z hz).add_const _)
  have a2 : (d.projected v).arg (ρ * z) = d.arg (ρ * z) + coverArgument (localCoord d.f (ρ * z)) :=
    Tendsto.limUnder_eq ((h.old_lim hz').add_const _)
  rw [a1, a2, h.arg_new hz, h.cmp.angle_eq (h.gso hz), h.gm_eq (subset_closure hz)]; ring

theorem ground (hsec : Sec u v Z Z' C) : (trc u v ρ d).grounded Z := by
  refine ⟨h.pair, h.arg_lim.1, fun s => ?_⟩
  obtain ⟨a', ha', hs'⟩ := h.val.2.2.1.2.2 s
  obtain ⟨a, ha, hs⟩ := hsec s a' ha'
  refine ⟨a, ha, fun t ht r hr x hx y hy e1 e2 => ?_⟩
  have hbk := h.fits.2 s
  have m1 : (Z s).run t ∈ (Z.across C s).openTrace := by rw [← hbk, e1]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have m2 : (Z s).run r ∈ (Z.across C s).openTrace := by rw [← hbk, e2]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨t', ht', r', hr', k1, k2, k3⟩ := hs t ht r hr m1 m2
  have hr1 : ∀ x : ℝ, mv u v ((trc u v ρ d).f (realPt x)) = d.f (realPt (ρ * x)) := fun x => by
    rw [h.lift_back (frontier_subset_closure (realPt_front x)), dil_real]
  rw [e1, hr1] at k1
  rw [e2, hr1] at k2
  have k4 := hs' t' ht' r' hr' (ρ * x) ((ray_dil h.pos).2 hx) (ρ * y) ((ray_dil h.pos).2 hy) k1 k2
  rw [k3, e1, e2] at k4
  have k5 : (trc u v ρ d).turn x y = d.turn (ρ * x : ℝ) (ρ * y : ℝ) - ddArg (mv u v) ((trc u v ρ d).f (realPt x)) ((trc u v ρ d).f (realPt y)) := by
    show d.turn (ρ * x) (ρ * y) - ddArg (mv u v) (mv v u (d.f (dilation ρ (realPt x)))) (mv v u (d.f (dilation ρ (realPt y)))) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul]; rfl
  rw [k5]; linarith

theorem lift_new : Lift H (localCoord (((trc u v ρ d).projected u).chart u)) ((trc u v ρ d).projected u).arg := by
  have hL := h.val.2.2.2.2
  have hc : ContinuousOn (fun z : ℂ => (ρ : ℂ) * z) H := by fun_prop
  refine ⟨(hL.1.comp hc fun z hz => N47_2FinLaw.dil_memH h.pos hz).congr fun z hz => h.arg_eq hz, fun z hz => ?_⟩
  have hz' := N47_2FinLaw.dil_memH h.pos hz
  have h1 := hL.2 _ hz'
  have e : deriv (localCoord (((trc u v ρ d).projected u).chart u)) z = ρ * deriv (localCoord ((d.projected v).chart v)) (ρ * z) := by
    rw [(Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hz) fun y hy => h.chart_pt (subset_closure hy)).deriv_eq]
    generalize localCoord ((d.projected v).chart v) = F at h1 ⊢
    have h2 : HasDerivAt F (deriv F (ρ * z)) (ρ * z) := by
      refine (differentiableAt_of_deriv_ne_zero h1.1).hasDerivAt
    have h3 : HasDerivAt (fun y : ℂ => (ρ : ℂ) * y) ρ z := by simpa using (hasDerivAt_id z).const_mul (ρ : ℂ)
    exact ((HasDerivAt.comp z h2 h3).deriv).trans (mul_comm _ _)
  rw [h.arg_eq hz, e]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 h.pos.ne') h1.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le, Complex.ofReal_mul, mul_assoc]
  exact congrArg _ h1.2

theorem inh (hK : 0 < K) : ((trc u v ρ d).projected u).inherits K w u := by
  have h1 : ∀ x : ℝ, ((trc u v ρ d).projected u).chart u (realPt x) = (d.projected v).chart v (realPt (ρ * x)) := fun x => by
    rw [h.chart (frontier_subset_closure (realPt_front x)), dil_real]
  have h2 : ((trc u v ρ d).projected u).b = dilS ρ (d.projected v).b := rfl
  have h3 := h.val.2.2.2.1
  generalize (trc u v ρ d).projected u = D at h1 h2 ⊢
  exact inh_dil hK h.pos h1 h2 h3

/-- **The field of the moved chart.** -/
theorem field (hi : InjOn (coverDisk v) (C.image (mv u v)).U) (g : HField) :
    d.coverField K v g = dilField (inv_pos.2 h.pos) ((trc u v ρ d).coverField K u g) := by
  have hm : ∀ z ∈ H, d.f (pt z) ∈ (C.image (mv u v)).U := fun z hz => h.strip'.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hF := conf_cover h.cmp.hv h.half' hi hm h.old_diff h.old_inj
  have hA : ContinuousOn (d.projected v).arg H := h.val.2.2.2.2.1
  refine (N47_2FinLaw.act_dil hF hA h.pos _).trans (congrArg _ (congrArg _ ?_))
  exact N14_1.pullAdd_congrOn (fun z hz => (h.chart_pt (subset_closure hz)).symm) (fun z hz => by
    show _ * _ = _ * _
    rw [h.arg_eq hz]) _

end Tr

end IGBlueprint.Lib.N49_5Fin
