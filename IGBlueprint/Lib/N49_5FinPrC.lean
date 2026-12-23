import IGBlueprint.Lib.N49_5FinPrL
import IGBlueprint.Lib.N49_5FinPrI
import IGBlueprint.Lib.N49_5FinLnk
import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 49.5, `ProdStep`: the chart of a cell goes from a near target to the fixed one

`trc u v ρ d`: the chart `d` of a cell over the target `v`, moved to the target `u` and dilated. `Tr`: the data. `Tr.chart`: the chart. `Tr.pair`: the lift
of its secants. `Tr.arg_eq`: the angle of the projected chart is the old one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

variable {K : ℝ} {w : Word} {u v : ℂ} {η ρ : ℝ} {Z Z' : BankPair} {C : Chamber} {d : RoundCell}

/-- The chart of a cell, moved to the target `u` and dilated. -/
def trc (u v : ℂ) (ρ : ℝ) (d : RoundCell) : RoundCell :=
  ⟨mv v u ∘ (d.f ∘ dilation ρ), fun z w => d.turn (ρ * z) (ρ * w) - ddArg (mv u v) (mv v u (d.f (pt (ρ * z)))) (mv v u (d.f (pt (ρ * w)))),
    dilS ρ d.b⟩

/-- A chart of the cell over the near target. -/
structure Tr (K : ℝ) (w : Word) (u v : ℂ) (η ρ : ℝ) (Z Z' : BankPair) (C : Chamber) (d : RoundCell) : Prop where
  cmp : Cmp u v η
  back : Near v u (η / 2)
  disk : C ∈ Z.disks
  walk : ∀ s, (Z s).Simple ∧ (Z s).finish = pole
  half : C.U ⊆ half
  reg : closure C.U ⊆ Reg (2 * η)
  arcs : ∀ s, (Z.across C s).map (mv u v) = Z'.across (C.image (mv u v)) s
  val : d.coverValid K w v Z' (C.image (mv u v))
  pos : 0 < ρ

namespace Tr

variable (h : Tr K w u v η ρ Z Z' C d)
include h

theorem hη : 0 < η := h.cmp.near.1

theorem reg' : closure C.U ⊆ Reg η := h.reg.trans (reg_mono (by linarith [h.hη]))

theorem so {z : ℂ} (hz : pt z ∈ C.U) : z ∈ So η := by
  obtain ⟨y, hy, e⟩ := h.half hz
  obtain rfl := OnePoint.coe_injective e
  have := (h.reg (subset_closure hz)).2.2
  exact ⟨hy, by linarith [h.hη]⟩

theorem inv {x : Sph} (hx : x ∈ closure C.U) : mv v u (mv u v x) = x := mv_inv h.cmp.hu h.cmp.hv h.cmp.near (h.reg' hx)

theorem cont : ContinuousOn (mv u v) (closure C.U) := (mv_cont h.cmp.hu h.cmp.near).mono h.reg'

theorem inj : InjOn (mv u v) (closure C.U) := (mv_inj h.cmp.hu h.cmp.hv h.cmp.near).mono h.reg'

theorem strip' : StripChart d.f (C.image (mv u v)).U (mv u v C.leave) (mv u v C.enter) := h.val.1.1

theorem close : closure (C.image (mv u v)).U = mv u v '' closure C.U :=
  (image_closure_of_isCompact isClosed_closure.isCompact h.cont).symm

theorem back_reg : closure (C.image (mv u v)).U ⊆ Reg (η / 2) := by
  rw [h.close]; rintro _ ⟨x, hx, rfl⟩; exact mv_reg h.cmp.hu h.cmp.hv h.cmp.near (h.reg' hx)

theorem back_inv {y : Sph} (hy : y ∈ closure (C.image (mv u v)).U) : mv u v (mv v u y) = y := by
  rw [h.close] at hy; obtain ⟨x, hx, rfl⟩ := hy; rw [h.inv hx]

theorem back_mem {y : Sph} (hy : y ∈ closure (C.image (mv u v)).U) : mv v u y ∈ closure C.U := by
  rw [h.close] at hy; obtain ⟨x, hx, rfl⟩ := hy; rw [h.inv hx]; exact hx

theorem half' : (C.image (mv u v)).U ⊆ IGBlueprint.half := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mv_half h.cmp.hu h.cmp.hv h.cmp.near (h.reg' (subset_closure hx))).2 (h.half hx)

theorem strip : StripChart (trc u v ρ d).f C.U C.leave C.enter := by
  have hle : C.leave ∈ closure C.U := by
    obtain ⟨-, -, -, k, hk, -⟩ := h.disk
    rw [(N38_1Fin.frontier_strip hk).2.1]; exact ⟨pt 0, N17_2Chart.pt_zero_mem, hk.1.2.1⟩
  have hen : C.enter ∈ closure C.U := by
    obtain ⟨-, -, -, k, hk, -⟩ := h.disk
    rw [(N38_1Fin.frontier_strip hk).2.1]; exact ⟨pole, N17_2Chart.pole_mem, hk.1.2.2⟩
  have h1 := strip_after (Φ := mv v u) h.strip' (fun hp => N17_2Comp.pole_not_mem_half (h.half' hp)) ((mv_cont h.cmp.hv h.back).mono h.back_reg)
    ((mv_inj h.cmp.hv h.cmp.hu h.back).mono h.back_reg) fun z hz => by
      obtain ⟨y, hy, e⟩ := h.half' hz
      obtain rfl := OnePoint.coe_injective e
      exact mv_diff h.cmp.hv h.cmp.hu h.back (h.back_reg (subset_closure hz)) hy
  have e : mv v u '' (C.image (mv u v)).U = C.U := by
    show mv v u '' (mv u v '' C.U) = C.U
    rw [image_image]
    exact (image_congr fun x hx => h.inv (subset_closure hx)).trans (image_id' _)
  rw [e, h.inv hle, h.inv hen] at h1
  exact N47_2FinLaw.strip_dil h1 h.pos

theorem dmem {x : Sph} (hx : x ∈ closure IGBlueprint.half) : d.f (dilation ρ x) ∈ closure (C.image (mv u v)).U := by
  rw [(N38_1Fin.frontier_strip h.strip').2.1]; exact ⟨_, N47_2FinLaw.dil_half h.pos hx, rfl⟩

theorem lift_back {x : Sph} (hx : x ∈ closure IGBlueprint.half) : mv u v ((trc u v ρ d).f x) = d.f (dilation ρ x) := h.back_inv (h.dmem hx)

theorem fmem {x : Sph} (hx : x ∈ closure IGBlueprint.half) : (trc u v ρ d).f x ∈ closure C.U := h.back_mem (h.dmem hx)

theorem fits : Z.fits C (trc u v ρ d).f := by
  refine ⟨h.strip, fun s => ?_⟩
  have h1 := h.val.1.2 s
  have hsub : (Z.across C s).trace ⊆ closure C.U := by
    have h0 : (Z.across C s).trace ⊆ closure (Z.across C s).openTrace := by
      show (Z.across C s).run '' Icc 0 1 ⊆ closure ((Z.across C s).run '' Ioo 0 1)
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      exact (N17_2Window.continuous_run _).continuousOn.image_closure
    exact h0.trans (closure_minimal ((across_open h.disk).trans frontier_subset_closure) isClosed_closure)
  obtain ⟨σ, hσ⟩ := exists_seen (h.cont.mono hsub) (h.inj.mono hsub)
  have h2 := hσ.openTrace
  rw [h.arcs s, ← h1] at h2
  have h3 : bank (trc u v ρ d).f s = mv v u '' bank d.f s := by
    show bank ((mv v u ∘ d.f) ∘ dilation ρ) s = _
    rw [N57_2Fin.bank_dil_eq h.pos]; exact image_comp _ _ _
  rw [h3, h2, image_image]
  exact (image_congr fun x hx => h.inv (hsub (open_sub _ hx))).trans (image_id' _)

/-! ### In the plane -/

/-- The chart in the plane. -/
theorem fin {z : ℂ} (hz : z ∈ closure H) : (trc u v ρ d).f (pt z) ≠ pole := by
  have hF := h.fits
  rcases (N47_2FinLaw.cl_iff.1 hz).lt_or_eq with h1 | h1
  · have h2 : (trc u v ρ d).f (pt z) ∈ C.U := hF.1.1.1.1.2.2.1.mapsTo ⟨z, h1, rfl⟩
    exact fun e => N17_2Comp.pole_not_mem_half (h.half (e ▸ h2))
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1.symm)
    rw [e]
    have key : ∀ s : Side, ∀ t ∈ Ico (0 : ℝ) 1, (Z s).run t ≠ pole := fun s t ht e =>
      ht.2.ne ((h.walk s).1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (h.walk s).2.symm))
    by_cases h0 : z.re = 0
    · rw [h0]
      have h2 : (trc u v ρ d).f (pt ((0 : ℝ) : ℂ)) = C.leave := by rw [Complex.ofReal_zero]; exact hF.1.1.2.1
      obtain ⟨l, hl, e, he, hle, h3, -⟩ := edge_times (h.walk .left).1 h.disk
      rw [h2, ← h3]; exact key _ _ ⟨hl.1, hle.trans_le he.2⟩
    · obtain ⟨s, hs⟩ : ∃ s : Side, z.re ∈ s.ray := N9_3Fin.sign_pos_or h0
      have h2 : (trc u v ρ d).f (pt (z.re : ℂ)) ∈ (Z.across C s).openTrace := by rw [← hF.2 s]; exact ⟨_, ⟨_, hs, rfl⟩, rfl⟩
      obtain ⟨l, hl, e, he, hle, -, -, h3⟩ := edge_times (h.walk s).1 h.disk
      rw [h3] at h2
      obtain ⟨t, ht, e2⟩ := h2
      rw [← e2]; exact key _ _ ⟨hl.1.trans ht.1.le, ht.2.trans_le he.2⟩

theorem ptg {z : ℂ} (hz : z ∈ closure H) : pt (localCoord (trc u v ρ d).f z) = (trc u v ρ d).f (pt z) := by
  obtain ⟨y, e⟩ := OnePoint.ne_infty_iff_exists.1 (h.fin hz)
  show pt (value ((trc u v ρ d).f (pt z))) = _
  rw [← e]; exact congrArg pt (N59_2Fin.value_pt y)

theorem greg {z : ℂ} (hz : z ∈ closure H) : pt (localCoord (trc u v ρ d).f z) ∈ Reg η := by
  rw [h.ptg hz]; exact h.reg' (h.fmem (N47_2FinLaw.pt_cl hz))

theorem gso {z : ℂ} (hz : z ∈ H) : localCoord (trc u v ρ d).f z ∈ So η :=
  h.so (by rw [h.ptg (subset_closure hz)]; exact h.fits.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)

/-- The old chart, over the new one. -/
theorem gm_eq {z : ℂ} (hz : z ∈ closure H) : gm u v (localCoord (trc u v ρ d).f z) = localCoord d.f (ρ * z) := by
  show value (mv u v (pt (localCoord (trc u v ρ d).f z))) = value (d.f (dilation ρ (pt z)))
  rw [h.ptg hz, h.lift_back (N47_2FinLaw.pt_cl hz)]

theorem g_cont : ContinuousOn (localCoord (trc u v ρ d).f) (closure H) := fun z hz => by
  have h1 : ContinuousWithinAt (fun z : ℂ => (trc u v ρ d).f (pt z)) (closure H) z :=
    (h.fits.1.1.1.2 _ (N47_2FinLaw.pt_cl hz)).comp OnePoint.continuous_coe.continuousWithinAt fun y hy => N47_2FinLaw.pt_cl hy
  have h3 : ContinuousAt value ((trc u v ρ d).f (pt z)) := by
    rw [← h.ptg hz]; exact N59_2Fin.continuousAt_value
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => (trc u v ρ d).f (pt z)) h3 h1

theorem g_inj : InjOn (localCoord (trc u v ρ d).f) (closure H) := fun z hz y hy e => by
  have := congrArg pt e
  rw [h.ptg hz, h.ptg hy] at this
  exact OnePoint.coe_injective (h.fits.1.2 (N47_2FinLaw.pt_cl hz) (N47_2FinLaw.pt_cl hy) this)

theorem g_diff : DifferentiableOn ℂ (localCoord (trc u v ρ d).f) H := fun z hz =>
  (h.fits.1.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (h.fin (subset_closure hz))).differentiableWithinAt

theorem dd_g : ContinuousOn (fun p : ℂ × ℂ => ddArg (mv u v) (pt (localCoord (trc u v ρ d).f p.1)) (pt (localCoord (trc u v ρ d).f p.2)))
    {p | p.1 ∈ closure H ∧ p.2 ∈ closure H ∧ p.1 ≠ p.2} := by
  have h1 := h.g_cont
  have h2 : ∀ z ∈ closure H, pt (localCoord (trc u v ρ d).f z) ∈ Reg η := fun z hz => h.greg hz
  have h3 := h.g_inj
  generalize localCoord (trc u v ρ d).f = g at h1 h2 h3 ⊢
  have c1 : ContinuousOn (fun p : ℂ × ℂ => g p.1) {p | p.1 ∈ closure H ∧ p.2 ∈ closure H ∧ p.1 ≠ p.2} :=
    ContinuousOn.comp (g := g) (f := Prod.fst) h1 continuousOn_fst fun p hp => hp.1
  have c2 : ContinuousOn (fun p : ℂ × ℂ => g p.2) {p | p.1 ∈ closure H ∧ p.2 ∈ closure H ∧ p.1 ≠ p.2} :=
    ContinuousOn.comp (g := g) (f := Prod.snd) h1 continuousOn_snd fun p hp => hp.2.1
  exact ContinuousOn.comp (g := fun p : ℂ × ℂ => ddArg (mv u v) (pt p.1) (pt p.2)) (f := fun p : ℂ × ℂ => (g p.1, g p.2)) h.cmp.dd_cont
    (c1.prodMk c2) fun p hp => ⟨h2 _ hp.1, h2 _ hp.2.1, fun e => hp.2.2 (h3 hp.1 hp.2.1 e)⟩

/-- **The lift of the secants.** -/
theorem pair : PairLift (closure H) (localCoord (trc u v ρ d).f) (trc u v ρ d).turn := by
  have h1 := N47_2FinLaw.pair_dil h.pos h.val.2.2.1.1 (g := fun z => localCoord d.f (ρ * z)) fun z _ => rfl
  have e : ∀ z ∈ closure H, ∀ w ∈ closure H, (trc u v ρ d).turn z w = d.turn (ρ * z) (ρ * w) -
      ddArg (mv u v) (pt (localCoord (trc u v ρ d).f z)) (pt (localCoord (trc u v ρ d).f w)) := fun z hz w hw => by rw [h.ptg hz, h.ptg hw]; rfl
  refine ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · exact (h1.1.sub h.dd_g).congr fun p hp => e _ hp.1 _ hp.2.1
  · rw [e z hz w hw]
    have hne : localCoord (trc u v ρ d).f z ≠ localCoord (trc u v ρ d).f w := fun e => hzw (h.g_inj hz hw e)
    have h2 := h.cmp.argOf (h.greg hz) (h.greg hw) hne
    have h3 := N27_1Fin.argOf_div (h1.2 z hz w hw hzw).1 h2 h2.1
    rw [h.gm_eq hz, h.gm_eq hw] at h3
    have h4 : localCoord d.f (ρ * w) - localCoord d.f (ρ * z) ≠ 0 := fun e4 => by
      have := (h1.2 z hz w hw hzw).1.1
      simp only at this
      rw [e4, zero_div] at this; exact this rfl
    have h5 : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
    have h6 : localCoord (trc u v ρ d).f w - localCoord (trc u v ρ d).f z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    convert h3 using 1
    simp only
    generalize localCoord d.f (ρ * w) - localCoord d.f (ρ * z) = a at h4
    generalize localCoord (trc u v ρ d).f w - localCoord (trc u v ρ d).f z = c at h6
    field_simp
  · have h2 : d.turn (ρ * z) (ρ * w) = d.turn (ρ * w) (ρ * z) := (h1.2 z hz w hw hzw).2
    rw [e z hz w hw, e w hw z hz, h2, ddArg_symm]

theorem pairH : PairLift H (localCoord (trc u v ρ d).f) (trc u v ρ d).turn := N27_3Fin.pairLift_mono h.pair subset_closure

theorem arg_lim : Lift H (localCoord (trc u v ρ d).f) (trc u v ρ d).arg ∧
    ∀ z ∈ H, Tendsto ((trc u v ρ d).turn z) (𝓝[≠] z) (𝓝 ((trc u v ρ d).arg z)) :=
  N57_2Fin.turn_arg h.g_diff (h.g_inj.mono subset_closure) h.pairH

/-- The old chart in the plane. -/
theorem old_diff : DifferentiableOn ℂ (localCoord d.f) H := fun z hz =>
  (h.strip'.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => N17_2Comp.pole_not_mem_half
    (h.half' (e ▸ h.strip'.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩ : pole ∈ (C.image (mv u v)).U))).differentiableWithinAt

theorem old_inj : InjOn (localCoord d.f) H := fun z hz y hy e => by
  by_contra hne
  have := (h.val.2.2.1.1.2 z (subset_closure hz) y (subset_closure hy) hne).1.1
  rw [show localCoord d.f y - localCoord d.f z = 0 from sub_eq_zero.2 e.symm, zero_div] at this
  exact this rfl

theorem old_lim {z : ℂ} (hz : z ∈ H) : Tendsto (d.turn z) (𝓝[≠] z) (𝓝 (d.arg z)) :=
  (N57_2Fin.turn_arg h.old_diff h.old_inj (N27_3Fin.pairLift_mono h.val.2.2.1.1 subset_closure)).2 z hz

/-- **The angle of the new chart.** -/
theorem arg_new {z : ℂ} (hz : z ∈ H) : (trc u v ρ d).arg z = d.arg (ρ * z) - (deriv (gm u v) (localCoord (trc u v ρ d).f z)).arg := by
  have hz' := N47_2FinLaw.dil_memH h.pos hz
  have hρ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  refine tendsto_nhds_unique ((h.arg_lim).2 z hz) ?_
  have t1 : Tendsto (fun w : ℂ => (ρ : ℂ) * w) (𝓝[≠] z) (𝓝[≠] (ρ * z)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw using fun e => hw (mul_left_cancel₀ hρ e)⟩
  have hgc : ContinuousAt (localCoord (trc u v ρ d).f) z := (h.g_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt
  have hnH : ∀ᶠ w in 𝓝[≠] z, w ∈ H ∧ w ≠ z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hz)] with w a b using ⟨b, a⟩
  have t2 : Tendsto (localCoord (trc u v ρ d).f) (𝓝[≠] z) (𝓝[≠] (localCoord (trc u v ρ d).f z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hgc.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [hnH] with w hw using fun e => hw.2 (h.g_inj (subset_closure hw.1) (subset_closure hz) e)⟩
  refine (((h.old_lim hz').comp t1).sub ((h.cmp.dd_lim (h.gso hz)).2.comp t2)).congr' ?_
  filter_upwards [hnH] with w hw
  show d.turn (ρ * z) (ρ * w) - ddArg (mv u v) (pt (localCoord (trc u v ρ d).f z)) (pt (localCoord (trc u v ρ d).f w)) = _
  rw [h.ptg (subset_closure hz), h.ptg (subset_closure hw.1)]; rfl

end Tr

end IGBlueprint.Lib.N49_5Fin
