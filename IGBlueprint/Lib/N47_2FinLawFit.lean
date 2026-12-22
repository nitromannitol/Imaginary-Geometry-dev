import IGBlueprint.Lib.N47_2FinLawRou
import IGBlueprint.Lib.N47_2FinLawMak
import IGBlueprint.Lib.N47_2FinLawKer
import IGBlueprint.Lib.N47_2FinBan
import IGBlueprint.Lib.N47_2FinEdgReg
import IGBlueprint.Lib.N15_6Q

/-!
# Node 47.2, step `LawStep`: the cells of the slit and the disks of the band

`cham_eq`: the chamber of a code is the gap with the same open set. `into`: a walk enters the open half-plane. `cell_fits`: the chart of a
cell in the disc has the banks on the right sides. `cell_unit`: one dilation puts the first point of the list on the unit circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps} {D : Chamber} {L₁ R₁ c₀ : Curve}

theorem dense_plane : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)

/-- **The chamber of a code is the gap around its point.** -/
theorem cham_eq (hf : frontierOrder L₁ R₁ c₀) (hc : Rel K p L₁ R₁ n c) (hD : D.gap L₁ R₁) (hn : pt (planeList n) ∈ D.U) : c.cham = D := by
  obtain ⟨z₀, hz₀, e₀⟩ := hc.base
  have hG := hc.geom
  have hD' := hD
  obtain ⟨⟨f₀, hf₀⟩, ⟨V, hV, hU⟩, hpL, hpR, -, -⟩ := hD'
  have hne : D.leave ≠ D.enter := (strip_ne hf₀).symm
  have hVn : c.f z₀ ∈ V := by
    rw [hU] at hn; obtain ⟨w, hw, e⟩ := hn
    rw [e₀, ← OnePoint.coe_injective e]; exact hw
  have hVe : c.f '' H = V := by
    obtain ⟨z, -, -, -, rfl⟩ := hV
    rw [hG.comp hz₀, connectedComponentIn_eq hVn]
  have hU' : pt '' (c.f '' H) = D.U := by rw [hVe, hU]
  have hs := hG.strip
  have hfs := N38_1Fin.frontier_strip hs
  have h0 : c.sp (pt 0) ∈ frontier D.U := by
    rw [← hU', hfs.1]; exact ⟨pt 0, N7_3Fin.realPt_zero ▸ realPt_front 0, rfl⟩
  have h1 : c.sp pole ∈ frontier D.U := by
    rw [← hU', hfs.1]; exact ⟨pole, N17_2Far.pole_mem_frontier, rfl⟩
  have h01 : c.sp (pt 0) ≠ c.sp pole := fun e =>
    OnePoint.coe_ne_infty (0 : ℂ) (hc.inj N17_2Chart.pt_zero_mem N17_2Chart.pole_mem e)
  have c0 := gap_contact hf hD hne h0 hc.ord.1.1 hc.ord.2.1
  have c1 := gap_contact hf hD hne h1 hc.far.1 hc.far.2
  have key : c.sp (pt 0) = D.leave ∧ c.sp pole = D.enter := by
    rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1
    · exact absurd (c0.trans c1.symm) h01
    · exact ⟨c0, c1⟩
    · have h2 := hc.ord.1
      rw [c0, c1] at h2
      exact absurd (prec_eq hpL h2) hne
    · exact absurd (c0.trans c1.symm) h01
  show (⟨pt '' (c.f '' H), c.sp pole, c.sp (pt 0)⟩ : Chamber) = D
  rw [hU', key.1, key.2]

/-- The first point of the list in an open set. -/
theorem first_mem {U : Region} (hU : IsOpen U) (hn : U.Nonempty) (hp : pole ∉ U) : pt (planeList (sInf {i | pt (planeList i) ∈ U})) ∈ U := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨z, rfl⟩ : ∃ z, pt z = x := ⟨_, pt_value fun e => hp (e ▸ hx)⟩
  obtain ⟨i, hi⟩ := dense_plane.exists_mem_open (hU.preimage OnePoint.continuous_coe) ⟨z, hx⟩
  exact Nat.sInf_mem (s := {i | pt (planeList i) ∈ U}) ⟨i, hi⟩

theorem strip_congr {F G : SphereMap} {U : Region} {x y : Sph} (hf : StripChart F U x y) (e : EqOn G F (closure half)) :
    StripChart G U x y := by
  obtain ⟨⟨⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩, hx, hy⟩, hinj⟩ := hf
  refine ⟨⟨⟨⟨hRh, hRU, hbij.congr (e.mono subset_closure).symm, hcont.congr (e.mono subset_closure), fun z hz hne => ?_⟩, hcl.congr e⟩,
    (e N17_2Chart.pt_zero_mem).trans hx, (e N17_2Chart.pole_mem).trans hy⟩, hinj.congr e.symm⟩
  rw [e (subset_closure hz)] at hne
  refine (hdiff z hz hne).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_H.mem_nhds (N4_5.mem_H_of_pt hz)] with w hw
  exact congrArg value (e (subset_closure ⟨w, hw, rfl⟩))

theorem strip_dil {F : SphereMap} {U : Region} {x y : Sph} (hf : StripChart F U x y) (hρ : 0 < ρ) : StripChart (F ∘ dilation ρ) U x y :=
  strip_congr (N15_6P.stripChart_cut hf hρ) N15_6P.eqOn_cut.symm

namespace Stp

variable (h : Stp d u f q Z Y l)
include h

theorem pre : Pre Z (gaps Z) Y := band_pre h.ord h.y0 h.y1

theorem disks : Z.disks = gaps Z := disks_eq h.pre

theorem closed_seen : Z.closed ⊆ N42_1Fin.Seen f q := closed_eq h.pre ▸ band_seen h.ord h.off

theorem closed_half : Z.closed ⊆ closure half := fun x hx => by
  rcases h.closed_seen hx with h | rfl | rfl | ⟨s, t, -, rfl, -⟩
  exacts [subset_closure h, N17_2Chart.pole_mem, N17_2Chart.pt_zero_mem, N47_2Fin.real_cl t]

/-- **The chart in the disc is an embedding of the band.** -/
theorem emb : Emb (d.place u ∘ f) Z (gaps Z) := by
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u h.u h.e h.e0
  have hPs := strip_place h.u h.e h.e0
  have hg := h.geo
  refine ⟨(hPc.comp hg.cont hg.maps).mono h.closed_half, fun x hx y hy e => ?_,
    fun C hC h => N17_2Comp.pole_not_mem_half ((gap_sub hC).1 h), fun C hC z hz => ?_⟩
  · exact hg.inj_seen (h.closed_seen hx) (h.closed_seen hy) (hPi (hg.maps (h.closed_half hx)) (hg.maps (h.closed_half hy)) e)
  · obtain ⟨w, hw, e⟩ := (gap_sub hC).1 hz
    obtain rfl : w = z := OnePoint.coe_injective e
    have h1 := hg.pt_coord hw
    have h2 : ∀ v ∈ H, d.place u (pt (localCoord f v)) ≠ pole := fun v hv e1 => by
      have := hPb.mapsTo (show pt (localCoord f v) ∈ half from ⟨_, (hg.pt_coord hv).1, rfl⟩)
      rw [e1] at this
      obtain ⟨_, -, e2⟩ := this
      exact OnePoint.coe_ne_infty _ e2
    refine ⟨by show d.place u (f (pt w)) ≠ pole; rw [h1.2]; exact h2 w hw, ?_⟩
    have h3 : DifferentiableAt ℂ (localCoord (d.place u) ∘ localCoord f) w :=
      (hPs.1.1.1.2.2.2.2 _ ⟨_, h1.1, rfl⟩ (h2 w hw)).comp w (h.hol.differentiableAt (N1_1.isOpen_H.mem_nhds hw))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hw] with v hv
    show value (d.place u (f (pt v))) = value (d.place u (pt (localCoord f v)))
    rw [(hg.pt_coord hv).2]

/-- **A walk enters the open half-plane.** -/
theorem into : Into (Z .left) (Z .right) := by
  obtain ⟨hs, hh⟩ := h.half_walk .left
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hs hh
  refine Or.inl ?_
  have hcf : ContinuousOn f (Z .left).trace := h.geo.cont.mono hh.2.2
  have h1 : ContinuousOn (fun r => f ((Z .left).run r)) (Icc 0 1) :=
    hcf.comp (N1_2.continuousOn_run _) fun r hr => run_mem _ hr
  have h0 : f ((Z .left).run 0) ∈ half := by
    show f (Z .left).start ∈ half
    rw [hh.1, h.geo.tip]; exact h.tip
  have h2 : ∀ᶠ r in 𝓝[Icc 0 1] (0 : ℝ), f ((Z .left).run r) ∈ half :=
    (h1 0 ⟨le_rfl, zero_le_one⟩).eventually_mem (N17_2Far.isOpen_half.mem_nhds h0)
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), f ((Z .left).run r) ∈ half ∧ r ∈ Ioo (0 : ℝ) 1 := by
    have h4 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact (h2.filter_mono h4).and (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨r, hr, hr1⟩ := h3.exists
  refine ⟨r, hr1, ?_⟩
  have hr2 : r ∈ Ico (0 : ℝ) 1 := ⟨hr1.1.le, hr1.2⟩
  rw [← pt_vl hs hh hr2] at hr ⊢
  rcases (p1.up r hr2).lt_or_eq with h5 | h5
  · exact ⟨_, h5, rfl⟩
  · exfalso
    have e : vl (Z .left) r = ((vl (Z .left) r).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h5.symm)
    have hne : (vl (Z .left) r).re ≠ 0 := fun h6 => by
      have h7 : vl (Z .left) r = vl (Z .left) 0 := by rw [p2, e, h6, Complex.ofReal_zero]
      exact hr1.1.ne' (p1.inj hr2 ⟨le_rfl, zero_lt_one⟩ h7)
    rw [e] at hr
    refine h.off .left _ hne ?_ (real_img h.geo hne hr)
    show pt _ ∈ _
    rw [← e, pt_vl hs hh hr2]; exact run_mem _ (Ico_subset_Icc_self hr2)

/-- **A disk has a code.** -/
theorem exists_rel {ν : MeasureTheory.Measure HField} (hG : GoodAt K p (Z .left) (Z .right) ν) (hD : D ∈ gaps Z) :
    pt (planeList (sInf {i | pt (planeList i) ∈ D.U})) ∈ D.U ∧
    Btw (Z .left) (Z .right) (sInf {i | pt (planeList i) ∈ D.U}) ∧
      ∃ c, Rel K p (Z .left) (Z .right) (sInf {i | pt (planeList i) ∈ D.U}) c ∧ c.cham = D := by
  have hD' := hD
  obtain ⟨⟨f₀, hf₀⟩, ⟨V, hV, hU⟩, -⟩ := hD'
  have hDo : IsOpen D.U := hf₀.1.1.1.2.1.1
  have hDn : D.U.Nonempty := hf₀.1.1.1.2.1.2.nonempty
  have hm := first_mem hDo hDn fun h1 => N17_2Comp.pole_not_mem_half ((gap_sub hD).1 h1)
  set j := sInf {i | pt (planeList i) ∈ D.U} with hj
  have hB : Btw (Z .left) (Z .right) j := ⟨V, hV, by
    rw [hU] at hm; obtain ⟨w, hw, e⟩ := hm
    rw [← OnePoint.coe_injective e]; exact hw⟩
  obtain ⟨i, hi, c, hc, z, hz, e⟩ := hG.ex h.into j hB
  have h1 : ∀ m, planeList m ∈ c.f '' H → pt (planeList m) ∈ D.U := fun m ⟨w, hw, e1⟩ => by
    obtain ⟨V', hV', h2⟩ := hB
    have e2 : c.f '' H = V := by
      have h3 : planeList j ∈ V := by
        rw [hU] at hm; obtain ⟨w, hw, e⟩ := hm
        rw [← OnePoint.coe_injective e]; exact hw
      obtain ⟨z', -, -, -, rfl⟩ := hV
      rw [hc.geom.comp hz, e, connectedComponentIn_eq h3]
    rw [hU, ← e1]; exact ⟨_, e2 ▸ mem_image_of_mem _ hw, rfl⟩
  have h2 : i = j := le_antisymm hi (Nat.sInf_le (h1 i hc.base))
  subst h2
  exact ⟨hm, hB, c, hc, cham_eq h.ord hc hD hm⟩

/-- **The chart of a cell in the disc.** -/
theorem cell_strip (hc : Rel K p (Z .left) (Z .right) n c) (hD : c.cham ∈ gaps Z) (hρ : 0 < ρ) :
    StripChart (cellAt d u f L c ρ b).f (c.cham.image (d.place u ∘ f)).U (c.cham.image (d.place u ∘ f)).leave
      (c.cham.image (d.place u ∘ f)).enter := by
  have hs : StripChart (c.sp ∘ dilation ρ) c.cham.U c.cham.leave c.cham.enter := strip_dil hc.geom.strip hρ
  have hE := h.emb
  have hcl : closure c.cham.U ⊆ Z.closed := disk_closed (h.disks ▸ hD)
  exact strip_after hs (hE.off _ hD) (hE.cont.mono hcl) (hE.inj.mono hcl) (hE.conf _ hD)

/-- **The banks of a cell in the disc.** -/
theorem cell_fits (hc : Rel K p (Z .left) (Z .right) n c) (hD : c.cham ∈ gaps Z) (hρ : 0 < ρ) :
    (Z.projected (d.place u ∘ f)).fits (c.cham.image (d.place u ∘ f)) (cellAt d u f L c ρ b).f := by
  have hs := h.cell_strip (L := L) (b := b) hc hD hρ
  obtain ⟨-, -, -, f₁, h1, h2⟩ := (pre_map h.pre h.emb).fit (mem_image_of_mem (fun C : Chamber => C.image (d.place u ∘ f)) hD)
  have hp : pole ∉ (c.cham.image (d.place u ∘ f)).U := by
    rintro ⟨x, hx, e⟩
    obtain ⟨z, hz, rfl⟩ := (gap_sub hD).1 hx
    exact (h.emb.conf _ hD z hx).1 e
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique hp hs h1
  refine ⟨hs, fun s => ?_⟩
  rw [← h2 s]
  have h3 : ∀ x : ℝ, (cellAt d u f L c ρ b).f (realPt x) = f₁ (realPt (a * x)) := fun x => by
    rw [he (N47_2Fin.real_cl x)]; exact congrArg f₁ (N17_1Fin.dilation_real a x)
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨realPt (a * x), ⟨a * x, ?_, rfl⟩, (h3 x).symm⟩
    have hx' : 0 < s.sign * x := hx
    show 0 < s.sign * (a * x)
    rw [mul_left_comm]; exact mul_pos ha hx'
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨realPt (x / a), ⟨x / a, ?_, rfl⟩, by rw [h3, mul_div_cancel₀ _ ha.ne']⟩
    have hx' : 0 < s.sign * x := hx
    show 0 < s.sign * (x / a)
    rw [← mul_div_assoc]; exact div_pos hx' ha

/-- **One dilation puts the first point of the list on the unit circle.** -/
theorem cell_unit (hc : Rel K p (Z .left) (Z .right) n c) (hD : c.cham ∈ gaps Z) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ L b, ∃ z ∈ H, ‖z‖ = 1 ∧
    (cellAt d u f L c ρ b).f (pt z) = pt (planeList (sInf {i | pt (planeList i) ∈ (c.cham.image (d.place u ∘ f)).U})) := by
  have hs := h.cell_strip (L := fun _ _ => 0) (b := ⟨fun _ => 0, ∅⟩) hc hD zero_lt_one
  have hp : pole ∉ (c.cham.image (d.place u ∘ f)).U := by
    rintro ⟨x, hx, e⟩
    obtain ⟨z, hz, rfl⟩ := (gap_sub hD).1 hx
    exact (h.emb.conf _ hD z hx).1 e
  obtain ⟨_, ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩, e⟩ := first_mem hs.1.1.1.2.1.1 hs.1.1.1.2.1.2.nonempty hp
  have h0 : z₀ ≠ 0 := by rintro rfl; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hz₀)
  have hρ : 0 < ‖z₀‖ := norm_pos_iff.2 h0
  refine ⟨‖z₀‖, hρ, fun L b => ⟨((‖z₀‖⁻¹ : ℝ) : ℂ) * z₀, dil_memH (inv_pos.2 hρ) hz₀, ?_, ?_⟩⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le, inv_mul_cancel₀ hρ.ne']
  · have h1 : ((‖z₀‖ : ℝ) : ℂ) * (((‖z₀‖⁻¹ : ℝ) : ℂ) * z₀) = z₀ := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]
    rw [← e]
    show (d.place u ∘ f) (c.sp (pt (((‖z₀‖ : ℝ) : ℂ) * (((‖z₀‖⁻¹ : ℝ) : ℂ) * z₀)))) = _
    rw [h1, hc.val _ (subset_closure hz₀)]

end Stp

end IGBlueprint.Lib.N47_2FinLaw
