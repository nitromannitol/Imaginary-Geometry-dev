import IGBlueprint.Lib.N64_2FinSlA
import IGBlueprint.Lib.N47_2FinLawFit

/-!
# Node 64.2: the cells of the two walks without a slit
The cells and the disks of the band (the proofs of `Lib/N47_2FinLawFit.lean` for `Stq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps} {D : Chamber} {w : Word}

namespace Stq

variable (h : Stq d u f q Z Y l)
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
  obtain ⟨i, hi, c, hc, z, hz, e⟩ := hG.ex h.ent j hB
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

end Stq

end IGBlueprint.Lib.N64_2Fin
