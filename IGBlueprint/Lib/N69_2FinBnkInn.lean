import IGBlueprint.Lib.N69_2FinBnkRid
import IGBlueprint.Lib.N69_2FinStem

/-!
# Node 69.2, `BankStep`: the bank and the walk of a copy go on together at interior points

`inner_gen`: the step at an interior time from common arcs with listed rays (`N67_1Fin.inner_go`, for each profile). `mt_clock`: the clock of the walk of the copy in the cover.
`LowGood.mt_rides`: the image of the walk of a copy in the cover runs along listed rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (toO toO_cont toO_maps)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead)
open IGBlueprint.Lib.N67_1Fin (Pic Both both_of both_germ co_comp co_move co_move_neg pt_val near_half)

variable {K : ℝ} {w : Word} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S : Curve} {l : ℝ} {s : Side} {z : ℕ → ℂ} {g : HField} {E : Set (Word × (Stage × HField))} {t v : ℝ}

/-- A curve in the cover has, under the cover map, common arcs with a listed ray. -/
def RidC (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (g : HField) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  ∃ j, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g),
    Both (fun r => value (coverOut u (pt (value (X.run r))))) (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) t τ

/-- **The step at an interior time**, for each profile. -/
theorem inner_gen (hu : u ∈ H) (h : N65_4Fin.RayGood K w z g) {E F : Curve} (hE : E.Simple) (hF : F.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hh : E.run t ∈ half) (hm : Meet E F t v) (rE : RidC K w u z g s E t) (rF : RidC K w u z g s F v) : Ahead E F t v := by
  have hev : E.run t = F.run v := by obtain ⟨a, -, b, -, e⟩ := hm; exact (N59_1Fin.arc_run e).2
  have hhF : F.run v ∈ half := hev ▸ hh
  refine N59_1Fin.ahead_of_co hE hF ht hv hh hhF ?_
  set Ψ : ℂ → ℂ := fun ζ => value (coverOut u (pt ζ)) with hΨ
  have c1 : Co (neg fun r => Ψ (value (E.run r))) (neg fun r => Ψ (value (F.run r))) (-t) (-v) := co_comp Ψ (N59_1Fin.co_of_meet hE hF ht hv hm hh)
  obtain ⟨i, τ, hτ, b1⟩ := rE
  obtain ⟨j, τ', hτ', b2⟩ := rF
  have h1 := co_move_neg b1 b2 c1
  have h2 : Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ = Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g) τ' := by
    have := N67_1Fin.Co.pos h1
    simp only [neg, neg_neg] at this
    exact this.symm
  have c2 : Co (fun r => Ψ (value (E.run r))) (fun r => Ψ (value (F.run r))) t v := co_move b1.symm b2.symm (h.keep i j s τ hτ τ' hτ' h2 h1)
  have cval : ∀ {A : Curve} {r : ℝ}, A.run r ∈ half → ContinuousAt (fun r => value (A.run r)) r := fun {A r} h1 =>
    ContinuousAt.comp (f := A.run) (N4_5.continuousAt_value (by rw [← pt_val h1]; exact OnePoint.coe_ne_infty _)) (N17_2Window.continuous_run A).continuousAt
  obtain ⟨p, hp, e1⟩ := hh
  have hvp : value (E.run t) = p := by rw [← e1]; rfl
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (x := pt p) fun e0 => by
    rw [OnePoint.coe_injective e0] at hp; exact lt_irrefl (0:ℝ) hp
  have hcov : ContinuousAt (coverOut u) (pt p) := N59_2Fin.continuousAt_coverOut hu fun e0 => by
    rw [OnePoint.coe_injective e0] at hp; exact lt_irrefl (0:ℝ) hp
  have hO' : {ζ : ℂ | pt ζ ∈ O ∧ coverOut u (pt ζ) ∈ half} ∈ 𝓝 (value (E.run t)) := by
    rw [hvp]
    exact inter_mem (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO) ((ContinuousAt.comp (f := fun ζ : ℂ => pt ζ) hcov
      OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (N36_2Fin.isOpen_half.mem_nhds (N67_1Fin.cover_half hu ⟨p, hp, rfl⟩)))
  refine N67_1Fin.co_lift (Ψ := Ψ) (cval ⟨p, hp, e1⟩) (cval hhF) (by show value _ = value _; rw [hev]) hO' (fun a ha b hb e2 => ?_) c2
  have e3 : coverOut u (pt a) = coverOut u (pt b) := by rw [← pt_val ha.2, ← pt_val hb.2]; exact congrArg pt e2
  exact OnePoint.coe_injective (hi ha.1 hb.1 e3)

/-- A ridden bank is ridden in the cover. -/
theorem bank_rid {Z : Curve} {φ : ℝ → ℝ} (p : Pic (coverOut u) Z φ) (hs : StrictMonoOn φ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : Z.run t ∈ half)
    (h : N65_4Fin.Rides K w z s g (Z.map (coverOut u)) (φ t)) : RidC K w u z g s Z t := by
  obtain ⟨j, τ, hτ, b⟩ := h
  exact ⟨j, τ, hτ, (N67_1Fin.both_pic p hs ht hh).trans (both_germ b)⟩

/-- **The clock of the walk of a copy in the cover.** -/
theorem mt_clock (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (h : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)) (s : Side) :
    ∃ κ, Pic (outF a i Ψ) (wlkV K a i s) κ ∧ StrictMonoOn κ (Icc 0 1) := by
  have hF := outF_strip (gap_ne (i := i) hS.slit.mid) hU
  obtain ⟨-, -, -, -, h5, h6⟩ := mt_facts (Ψ := Ψ) hS hU h s
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinj : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, outF a i Ψ ((wlkV K a i s).run x) = outF a i Ψ ((wlkV K a i s).run y) → x = y := fun x hx y hy e =>
    h6 hx hy (hF.2 (h5 (mem_image_of_mem _ hx)) (h5 (mem_image_of_mem _ hy)) e)
  obtain ⟨κ, p⟩ := N67_1Fin.exists_pic (hF.1.1.2.mono h5) I0 I1 fun e => zero_ne_one (hinj 0 I0 1 I1 e)
  refine ⟨κ, p, fun x hx y hy hxy => (p.mono hx hy hxy.le).lt_of_ne fun e => hxy.ne (hinj x hx y hy ?_)⟩
  rw [← p.run x hx, ← p.run y hy, e]

/-- **The walk of a copy is ridden in the cover.** -/
theorem LowGood.mt_rides (h : LowGood E K w z a g) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hu : u ∈ H) (hi : i ≤ a.index.natAbs) {κ : ℝ → ℝ}
    (p : Pic (outF a i Ψ) (wlkV K a i s) κ) (hs : StrictMonoOn κ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : (mtV K a i Ψ s).run (κ t) ∈ half)
    (hex : ∀ y : ℝ, (wlkV K a i s).run t = realPt y → ¬ (i = 0 ∧ s = .right ∧ 0 < y)) : RidC K w u z g s (mtV K a i Ψ s) (κ t) := by
  have htI := Ioo_subset_Icc_self ht
  have hcl : ∀ x ∈ Icc (0 : ℝ) 1, (wlkV K a i s).run x ∈ closure half := fun x hx => (h.chord hi s).2.2 (mem_image_of_mem _ hx)
  have hrun : ∀ x ∈ Icc (0 : ℝ) 1, coverOut u ((mtV K a i Ψ s).run (κ x)) = toO a i ((wlkV K a i s).run x) := fun x hx => by
    rw [show (mtV K a i Ψ s).run (κ x) = outF a i Ψ ((wlkV K a i s).run x) from p.run x hx]; exact mt_out hS hU (hcl x hx)
  have hin : toO a i ((wlkV K a i s).run t) ∈ half := hrun t htI ▸ N67_1Fin.cover_half hu hh
  obtain ⟨j, τ, hτ, b⟩ := h.germ_all hi ht hin hex
  refine ⟨j, τ, hτ, Both.trans (Both.symm ?_) (both_germ b)⟩
  have hc : ContinuousAt (fun x => (mtV K a i Ψ s).run (κ x)) t :=
    ContinuousAt.comp (f := κ) (N17_2Window.continuous_run _).continuousAt (p.cts.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hN : {x | (mtV K a i Ψ s).run (κ x) ∈ half} ∩ Icc 0 1 ∈ 𝓝 t := inter_mem (hc.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hh)) (Icc_mem_nhds ht.1 ht.2)
  refine both_of hN (p.cts.mono inter_subset_right) (hs.mono inter_subset_right) fun x hx => ?_
  show value (coverOut u (pt (value ((mtV K a i Ψ s).run (κ x))))) = _
  rw [pt_val hx.1, hrun x hx.2]

end IGBlueprint.Lib.N69_2Fin
