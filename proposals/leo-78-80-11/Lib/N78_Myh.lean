import IGBlueprint.Lib.N78_MyhLim
import IGBlueprint.Lib.N78_MyhFrm
import IGBlueprint.Lib.N78_MyfTop

/-!
# Node 78.1, `MoveSideStep`: the sides of the moving path

`moveSide`: the mean of a pair, read from one of its paths, has on both sides of the OTHER path the heights of a flow line, if this path has a run in the chambers.
`move_core`: for any held value `V` and any turns `Q` of the chambers which fit the walls, so for the present and for the corrected words of `HeldTurn` (`N78_MyhEnd`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E inv)
open IGBlueprint.Lib.N79_1Rul.Rai (Bank Fit half_mono)
open IGBlueprint.Lib.N78_Myf (real_cl)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {r : ℝ} {f : ℂ → ℂ} {e : Side}

/-- **The half disk meets a chamber which the moving path enters.** -/
theorem meets (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hb : NoBank B) (Bk : Bank I B e 0 1 r f) :
    ∃ D ∈ I.disks A second, (B.openTrace ∩ D.U).Nonempty ∧ ∃ z ∈ halfDisk r, pt (f z) ∈ D.U := by
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, S⟩ := exists_seat hI o
  obtain ⟨y', Q⟩ := S.arm
  obtain ⟨hr, fc, fi, -, -, ft, -⟩ := Bk
  obtain ⟨x, hx, h4, h5⟩ := dense_off hI o hb (γ := fun x : ℝ => f x) (show -r < r by linarith)
    (fc.comp Complex.continuous_ofReal.continuousOn fun x hx => real_cl hr hx)
    (fun x hx y hy h => Complex.ofReal_injective (fi (real_cl hr hx) (real_cl hr hy) h)) fun x hx => by
      obtain ⟨s, hs, h⟩ := ft x hx
      have hs' := Ioo_subset_Icc_self hs
      exact ⟨s, hs', by rw [h]; exact Q.run_pt hs'⟩
  obtain ⟨s, hs, h⟩ := ft x hx
  have hs' := Ioo_subset_Icc_self hs
  have hrun : B.run s = pt (f x) := by rw [h]; exact Q.run_pt hs'
  have re1 : (f x).re < I.modulus := by rw [h, ← Arm.ext_mid hs']; exact Q.re_lt hs.2
  have re0 : 0 < (f x).re := lt_of_le_of_ne (by rw [h]; exact (Q.re _ hs').1) (Ne.symm h4)
  obtain ⟨D, hD, hin⟩ : ∃ D ∈ I.disks A second, pt (f x) ∈ D.U := by
    rcases some_chamber hI o (ζ := f x) ⟨re0, re1⟩ (hrun ▸ ⟨s, hs', rfl⟩) (fun h => by
      obtain ⟨e', he'⟩ := wall_rail hI o re0 h; exact h5 e' he') with ⟨D, hD, h1, -⟩ | ⟨D, hD, h1, -⟩
    · exact ⟨D, hD.1, h1⟩
    · exact ⟨D, hD.1, h1⟩
  refine ⟨D, hD, ⟨_, ⟨s, hs, rfl⟩, hrun ▸ hin⟩, ?_⟩
  have hop : IsOpen D.U := (N79_1Rul.chart_strip hD.2.1).1.1.1.2.1.1
  have h1 : ContinuousWithinAt (fun z => pt (f z)) (closure (halfDisk r)) (x : ℂ) := (OnePoint.continuous_coe.comp_continuousOn fc) _ (real_cl hr hx)
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhdsWithin_neBot.1 (real_cl hr hx) |>.nonempty_of_mem
    (inter_mem self_mem_nhdsWithin ((h1.mono subset_closure) (hop.mem_nhds hin)))
  exact ⟨z, hz, hz'⟩

/-- **The sides of the moving path**, for any held value `V` and any turns `Q` of the chambers which fit the walls. -/
theorem move_core {p : PairParameters} (hp : p.good) {X : DirectedPair} (hI : I.marked) (o : I.ordered X) (hb : Bare X) (j : Bool) {V : ℂ → ℝ}
    {Q : Chamber → (ℂ → ℝ) → Prop} (hV : Held p I (pr X j) (!j) V Q)
    (hr : ∀ D ∈ I.disks (pr X j) (!j), ∃ v τ, ChamberWord p I (pr X j) (!j) D v ∧ Q D τ)
    (hfit : ∀ D ∈ I.disks (pr X j) (!j), ∀ τ, Q D τ → FitsWalls I (pr X j) (!j) D τ) (hRun : N78_Mue.Runs p I X j) :
    SideRead p I X (fun x => V x + cellCorr p I (pr X j) (!j) (pr X (!j)) x) (!j) := by
  intro e r f T a Bk hroom Ft
  have o' := N78_Myf.ord_pr o j
  have hbB := N78_Myf.bank_pr hb (!j)
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, S⟩ := exists_seat hI o'
  obtain ⟨y', Q⟩ := S.arm
  obtain ⟨D', hD', hBD, z₀, hz₀, hin⟩ := meets hI o' hbB Bk
  have hs : f '' halfDisk r ⊆ I.openStrip := image_subset_iff.2 fun z hz => (hroom hz).1
  have hoff : ∀ w ∈ f '' halfDisk r, I.logPoint w ∉ inRegion I (pr X j) := by
    rintro _ ⟨z, hz, rfl⟩ hw
    refine (hroom hz).2.2 ?_
    have h2 : pt (N79_1Rul.Rai.look I (f z)) = I.logPoint (f z) := (N78_Mub.read_E hI (hroom hz).1).symm
    show pt (N79_1Rul.Rai.look I (f z)) ∈ _
    rw [h2]
    cases j; exacts [Or.inl hw, Or.inr hw]
  have hoffB : ∀ z ∈ halfDisk r, pt (f z) ∉ (pr X (!j)).trace := by
    rintro z hz ⟨t, ht, h1⟩
    have h2 : ext (pr X (!j)) t = f z := by
      rw [Arm.ext_mid ht]; exact pt_emb.injective ((Q.run_pt ht).symm.trans h1)
    have h3 := R.mem_room.1 (hroom hz)
    cases j
    · exact h3.2.2 0 ⟨t, (congrFun (N78_Myf.dk0 _) t).trans h2⟩
    · exact h3.2.1 0 ⟨t, (congrFun (N78_Myf.dk0 _) t).trans h2⟩
  obtain ⟨D, hD, hc, hB, v, τ, hv, hτ, hN⟩ := frame_in hV hI o' hr
    ((N78_Myf.half_pre Bk.1).1.image f (Bk.2.1.mono subset_closure)) hs hoff ⟨z₀, hz₀, rfl⟩ hD' hin hBD
  obtain ⟨st, hst⟩ := hRun D hD hc hB v hv
  obtain ⟨T', hF, hW⟩ := hfit D hD τ hτ
  have main := side_lim (k := p.q) hI o' hbB Bk Ft hD (fun z hz => (hN _ ⟨z, hz, rfl⟩).1) hoffB hF hW (word_ord hp hI o' hD hv) hst
  refine (main.sub_const (if (!j) then p.d else 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) Bk.1)] with z h1 h2
  have h3 : plain p I (fun x => V x + cellCorr p I (pr X j) (!j) (pr X (!j)) x) (f z) = _ := (hN _ ⟨z, ⟨h1, h2⟩, rfl⟩).2
  rw [h3]; ring

/-- The held value of the present words. -/
theorem held_of {p : PairParameters} (hU : ValueUnique p I A second) (hI : I.marked) (hA : HeldPath I A second) :
    Held p I A second (heldValue p I A second) (HeldTurn I (I.pieces A second).1 (I.pieces A second).2) := by
  intro D hD v hv τ hτ N hN hs hoff w₀ hw₀ h0 w hw
  have d0 : ∀ u : ℂ, deck 0 u = u := fun u => by simp [deck]
  have h1 := (held_form (j := 0) hU hI hA (Or.inl ⟨hD, hv, hτ, rfl⟩) hN hs hoff hw₀ (by rw [d0]; exact h0) w hw).2
  rwa [d0] at h1

/-- **The sides of the moving path**, from the shared parts. -/
theorem moveSide_of (h : Shared) : MoveSideStep := fun p hp I hI X o hb j hRun =>
  have hA := held_pr o j
  have hbA := N78_Myf.bank_pr hb j
  move_core hp hI o hb j (held_of (h.uniq p hp I hI X o hb j) hI hA) (h.record p hp I hI (pr X j) (!j) hA hbA).1 (h.fits I hI (pr X j) (!j) hA hbA) hRun

/-- **The sides of the moving path**, from the shared parts. -/
theorem moveSide : FromShared MoveSideStep := moveSide_of

end IGBlueprint.Lib.N78_Myh
