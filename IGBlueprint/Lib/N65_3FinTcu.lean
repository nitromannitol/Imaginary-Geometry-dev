import IGBlueprint.Lib.N65_3FinBiE
import IGBlueprint.Lib.N61_3Fin
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N64_4FinBnk
import IGBlueprint.Lib.N65_4FinISpl

/-!
# Node 65.3, `CutStep`: the cut for one sample

`cutting_of`: at a time `t` before the fusion at which the rest of the path is in a cap of 61.3, and for a pole `y` in the old arc, the comparison field
`HH` of 61.3 with this pole gives a `Cutting`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst)
open IGBlueprint.Lib.N61_3Fin (Ag Chc SS HH Gp Ov Reg chO bw rst vY tY lst gp)
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N65_4Fin (Facts)
open IGBlueprint.Fusion (parentArm)
open IGBlueprint.Lib.N57_2Fin (Rcut liftC trace_eq lift_ok)
open IGBlueprint.Lib.N63_7Fin (Fo ta fo Fo_cov field_out Fo_pt)

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {t : ℝ≥0} {y : ℝ} {c : Chc}

/-- The cut at the time `t` with the pole at the gap `y`. -/
def cutAt (K : ℝ) (w : Word) (u : ℂ) (g : HField) (t : ℝ≥0) (y : ℝ) : OneCut :=
  ⟨u, {radialTarget K w u g with V := fun _ _ => (radialTarget K w u g).W t + y}, 0, t⟩

/-- The comparison field of 61.3 with a constant pole and a constant cap. -/
def cmpAt (K : ℝ) (w : Word) (u : ℂ) (g : HField) (t : ℝ≥0) (y : ℝ) (c : Chc) : HField :=
  HH K (w.circular K u) t (fun _ => y) (fun _ => c) ((radialTarget K w u g).past t, rst K w u t g)

/-- What is used about the bare word at the comparison field. -/
structure BareAt (K : ℝ) (v : ℂ) (h : HField) : Prop where
  whole : N47_2Fin.Whole (radialTarget K .bare v h)
  gen : N23_1Fin.AllGen (radialTarget K .bare v h).W
  start : (radialTarget K .bare v h).W 0 = 2 * v.arg
  cuts : ∀ ε > 0, ∃ t < ε, Rcut (radialTarget K .bare v h) t
  shape : N56_9Fin.properShape K .bare v h (N56_9Fin.geometricBanks K .bare v h)
  banks : N56_9Fin.geometricBanks K .bare v h = joined (fusedAt K .bare h v)
  facts : Facts (fusedAt K .bare h v)

/-- The open set on which the fields agree, in the outward coordinate. -/
def OutOv (K : ℝ) (w : Word) (u : ℂ) (g : HField) (t : ℝ≥0) (y : ℝ) (c : Chc) : Set ℂ :=
  {z | z ≠ 0 ∧ -z⁻¹ ∈ Ov c.1 ((bw (w.circular K u) t ((radialTarget K w u g).past t)).w + c.1)
    (tY t (fun _ => y) ((radialTarget K w u g).past t)) c.2 (vY y)}

/-- **The points of a bank of the bare word are in the image of the path**, off the two ends. -/
theorem bank_point {v : ℂ} {h : HField} (hv : v ∈ H) (hB : BareAt K v h) {U : Set ℂ}
    (hU : ∀ x ∈ (N56_9Fin.radialPath K .bare v h).trace, ∃ z ∈ U, diskToHalf v x = pt z) (s : Side) {x' : ℝ} (hx' : x' ∈ Ioo (0 : ℝ) 1) :
    ∃ z, (z ≠ 0 ∧ -z⁻¹ ∈ U) ∧ (parentArm (fusedAt K .bare h v) s).run x' = pt z := by
  obtain ⟨φ, hφ, -⟩ := hB.facts.clock s
  obtain ⟨x, hxI, rfl⟩ : x' ∈ φ '' Icc 0 1 := intermediate_value_Icc zero_le_one hφ.cts (by rw [hφ.zero, hφ.one]; exact ⟨hx'.1.le, hx'.2.le⟩)
  have hx : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxI.1 fun e => hx'.1.ne (by rw [← e, hφ.zero]), lt_of_le_of_ne hxI.2 fun e => hx'.2.ne (by rw [e, hφ.one])⟩
  have hrun : (parentArm (fusedAt K .bare h v) s).run (φ x) = coverOut v ((joined (fusedAt K .bare h v) s).run x) := hφ.run x hxI
  have eX : N56_9Fin.fullLift K .bare v h = liftC (radialTarget K .bare v h) := trace_eq hB.whole hB.gen v hB.start
  obtain ⟨hL, hf, -, -, hocc⟩ := hB.shape
  rw [hB.banks] at hocc
  have hord := hocc.1.1
  have hrim := N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hord)
  obtain ⟨hs, h0, h1⟩ := hord.1 s
  set A := joined (fusedAt K .bare h v) s with hA
  have hm : A.run x ∈ (N56_9Fin.fullLift K .bare v h).trace := hrim (N57_2Fin.rim_of ⟨x, hxI, rfl⟩)
  have hn0 : A.run x ≠ pt 0 := fun e => hx.1.ne' (hs hxI ⟨le_rfl, zero_le_one⟩ (e.trans (h0.trans hf).symm))
  have hn1 : A.run x ≠ pole := fun e => hx.2.ne (hs hxI ⟨zero_le_one, le_rfl⟩ (e.trans (h1.trans hL.2.1).symm))
  have hpo : coverOut v (A.run x) ≠ pole := N64_4Fin.lift_once hv hB.whole hB.gen hB.start hB.cuts (eX ▸ hm) hn0 hn1
  have hmem : coverDisk v (A.run x) ∈ (N56_9Fin.radialPath K .bare v h).trace := by
    rw [← hL.2.2.2.2.2, N61_3Fin.map_trace hL.2.2.2.2.1]; exact mem_image_of_mem _ hm
  obtain ⟨z, hz, e⟩ := hU _ hmem
  have e2 : coverOut v (A.run x) = exchange (pt z) := by rw [← e]; rfl
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hpo (e2.trans N59_2Fin.exchange_zero)
  refine ⟨-z⁻¹, ⟨neg_ne_zero.2 (inv_ne_zero hz0), by rw [inv_neg, inv_inv, neg_neg]; exact hz⟩, ?_⟩
  rw [hrun, e2, N33_1Fin.exchange_pt hz0]

/-- **The cut**, for one sample. -/
theorem cutting_of (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hR : N49_3Fin.Run (w.circular K u) (radialTarget K w u g))
    (h0 : (radialTarget K w u g).W 0 = 2 * u.arg) (hG : Gp (w.circular K u) t ((radialTarget K w u g).past t))
    (hS : (radialTarget K w u g).past t ∈ SS (w.circular K u) t (fun _ => y) c) (ht : t < Fusion.time (fusedAt K w g u))
    (hfar : ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ρ' < c.2.2.2.1 ∧ ∀ s, ((radialTarget K w u g).rest t).tip s ∈
      chO c.1 ((bw (w.circular K u) t ((radialTarget K w u g).past t)).w + c.1) '' Reg c.2 ρ')
    (hW : ∀ s, (radialTarget K .bare (vY y) (cmpAt K w u g t y c)).W s =
      ((radialTarget K w u g).rest t).W s + tY t (fun _ => y) ((radialTarget K w u g).past t))
    (hB : BareAt K (vY y) (cmpAt K w u g t y c)) :
    Cutting (fusedAt K w g u) t (fusedAt K .bare (cmpAt K w u g t y c) (vY y)) (cutAt K w u g t y) (OutOv K w u g t y c) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have hpos := List.length_pos_of_ne_nil hn
  obtain ⟨hb, hbw, -⟩ := N61_3Fin.wd_past (K := K) hoff htot hn hG hS.1
  set r := radialTarget K w u g with hr
  set a := w.circular K u with ha
  set P := r.past t with hP
  set h' := cmpAt K w u g t y c with hh
  have hgc := N61_3Fin.gap_two_pi hn hS
  have hq := N61_3Fin.SS_ok hS
  have hS' := hS
  obtain ⟨hC, hS1, hS2, -, hS4, -⟩ := hS'
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  have hY : y ∈ Ioo 0 (2 * π) := ⟨hm.trans_le hS4.1, hS4.2.trans_lt hM⟩
  have hv := (N61_3Fin.vY_mem hY).1
  have hP1 : P.1 t = r.W t := N61_3Fin.drv_past r t
  have eg : (cutAt K w u g t y).gap = y := by
    show r.W t + y - r.W t = _; ring
  have eV : (cutAt K w u g t y).V = r.W t + y := rfl
  have ev : (cutAt K w u g t y).v = vY y := by
    show cis ((fullTurn - (cutAt K w u g t y).gap) / 2) = _
    rw [eg]; rfl
  have hCu : Cu (cutAt K w u g t y) := ⟨by show (cutAt K w u g t y).gap ∈ _; rw [eg]; exact hY, hu, hR.whole.cont, hR.gen.gen0 t⟩
  have hc₀ : tY t (fun _ => y) P = 2 * π - (r.W t + y) := by unfold tY; rw [hP1]
  -- the fields
  have hf : (cutAt K w u g t y).field K g = N61_3Fin.Uq K (vY y) (tY t (fun _ => y) P) (rst K w u t g).2 := by
    rw [N49_1Fin.field_hF hCu K g, ev, eV, hc₀]; rfl
  have hcor : N61_3Fin.corr K a t (fun _ => y) c P = regular dWin (N61_3Fin.dlt K c.1 (bw a t P) (N61_3Fin.pw K t (fun _ => y) P) c.2) :=
    ite_eq_left hS
  have hh2 : h' = N61_3Fin.Uq K (vY y) (tY t (fun _ => y) P) ((rst K w u t g).2 -
      regular dWin (N61_3Fin.dlt K c.1 (bw a t P) (N61_3Fin.pw K t (fun _ => y) P) c.2)) := by
    have h1 := N61_3Fin.HH_eq (K := K) (a := a) (t := t) (p := P) (Y := fun _ => y) (ch := fun _ => c) hY (rst K w u t g)
    rw [hcor] at h1
    exact h1
  have hag := N61_3Fin.ag_ov (K := K) (b := bw a t P) (b' := N61_3Fin.pw K t (fun _ => y) P) (c₀ := tY t (fun _ => y) P) hv hgc hq rfl (rst K w u t g).2
  rw [← hf, ← hh2] at hag
  have hO := N61_3Fin.ov_open (g := (c.1 : ℝ)) (β := (bw a t P).w + c.1) (c₀ := tY t (fun _ => y) P) (v := vY y) hq
  -- the path
  have hWr := N61_2Fin.whole_rest hR.whole hR.gen t
  have hpath := N61_3Fin.path_turn hWr hW
  obtain ⟨ρ', hρ0, hρ, hfar⟩ := hfar
  have hA : ∀ x ∈ (N56_9Fin.radialPath K .bare (vY y) h').trace, ∃ z ∈ Ov c.1 ((bw a t P).w + c.1) (tY t (fun _ => y) P) c.2 (vY y),
      diskToHalf (vY y) x = pt z := by
    intro x hx
    have hpath' : N56_9Fin.radialPath K .bare (vY y) h' = _ := hpath
    rw [hpath', N61_3Fin.map_trace (N61_3Fin.trn_cont _).continuousOn] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨ζ, hζ, rfl⟩ := N61_3Fin.path_mem hWr (N61_3Fin.creg_compact hgc hq).isClosed hfar hx
    obtain ⟨h1, h2⟩ := N61_3Fin.mem_ov (c₀ := tY t (fun _ => y) P) hv ⟨hS1, hS2⟩ hm hM hq hρ.le hS4 (by unfold tY; rw [hbw]; ring) hζ
    exact ⟨_, h2, h1⟩
  have eX : N56_9Fin.fullLift K .bare (vY y) h' = liftC (radialTarget K .bare (vY y) h') := trace_eq hB.whole hB.gen _ hB.start
  refine ⟨ht, hCu, rfl, ev.symm, rfl, rfl, ⟨⟨_, hW⟩, hB.whole, hB.gen, hB.start, hv, ?_⟩, fun x hx _ => ?_, N61_3Fin.inv_open hO, ?_, fun s x hx => ?_⟩
  · have h1 := hB.shape.2.2.2.2
    rw [hB.banks, eX] at h1
    exact h1
  · show _ = Fo _ (coverOut (vY y) x)
    rw [← ev]
    exact (Fo_cov hCu hR.gen h0 hx).symm
  · have h1 := hag.symm.out hO (dual K)
    rw [field_out hCu hK0 g] at h1
    have e : coordField hWin (localCoord (Fo (cutAt K w u g t y))) (ta (cutAt K w u g t y)) (chi (dual K)) (centeredOut (dual K) g) =
        pullAdd hWin (fo (cutAt K w u g t y)) (fun z => -chi (dual K) * ta (cutAt K w u g t y) z) (centeredOut (dual K) g) :=
      N14_1.pullAdd_congrOn (fun z hz => by show value (Fo _ (pt z)) = _; rw [Fo_pt hCu hz]; rfl) (fun _ _ => rfl) _
    show Ag _ _ (coordField hWin (localCoord (Fo (cutAt K w u g t y))) (ta (cutAt K w u g t y)) (chi (dual K)) (centeredOut (dual K) g))
    rw [e]; exact h1
  · obtain ⟨z, hz, e⟩ := bank_point hv hB hA s hx
    exact ⟨z, hz, e⟩

end IGBlueprint.Lib.N65_3Fin
