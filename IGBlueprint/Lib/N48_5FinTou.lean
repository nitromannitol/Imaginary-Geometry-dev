import IGBlueprint.Lib.N48_5FinDefs
import IGBlueprint.Lib.N48_5FinSid
import IGBlueprint.Lib.N48_5FinBdy
import IGBlueprint.Lib.N49_1FinLaw
import IGBlueprint.Lib.N49_1FinPai
import IGBlueprint.Lib.N49_2FinPrj
import IGBlueprint.Lib.N51_3FinInp
import IGBlueprint.Lib.N51_3FinPlc
import IGBlueprint.Lib.N51_3FinIna
import IGBlueprint.Lib.N36_2FinTarEnd

/-!
# Node 48.5: two seeds of different cells (`TourStep`)

`Brn`: one branch to `v` with its closing mark. `side_of`: when `w` is separated from `v` while the closing mark is apart from the tip, no label between the
closing and the labels of `v` is cut off. With `Sid.ps_lt_of_side` this gives the order of the positions, and the clock of the tour gives the order of the visits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin.Tou

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N51_3Fin IGBlueprint.Lib.N48_5Fin.Bdy IGBlueprint.Lib.N48_5Fin.Sid
open IGBlueprint.Lib.N48_5Fin.Ext
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N1_1 (Lc Lc_nonneg)
open IGBlueprint.Lib.N49_1Fin (Fine gp RT i1 gap_i1)
open IGBlueprint.Lib.N49_3Fin (toH Free flow_of_mark cut_trace cut_strict trace_prefix)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_iff Cut prefix_map prefix_of_strict mem_atPoint split_prefix)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)

local notation "I" => unitInterval

/-- The cut of the path `r` to `v` at the time `t`, in the half-plane. -/
def Q (v : ℂ) (r : Radial) (t : ℝ≥0) : Curve := (r.arc t).map (diskToHalf v)

section Path

variable {v w : ℂ} {r : Radial} (hr : Whole r) (hA : AllGen r.W) (hF : Fine v r) (hv : v ∈ H)
include hr hv

theorem Q_trace (t : ℝ≥0) : (Q v r t).trace = toH v '' (radialTip r.W '' Icc 0 t) := cut_trace hr hv t

theorem Q_strict {s t : ℝ≥0} (h : s < t) : (Q v r s).StrictPrefix (Q v r t) := by
  refine ⟨prefix_map (hr.arc_prefix h.le) (N59_2Fin.continuous_diskToHalf v hv), fun e => h.ne ?_⟩
  have h1 : ∀ t, N49_1Fin.Cr v r t = (Q v r t).trace := fun t => by
    rw [Q_trace hr hv]; exact image_image (diskToHalf v) pt (radialTip r.W '' Icc 0 t)
  refine N49_2Fin.Ur_time hr hv ?_
  rw [← (N49_1Fin.sv_cr hr hv s).2.1, ← (N49_1Fin.sv_cr hr hv t).2.1, h1, h1, e]

include hA

omit hr in
theorem mem_cell {ζ : ℂ} (hζ : toH v ζ = pt w) {t : ℝ≥0} {B : Curve} (hB : B.trace = toH v '' (radialTip r.W '' Icc 0 t)) :
    pt w ∈ B.atPoint v ↔ ζ ∈ r.dom t := by
  rw [(cell_eq hA hv hB).1, ← hζ]
  exact Function.Injective.mem_set_image (f := toH v) (N49_1Fin.isEmb hv).injective

include hF

/-- **No label between the closing and the labels of `v` is cut off** while the closing mark is apart from the tip. -/
theorem side_of {s : ℝ≥0} (hs : 0 < s) (hg : r.V 1 s - r.W s ∈ Ioo 0 (2 * π)) {a b : ℝ} (hb : Av (N51_3Fin.bd b) (pt v) (Q v r s))
    (hab : b < a ∧ a ≤ 0 ∨ 0 ≤ a ∧ a < b) (ha : ∀ A : Curve, A.StrictPrefix (Q v r s) → Av (N51_3Fin.bd a) (pt v) A) :
    Av (N51_3Fin.bd a) (pt v) (Q v r s) := by
  have key : ∀ x t, Av (N51_3Fin.bd x) (pt v) (Q v r t) ↔ Free r.W t (bA v x) := fun x t => by
    rw [← toH_bA hv]; exact av_free hA hv (Q_trace hr hv t) _
  have h0 : r.V 1 0 = 2 * π := by rw [hF.mark 0]; simp [cotInt]
  have hfl := flow_of_mark hF.cW (hF.cV 1) hF.free (fun t => by rw [h0]; exact hF.mark t) s
  have ha' : ∀ t < s, Free r.W t (bA v a) := fun t ht => (key a t).1 (ha _ (Q_strict hr hv ht))
  have ma := bA_mem hv a
  have mb := bA_mem hv b
  rw [← hF.start] at ma mb
  have hm := bA_strict hv
  have hz : bA v 0 = 2 * π := bA_zero
  rw [key] at hb ⊢
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact keep_low hA hs hfl mb.1 (hm h1).le (by rw [h0, ← hz]; exact hm.monotone h2) ma.2 hb ha' hg.2
  · exact keep_high hA hs hfl mb.2 (hm h2).le (by rw [h0, ← hz]; exact hm.monotone h1) ma.1 hb ha' hg.1

end Path

/-- **The step `TourStep`.** -/
theorem tourStep : TourStep := by
  intro h35 h49 K hK z hz e he
  have hI := inputs_of h35 h49
  have hw2 : Word.bare.twoEnded K := ⟨N36_2Fin.bare_legal, fun e r _ => by
    rw [show Word.bare.cum e r = 0 by cases e <;> rfl]; unfold avoid; linarith [hK.1]⟩
  have hb := N36_2Fin.bare_branching (K := K) hK.1
  have hzH : ∀ i, z i ∈ H := fun i => mem_dense hz.1 i
  have h1 := ae_all_iff.2 fun i => N51_1Fin.Tre.cut_ae h35 hK hb (hzH i)
  have h2 := ae_all_iff.2 fun i => N49_1Fin.fineStep h35 K hK (z i) (hzH i)
  filter_upwards [cel_ae hI hK hw2 he hz, h1, h2] with g C h1 h2 A hT hden i j hij hR
  obtain ⟨Z, vv, T, t1, t2, -, -, t5, -, -⟩ := hT
  have hrd := C.rd he t1
  set v := z i with hvi
  set w := z j with hwj
  set d := fusedAt K .bare g v with hd
  have hv : v ∈ H := hzH i
  have hw : w ∈ H := hzH j
  obtain ⟨hRun, -, -⟩ := h1 i
  have hF : Fine v (RT K v g) := h2 i
  set r := RT K v g with hr
  have hW : Whole r := hRun.whole
  have hA : AllGen r.W := hRun.gen
  obtain ⟨ζ, hζD, hζ, ⟨t₀, ht₀⟩, hgap⟩ := hR
  change toH v ζ = pt w at hζ
  set s := N36_2Fin.swl r ζ with hs
  change r.V 1 s - r.W s ∈ Ioo 0 (2 * π) at hgap
  -- the time of the separation
  have hlt : ∀ t < s, ζ ∈ r.dom t := fun t ht => by
    by_contra h'; exact absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | ζ ∉ r.dom t} from h')) (not_le.2 ht)
  have hsn : ζ ∉ r.dom s := fun h' => by
    obtain ⟨δ, hδ, h3⟩ := N49_1Fin.right_open hW h'
    have h4 : s + δ.toNNReal ≤ s := le_csInf ⟨t₀, ht₀⟩ fun x hx => by
      by_contra h5
      refine hx (h3 x ?_)
      have := NNReal.coe_lt_coe.2 (not_le.1 h5)
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
    have h5 : 0 < δ.toNNReal := Real.toNNReal_pos.2 hδ
    exact absurd h4 (not_le.2 (lt_add_of_pos_right _ h5))
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h' => hsn ?_
    rw [h']; show ζ ∈ radialDomain r.W 0; rw [N24_2Fin.dom_zero]; exact hζD
  -- it is before the fusion
  set τ := Fusion.time d with hτ
  have hPQ : Fusion.past d = Q v r τ := rfl
  have hsτ : s < τ := by
    have h3 : ζ ∉ r.dom τ := fun h' => hij ((mem_cell hA hv hζ (Q_trace hW hv τ)).2 h')
    refine lt_of_le_of_ne (not_lt.1 fun h' => h3 (hlt _ h')) fun e' => ?_
    have h4 := (N51_1Fin.Tre.marked_of (d := d) hv hRun).2.2.2.2.2.2
    have h5 : ∀ i : (Word.bare.circular K v).Idx, r.gap (Word.bare.circular K v) i τ = (Fusion.side d).select fullTurn 0 := h4
    rw [N36_2Fin.Rad.circ_eq] at h5
    have h6 := h5 (i1 v.arg K)
    rw [gap_i1] at h6
    have h7 : r.V 1 s - r.W s = (Fusion.side d).select fullTurn 0 := by rw [e']; exact h6
    rw [h7] at hgap
    rcases h8 : Fusion.side d with _ | _ <;> rw [h8] at hgap
    · exact absurd hgap.2 (by show ¬ fullTurn < 2 * π; unfold fullTurn; exact lt_irrefl _)
    · exact absurd hgap.1 (lt_irrefl _)
  -- the two cuts
  have ci : Cut (N36_2Fin.targetBranch K .bare (pt v) g) (Fusion.past d) v := C.cut i
  have cj : Cut (N36_2Fin.targetBranch K .bare (pt w) g) (Fusion.past (fusedAt K .bare g w)) w := C.cut j
  have hrds : ∀ n, Rds (range e) (fun x => N36_2Fin.targetBranch K .bare x g) (Fusion.past (fusedAt K .bare g (z n))) (z n) := fun n B hB => by
    obtain ⟨m, m1, m2⟩ := (C.cut n).reads (T := fun m => N36_2Fin.targetBranch K .bare (e m) g) he (C.split n) hB
    refine ⟨⟨e m, mem_range_self m, fun e' => m1.1 ?_⟩, m1, m2⟩
    have h3 : B.start = pt 0 := by
      rw [N49_3Fin.start_prefix m2]
      show (N36_2Fin.targetBranch K .bare (e m) g).start = _
      rw [e', show N36_2Fin.targetBranch K .bare (pt 0) g = Curve.const (pt 0) from ite_eq_left rfl]
      exact N51_3Fin.const_run _ _
    rw [e', ← h3]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbef : ∀ B : Curve, B.StrictPrefix (Q v r s) → pt w ∈ B.atPoint v := fun B hB => by
    obtain ⟨t, ht, h3⟩ := cut_strict hW hv hs0 hB
    exact (mem_cell hA hv hζ h3).2 (hlt t ht)
  have hsep : pt w ∉ (Q v r s).atPoint v := fun h' => hsn ((mem_cell hA hv hζ (Q_trace hW hv s)).1 h')
  have hCP : (Q v r s).StrictPrefix (Fusion.past d) := Q_strict hW hv hsτ
  have hLC : 0 < Lc (Q v r s) := by
    refine lt_of_le_of_ne (Lc_nonneg _) fun h0 => hs0.ne' ?_
    have h3 : (Q v r s).trace = (Q v r 0).trace := by
      have h4 := trace_prefix (Q_strict hW hv hs0).1
      refine Subset.antisymm ?_ h4
      obtain ⟨y, hy⟩ : (Q v r 0).trace.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      obtain ⟨x, -, hx⟩ := h4 hy
      rintro _ ⟨x', -, rfl⟩
      rw [N10_9Fin.run_const h0.symm x' x, hx]; exact hy
    have h1 : ∀ t, N49_1Fin.Cr v r t = (Q v r t).trace := fun t => by
      rw [Q_trace hW hv]; exact image_image (diskToHalf v) pt (radialTip r.W '' Icc 0 t)
    refine N49_2Fin.Ur_time hW hv ?_
    rw [← (N49_1Fin.sv_cr hW hv s).2.1, ← (N49_1Fin.sv_cr hW hv 0).2.1, h1, h1, h3]
  have hCQ : (Q v r s).Prefix (Fusion.past (fusedAt K .bare g w)) := prefix_of_strict hLC fun x hx => by
    have h3 := N51_1Fin.Tre.strict_part hLC hx
    have h4 : ((Q v r s).part 0 x).StrictPrefix (Fusion.past d) := ⟨prefix_trans h3.1 hCP.1, fun e' =>
      hCP.2 (N51_1Fin.Tre.prefix_antisymm hLC hCP.1 (e' ▸ h3.1))⟩
    obtain ⟨m, m1, m2⟩ := ci.reads (T := fun m => N36_2Fin.targetBranch K .bare (e m) g) he (C.split i) h4
    have h5 : pt v ∈ ((Q v r s).part 0 x).atPoint w := by
      have h6 := hbef _ h3
      have h7 : ((Q v r s).part 0 x).atPoint v = ((Q v r s).part 0 x).atPoint w := connectedComponentIn_eq h6
      rw [← h7]; exact mem_atPoint hv m1.2.1
    have h6 := av_cell hw hv h5 m1
    exact cj.before (N51_1Fin.Tre.good_mem he m) (split_prefix (C.split j m).symm m2 h6) h6
  -- the order of the positions
  have hpos : N51_3Fin.position (N51_1Fin.boundaryTree K .bare e g) vv (fusedAt K .bare g w) < N51_3Fin.position (N51_1Fin.boundaryTree K .bare e g) vv d := by
    rw [C.pos he t1 i, C.pos he t1 j]
    refine ps_lt_of_side hrd hv hw (C.grown he t1 i) (C.grown he t1 j) (hrds i) (hrds j) hCP hCQ hsep hbef fun α β hβ hs' hα => ?_
    have eα := hrd.tree.bd_sg α
    have eβ := hrd.tree.bd_sg β
    rw [← eα]
    exact side_of hW hA hF hv hs0 hgap (b := N51_3Fin.sg β) (by rw [eβ]; exact hβ) hs' (by rw [eα]; exact hα)
  -- the order of the visits
  have htime : ∀ n, A.firstTime {pt (z n)} ∈ I ∧ T (A.firstTime {pt (z n)}) = N51_3Fin.position (N51_1Fin.boundaryTree K .bare e g) vv (fusedAt K .bare g (z n)) := fun n => by
    obtain ⟨x, hx, hu⟩ := hden.1 n
    have e1 : A.firstTime {pt (z n)} = x := by
      show sInf _ = x
      have e' : {s ∈ unitInterval | A.run s ∈ ({pt (z n)} : Set Sph)} = {x} := Subset.antisymm (fun s hs => hu s hs) (singleton_subset_iff.2 hx)
      rw [e', csInf_pair]; exact inf_eq_right.2 hx.1.2
    rw [e1]
    refine ⟨hx.1, ((t5 n).2.2.2 x hx.1).2 ?_⟩
    have hm : x ∈ A.inRegion (Fusion.cell (fusedAt K .bare g (z n))) := ⟨hx.1, by rw [hx.2]; exact (C.cut n).mem⟩
    exact ⟨csInf_le ⟨0, fun y hy => hy.1.1⟩ hm, le_csSup ⟨1, fun y hy => hy.1.2⟩ hm⟩
  show A.firstTime {pt w} < A.firstTime {pt v}
  by_contra h'
  have h3 := t2.2.1 (htime i).1 (htime j).1 (not_lt.1 h')
  rw [(htime i).2, (htime j).2] at h3
  exact absurd hpos (not_lt.2 h3)

end IGBlueprint.Lib.N48_5Fin.Tou
