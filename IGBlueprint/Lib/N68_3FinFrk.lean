import IGBlueprint.Lib.N68_3FinInn
import IGBlueprint.Lib.N51_3FinUnq

/-!
# Node 68.3: an earlier seed in another face (`Sit.sep`)

The seeds `p` and `u` are in different cells, `p` is visited first, and the face `V` of `p` at the end of the past of `u` has an untouched boundary point. So the cell of
`p` is before the cell of `u` in the tour of the tree. Let `v` be a label at `V`. The past of `u` leaves the branch to `v` at a visited boundary point `y`. At this time a
label `g` is free for `u`, and `y` is between `v` and `g`, with `v` on the side of the start: in the opposite case the cell of `u` is first.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg)
open IGBlueprint.Lib.N49_3Fin (trace_prefix)
open IGBlueprint.Lib.N51_1Fin.Tre (Cut Av av_iff av_open mem_atPoint split_prefix prefix_of_strict strict_part good_dense good_sub exists_free)
open IGBlueprint.Lib.N51_3Fin (Lab Rd Grown Evt Bf ps sg bd com at' len_le eq_bg bg bg_len bg_prefix bg_mono strict_piece run_common av_mono)
open IGBlueprint.Lib.N67_2Fin (mark_mem mem_block)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)

local notation "I" => unitInterval

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve}

/-- **The cell of an earlier seed** is before the cell of the later one in the tour. -/
theorem Sit.before (h : Sit R K w g e z A) {i j : ℕ} (hne : Fusion.cell (fusedAt K w g (z i)) ≠ Fusion.cell (fusedAt K w g (z j))) (hlt : A.visitOrder z i j) :
    ∃ Z v, (boundaryTree K w e g).tours e Z v ∧ ps (range e) (fun v => targetBranch K w v g) v (Fusion.past (fusedAt K w g (z i))) <
      ps (range e) (fun v => targetBranch K w v g) v (Fusion.past (fusedAt K w g (z j))) := by
  obtain ⟨Z, v, T, ht, hT, -, hcells, hins, -⟩ := h.tour
  refine ⟨Z, v, ht, ?_⟩
  have hp := fun i => h.cel.pos h.labels ht i
  have key : ∀ i, A.firstTime {pt (z i)} ∈ I ∧ T (A.firstTime {pt (z i)}) = position (boundaryTree K w e g) v (fusedAt K w g (z i)) := fun i => by
    obtain ⟨-, ⟨hm, -⟩, -, hc⟩ := hins i
    have hτ : A.firstTime {pt (z i)} ∈ I := N37_3.firstTime_mem A _
    have hq : A.run (A.firstTime {pt (z i)}) = pt (z i) := N44_1Fin.Cod.visit_run h.dense i
    exact ⟨hτ, (hc _ hτ).2 (mem_block hτ (by rw [hq]; exact mark_mem (d := fusedAt K w g (z i)) hm))⟩
  obtain ⟨i1, i2⟩ := key i
  obtain ⟨j1, j2⟩ := key j
  have h1 := hT.2.1 i1 j1 (le_of_lt hlt)
  rw [i2, j2] at h1
  rw [← hp i, ← hp j]
  exact lt_of_le_of_ne h1 fun e' => hne ((hcells i j).1 e')

/-- Beginnings of the past and of a branch. -/
theorem part_bg {P c : Curve} (hc : 0 < Lc c) {t : ℝ} (ht : t ∈ I) (h : (P.part 0 t).Prefix c) : P.part 0 t = bg c (t * Lc P) := by
  have h1 := eq_bg hc h
  rwa [Lc_part P ht] at h1

/-- **The separation from the label of an earlier seed.** -/
theorem Sit.sep (h : Sit R K w g e z A) {i j : ℕ} (hij : i ≠ j) (hcol : Collar K w g (z i) (z j)) (hlt : A.visitOrder z i j) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ (v q : Lab (range e)) (x : ℝ), (Fusion.past (fusedAt K w g (z j))).run t = bd x ∧
      (x < 0 ∧ sg v < x ∧ x < sg q ∨ 0 < x ∧ sg q < x ∧ x < sg v) ∧
      (v : Sph) ∉ (Fusion.past (fusedAt K w g (z j))).trace ∧ (v : Sph) ∈ closure ((Fusion.past (fusedAt K w g (z j))).atPoint (z i)) ∧
      (q : Sph) ∉ ((Fusion.past (fusedAt K w g (z j))).part 0 t).trace ∧
      (q : Sph) ∈ closure (((Fusion.past (fusedAt K w g (z j))).part 0 t).atPoint (z j)) := by
  set P := Fusion.past (fusedAt K w g (z j)) with hP
  set P' := Fusion.past (fusedAt K w g (z i)) with hP'
  have hcj : Cut _ P (z j) := h.cel.cut j
  have hci : Cut _ P' (z i) := h.cel.cut i
  have hoff : pt (z i) ∉ P.trace := h.off_past hij
  -- the cells are different
  have hne : Fusion.cell (fusedAt K w g (z i)) ≠ Fusion.cell (fusedAt K w g (z j)) := fun e' => by
    obtain ⟨_, _, _, -, -, -, -, hins, -⟩ := h.tour
    obtain ⟨-, ⟨hm, -⟩, -⟩ := hins i
    have h1 : pt (z i) ∈ P.atPoint (z j) := by
      have := mark_mem (d := fusedAt K w g (z i)) hm
      rw [e'] at this; exact this
    exact hcj.no (by rw [show P.atPoint (z j) = P.atPoint (z i) from connectedComponentIn_eq h1]; exact hcol)
  obtain ⟨Z, ν, ht, hps⟩ := h.before hne hlt
  have hRd := h.cel.rd h.labels ht
  have hT := hRd.tree
  set T : Sph → Curve := fun v => targetBranch K w v g with hTdef
  have gP : Grown (range e) T P := h.cel.grown h.labels ht j
  have gP' : Grown (range e) T P' := h.cel.grown h.labels ht i
  have hzero : pt 0 ∈ P.trace := (h.stg j).zero_mem (N49_3Fin.cut_trace (h.good j).run.whole (h.good j).pos _)
  -- a label at the face of `p`
  obtain ⟨v, hvS, hv⟩ := exists_free (good_dense h.labels) (good_sub h.labels) hci.hq hoff hcol
  have hv' := (av_iff hci.hq hoff).1 hv
  have hv0 : v ≠ pt 0 := fun h' => hv'.1 (h' ▸ hzero)
  have hvf : v ∈ frontier half := h.labels.1 hvS
  obtain ⟨m, rfl⟩ := hvS
  set v : Lab (range e) := ⟨e m, mem_range_self m, hv0⟩ with hvd
  have hLv := hT.len' v
  -- beginnings of the branch to `v` with `v` free for `p` are beginnings of the past of `p`
  have hback : ∀ {B : Curve}, B.Prefix (T v) → Av (e m) (pt (z i)) B → B.Prefix P' := fun {B} hB ha =>
    hci.before hvf (split_prefix (h.cel.split i m).symm hB ha) ha
  -- the past of `u` leaves this branch
  have hnp : ¬ P.Prefix (T v) := fun h1 => by
    have h2 := hback h1 hv
    have h3 : P.StrictPrefix P' := ⟨h2, fun e' => hci.none hvf (e' ▸ hv)⟩
    obtain ⟨t, ht', e'⟩ := strict_piece h3
    have h4 : P.Prefix (P'.part 0 t) := by rw [← e']; exact ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩
    exact lt_asymm hps (hRd.ps_lt gP' gP ht' h4)
  obtain ⟨t₀, ht₀, hnt⟩ : ∃ t ∈ Ico (0 : ℝ) 1, ¬ (P.part 0 t).Prefix (T v) := by
    by_contra! h'; exact hnp (prefix_of_strict hcj.len h')
  -- a free label for `u`
  have hst := strict_part hcj.len ht₀
  obtain ⟨q', hq1, hq2⟩ := hcj.reads (T := fun m => targetBranch K w (e m) g) h.labels (h.cel.split j) hst
  have hoffu : ∀ {t : ℝ}, t ∈ I → pt (z j) ∉ (P.part 0 t).trace := fun ht' h' => hcj.off (trace_prefix (prefix_self_part ht') h')
  have ht₀I : t₀ ∈ I := ⟨ht₀.1, ht₀.2.le⟩
  have h0t : ∀ {t : ℝ}, t ∈ I → pt 0 ∈ (P.part 0 t).trace := fun {t} ht' => by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    obtain ⟨a, ha⟩ := gP.2 0 ⟨le_rfl, zero_lt_one⟩
    have h1 := run_common (hT.len' a) ⟨le_rfl, zero_le_one⟩ ha
    rw [zero_mul, zero_div] at h1
    rw [N1_1.part_run P ht' ⟨le_rfl, zero_le_one⟩, mul_zero, h1]
    exact hT.start a a.2.1 a.2.2
  have hq0 : e q' ≠ pt 0 := fun h' => hq1.1 (h' ▸ h0t ht₀I)
  set q : Lab (range e) := ⟨e q', mem_range_self q', hq0⟩ with hqd
  have hLq := hT.len' q
  set ℓ := t₀ * Lc P with hℓ
  have hLP := hcj.len
  have hℓ0 : 0 ≤ ℓ := mul_nonneg ht₀.1 hLP.le
  have hℓP : ℓ < Lc P := mul_lt_of_lt_one_left hLP ht₀.2
  have hℓq : ℓ ≤ Lc (T q) := by have := len_le hq2; rwa [Lc_part P ht₀I] at this
  have hPq : P.part 0 t₀ = bg (T q) ℓ := part_bg hLq ht₀I hq2
  set κ := com T v q with hκ
  have hκ0 : 0 < κ := hT.com_pos v q
  have hκℓ : κ < ℓ := by
    by_contra! h1
    refine hnt ?_
    rw [hPq, ← hT.com_eq hℓ0 h1]
    exact bg_prefix hLv hℓ0 (h1.trans (hT.com_le v q))
  -- points of the past
  have hrun : ∀ r : ℝ, 0 ≤ r → r ≤ ℓ → P.run (r / Lc P) = at' T q r := fun r h1 h2 => by
    have h3 : r / Lc P ∈ I := ⟨div_nonneg h1 hLP.le, (div_le_one hLP).2 (h2.trans hℓP.le)⟩
    have h4 : (P.part 0 (r / Lc P)).Prefix (T q) := prefix_trans (prefix_part h3 ht₀I ((div_le_iff₀ hLP).2 h2)) hq2
    have h5 := run_common hLq h3 h4
    rwa [div_mul_cancel₀ _ hLP.ne'] at h5
  have hκv : κ < Lc (T v) := by
    refine lt_of_le_of_ne (hT.com_le v q) fun h1 => hv'.1 ?_
    have h2 := hrun κ hκ0.le hκℓ.le
    have h4 : at' T q κ = at' T v κ := (hT.at_congr le_rfl).symm
    rw [h4, h1, hT.at_end v] at h2
    have h3 : (v : Sph) = P.run (Lc (T v) / Lc P) := h2.symm
    show (v : Sph) ∈ P.trace
    rw [h3]
    exact ⟨_, ⟨div_nonneg hLv.le hLP.le, (div_le_one hLP).2 (by rw [← h1]; exact (hκℓ.trans hℓP).le)⟩, rfl⟩
  have hκq : κ < Lc (T q) := hκℓ.trans_le hℓq
  set t := κ / Lc P with htd
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hκ0 hLP, (div_lt_one hLP).2 (hκℓ.trans hℓP)⟩
  have htt : t ≤ t₀ := (div_le_iff₀ hLP).2 hκℓ.le
  have hstI : t ∈ I := ⟨htI.1.le, htI.2.le⟩
  obtain ⟨x, hx0, hx1, -, -⟩ := hT.fork' hRd.hp hκv hκq
  have hX : (hT.twig hRd.hp).X v ((hT.twig hRd.hp).κ v q) = x := by
    show sg (at' T v (com T v q)) = x
    rw [hx1, N51_3Fin.sg_bd]
  have hFst : (hT.twig hRd.hp).Fst v q := by
    refine ((hT.twig hRd.hp).fst_or ⟨hκv, hκq⟩).resolve_right fun hF => ?_
    -- the past of `p` follows the branch to `v` after the separation
    have hsv : κ / Lc (T v) ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hκ0.le hLv.le, (div_lt_one hLv).2 hκv⟩
    have hbgκ : bg (T v) κ = P.part 0 t := by
      rw [hT.com_eq hκ0.le le_rfl]
      have := part_bg hLq hstI (prefix_trans (prefix_part hstI ht₀I htt) hq2)
      rw [this, htd, div_mul_cancel₀ _ hLP.ne']
    have hav : Av (e m) (pt (z i)) ((T v).part 0 (κ / Lc (T v))) := by
      show Av (e m) (pt (z i)) (bg (T v) κ)
      rw [hbgκ]; exact av_mono (trace_prefix (prefix_self_part hstI)) hv
    obtain ⟨r, hr, har⟩ := av_open (frontier_subset_closure hvf) hci.hq hsv hav
    have hrI : r ∈ I := ⟨hsv.1.trans hr.1.le, hr.2⟩
    have hBr := hback (prefix_self_part hrI) har
    have hBs : ((T v).part 0 r).StrictPrefix P' := ⟨hBr, fun e' => hci.none hvf (e' ▸ har)⟩
    obtain ⟨r', hr', er⟩ := strict_piece hBs
    obtain ⟨u', hu', hA'⟩ := gP'.bf hT hr'
    have hu'I : u' ∈ I := ⟨hr'.1.trans hu'.1.le, hu'.2.le⟩
    set A' := P'.part 0 u' with hA'd
    obtain ⟨-, a', ha'⟩ := hA'.1
    have hlen : κ < Lc ((T v).part 0 r) := by
      rw [Lc_part _ hrI]; exact (div_lt_iff₀ hLv).1 hr.1
    have hpre : ((T v).part 0 r).Prefix A' := by rw [er]; exact prefix_part ⟨hr'.1, hr'.2.le⟩ hu'I hu'.1.le
    have hκa : κ < com T v a' := by
      refine hlen.trans_le (hT.le_com (Lc_nonneg _) (len_le (prefix_self_part hrI)) (len_le (prefix_trans hpre ha')) ?_)
      rw [← eq_bg hLv (prefix_self_part hrI), ← eq_bg (hT.len' a') (prefix_trans hpre ha')]
    have hκA' : κ < Lc A' := hlen.trans_le (len_le hpre)
    -- so all late events of the past of `u` are before those of the past of `p`
    refine lt_irrefl _ (hps.trans ((hRd.ps_le gP fun A hA => ?_).trans_lt (hRd.lt_ps gP' hA')))
    obtain ⟨a, ha, rfl⟩ := strict_piece hA.2
    obtain ⟨b, hb, hB⟩ := gP.bf hT (t := max a t₀) ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 ht₀.2⟩
    have hab : a < b := (le_max_left _ _).trans_lt hb.1
    have htb : t₀ < b := (le_max_right _ _).trans_lt hb.1
    have hbI : b ∈ I := ⟨ha.1.trans hab.le, hb.2.le⟩
    refine (hRd.mono hA.1 hB.1 (N51_3Fin.part_lt hLP ha.1 hab hb.2.le)).le.trans (le_of_lt ?_)
    have hB2 := hB.1
    obtain ⟨-, b', hb'⟩ := hB2
    have hℓB : ℓ < Lc (P.part 0 b) := by rw [Lc_part P hbI]; exact mul_lt_mul_of_pos_right htb hLP
    have hqb : ℓ ≤ com T q b' := by
      have h1 : (P.part 0 t₀).Prefix (T b') := prefix_trans (prefix_part ht₀I hbI htb.le) hb'
      refine hT.le_com hℓ0 hℓq (hℓB.le.trans (len_le hb')) ?_
      rw [← hPq, part_bg (hT.len' b') ht₀I h1]
    rw [hRd.iff hB.1 hA'.1 hb' ha']
    set W := hT.twig hRd.hp with hW
    have e1 : W.κ q v = κ := hT.com_symm q v
    have k1 : W.κ q v < W.κ v a' := by rw [e1]; exact hκa
    have F1 : W.Fst q a' := (W.fst_right k1).1 hF
    have e2 : W.κ q a' = κ := (W.iso k1).trans e1
    have k2 : W.κ q a' < W.κ q b' := by rw [e2]; exact hκℓ.trans_le hqb
    have F2 : W.Fst b' a' := (W.fst_left k2).1 F1
    have e3 : W.κ b' a' = κ := by
      have h1 : W.κ a' q < W.κ q b' := by rw [W.symm a' q]; exact k2
      rw [W.symm b' a', W.iso h1, W.symm a' q, e2]
    exact Or.inr ⟨by show W.κ b' a' < _; rw [e3]; exact hκℓ.trans hℓB, by show W.κ b' a' < _; rw [e3]; exact hκA', F2⟩
  have hF2 := hFst.2
  simp only [hX] at hF2
  have hqt : Av (e q') (pt (z j)) (P.part 0 t) := av_mono (trace_prefix (prefix_part hstI ht₀I htt)) hq1
  have hqt' := (av_iff hcj.hq (hoffu hstI)).1 hqt
  refine ⟨t, htI, v, q, x, ?_, hF2, hv'.1, hv'.2, hqt'.1, hqt'.2⟩
  rw [htd, hrun κ hκ0.le hκℓ.le]
  exact (hT.at_congr (le_refl (com T v q))).symm.trans hx1

end IGBlueprint.Lib.N68_3Fin
