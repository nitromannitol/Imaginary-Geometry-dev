import IGBlueprint.Lib.N51_3FinDsy

/-!
# Node 51.3: the cells ahead of the tour

`c` is the branch to an interior point `z`, `c.part 0 a` its cut. `mt σ` is the position of the beginning `c.part 0 σ` in the tour `Z`; it is strictly
monotone, and `Z` is at `c.run σ` at this time. `bt C` is the last `σ` with `mt σ ≤ C`; it is continuous. `ahead`: until the time `C` the tour does not
enter the cell of `z` off `c.part 0 (bt C)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one part_run)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono)
open IGBlueprint.Lib.N49_3Fin (trace_prefix)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_time av_iff av_anti av_open split_none split_prefix trace_past Cut mem_atPoint atPoint_open atPoint_sub Fwd)

local notation "I" => unitInterval

/-- **A boundary branch does not enter the cell of `q` off `A`** if its target is not available together with `q` off `A`. -/
theorem miss_of {A c T : Curve} {v : Sph} {q : ℂ} (hA : A.Prefix c) (hq : q ∈ H) (hoff : pt q ∉ A.trace) (hv : v ∈ frontier half) (hE : N36_2Fin.Ends T v)
    (hF : Fwd T v) (hs : T.toSplit half v (pt q) = c.toSplit half v (pt q)) (hno : ¬ Av v (pt q) A) : Disjoint (A.atPoint q) T.trace := by
  have hvc := frontier_subset_closure hv
  have hn := split_none hvc hq hE
  obtain ⟨h1, -⟩ := N36_2Fin.split_facts T v (pt q)
  have hP : (T.toSplit half v (pt q)).trace ⊆ A.trace := by
    rw [hs]
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨h1', -⟩ := N36_2Fin.split_facts c v (pt q)
    have : sSup (insert 0 {t ∈ I | availableTogether half v (pt q) c t}) ≤ a := by
      refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro t (rfl | ⟨ht, hav⟩)
      · exact ha.1
      · by_contra hlt
        exact hno (av_anti hq (trace_prefix (prefix_part ha ht (not_le.1 hlt).le)) (av_time.1 hav))
    exact trace_prefix (prefix_part (c := c) h1' ha this)
  set σ := sSup (insert 0 {t ∈ I | availableTogether half v (pt q) T t}) with hσ
  have eP : (T.toSplit half v (pt q)).trace = Past T σ := trace_past T h1
  have hqP : pt q ∉ (T.toSplit half v (pt q)).trace := fun h' => hoff (hP h')
  rw [disjoint_left]
  rintro y hy ⟨t, ht, rfl⟩
  have hyA := (atPoint_sub hy).2
  rcases le_or_gt t σ with h3 | h3
  · exact hyA (hP (eP ▸ ⟨t, ⟨ht.1, h3⟩, rfl⟩))
  · have hσ1 : σ < 1 := h3.trans_le ht.2
    obtain ⟨W, w1, w2, w3, w4⟩ := hF σ ⟨h1.1, hσ1⟩
    obtain ⟨p, hp, hpW⟩ := mem_closure_iff.1 (w4 t ⟨h3.le, ht.2⟩) _ atPoint_open hy
    have hsub : A.atPoint q ∪ W ⊆ (T.toSplit half v (pt q)).atPoint q := by
      refine ((isPreconnected_connectedComponentIn (F := half \ A.trace) (x := pt q)).union p hp hpW w2).subset_connectedComponentIn
        (Or.inl (mem_atPoint hq hoff)) (union_subset (fun x hx => ⟨(atPoint_sub hx).1, fun h' => (atPoint_sub hx).2 (hP h')⟩) ?_)
      rw [eP]; exact w1
    exact hn ((av_iff hq hqP).2 ⟨by rw [eP]; rintro ⟨s, hs1, e'⟩; exact absurd (hE.2 s ⟨hs1.1, hs1.2.trans h1.2⟩ e') (hs1.2.trans_lt hσ1).ne,
      closure_mono (subset_union_right.trans hsub) w3⟩)

/-- The branch to `z`, its cut and the tour. -/
structure Sit (S : Set Sph) (B : Sph → Curve) (e : BoundaryList) (Z : Curve) (v : Curve → ℝ) (c : Curve) (a : ℝ) (z : ℂ) : Prop where
  rd : Rd S B e Z v
  mem : a ∈ I
  zero : c.run 0 = pt 0
  cut : Cut c (c.part 0 a) z
  split : ∀ i : Lab S, (B i).toSplit half i (pt z) = c.toSplit half i (pt z)
  grown : Grown S B (c.part 0 a)

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ} {c : Curve} {a : ℝ} {z : ℂ}

/-- The position of a beginning of the branch. -/
def mt (S : Set Sph) (B : Sph → Curve) (v : Curve → ℝ) (c : Curve) (σ : ℝ) : ℝ := ps S B v (c.part 0 σ)

/-- The beginning of the branch at the time `C` of the tour. -/
def bt (S : Set Sph) (B : Sph → Curve) (v : Curve → ℝ) (c : Curve) (a C : ℝ) : ℝ := sSup {τ ∈ Icc 0 a | mt S B v c τ ≤ C}

theorem prefix_rfl (A : Curve) : A.Prefix A := ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one _⟩

namespace Sit

theorem len (h : Sit S B e Z v c a z) : 0 < Lc c := h.cut.len.trans_le (len_le h.cut.pre)

theorem pos (h : Sit S B e Z v c a z) : 0 < a := by
  have := h.cut.len
  rw [Lc_part c h.mem] at this
  exact (pos_iff_pos_of_mul_pos this).2 h.len

theorem inI (h : Sit S B e Z v c a z) {σ : ℝ} (hσ : σ ∈ Icc 0 a) : σ ∈ I := ⟨hσ.1, hσ.2.trans h.mem.2⟩

theorem grow (h : Sit S B e Z v c a z) {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ a) : Grown S B (c.part 0 σ) := by
  have hI := h.inI ⟨h0.le, h1⟩
  refine ⟨by rw [Lc_part c hI]; exact mul_pos h0 h.len, fun t ht => ?_⟩
  have h2 : σ * t / a ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg h0.le ht.1) h.pos.le, (div_lt_one h.pos).2 (by nlinarith [ht.1, ht.2])⟩
  obtain ⟨i, hi⟩ := h.grown.2 _ h2
  rw [part_part c h.mem ⟨h2.1, h2.2.le⟩, mul_div_cancel₀ _ h.pos.ne'] at hi
  exact ⟨i, by rw [part_part c hI ⟨ht.1, ht.2.le⟩]; exact hi⟩

theorem mt_zero (S : Set Sph) (B : Sph → Curve) (v : Curve → ℝ) (c : Curve) : mt S B v c 0 = 0 := by
  unfold mt ps
  have : Bf S B (c.part 0 0) = ∅ := by
    refine eq_empty_of_forall_notMem fun A hA => ?_
    obtain ⟨u, hu, e'⟩ := strict_piece hA.2
    refine hA.2.2 ?_
    rw [e', part_part c ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.le⟩, zero_mul]
  rw [this, image_empty, Real.sSup_empty]

/-- **The position is strictly monotone.** -/
theorem mt_strict (h : Sit S B e Z v c a z) : StrictMonoOn (mt S B v c) (Icc 0 a) := by
  intro s hs t ht hst
  have ht0 : 0 < t := hs.1.trans_lt hst
  have hG := h.grow ht0 ht.2
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, mt_zero]
    obtain ⟨u, -, hu⟩ := hG.bf h.rd.tree ⟨le_rfl, zero_lt_one⟩
    exact (h.rd.val hu.1).1.1.trans_lt (h.rd.lt_ps hG hu)
  · have h2 : s / t ∈ Ico (0:ℝ) 1 := ⟨div_nonneg h0.le ht0.le, (div_lt_one ht0).2 hst⟩
    refine h.rd.ps_lt hG (h.grow h0 (hst.le.trans ht.2)) h2 ?_
    rw [part_part c (h.inI ht) ⟨h2.1, h2.2.le⟩, mul_div_cancel₀ _ ht0.ne']
    exact prefix_rfl _

/-- **The tour is on the branch at these times.** -/
theorem mt_run (h : Sit S B e Z v c a z) {σ : ℝ} (hσ : σ ∈ Icc 0 a) : mt S B v c σ ∈ I ∧ Z.run (mt S B v c σ) = c.run σ := by
  rcases hσ.1.eq_or_lt with h0 | h0
  · rw [← h0, mt_zero, h.zero]
    exact ⟨⟨le_rfl, zero_le_one⟩, h.rd.tour.1.1⟩
  · obtain ⟨h1, h2⟩ := h.rd.place (h.grow h0 hσ.2)
    exact ⟨h1, h2.trans (part_fin c (h.inI hσ))⟩

theorem past_sub (h : Sit S B e Z v c a z) {σ : ℝ} (hσ : σ ∈ Icc 0 a) : Past c σ ⊆ Past Z (mt S B v c σ) := by
  rintro _ ⟨τ, hτ, rfl⟩
  have h1 : τ ∈ Icc 0 a := ⟨hτ.1, hτ.2.trans hσ.2⟩
  exact ⟨_, ⟨(h.mt_run h1).1.1, h.mt_strict.monotoneOn h1 hσ hτ.2⟩, (h.mt_run h1).2⟩

theorem bt_mem (h : Sit S B e Z v c a z) (C : ℝ) : bt S B v c a C ∈ Icc 0 a :=
  ⟨Real.sSup_nonneg fun _ hx => hx.1.1, Real.sSup_le (fun _ hx => hx.1.2) h.pos.le⟩

theorem le_bt {C τ : ℝ} (hτ : τ ∈ Icc 0 a) (hC : mt S B v c τ ≤ C) : τ ≤ bt S B v c a C := le_csSup ⟨a, fun _ hx => hx.1.2⟩ ⟨hτ, hC⟩

theorem lt_mt {C τ : ℝ} (hτ : τ ∈ Icc 0 a) (hC : bt S B v c a C < τ) : C < mt S B v c τ := not_le.1 fun h' => (le_bt hτ h').not_gt hC

theorem mt_bt (h : Sit S B e Z v c a z) {C : ℝ} (hC : 0 ≤ C) : mt S B v c (bt S B v c a C) ≤ C := by
  have h1 := h.bt_mem C
  have hne : {τ ∈ Icc 0 a | mt S B v c τ ≤ C}.Nonempty := ⟨0, ⟨le_rfl, h.pos.le⟩, by rw [mt_zero]; exact hC⟩
  rcases h1.1.eq_or_lt with h0 | h0
  · rw [← h0, mt_zero]; exact hC
  · refine h.rd.ps_le (h.grow h0 h1.2) fun A hA => ?_
    obtain ⟨u, hu, rfl⟩ := strict_piece hA.2
    have h2 := part_part c (h.inI h1) (v := u) ⟨hu.1, hu.2.le⟩
    rw [h2] at hA ⊢
    obtain ⟨τ, ⟨hτ, hτ'⟩, h3⟩ := exists_lt_of_lt_csSup hne (show bt S B v c a C * u < _ from mul_lt_of_lt_one_right h0 hu.2)
    exact (h.rd.le_ps ⟨hA.1, part_lt h.len (mul_nonneg h0.le hu.1) h3 (h.inI hτ).2⟩).trans hτ'

theorem bt_mt (h : Sit S B e Z v c a z) {τ : ℝ} (hτ : τ ∈ Icc 0 a) : bt S B v c a (mt S B v c τ) = τ :=
  le_antisymm (h.mt_strict.le_iff_le (h.bt_mem _) hτ |>.1 (h.mt_bt (h.mt_run hτ).1.1)) (le_bt hτ le_rfl)

theorem bt_mono (h : Sit S B e Z v c a z) : Monotone (bt S B v c a) := by
  intro C C' hC
  rcases ({τ ∈ Icc 0 a | mt S B v c τ ≤ C} : Set ℝ).eq_empty_or_nonempty with h1 | h1
  · unfold bt; rw [h1, Real.sSup_empty]; exact (h.bt_mem C').1
  · exact csSup_le_csSup ⟨a, fun _ hx => hx.1.2⟩ h1 fun x hx => ⟨hx.1, hx.2.trans hC⟩

theorem bt_cont (h : Sit S B e Z v c a z) : Continuous (bt S B v c a) := by
  have h1 : Monotone fun C => (⟨bt S B v c a C, h.bt_mem C⟩ : Icc 0 a) := fun C C' hC => h.bt_mono hC
  exact continuous_subtype_val.comp (h1.continuous_of_surjective fun τ => ⟨mt S B v c τ, Subtype.ext (h.bt_mt τ.2)⟩)

theorem bt_lt (h : Sit S B e Z v c a z) {C : ℝ} (hC : 0 ≤ C) (h1 : C < mt S B v c a) : bt S B v c a C < a :=
  lt_of_le_of_ne (h.bt_mem C).2 fun e' => by have := h.mt_bt hC; rw [e'] at this; exact absurd h1 (not_lt.2 this)

theorem off (h : Sit S B e Z v c a z) {σ : ℝ} (hσ : σ ∈ Icc 0 a) : pt z ∉ (c.part 0 σ).trace := fun h' =>
  h.cut.off (trace_prefix (prefix_part (h.inI hσ) h.mem hσ.2) h')

/-- **An event in the cell is after a longer beginning of the branch.** -/
theorem event (h : Sit S B e Z v c a z) {σ : ℝ} (hσ : σ ∈ Ico 0 a) {A : Curve} (hA : Evt S B A) (hV : A.finish ∈ (c.part 0 σ).atPoint z) :
    ∃ τ ∈ Ioc σ a, (c.part 0 τ).Prefix A := by
  have hσ' : σ ∈ Icc 0 a := ⟨hσ.1, hσ.2.le⟩
  obtain ⟨i, hi⟩ := hA.2
  have hv := h.rd.tree.sub i.2.1
  have hR := h.rd.tree.runs i i.2.1 i.2.2
  have hLA : A.finish ∈ (B i).trace := trace_prefix hi ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have ha : Av i (pt z) (c.part 0 σ) := by
    by_contra hno
    exact disjoint_left.1 (miss_of (prefix_self_part (h.inI hσ')) h.cut.hq (h.off hσ') hv hR.1 hR.2 (h.split i) hno) hV hLA
  obtain ⟨t, ht, ha'⟩ := av_open (frontier_subset_closure hv) h.cut.hq ⟨hσ.1, hσ.2.trans_le h.mem.2⟩ ha
  have htI : t ∈ I := ⟨hσ.1.trans ht.1.le, ht.2⟩
  have hta : t ≤ a := h.cut.time hv h.mem rfl htI ha'
  have htp : (c.part 0 t).Prefix (B i) := split_prefix (h.split i) (prefix_self_part htI) ha'
  by_contra! hcon
  -- otherwise the event is a beginning of all these parts
  have hBL := h.rd.tree.len' i
  have key : ∀ s ∈ Ioc σ t, Lc A ≤ s * Lc c := fun s hs => by
    have hsI : s ∈ I := ⟨hσ.1.trans hs.1.le, hs.2.trans ht.2⟩
    have h1 : (c.part 0 s).Prefix (B i) := prefix_trans (prefix_part hsI htI hs.2) htp
    by_contra! hlt
    refine hcon s ⟨hs.1, hs.2.trans hta⟩ ?_
    rw [← Lc_part c hsI] at hlt
    rw [eq_bg hBL h1, eq_bg hBL hi]
    exact bg_mono hBL (Lc_nonneg _) hlt.le (len_le hi)
  have h2 : Lc A ≤ σ * Lc c := by
    refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
    have h3 : σ < x / Lc c := (lt_div_iff₀ h.len).2 hx
    have := key (min (x / Lc c) t) ⟨lt_min h3 ht.1, min_le_right _ _⟩
    exact this.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) h.len.le).trans (div_mul_cancel₀ _ h.len.ne').le)
  refine (atPoint_sub hV).2 ?_
  have h4 : A.Prefix (c.part 0 σ) := by
    have h5 : (c.part 0 σ).Prefix (B i) := prefix_trans (prefix_part (h.inI hσ') htI ht.1.le) htp
    rw [← Lc_part c (h.inI hσ')] at h2
    rw [eq_bg hBL h5, eq_bg hBL hi]
    exact bg_mono hBL (Lc_nonneg _) h2 (len_le h5)
  exact trace_prefix h4 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **The tour does not enter the cell ahead.** -/
theorem ahead (h : Sit S B e Z v c a z) {C : ℝ} (hC : 0 ≤ C) (hCa : C < mt S B v c a) :
    Disjoint ((c.part 0 (bt S B v c a C)).atPoint z) (Past Z C) := by
  have hC1 : C ≤ 1 := hCa.le.trans (h.mt_run ⟨h.pos.le, le_rfl⟩).1.2
  have hs := h.bt_mem C
  rw [disjoint_left]
  rintro _ hx ⟨u, hu, rfl⟩
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun e' => by
    refine zero_not_half (?_ : pt 0 ∈ half)
    have h1 := (atPoint_sub hx).1
    rw [← e'] at h1
    exact h.rd.tour.1.1 ▸ h1
  have hO : IsOpen (Z.run ⁻¹' (c.part 0 (bt S B v c a C)).atPoint z) := atPoint_open.preimage (N17_2Window.continuous_run Z)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO u hx
  have h1 : max (u - δ) 0 < u := max_lt (by linarith) hu0
  have h2 : (max (u - δ) 0 + u) / 2 ∈ closure (v '' BoundaryTree.events fun n => B (e n)) := by
    rw [h.rd.tour.2.2.2.1]
    exact ⟨by linarith [le_max_right (u - δ) 0], by linarith [hu.2]⟩
  obtain ⟨_, h3, A, hA, rfl⟩ := mem_closure_iff_nhds.1 h2 _ (Ioo_mem_nhds (a := max (u - δ) 0) (b := u) (by linarith) (by linarith))
  have hA' := h.rd.events.1 hA
  have h4 : A.finish ∈ (c.part 0 (bt S B v c a C)).atPoint z := by
    rw [← (h.rd.val hA').2]
    refine hb ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [h3.1, le_max_left (u - δ) 0], by linarith [h3.2]⟩
  obtain ⟨τ, hτ, hp⟩ := h.event ⟨hs.1, h.bt_lt hC hCa⟩ hA' h4
  have hτ' : τ ∈ Icc 0 a := ⟨hs.1.trans hτ.1.le, hτ.2⟩
  have h5 : mt S B v c τ ≤ v A := h.rd.ps_le (h.grow (hs.1.trans_lt hτ.1) hτ.2) fun X hX => by
    refine (h.rd.mono hX.1 hA' ⟨prefix_trans hX.2.1 hp, fun e' => hX.2.2 ?_⟩).le
    exact (N51_1Fin.Tre.prefix_antisymm (h.grow (hs.1.trans_lt hτ.1) hτ.2).1 (e' ▸ hp) hX.2.1).symm
  exact absurd (lt_mt hτ' hτ.1) (not_lt.2 (h5.trans (h3.2.le.trans hu.2)))

/-- **A time at which the branch grows**: the tour is at the tip of the branch. -/
theorem tip (h : Sit S B e Z v c a z) {C : ℝ}
    (hg : ∀ ε > 0, ∃ C₁ C₂, |C₁ - C| < ε ∧ |C₂ - C| < ε ∧ C₁ ≤ C₂ ∧ 0 ≤ C₂ ∧ bt S B v c a C₁ ≠ bt S B v c a C₂) : Z.run C = c.run (bt S B v c a C) := by
  have hcl : IsClosed {x : ℝ × ℝ | Z.run x.1 = c.run x.2} :=
    isClosed_eq ((N17_2Window.continuous_run Z).comp continuous_fst) ((N17_2Window.continuous_run c).comp continuous_snd)
  suffices hm : (C, bt S B v c a C) ∈ {x : ℝ × ℝ | Z.run x.1 = c.run x.2} from hm
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 h.bt_cont C ε hε
  obtain ⟨C₁, C₂, h1, h2, h3, h4, h5⟩ := hg (min δ ε) (lt_min hδ hε)
  have h6 : bt S B v c a C₁ < bt S B v c a C₂ := lt_of_le_of_ne (h.bt_mono h3) h5
  obtain ⟨τ, t1, t2⟩ := exists_between h6
  have hτ : τ ∈ Icc 0 a := ⟨(h.bt_mem C₁).1.trans t1.le, t2.le.trans (h.bt_mem C₂).2⟩
  have u1 := lt_mt hτ t1
  have u2 : mt S B v c τ ≤ C₂ := (h.mt_strict.monotoneOn hτ (h.bt_mem C₂) t2.le).trans (h.mt_bt h4)
  have d1 := hd C₁ (by rw [Real.dist_eq]; exact h1.trans_le (min_le_left _ _))
  have d2 := hd C₂ (by rw [Real.dist_eq]; exact h2.trans_le (min_le_left _ _))
  have g1 := h1.trans_le (min_le_right _ _)
  have g2 := h2.trans_le (min_le_right _ _)
  rw [Real.dist_eq] at d1 d2
  rw [abs_lt] at d1 d2 g1 g2
  refine ⟨(mt S B v c τ, τ), (h.mt_run hτ).2, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

end Sit

end IGBlueprint.Lib.N51_3Fin
