import IGBlueprint.Lib.N10_7FinLdr
import IGBlueprint.Lib.N10_7FinSts

/-!
# Node 10.7: the state of a side run

`StG`: both passes are simple at low points and the pass toward the tested end has a scale at each piece.
`state_bot`, `state_top`, `state_le`: this fails with an exponentially small probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (mvU mvM top_eq)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange opp_opp)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem exp_three {C₁ c₁ C₂ c₂ C₃ c₃ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂)
    (hC₃ : 0 < C₃) (hc₃ : 0 < c₃) (n : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℝ, 0 ≤ L →
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * L)) + ENNReal.ofReal (C₂ * Real.exp (-c₂ * L)) +
        n * ENNReal.ofReal (C₃ * Real.exp (-c₃ * L)) ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  refine ⟨C₁ + C₂ + n * C₃, min c₁ (min c₂ c₃), by positivity, lt_min hc₁ (lt_min hc₂ hc₃), fun L hL => ?_⟩
  set c := min c₁ (min c₂ c₃) with hc
  have h : ∀ c', c ≤ c' → Real.exp (-c' * L) ≤ Real.exp (-c * L) := fun c' hc' =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hc') hL)
  have h1 := h c₁ (min_le_left _ _)
  have h2 := h c₂ ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := h c₃ ((min_le_right _ _).trans (min_le_right _ _))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h1 hC₁.le, mul_le_mul_of_nonneg_left h2 hC₂.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₃.le) hn]

/-- The path of the first piece has the law of the chord. -/
theorem first_law {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (S : Set Curve) :
    (w.field k) {h | (sampleStage (k, w, h)).path ∈ S} ≤ chordal k w S := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm := (measurable_sample k).comp (measurable_const (a := w) |>.prodMk measurable_id)
  have hp : AEMeasurable Stage.path (stageLaw k w) := PathMeasurable.aemeasurable_path hk.1 hw.1
  calc (w.field k) {h | (sampleStage (k, w, h)).path ∈ S}
      = (w.field k) ((fun h => sampleStage (k, w, h)) ⁻¹' {a | a.path ∈ S}) := rfl
    _ ≤ ((w.field k).map fun h => sampleStage (k, w, h)) {a | a.path ∈ S} := Measure.le_map_apply hm.aemeasurable _
    _ = stageLaw k w (Stage.path ⁻¹' S) := by rw [sample_law hk hw]; rfl
    _ ≤ chordal k w S := Measure.le_map_apply hp _

/-- The outer chart of a pass, read from its past. -/
abbrev Oc (r : SideRun) (e : End) (h : HField) (c : Bool) : SphereMap := fillChart (outF r.s (f0 r e) (prr r c h))

/-- The level of the ladder. -/
def rho (L : ℝ) : ℝ := lev (1 / 2) L 9
/-- The level of the bank of the pass that starts at the tested end. -/
def rF (N : ℕ) (L : ℝ) : ℝ := lev (1 / 2) L (32 * N + 13)
/-- The lowest level. -/
def lo (N : ℕ) (L : ℝ) : ℝ := lev (1 / 2) L (32 * N + 38)

/-- **The good states.** -/
structure StG (r : SideRun) (e : End) (h : HField) (N : ℕ) (L : ℝ) : Prop where
  ok : RunOK r e h
  end_ : EndSt r e h N (lo N L)
  far : FarHigh (psg r h (aw e)) (Oc r e h (aw e)) (rF N L)
  mono : 0 < e.displacement r.u → BankMono (psg r h (aw e)).side (Oc r e h (aw e)) (rF N L)
  ins : InSt (psg r h (!aw e)) (Oc r e h (!aw e)) (rho L) L N

/-- The first cursor of a pass is followed by a last cursor. -/
theorem StG.mk' {r : SideRun} {e : End} {h : HField} {N : ℕ} {L : ℝ} (hL : 0 ≤ L) (H : RunOK r e h)
    (hlen : ∀ c n, ((psg r h c).cursor n).done = false → n ≤ N)
    (hfar : FarHigh (psg r h (aw e)) (Oc r e h (aw e)) (rF N L))
    (hhi : ∀ n, 0 < n → ((psg r h (aw e)).cursor n).done = false →
      PieceHigh (psg r h (aw e)) (Oc r e h (aw e)) (lo N L) n)
    (hmono : 0 < e.displacement r.u → BankMono (psg r h (aw e)).side (Oc r e h (aw e)) (rF N L))
    (hins : InSt (psg r h (!aw e)) (Oc r e h (!aw e)) (rho L) L N) : StG r e h N L := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlo : lo N L ≤ rF N L := lev_anti h2 hL (by linarith)
  have hlo2 : lo N L ≤ lev (rho L) L (32 * N + 4) := by
    rw [show lev (rho L) L (32 * N + 4) = lev (1 / 2) L (9 + (32 * N + 4)) from lev_add _ _ _ _]
    exact lev_anti h2 hL (by linarith)
  refine ⟨H, ⟨hlen, (hfar.congr (outF_out H _)).mono hlo, fun n hn h0 => ?_, fun n h0 => ?_⟩, hfar, hmono, hins⟩
  · exact (hhi n hn h0).congr (H.ord _) (H.val _) (H.reg _) h0 (outF_out H _)
  · obtain ⟨h3, ⟨t, h4, h5⟩, -⟩ := hins n (hlen _ n h0) h0
    refine ⟨(h3.congr (H.ord _) (H.val _) (H.reg _) h0 (outF_out H _)).mono hlo2, t, h4, fun x hx hxt => ?_⟩
    rw [← outF_out H _ (realPt_mem _)]
    exact notMem_mono hlo2 (h5 x hx hxt)

variable {k : ℝ} {b : ℝ} {js : List ℝ}

theorem abs_bound {A : Set ℝ} (hA : A.Finite) : ∃ B, 0 ≤ B ∧ ∀ x ∈ A, |x| ≤ B := by
  obtain ⟨B, hB⟩ := (hA.image fun x => |x|).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

/-- The marks in the side disk. -/
theorem steps_side {s : Side} {r : SideRun} (hr : Drn k s b js r) {T : ℝ ≃o ℝ}
    (hT : ∀ u : Wall, u.valid → u.inSide r.disk = mvU T u) {i : ℝ × ℝ} (hi : i ∈ (r.u.inSide r.disk).steps) :
    ∃ m ∈ r.u.steps, i.1 = T m.1 := by
  rw [hT _ hr.val] at hi
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  exact ⟨m, hm, rfl⟩

theorem marks_free {e : End} {u : Wall} (h : e.markFree u) {m : ℝ × ℝ} (hm : m ∈ u.steps) :
    if e = .bottom then 1 ≤ m.1 else m.1 ≤ 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
  exact h i

theorem union_three {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S N A B : Set Ω} {E : ℕ → Set Ω} {n : ℕ}
    {x y z : ℝ≥0∞} (hN : μ N = 0) (hA : μ A ≤ x) (hB : μ B ≤ y) (hE : ∀ j ∈ Finset.range n, μ (E j) ≤ z)
    (h : S ⊆ N ∪ A ∪ B ∪ ⋃ j ∈ Finset.range n, E j) : μ S ≤ x + y + n * z := by
  refine (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans ?_) hB)) ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ hE).trans ?_))))
  · rw [hN, zero_add]; exact hA
  · rw [Finset.card_range, nsmul_eq_mul]

/-- The arc of the pass before. -/
def eh (o : Option (ℕ → Rc)) : Curve := o.elim (Curve.const (pt 0)) N8_1Fin.arcH
/-- The outer chart of a pass from the arc before. -/
def ph (s : Side) (f : BankMap) (c : Bool) : Curve → BankMap := if c then N9_3Fin.dnMap s f else fun _ => f

theorem ph_eq (r : SideRun) (f : BankMap) (c : Bool) (h : HField) :
    ph r.s f c (eh (prr r c h)) = outF r.s f (prr r c h) := by cases c <;> rfl

theorem fam_alt {B : ℝ} {G : Set (List ℝ)} {N : ℕ} {σ : Side} {r : SideRun} {f : BankMap} {c : Bool} {F : HField → Pass}
    (h : Fam k σ B G N r.law (prr r c) F id (outF r.s f)) :
    Fam k σ B G N r.law (prr r c) F eh (ph r.s f c) := by
  refine ⟨h.fresh, h.hk, h.hs, measurable_elim N8_1Fin.measurable_arcH _, ?_, h.good.mono fun x hx => ?_⟩
  · unfold ph
    split_ifs
    · exact N9_3Fin.measurable_dnMap _ _
    · exact measurable_const
  · rw [ph_eq]; exact hx

/-- **The bottom end.** -/
theorem state_bot (hk : ordinary k) (b : ℝ) (js : List ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {s : Side} {r : SideRun}, Drn k s b js r → End.markFree .bottom r.u → ∀ {L : ℝ}, 1 ≤ L →
      r.law {h | ¬ StG r .bottom h (Mv js) L} ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨B, G, hB, hG, hFam⟩ := exists_bounds hk b js
  obtain ⟨C₁, c₁, hC₁, hc₁, H1⟩ := op_le hk hB (Mv js)
  obtain ⟨C₂, c₂, hC₂, hc₂, H2⟩ := in_states hk hB hG (Mv js)
  obtain ⟨BB, hBB, hBv⟩ := abs_bound (finite_A0 b js)
  obtain ⟨C₃, c₃, hC₃, hc₃, H3⟩ : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ (0 < b → ∀ {w : Word} {s : Side} {D : SphereMap}
      {T : ℝ ≃o ℝ} {a L : ℝ}, w.ready →
      Dsk s D T → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ 2 + BB) →
      (∀ z ∈ Ico 0 (T 1), -2 + b ≤ w.cum s z) → (∀ m ∈ w.sites s, 0 < s.sign * m → T 1 ≤ s.sign * m) →
      0 < a → a ≤ 1 → 0 ≤ L →
      chordal k w {c | ¬ SplitAt D c a (Real.exp (-(3 * L)) * a)} ≤ ENNReal.ofReal (C * Real.exp (-c * L))) := by
    by_cases hb : 0 < b
    · obtain ⟨C, c, h1, h2, h3⟩ := split_le hk hb (BB := 2 + BB) (by positivity)
      exact ⟨C, c, h1, h2, fun _ => h3⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hb⟩
  obtain ⟨C, c, hC, hc, H⟩ := exp_three hC₁ hc₁ hC₂ hc₂ hC₃ hc₃ (4 * Mv js + 6)
  refine ⟨C, c, hC, hc, fun {s r} hr hfree {L} hL => ?_⟩
  obtain rfl := hr.hs
  have hL0 : 0 < L := one_pos.trans_le hL
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  obtain ⟨T, hD, hT⟩ := exists_disk hr.mid r.s
  change Dsk r.s r.disk.chart T at hD
  obtain ⟨w1, w2, w3⟩ := hr.wall
  have F0 := fam_alt (hFam hr .bottom false)
  have F1 := fam_alt (hFam hr .bottom true)
  have hm : ∀ i ∈ (r.u.inSide r.disk).steps, T 1 ≤ i.1 := fun i hi => by
    obtain ⟨m, hm, e⟩ := steps_side hr hT hi
    have h2 := marks_free hfree hm
    rw [ite_eq_left rfl] at h2
    rw [e]; exact T.monotone h2
  have hfar : ∀ h, FarHigh (psg r h false) r.disk.chart (1 / 2) := fun h =>
    bot_far (p := psg r h false) hD hm (by norm_num)
  -- the three bad events
  have e1 := H1 (L := L) (r := 1 / 2) F0.fresh F0.hk F0.hs F0.he F0.hφ (by norm_num) hL0.le
    (F0.good.mono fun h hh => ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩)
  have e2 := H2 (ρ := rho L) F1 (lev_pos (by norm_num) L 9) hL0.le
  simp only [ph_eq] at e1 e2
  have e3 : ∀ j ∈ Finset.range (4 * Mv js + 6), r.law {h | ((psg r h false).cursor 0).w.ready ∧
      ¬ SplitAt r.disk.chart (pth (psg r h false) 0) (lev (lev (1 / 2) L 1) L (8 * j + 1))
        (lev (lev (1 / 2) L 1) L (8 * j + 4))} ≤ ENNReal.ofReal (C₃ * Real.exp (-c₃ * L)) := by
    intro j _
    set w := passWord r.k r.s (r.u.inSide r.disk) with hw
    by_cases hrd : w.ready
    · have hb : 0 < b := by rw [← w2]; exact (N8_4Fin.pw_ready hk' r.s w1).1 hrd
      have hdat := dat_up w1 w2 w3
      have hcum := fun z hz => N8_4Fin.pw_cum (k := r.k) r.s w1 (r := z) hz
      set a := lev (lev (1 / 2) L 1) L (8 * j + 1) with ha
      have hle : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → lev y L x ≤ y := fun x hx y hy =>
        mul_le_of_le_one_left hy (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hx hL0.le)))
      have hp0 : 0 < lev (1 / 2) L 1 := lev_pos (by norm_num) L 1
      have h4 := H3 hb (w := w) (s := r.s) (D := r.disk.chart) (T := T) (a := a) (L := L) hrd hD
        (fun z hz => by rw [(hcum z hz).2, hr.hk]) (fun σ z hz => ?_) (fun z hz => ?_) (fun m hm' hm0 => ?_)
        (lev_pos hp0 L _) ((hle _ (by positivity) _ hp0.le).trans ((hle 1 zero_le_one _ (by norm_num)).trans
          (by norm_num))) hL0.le
      · have e4 : lev (lev (1 / 2) L 1) L (8 * j + 4) = Real.exp (-(3 * L)) * a := by
          rw [ha, lev_add]; congr 1; ring
        rw [e4]
        refine (measure_mono fun h hh => hh.2).trans ?_
        rw [← hr.hk] at h4
        exact (first_law hk' hrd {c | ¬ SplitAt r.disk.chart c a (Real.exp (-(3 * L)) * a)}).trans h4
      · have hav : |avoid r.k| ≤ 2 := by
          unfold avoid; rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2]
        rcases side_cases σ r.s with rfl | rfl
        · rw [(hcum z hz).1]
          exact (abs_add_le _ _).trans (add_le_add (by norm_num) (hBv _ (hdat.val z hz)))
        · rw [(hcum z hz).2]; linarith
      · rw [(hcum z hz.1).1, val_before fun i hi => hz.2.trans_le (hm i hi), w2]
      · obtain ⟨i, hi, e5⟩ := first_marks (p := psg r 0 false) w1 (x := m) hm' hm0
        have e5 : m = r.s.sign * i.1 := e5
        rw [e5, sgn]; exact hm i hi
    · refine le_of_eq_of_le ?_ zero_le
      rw [show {h | ((psg r h false).cursor 0).w.ready ∧ _} = (∅ : Set HField) from
        eq_empty_of_forall_notMem fun h hh => hrd hh.1]
      exact measure_empty
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hl1 : Real.exp (-L) * (1 / 2) = lev (1 / 2) L 1 := by unfold lev; rw [one_mul]
  refine (union_three (measure_mono_null (fun h hh => hh) (ae_iff.1 ((hr.ok hk .bottom).and (hr.ae hk)))) e1 e2 e3
    fun h hh => ?_).trans (H L hL0.le)
  by_contra hcon
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hcon
  refine hh ?_
  obtain ⟨H, hA⟩ := not_not.1 n1
  have q0 : EqOn (Oc r .bottom h false) r.disk.chart (closure half) := outF_out H false
  have q1 : EqOn (Oc r .bottom h true) (r.disk.chart ∘ (r.up h).retained.chart ∘ exchange) (closure half) :=
    outF_out H true
  have hf0 := (hfar h).congr q0.symm
  have hpc := not_not.1 (not_and.1 n2 hf0)
  rw [hl1] at hpc
  have hlen : ∀ c n, ((psg r h c).cursor n).done = false → n ≤ Mv js := fun c n h0 =>
    dat_len (H.ord c) (H.reg c) (hA.dat c) h0
  obtain ⟨m, a0, a1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  obtain ⟨y, y1, y2⟩ := bot_lad (p := psg r h false) (N := 4 * Mv js + 4) (H.ord false) (H.val false) (H.reg false)
    hD a0 a1 hm (lev_pos (by norm_num) L 1) (ρ := lev (1 / 2) L 1)
    ((lev_anti hhalf hL0.le (zero_le_one)).trans_lt (by unfold lev; rw [zero_mul, neg_zero, Real.exp_zero]; norm_num))
    hL0 (fun hrd j hj => not_not.1 fun hs => n4 j (Finset.mem_range.2 (by omega)) ⟨hrd, hs⟩)
    fun n hn hn0 => (hpc n (hlen false n (nd_le a0 hn)) hn0 (nd_le a0 hn)).congr (H.ord false) (H.val false)
      (H.reg false) (nd_le a0 hn) q0
  have hins := not_not.1 (not_and.1 n3 ⟨y, by
    have e : lev (lev (1 / 2) L 1) L 8 = rho L := by
      unfold rho; rw [show (9 : ℝ) = 1 + 8 by norm_num]; exact lev_add _ _ _ _
    rw [e] at y1
    exact y1.congr q1.symm, y2⟩)
  refine StG.mk' hL0.le H hlen (hf0.mono ?_) (fun n hn h0 => (hpc n (hlen false n h0) hn h0).mono ?_)
    (fun _ => ((bot_mono hD _).congr q0.symm)) hins
  · refine (lev_anti hhalf hL0.le (show (0 : ℝ) ≤ _ by positivity)).trans (le_of_eq ?_)
    unfold lev; rw [zero_mul, neg_zero, Real.exp_zero, one_mul]
  · exact lev_anti hhalf hL0.le (by have : (0 : ℝ) ≤ Mv js := Nat.cast_nonneg _; linarith)

end IGBlueprint.Lib.N10_7Fin
