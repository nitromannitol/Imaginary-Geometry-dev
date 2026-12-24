import IGBlueprint.Lib.N78_MugWrd
import IGBlueprint.Lib.N78_MubCel
import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_2Measure
import IGBlueprint.Lib.N78_MhgTrm

/-!
# Node 78.1: the tight terminal word of a chamber at the outer edge

`term_ex`: with its canonical exit the chamber has a terminal word without idle marks. `term_uniq`: there is only one.
The construction is that of `Root782.term_word` (node 78.2), without the matching of heights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Real
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mpq IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mub
open IGBlueprint.E3 (canonLeave edgeHeights cellPiece)

variable {I : AnnularCut} {A B : Curve} {D : Chamber} {p : PairParameters}

theorem word_true (p : PairParameters) (I : AnnularCut) (A : Curve) (D : Chamber) : I.word p true A D = p.word := by
  unfold AnnularCut.word; rfl

theorem ready_true (hp : p.good) (I : AnnularCut) (A : Curve) (D : Chamber) : (I.word p true A D).ready := by
  have h := fun s => QWrap.base_gt p hp true I A D s le_rfl
  rw [word_true] at h ⊢
  refine N6_3Fin.ready_of_cum ((ordered_iff _).2 fun s => ?_) h
  cases s <;> simp [PairParameters.word, Word.adjacent, Word.atSide, Side.select]

/-- **A terminal word without idle marks**, for a chamber with a half disc at its exit. -/
theorem term_exists (hp : p.good) (hI : I.marked) (s : Bool) (C : Chamber) (ch : StripChart C.chart C.U C.enter C.leave) (hpole : pole ∉ closure C.U)
    (sub : C.U ⊆ N78_2Host.band I.modulus) (yZ : ℝ) (hex : C.leave = pt ((I.modulus:ℂ) + yZ*Complex.I))
    (half_disk : ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + yZ * Complex.I) r, z.re < I.modulus → pt z ∈ C.U)
    (ent0 : C.enter ∉ N78_2Host.line I.modulus)
    (hup : ∀ x t : ℝ, C.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → C.chart (realPt (t*x)) ∈ I.oneEdge)
    (vready : (I.word p s A C).ready) : ∃ w : Word, I.terminalWord p s A C w ∧ Tgt w := by
  have hlam : lam p.q = π / Real.sqrt p.q := by
    unfold lam InteractingSLE.sleLambda
    rfl
  have hlam0 : 0 < lam p.q := by
    rw [hlam]
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have ev : ∀ σ : Side, ∀ᶠ r in atTop, C.chart (realPt (σ.sign*r)) ∈ N78_2Host.line I.modulus := fun σ =>
    N78_2Mark.eventually_far ch sub hex (by simp) half_disk σ
  have thr : ∀ σ : Side, ∃ T > 0, ∀ r, 0 ≤ r → (C.chart (realPt (σ.sign*r)) ∈ N78_2Host.line I.modulus ↔ T ≤ r) :=
    fun σ => N78_2Mark.far_threshold ch hpole ent0 σ hup (ev σ)
  choose T hT0 hT using thr
  obtain ⟨cont, mono, per, er⟩ := Root782.edge_facts I hI
  have hbv : ∀ x x', x ≤ x' → (∀ a ∈ I.outer.boundary.changes, a ∉ Ioc x x') →
      I.outer.boundary.value x' = I.outer.boundary.value x := by
    intro x x' hxx h
    show (I.outer.jumps.map fun m => if m.1 ≤ x' then m.2 else 0).sum =
      (I.outer.jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have mem : m.1 ∈ I.outer.boundary.changes := List.mem_toFinset.2 (List.mem_map_of_mem hm)
    by_cases h1 : m.1 ≤ x
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hxx)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h _ mem ⟨not_le.1 h1, h2⟩]
  have hC0 : (0:ℝ) ∈ I.rightBank.changes := Finset.mem_insert_self _ _
  have hC : ∀ t ∈ Ico (0:ℝ) (2*π), I.edgeAngle t ∈ I.outer.boundary.changes → t ∈ I.rightBank.changes := by
    intro t ht hb
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨I.edgeAngle t, hb, ?_⟩)
    have h : ∃ y, y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = I.edgeAngle t := ⟨t, ht, rfl⟩
    exact mono.injective (Classical.epsilon_spec h).2
  have bank := N78_2Sits.bank_facts cont mono I.outer.boundary.changes I.outer.boundary.value hbv
    I.rightBank.changes hC0 hC
  set Ch : Set ℝ := {u | u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ I.rightBank.changes} with hCh
  have fin : ∀ R, (Ch ∩ Icc (-R) R).Finite := bank.1
  have step : ∀ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → ⌊y'/(2*π)⌋ = ⌊y/(2*π)⌋ ∧
      I.outer.boundary.value (I.edgeAngle (y' - 2*π*(⌊y'/(2*π)⌋ : ℤ))) =
        I.outer.boundary.value (I.edgeAngle (y - 2*π*(⌊y/(2*π)⌋ : ℤ))) := bank.2.1
  have ins : ∀ u ∉ Ch, u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ Ioo 0 (2*π) := bank.2.2
  have rh : ∀ u ∉ Ch, I.rightHeight p u =
      I.outer.boundary.value (I.edgeAngle (u - 2*π*(⌊u/(2*π)⌋ : ℤ))) - (⌊u/(2*π)⌋ : ℤ)*p.r := by
    intro u hu
    have h : u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn := ins u hu
    show (if u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn then
      I.outer.boundary.value (I.edgeAngle (u - fullTurn*(⌊u/fullTurn⌋ : ℤ))) else 0) - _ = _
    rw [ite_eq_left h]
    rfl
  set F : Side → ℝ → ℝ := fun σ u => σ.sign*(I.rightHeight p u + (if s then p.d else 0) -
      chi p.q*(if σ = .right then π/2 else -(3*π/2)))/lam p.q - 1 with hFdef
  have hF : ∀ σ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F σ y' = F σ y := by
    intro σ y y' h
    have q := step y y' h
    have e : I.rightHeight p y' = I.rightHeight p y := by
      rw [rh y (h y left_mem_uIcc), rh y' (h y' right_mem_uIcc), q.2, q.1]
    simp only [hFdef, e]
  obtain ⟨w₀, wr₀, wnear₀, wfar₀⟩ := N78_2Mark.exists_farWord ch hpole Ch fin F hF T hT0 hT _ vready
  obtain ⟨w, wt, we⟩ := exists_tight wr₀.1
  have wr : w.ready := ready_same wr₀ wt.ordered fun s => we s 0
  have wfar : ∀ (s : Side) (r u : ℝ), 0 ≤ r → C.chart (realPt (s.sign * r)) = pt ((I.modulus : ℂ) + u * Complex.I) → u ∉ Ch →
      w.cum s r = F s u := fun s r u h1 h2 h3 => (we s r).trans (wfar₀ s r u h1 h2 h3)
  refine ⟨w, ⟨wr, fun σ r hr h => (we σ r).trans (wnear₀ σ r hr h), ?_⟩, wt⟩
  intro x hx y hxy hy
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [Word.breaks])
  have yCh : y ∉ Ch := hy
  rw [N78_2Mark.heights_eq_cum wr.1 p.q hx]
  have key : ∀ σ : Side, σ.sign*(σ.sign*x) = x → 0 ≤ σ.sign*x → w.cum σ (σ.sign*x) = F σ y := by
    intro σ e h0
    refine wfar σ (σ.sign*x) y h0 ?_ yCh
    rw [e]
    exact hxy
  rcases lt_or_gt_of_ne x0 with h | h
  · have k := key .left (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .left * x = -x := by simp [Side.sign]
    rw [e] at k
    rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), k, ← hlam]
    simp only [hFdef, Side.sign, reduceCtorEq, ite_false]
    field_simp
    ring
  · have k := key .right (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .right * x = x := by simp [Side.sign]
    rw [e] at k
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, k, ← hlam]
    simp only [hFdef, Side.sign, ite_true]
    field_simp
    ring

/-- The exit is on the edge and beside it a half disc is in the chamber. -/
theorem canon_disk (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) (h : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ y : ℝ, (canonLeave I D).leave = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∧
      ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + (y : ℂ) * Complex.I) r, z.re < I.modulus → pt z ∈ D.U := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := sep_of hI o'
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B true o'
  obtain ⟨P, -⟩ := R.pocket D hD h
  have hin : ∀ y ∈ Icc h₀ h₁, pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U := fun y hy =>
    IGBlueprint.Piece.far_mem_closure P hm R.lt (R.pb.bank hm) (R.pc.bank hm) ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have eh : edgeHeights I D = Icc h₀ h₁ := by
    ext y
    refine ⟨fun h => ?_, hin y⟩
    have := P.heights ((I.modulus : ℂ) + (y : ℂ) * Complex.I) (by simp) h
    simpa using this
  have lt := R.lt
  refine ⟨(h₀ + h₁) / 2, ?_, ?_⟩
  · unfold canonLeave; rw [ite_eq_right (fun d => (not_disjoint_iff_nonempty_inter.2 h) d), eh, csInf_Icc R.lt.le, csSup_Icc R.lt.le]
  · exact IGBlueprint.Piece.N78_LastChamber.half_disk P hm (R.pb.bank hm) (R.pc.bank hm) (by simp) (by simpa using ⟨by linarith, by linarith⟩)
      (hin _ ⟨by linarith, by linarith⟩)

/-- **The tight terminal word of the chamber with its canonical exit exists.** -/
theorem term_ex (hp : p.good) (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) (h : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ w, I.terminalWord p true A (canonLeave I D) w ∧ Tgt w := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  obtain ⟨c1, c2, c3⟩ := canon_facts hI o' hD
  obtain ⟨y, e, hd⟩ := canon_disk hI o hD h
  rw [← c2] at hd h
  have lf := N78_Mto.last_facts hI o' c1 h
  refine term_exists hp hI true _ (N79_1Rul.chart_strip c1.2.1) (N78_Mhg.far_pole hI o' c1) ?_ y e hd ?_ lf.2.1 (ready_true hp I A _)
  · exact N79_1RulMov.disk_sub c1
  · exact (IGBlueprint.PassesProof.passes_at I hI (sep_of hI o') A B true o' _ c1.2.2.2.1).2

/-- **There is only one tight terminal word.** -/
theorem term_uniq (hq : 0 < p.q) (hM : D.marked) (h0 : D.enter ∉ I.oneEdge) {s : Bool}
    (hup : ∀ x t : ℝ, D.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → D.chart (realPt (t*x)) ∈ I.oneEdge) {w w' : Word}
    (h : I.terminalWord p s A D w) (h' : I.terminalWord p s A D w') (ht : Tgt w) (ht' : Tgt w') : w = w' := by
  refine word_ext ht ht' fun σ r hr => ?_
  by_cases he : D.chart (realPt (σ.sign * r)) ∈ I.oneEdge
  swap
  · rw [h.2.1 σ r hr he, h'.2.1 σ r hr he]
  have r0 : 0 < r := by
    refine hr.lt_of_ne fun e => h0 ?_
    rw [← e, mul_zero] at he
    rwa [← N79_1Rul.chart_zero hM]
  have far : ∀ t, r ≤ t → ∃ y : ℝ, D.chart (realPt (σ.sign * t)) = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) := fun t hle => by
    have h1 := hup _ (t / r) he ((one_le_div r0).2 hle)
    rw [show t / r * (σ.sign * r) = σ.sign * t by field_simp] at h1
    obtain ⟨z, hz, e⟩ := h1
    refine ⟨z.im, e.symm.trans (congrArg pt (Complex.ext (by simpa using hz) (by simp)))⟩
  choose! y hy using far
  have yinj : InjOn y (Ici r) := fun t ht u hu e => by
    have h1 : D.chart (realPt (σ.sign * t)) = D.chart (realPt (σ.sign * u)) := by rw [hy t ht, hy u hu, e]
    have h2 := N79_1Rul.chart_inj hM (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h1
    exact sg_inj (Complex.ofReal_injective (OnePoint.coe_injective h2))
  have cC : {u : ℝ | u - fullTurn * (⌊u / fullTurn⌋ : ℤ) ∈ I.rightBank.changes}.Countable := by
    refine ((countable_univ (α := ℤ)).biUnion fun n _ => (I.rightBank.changes.countable_toSet.image fun c => c + fullTurn * (n : ℝ))).mono fun u hu => ?_
    exact mem_iUnion₂.2 ⟨⌊u / fullTurn⌋, trivial, _, hu, by simp⟩
  have bad : ({t ∈ Ici r | y t - fullTurn * (⌊y t / fullTurn⌋ : ℤ) ∈ I.rightBank.changes} ∪
      (fun t => σ.sign * t) ⁻¹' (w.breaks ∪ w'.breaks : Finset ℝ)).Countable := by
    refine Countable.union ?_ (((w.breaks ∪ w'.breaks).countable_toSet).preimage fun _ _ e => sg_inj e)
    exact MapsTo.countable_of_injOn (f := y) (fun t h => h.2) (yinj.mono fun t h => h.1) cC
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 ((N78_Mhg.cum_right w σ r).and (N78_Mhg.cum_right w' σ r))
  obtain ⟨t, htb, ht1⟩ := (bad.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show r < δ from hδ))
  obtain ⟨e1, e2⟩ := hs ⟨ht1.1.le, ht1.2⟩
  have hb : σ.sign * t ∉ w.breaks ∧ σ.sign * t ∉ w'.breaks := by
    constructor <;> exact fun k => htb (Or.inr (by simp [k]))
  have hc : y t - fullTurn * (⌊y t / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun k => htb (Or.inl ⟨ht1.1.le, k⟩)
  have k := (h.2.2 _ hb.1 _ (hy t ht1.1.le) hc).trans (h'.2.2 _ hb.2 _ (hy t ht1.1.le) hc).symm
  rw [N78_2Mark.heights_eq_cum ht.ordered _ hb.1, N78_2Mark.heights_eq_cum ht'.ordered _ hb.2] at k
  have c0 : 0 < π / Real.sqrt p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  have t0 : 0 < t := r0.trans ht1.1
  rw [← e1, ← e2]
  cases σ
  · have a : Side.sign .left * t = -t := by simp [Side.sign]
    rw [a, ite_eq_left (by linarith), ite_eq_left (by linarith), neg_neg] at k
    have := mul_left_cancel₀ (neg_ne_zero.2 c0.ne') k
    linarith
  · have a : Side.sign .right * t = t := by simp [Side.sign]
    rw [a, ite_eq_right (by linarith), ite_eq_right (by linarith)] at k
    have := mul_left_cancel₀ c0.ne' k
    linarith

end IGBlueprint.Lib.N78_Mug
