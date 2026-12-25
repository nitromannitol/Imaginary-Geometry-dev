import IGBlueprint.Lib.PrintedP5SizeCut
import IGBlueprint.Lib.PrintedP5Near

/-!
# IG IV, Theorem 1.7: two lines with the same stopped curve

A stopped curve does not know the times of its line, but it knows the sizes. If two lines stopped at the size `S` are the
same curve, then their points at every smaller size are the same (`point_eq`), and so are their pieces between two
smaller sizes, in logarithmic coordinates (`arc_same`) and in the plane (`piece_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (arcRaw)
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

variable {a b : OffRay} {S : ℝ}

theorem size_mono (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : a.size s ≤ a.size t :=
  hst.eq_or_lt.elim (fun h => (congrArg a.size h).le) fun h => (size_lt ha hs h).le

theorem size_inj (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : a.size s = a.size t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (size_lt ha hs h1).ne
  · exact h1
  · exact absurd h.symm (size_lt ha ht h1).ne

/-- The point of a stopped line at a part of its size. -/
theorem run_size (ha : Continuous a.u) {T t : ℝ} (ht : t ∈ Icc 0 T) (h0 : 0 < a.size T) :
    (a.liftedPart T).run (a.size t / a.size T) = pt (a.u t) := by
  have hT : 0 < T := (ht.1.trans ht.2).lt_of_ne fun h => by
    rw [← h, size_start ha] at h0
    exact lt_irrefl _ h0
  set p := arcRaw a.u 0 T hT.le ha.continuousOn with hp
  have hsz : a.size T = Curve.clock p 1 := N46_2Fin.size_eq ha hT.le
  have hL : 0 < Curve.clock p 1 := hsz ▸ h0
  have e : a.liftedPart T = Curve.ofRaw p := (N46_2Fin.lifted_eq a T).trans (arc_eq hT.le ha.continuousOn)
  have h1 : a.size t / a.size T = (N4_3Rep.Phi p (frac T t) : ℝ) := by
    rw [N4_3Rep.Phi_coe p hL, hp, ← size_frame ha hT ht, ← hp, ← hsz]
  rw [h1, N1_2.run_eq_rep, e, N1_1.rep_ofRaw_Phi hL]
  show pt (a.u (0 + (T - 0) * ((frac T t : unitInterval) : ℝ))) = _
  rw [frac_coe hT ht, zero_add, sub_zero, mul_div_cancel₀ _ hT.ne']

/-- A line whose stopped curve has a positive size reaches this size. -/
theorem reached_of_eq (ha : Continuous a.u) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) : ∃ t : ℝ, 0 ≤ t ∧ b.size t = S :=
  ⟨offTime b S, Real.sInf_nonneg fun _ ht => ht.1,
    (congrArg (fun c : Curve => Curve.clock c.rep 1) h).symm.trans (offTime_least ha hs).1.2⟩

/-- **The points.** Two lines with the same stopped curve have the same point at every smaller size. -/
theorem point_eq (ha : Continuous a.u) (hb : Continuous b.u) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) {t t' : ℝ} (ht : t ∈ Icc 0 (offTime a S)) (ht' : t' ∈ Icc 0 (offTime b S))
    (he : a.size t = b.size t') : a.u t = b.u t' := by
  have h1 := (offTime_least ha hs).1.2
  have h2 := (offTime_least hb (reached_of_eq ha hS hs h)).1.2
  have e1 := run_size ha ht (hS.trans_eq h1.symm)
  have e2 := run_size hb ht' (hS.trans_eq h2.symm)
  rw [h1] at e1
  rw [h2, ← he] at e2
  have h3 : a.liftedPart (offTime a S) = b.liftedPart (offTime b S) := h
  rw [h3] at e1
  exact OnePoint.coe_injective (e1.symm.trans e2)

/-- A size below a size which is reached is reached before it. -/
theorem time_mem (ha : Arcy a) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) {x : ℝ} (hx : x ∈ Icc 0 S) :
    offTime a x ∈ Icc 0 (offTime a S) ∧ a.size (offTime a x) = x := by
  have hT := (offTime_least ha.1 hs).1
  obtain ⟨t, ht, htx⟩ := intermediate_value_Icc hT.1 (size_cont ha.1 _)
    (show x ∈ Icc (a.size 0) (a.size (offTime a S)) from ⟨(size_start ha.1).trans_le hx.1, hx.2.trans_eq hT.2.symm⟩)
  have e : offTime a x = t := by rw [← htx]; exact offTime_size ha ht.1
  exact ⟨e ▸ ht, by rw [e, htx]⟩

/-- The line `b` follows the line `a` up to the size `S`, by the times of equal size. -/
theorem follow (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) :
    Fol a.u b.u 0 (offTime a S) fun t => offTime b (a.size t) := by
  have hs' := reached_of_eq ha.1 hS hs h
  have hT := (offTime_least ha.1 hs).1
  have hsz : ∀ t ∈ Icc 0 (offTime a S), a.size t ∈ Icc 0 S := fun t ht =>
    ⟨(size_start ha.1).symm.trans_le (size_mono ha le_rfl ht.1), (size_mono ha ht.1 ht.2).trans_eq hT.2⟩
  have key : ∀ t ∈ Icc 0 (offTime a S), offTime b (a.size t) ∈ Icc 0 (offTime b S) ∧
      b.size (offTime b (a.size t)) = a.size t := fun t ht => time_mem hb hs' (hsz t ht)
  have hm : StrictMonoOn (fun t => offTime b (a.size t)) (Icc 0 (offTime a S)) := fun s hs1 t ht hst => by
    by_contra hc
    have h1 := size_mono hb (key t ht).1.1 (not_lt.1 hc)
    rw [(key t ht).2, (key s hs1).2] at h1
    exact (size_lt ha hs1.1 hst).not_ge h1
  refine ⟨?_, hm, fun t ht => (point_eq ha.1 hb.1 hS hs h ht (key t ht).1 (key t ht).2.symm).symm⟩
  let f : Icc 0 (offTime a S) → Icc 0 (offTime b S) := fun t => ⟨offTime b (a.size t), (key t t.2).1⟩
  have hf : Monotone f := fun s t hst => hm.monotoneOn s.2 t.2 hst
  have hsurj : Function.Surjective f := fun t' => by
    have hT' := (offTime_least hb.1 hs').1
    have hx : b.size t' ∈ Icc 0 S :=
      ⟨(size_start hb.1).symm.trans_le (size_mono hb le_rfl t'.2.1), (size_mono hb t'.2.1 t'.2.2).trans_eq hT'.2⟩
    have hy := time_mem ha hs hx
    exact ⟨⟨_, hy.1⟩, Subtype.ext ((congrArg (offTime b) hy.2).trans (offTime_size hb t'.2.1))⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp (hf.continuous_of_surjective hsurj))

/-- **The pieces**, in logarithmic coordinates. -/
theorem arc_same (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ S) :
    arc a.u (offTime a x) (offTime a y) = arc b.u (offTime b x) (offTime b y) := by
  have h1 := time_mem ha hs ⟨hx, hxy.le.trans hy⟩
  have h2 := time_mem ha hs ⟨hx.trans hxy.le, hy⟩
  have hlt : offTime a x < offTime a y := by
    by_contra hc
    have := size_mono ha h2.1.1 (not_lt.1 hc)
    rw [h1.2, h2.2] at this
    exact hxy.not_ge this
  have hf := follow ha hb hS hs h
  have hI : Icc (offTime a x) (offTime a y) ⊆ Icc 0 (offTime a S) := Icc_subset_Icc h1.1.1 h2.1.2
  have := arc_of_fol (α := a.u) (β := b.u) hlt ha.1.continuousOn hb.1.continuousOn
    ⟨hf.cont.mono hI, hf.mono.mono hI, fun q hq => hf.pos q (hI hq)⟩
  simpa only [h1.2, h2.2] using this

/-- **The pieces**, in the plane. -/
theorem piece_same (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ S) :
    a.piece (offTime a x) (offTime a y) = b.piece (offTime b x) (offTime b y) := by
  have h1 := time_mem ha hs ⟨hx, hxy.le.trans hy⟩
  have h2 := time_mem ha hs ⟨hx.trans hxy.le, hy⟩
  have hlt : offTime a x < offTime a y := by
    by_contra hc
    have := size_mono ha h2.1.1 (not_lt.1 hc)
    rw [h1.2, h2.2] at this
    exact hxy.not_ge this
  have hf := follow ha hb hS hs h
  have hI : Icc (offTime a x) (offTime a y) ⊆ Icc 0 (offTime a S) := Icc_subset_Icc h1.1.1 h2.1.2
  have := arc_of_fol (α := a.pos) (β := b.pos) hlt (Complex.continuous_exp.comp ha.1).continuousOn
    (Complex.continuous_exp.comp hb.1).continuousOn
    ⟨hf.cont.mono hI, hf.mono.mono hI, fun q hq => congrArg Complex.exp (hf.pos q (hI hq))⟩
  simp only [h1.2, h2.2] at this
  exact this

end IGBlueprint.PrintedP5
