import IGBlueprint.Lib.N11_4SqfTip
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N7_3FinNext

/-! # Node 11.4, the middle of a walk, `RecStep`: a chord is determined by its picture

`tight_eq`: words without idle marks which read the same off finitely many points are equal. `chart_eq`: charts of one domain with the same launch point, the same
goal and the same normalisation agree. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

theorem sgq (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

/-- The cumulative weight of a list. -/
def cw (s : Side) (l : Marks) (r : ℝ) : ℝ := (l.map fun m => if s.sign * m.1 ≤ r then m.2 else 0).sum

theorem cw_cons (s : Side) (m : ℝ × ℝ) (l : Marks) (r : ℝ) : cw s (m :: l) r = (if s.sign * m.1 ≤ r then m.2 else 0) + cw s l r := by
  simp [cw]

theorem cw_zero (s : Side) {l : Marks} {r : ℝ} (h : ∀ m ∈ l, r < s.sign * m.1) : cw s l r = 0 := by
  induction l with
  | nil => simp [cw]
  | cons a t ih =>
    rw [cw_cons, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
    simp [not_le.2 (h a List.mem_cons_self)]

theorem list_eq (s : Side) : ∀ l l' : Marks, l.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) → l'.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) →
    (∀ a ∈ l, a.2 ≠ 0 ∧ 0 ≤ s.sign * a.1) → (∀ a ∈ l', a.2 ≠ 0 ∧ 0 ≤ s.sign * a.1) → (∀ r, 0 ≤ r → cw s l r = cw s l' r) → l = l' := by
  have head : ∀ (a : ℝ × ℝ) (t : Marks), (a :: t).Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) → cw s (a :: t) (s.sign * a.1) = a.2 := fun a t h => by
    rw [cw_cons, ite_eq_left le_rfl, cw_zero s (List.pairwise_cons.1 h).1, add_zero]
  have low : ∀ (a : ℝ × ℝ) (t : Marks) (r : ℝ), (a :: t).Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) → r < s.sign * a.1 → cw s (a :: t) r = 0 := fun a t r h hr =>
    cw_zero s fun m hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hr
      · exact hr.trans ((List.pairwise_cons.1 h).1 m hm)
  intro l
  induction l with
  | nil =>
    rintro (_ | ⟨b, t'⟩) - h2 - h4 h
    · rfl
    · have hb := h4 b List.mem_cons_self
      have := h _ hb.2
      rw [head b t' h2] at this
      exact absurd this.symm hb.1
  | cons a t ih =>
    rintro (_ | ⟨b, t'⟩) h1 h2 h3 h4 h
    · have ha := h3 a List.mem_cons_self
      have := h _ ha.2
      rw [head a t h1] at this
      exact absurd this ha.1
    · have ha := h3 a List.mem_cons_self
      have hb := h4 b List.mem_cons_self
      have e : s.sign * a.1 = s.sign * b.1 := by
        rcases lt_trichotomy (s.sign * a.1) (s.sign * b.1) with k | k | k
        · have := h _ ha.2
          rw [head a t h1, low b t' _ h2 k] at this
          exact absurd this ha.1
        · exact k
        · have := h _ hb.2
          rw [head b t' h2, low a t _ h1 k] at this
          exact absurd this.symm hb.1
      have e1 : a.1 = b.1 := by rw [← sgq s a.1, e, sgq]
      have e2 : a.2 = b.2 := by
        have := h _ ha.2
        rw [head a t h1, e, head b t' h2] at this
        exact this
      obtain rfl : a = b := Prod.ext e1 e2
      congr 1
      refine ih t' (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2 (fun m hm => h3 m (List.mem_cons_of_mem _ hm)) (fun m hm => h4 m (List.mem_cons_of_mem _ hm)) fun r hr => ?_
      have := h r hr
      rw [cw_cons, cw_cons] at this
      exact add_left_cancel this

theorem ord_nonneg {w : Word} (hw : w.ordered) (s : Side) : ∀ a ∈ w.atSide s, 0 ≤ s.sign * a.1 := by
  intro a ha
  obtain ⟨-, h3, -, h4⟩ := hw
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
  cases s
  · have : w.xL i ≤ 0 := h3 i
    show 0 ≤ -1 * (w.left.get i).1
    have h : (w.left.get i).1 ≤ 0 := this
    linarith
  · have : 0 ≤ w.xR i := h4 i
    show 0 ≤ 1 * (w.right.get i).1
    have h : 0 ≤ (w.right.get i).1 := this
    linarith

/-- **A word without idle marks is determined by its readings**, off finitely many points. -/
theorem tight_eq {w w' : Word} (hw : w.ordered) (hw' : w'.ordered) (ht : Tight w) (ht' : Tight w') {F : Set ℝ} (hF : F.Finite)
    (h : ∀ s : Side, ∀ v ∈ s.ray, v ∉ F → w.cum s |v| = w'.cum s |v|) : w = w' := by
  have ab : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → |x| = s.sign * x := fun s x hx => by
    rw [← abs_of_nonneg hx, abs_mul]; cases s <;> simp [Side.sign]
  have srt : ∀ {u : Word}, u.ordered → Tight u → ∀ s, (u.atSide s).Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) := fun {u} hu tu s =>
    (tu s).1.imp_of_mem fun {a b} ha hb k => by rwa [ab s _ (ord_nonneg hu s a ha), ab s _ (ord_nonneg hu s b hb)] at k
  have ev : ∀ (s : Side) (l : Marks) (r : ℝ), ∀ᶠ r' in 𝓝[>] r, cw s l r' = cw s l r := fun s l r => by
    induction l with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons a t ih =>
      by_cases k : s.sign * a.1 ≤ r
      · filter_upwards [ih, self_mem_nhdsWithin] with r' h1 h2
        rw [cw_cons, cw_cons, h1, ite_eq_left k, ite_eq_left (k.trans (le_of_lt h2))]
      · filter_upwards [ih, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 k))] with r' h1 h2
        rw [cw_cons, cw_cons, h1, ite_eq_right k, ite_eq_right (not_le.2 h2)]
  have side : ∀ s, w.atSide s = w'.atSide s := fun s => by
    refine list_eq s _ _ (srt hw ht s) (srt hw' ht' s) (fun a ha => ⟨(ht s).2 a ha, ord_nonneg hw s a ha⟩)
      (fun a ha => ⟨(ht' s).2 a ha, ord_nonneg hw' s a ha⟩) fun r hr => ?_
    have fin : ∀ᶠ r' in 𝓝[>] r, s.sign * r' ∉ F := by
      have h1 : ((fun x => s.sign * x) ⁻¹' F).Finite := hF.preimage fun x _ y _ e => by
        have := congrArg (fun q => s.sign * q) e
        simpa only [sgq] using this
      have h2 := h1.isClosed.isOpen_compl
      by_cases k : r ∈ (fun x => s.sign * x) ⁻¹' F
      · have h3 : ∀ᶠ r' in 𝓝[≠] r, r' ∉ (fun x => s.sign * x) ⁻¹' F := by
          have h4 := (h1.subset (sdiff_subset (t := {r}))).isClosed.isOpen_compl.mem_nhds (x := r) (fun k => k.2 rfl)
          filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with x h5 h6 h7
          exact h5 ⟨h7, h6⟩
        exact h3.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
      · exact mem_nhdsWithin_of_mem_nhds (h2.mem_nhds k)
    obtain ⟨r', h1, h2, h3, h4⟩ := ((ev s _ r).and ((ev s _ r).and (fin.and self_mem_nhdsWithin))).exists
    have h5 : (0 : ℝ) < r' := hr.trans_lt h4
    have hm : s.sign * r' ∈ s.ray := by show 0 < s.sign * (s.sign * r'); rwa [sgq]
    have h6 := h s _ hm h3
    rw [ab s _ (le_of_lt hm), sgq, N7_3Fin.cum_eq hw, N7_3Fin.cum_eq hw'] at h6
    rw [← h1, ← h2]
    exact h6
  have hl := side .left
  have hr := side .right
  cases w; cases w'
  exact congrArg₂ Word.mk hl hr

/-- **Charts of one domain** with the same launch point and goal, which have one access each, and the same normalisation. -/
theorem chart_eq {d d' : ChordData} (hd : d.good) (hd' : d'.good) (hr : d.region = d'.region) (hl : d.launch = d'.launch) (hg : d.goal = d'.goal)
    (h0 : ∀ p ∈ closure half, d'.f p = d'.launch → p = pt 0) (h1 : ∀ p ∈ closure half, d'.f p = d'.goal → p = pole) {c : Sph}
    (hc : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ d.f (pt p) = c) (hc' : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ d'.f (pt p) = c) : EqOn d.f d'.f (closure half) := by
  have hU : pole ∉ d'.region := fun h => by
    obtain ⟨z, -, e⟩ := hd'.2.2 h
    exact OnePoint.coe_ne_infty z e
  obtain ⟨a, ha, e⟩ := N13_1Fin.chord_unique (f := d.f) (g := d'.f) (x := d'.launch) (y := d'.goal) hU ⟨hr ▸ hd.2.1, hl, hg⟩ ⟨hd'.2.1, rfl, rfl⟩ h0 h1
  obtain ⟨p, n1, i1, e1⟩ := hc
  obtain ⟨p', n2, i2, e2⟩ := hc'
  have k1 : pt p ∈ half := ⟨p, i1, rfl⟩
  have k2 : pt p' ∈ half := ⟨p', i2, rfl⟩
  have k3 : pt ((a : ℂ) * p + 0) ∈ half := ⟨_, by show 0 < ((a : ℂ) * p + 0).im; simp only [add_zero, Complex.im_ofReal_mul]; exact mul_pos ha i1, rfl⟩
  have k4 : d'.f (pt ((a : ℂ) * p + 0)) = d'.f (pt p') := by
    have := e (subset_closure k1)
    rw [e2, ← e1, this]
    show _ = d'.f (N17_2Chart.aff a 0 (pt p))
    rw [N17_2Chart.aff_pt]; simp
  have k5 : (a : ℂ) * p + 0 = p' := OnePoint.coe_injective (hd'.2.1.1.2.2.1.injOn k3 k2 k4)
  have k6 : a = 1 := by
    have := congrArg norm k5
    rw [add_zero, norm_mul, n1, n2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
    exact this
  intro q hq
  have h2 := e hq
  rw [h2, k6]
  show d'.f (N17_2Chart.aff 1 0 q) = d'.f q
  congr 1
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show N17_2Chart.aff 1 0 (pt z) = pt z; rw [N17_2Chart.aff_pt]; simp

end IGBlueprint.Lib.N11_4Sqf
