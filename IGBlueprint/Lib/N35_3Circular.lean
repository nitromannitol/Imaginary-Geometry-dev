import IGBlueprint.Lib.N35_3MarkSums

/-!
# Node 35.3: the circle word of an interior target is legal

* `arg_sub_mono`: the argument of a point seen from a boundary mark grows with the mark.
* `circ_sum`: weights of the circle word in the marks of the old word.
* `circular35`: the circle word is legal, has total `K-6` and strength zero.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N35_3

theorem arg_sub_mono {u : ℂ} (hu : u ∈ H) {x y : ℝ} (h : x ≤ y) :
    (u-x).arg ≤ (u-y).arg := by
  have hu' : 0 < u.im := hu
  have im1 : ∀ t : ℝ, (u-t).im = u.im := fun t => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have re1 : ∀ t : ℝ, (u-t).re = u.re - t := fun t => by
    rw [Complex.sub_re, Complex.ofReal_re]
  by_contra hc
  rw [not_le] at hc
  have h1 := Complex.arg_le_pi (u-x)
  have h2 : 0 ≤ (u-y).arg := Complex.arg_nonneg_iff.2 (by rw [im1]; exact hu'.le)
  have h3 : (u-y).arg ≠ 0 := fun h0 => by
    have h4 := (Complex.arg_eq_zero_iff.1 h0).2
    rw [im1] at h4
    exact hu'.ne' h4
  have h4 : 0 < (u-y).arg := lt_of_le_of_ne h2 h3.symm
  have h5 : 0 < Real.sin ((u-x).arg - (u-y).arg) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have n1 : 0 < ‖u-x‖ := norm_pos_iff.2 fun h0 => by
    have h6 := im1 x
    rw [h0, Complex.zero_im] at h6
    exact hu'.ne h6
  have n2 : 0 < ‖u-y‖ := norm_pos_iff.2 fun h0 => by
    have h6 := im1 y
    rw [h0, Complex.zero_im] at h6
    exact hu'.ne h6
  have h6 := mul_pos (mul_pos n1 n2) h5
  have h7 : ‖u-x‖*‖u-y‖*Real.sin ((u-x).arg - (u-y).arg) =
      (‖u-x‖*Real.sin (u-x).arg)*(‖u-y‖*Real.cos (u-y).arg) -
        (‖u-x‖*Real.cos (u-x).arg)*(‖u-y‖*Real.sin (u-y).arg) := by
    rw [Real.sin_sub]
    ring
  rw [h7, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg, im1, im1, re1, re1] at h6
  nlinarith

/-- Twice the argument of `u` seen from a mark. -/
def loc (u : ℂ) (x : ℝ) : ℝ := 2*(u-x).arg

theorem loc_mono {u : ℂ} (hu : u ∈ H) {x y : ℝ} (h : x ≤ y) : loc u x ≤ loc u y := by
  have h1 := arg_sub_mono hu h
  unfold loc
  linarith

theorem loc_mem {u : ℂ} (hu : u ∈ H) (x : ℝ) : 0 < loc u x ∧ loc u x < fullTurn := by
  have hu' : 0 < u.im := hu
  have him : (u-x).im = u.im := by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have h1 : 0 ≤ (u-x).arg := Complex.arg_nonneg_iff.2 (by rw [him]; exact hu'.le)
  have h2 : (u-x).arg ≠ 0 := fun h0 => by
    have h4 := (Complex.arg_eq_zero_iff.1 h0).2
    rw [him] at h4
    exact hu'.ne' h4
  have h3 : (u-x).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr (by rw [him]; exact hu'.ne'))
  have h4 : 0 < (u-x).arg := lt_of_le_of_ne h1 h2.symm
  unfold loc fullTurn
  constructor <;> linarith

/-- The gap of an entry of a circle word with driver `c`. -/
def entryGap (c : ℝ) (d : ℝ × ℝ × ℤ) : ℝ := d.1 + 2*π*(d.2.2 : ℝ) - c

theorem entryGap_zero (c a b : ℝ) : entryGap c (a,b,0) = a - c := by
  change a + 2*π*((0 : ℤ) : ℝ) - c = _
  rw [Int.cast_zero, mul_zero, add_zero]

theorem part_sum (c : ℝ) (g : ℝ → ℝ) (l : Marks) (p : ℝ → Prop) :
    ((l.map fun q : ℝ × ℝ => (g q.1,q.2,(0 : ℤ))).map fun d : ℝ × ℝ × ℤ =>
      if p (entryGap c d) then d.2.1 else 0).sum = wt l fun x => p (g x - c) := by
  rw [List.map_map]
  unfold wt
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  exact ite_iff (by rw [entryGap_zero]) _ _

theorem circ_data (w : Word) (K : ℝ) (u : ℂ) : (w.circular K u).data =
    ((0,0) :: w.right).map (fun q : ℝ × ℝ => (loc u q.1,q.2,(0 : ℤ))) ++
      [(fullTurn,w.balance K,0)] ++
      ((0,0) :: w.left).reverse.map (fun q : ℝ × ℝ => (loc u q.1 + fullTurn,q.2,(0 : ℤ))) :=
  rfl

/-- Weights of the circle word. -/
theorem circ_sum (w : Word) (K : ℝ) (u : ℂ) (p : ℝ → Prop) :
    (∑ i : (w.circular K u).Idx,
      if p ((w.circular K u).gap i) then (w.circular K u).ρ i else 0) =
      wt w.right (fun x => p (loc u x - loc u 0)) +
        (if p (fullTurn - loc u 0) then w.balance K else 0) +
        wt w.left (fun x => p (loc u x + fullTurn - loc u 0)) := by
  refine (Fin.sum_univ_fun_getElem (w.circular K u).data (fun d : ℝ × ℝ × ℤ =>
    if p (entryGap (loc u 0) d) then d.2.1 else 0)).trans ?_
  rw [circ_data, List.map_append, List.map_append, List.sum_append, List.sum_append, part_sum,
    part_sum (loc u 0) (fun x => loc u x + fullTurn), wt_reverse, wt_zero_cons, wt_zero_cons]
  congr 2
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ite_iff (by rw [entryGap_zero]) _ _

theorem circ_ordered {w : Word} (hw : w.ordered) (K : ℝ) {u : ℂ} (hu : u ∈ H) :
    (w.circular K u).ordered := by
  have h0 := loc_mem hu 0
  have hl : ∀ m ∈ ((0,0) :: w.left).reverse, m.1 ≤ 0 := fun m hm => by
    rcases List.mem_cons.1 (List.mem_reverse.1 hm) with rfl | hm
    · exact le_rfl
    · exact N14_1.left_nonpos hw hm
  have hr : ∀ m ∈ ((0,0) :: w.right), 0 ≤ m.1 := fun m hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact le_rfl
    · exact N14_1.right_nonneg hw hm
  have hpr : (((0,0) :: w.right : Marks)).Pairwise fun a b => a.1 ≤ b.1 :=
    List.pairwise_cons.2 ⟨fun m hm => N14_1.right_nonneg hw hm, right_pairwise hw⟩
  have hpl : (((0,0) :: w.left : Marks)).Pairwise fun a b => b.1 ≤ a.1 :=
    List.pairwise_cons.2 ⟨fun m hm => N14_1.left_nonpos hw hm, left_pairwise hw⟩
  have hpw : (w.circular K u).data.Pairwise fun a b =>
      entryGap (loc u 0) a ≤ entryGap (loc u 0) b := by
    rw [circ_data]
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩,
      ?_, ?_⟩
    · refine List.pairwise_map.2 (hpr.imp fun {a b} hab => ?_)
      rw [entryGap_zero, entryGap_zero]
      linarith [loc_mono hu hab]
    · intro a ha b hb
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton.1 hb, entryGap_zero, entryGap_zero]
      linarith [(loc_mem hu m.1).2]
    · refine List.pairwise_map.2 (List.pairwise_reverse.2 (hpl.imp fun {a b} hab => ?_))
      rw [entryGap_zero, entryGap_zero]
      linarith [loc_mono hu hab]
    · intro a ha b hb
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 ha
        rw [entryGap_zero, entryGap_zero]
        linarith [(loc_mem hu m'.1).2, (loc_mem hu m.1).1]
      · rw [List.mem_singleton.1 ha, entryGap_zero, entryGap_zero]
        linarith [(loc_mem hu m.1).1]
  have hmem : ∀ d ∈ (w.circular K u).data, entryGap (loc u 0) d ∈ Icc 0 (2*π) := by
    intro d hd
    have hf : fullTurn = 2*π := rfl
    rw [circ_data] at hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
        rw [entryGap_zero, ← hf]
        have h1 := loc_mono hu (hr m hm)
        exact ⟨by linarith, by linarith [(loc_mem hu m.1).2]⟩
      · rw [List.mem_singleton.1 hd, entryGap_zero, ← hf]
        exact ⟨by linarith, by linarith⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
      rw [entryGap_zero, ← hf]
      have h1 := loc_mono hu (hl m hm)
      exact ⟨by linarith [(loc_mem hu m.1).1], by linarith⟩
  refine ⟨fun i j hij => ?_, fun i => hmem _ (List.get_mem _ i)⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.1 hpw i j hlt

theorem circ_low {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {u : ℂ} (hu : u ∈ H)
    (t : ℝ) : -2 < wt w.right (fun x => loc u x - loc u 0 ≤ t) +
        (if fullTurn - loc u 0 ≤ t then w.balance K else 0) +
        wt w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t) := by
  by_cases ht : fullTurn - loc u 0 ≤ t
  · have h1 : wt w.right (fun x => loc u x - loc u 0 ≤ t) = w.total .right := by
      rw [N7_1H.total_eq]
      exact wt_true fun m _ => by linarith [(loc_mem hu m.1).2]
    have h2 := wt_not w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t)
    have h3 : (w.left.map Prod.snd).sum = w.total .left := (N7_1H.total_eq w .left).symm
    have h4 := (wt_left hK hw (fun x => ¬loc u x + fullTurn - loc u 0 ≤ t)
      fun x y _ hyx hy hx => hy (by linarith [loc_mono hu hyx])).2
    have h5 : w.balance K = K-6-w.total .left-w.total .right := rfl
    rw [ite_yes ht, h1, h5]
    linarith
  · have h1 : wt w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t) = 0 :=
      wt_false fun m _ hm => ht (by linarith [(loc_mem hu m.1).1])
    rw [ite_no ht, h1, add_zero, add_zero]
    exact (wt_right hK hw _ fun x y _ hxy hy => by linarith [loc_mono hu hxy]).1

theorem circ_high {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {u : ℂ} (hu : u ∈ H)
    (t : ℝ) : -2 < wt w.right (fun x => t ≤ loc u x - loc u 0) +
        (if t ≤ fullTurn - loc u 0 then w.balance K else 0) +
        wt w.left (fun x => t ≤ loc u x + fullTurn - loc u 0) := by
  by_cases ht : t ≤ fullTurn - loc u 0
  · have h1 : wt w.left (fun x => t ≤ loc u x + fullTurn - loc u 0) = w.total .left := by
      rw [N7_1H.total_eq]
      exact wt_true fun m _ => by linarith [(loc_mem hu m.1).1]
    have h2 := wt_not w.right (fun x => t ≤ loc u x - loc u 0)
    have h3 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
    have h4 := (wt_right hK hw (fun x => ¬t ≤ loc u x - loc u 0)
      fun x y _ hxy hy hx => hy (by linarith [loc_mono hu hxy])).2
    have h5 : w.balance K = K-6-w.total .left-w.total .right := rfl
    rw [ite_yes ht, h1, h5]
    linarith
  · have h1 : wt w.right (fun x => t ≤ loc u x - loc u 0) = 0 :=
      wt_false fun m _ hm => ht (by linarith [(loc_mem hu m.1).2])
    rw [ite_no ht, h1, zero_add, zero_add]
    exact (wt_left hK hw _ fun x y _ hyx hy => by linarith [loc_mono hu hyx]).1

theorem circ_total (w : Word) (K : ℝ) (u : ℂ) : (w.circular K u).total = K-6 := by
  have h1 : (w.circular K u).total = (w.right.map Prod.snd).sum + w.balance K +
      (w.left.map Prod.snd).sum := by
    refine Eq.trans ?_ ((circ_sum w K u (fun _ => True)).trans ?_)
    · exact Finset.sum_congr rfl fun i _ => (ite_yes trivial _ _).symm
    · exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (wt_true (p := fun _ => True) fun _ _ => trivial) (ite_yes trivial _ _))
        (wt_true (p := fun _ => True) fun _ _ => trivial)
  have h3 : (w.left.map Prod.snd).sum = w.total .left := (N7_1H.total_eq w .left).symm
  have h4 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
  have h5 : w.balance K = K-6-w.total .left-w.total .right := rfl
  rw [h1, h3, h4, h5]
  ring

theorem circular35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (u : ℂ) (hu : u ∈ H) :
    let a := w.circular K u
    a.legal ∧ a.total = K-6 ∧ a.strength K = 0 := by
  have hK0 : 0 < K := by linarith
  refine ⟨⟨circ_ordered hw.1.1 K hu, fun x _ => ⟨?_, ?_⟩⟩, circ_total w K u, ?_⟩
  · refine (circ_low hK hw hu x).trans_eq (Eq.symm ?_)
    exact (Finset.sum_congr rfl fun i _ => ite_iff Iff.rfl _ _).trans
      (circ_sum w K u fun y => y ≤ x)
  · refine (circ_high hK hw hu x).trans_eq (Eq.symm ?_)
    exact (Finset.sum_congr rfl fun i _ => ite_iff Iff.rfl _ _).trans
      (circ_sum w K u fun y => x ≤ y)
  · have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
    have hsq : Real.sqrt K*Real.sqrt K = K := Real.mul_self_sqrt hK0.le
    change chi K + (2+(w.circular K u).total)/(2*Real.sqrt K) = 0
    have hchi : chi K = 2/Real.sqrt K - Real.sqrt K/2 := rfl
    have h1 : 2/Real.sqrt K - Real.sqrt K/2 + (2+(K-6))/(2*Real.sqrt K) =
        (K - Real.sqrt K*Real.sqrt K)/(2*Real.sqrt K) := by
      field_simp
      ring
    rw [circ_total, hchi, h1, hsq, sub_self, zero_div]

end IGBlueprint.Lib.N35_3
