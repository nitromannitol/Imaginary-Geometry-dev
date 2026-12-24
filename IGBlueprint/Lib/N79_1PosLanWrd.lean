import IGBlueprint.Lib.N79_1PosLanOri
import IGBlueprint.Lib.N79_1PosTub
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N42_1Angle

/-!
# Step 1a of 79.1, `LandStep`: the partial sums of the word along the two ends of the band

`left_cum`: on the inner edge the sums are 0 (first line) or the weights of the pair (second line). `right_crit`: on the outer edge they are
`-2` and `q - 4`, both above the critical weight `q / 2 - 4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective value_pt pt_ne)
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem realPt_inj)

local notation "band" => N79_1Pos.band

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η δ : ℝ} {j : Bool} {T : N79_1Pos.Tube} {f : SphereMap}

/-- Near a point of one end of the band the real line stays on this end. -/
theorem Cht.near_edge (h : Cht I m j δ f) {x₀ e : ℝ} (he : e = 0 ∨ e = I.modulus) (h1 : (value (f (realPt x₀))).re = e)
    (h2 : |hg I m j (value (f (realPt x₀)))| < δ * I.modulus) :
    ∀ᶠ x : ℝ in 𝓝 x₀, (value (f (realPt x))).re = e ∧ |hg I m j (value (f (realPt x)))| < δ * I.modulus := by
  have hI := h.mod
  have h3 : Tendsto (fun x : ℝ => f (realPt x)) (𝓝 x₀) (𝓝 (f (realPt x₀))) :=
    (h.chart.1.2 _ (realPt_mem x₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_pt.comp Complex.continuous_ofReal).tendsto x₀, .of_forall fun y => realPt_mem y⟩)
  set O : Set ℂ := {w | |w.re - e| < I.modulus} ∩ {w | |hg I m j w| < δ * I.modulus} with hO
  have hOo : IsOpen O := (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter (isOpen_lt hg_cont.abs continuous_const)
  obtain ⟨w₀, -, e0⟩ := h.maps (realPt_mem x₀)
  rw [e0, value_pt] at h1 h2
  have hmO : f (realPt x₀) ∈ pt '' O := ⟨w₀, ⟨by show |w₀.re - e| < _; rw [h1, sub_self, abs_zero]; exact hI, h2⟩, e0.symm⟩
  filter_upwards [h3.eventually ((OnePoint.isOpenMap_coe _ hOo).mem_nhds hmO)] with x hx
  obtain ⟨w, hw, e1, hn⟩ := h.edge x
  obtain ⟨w', hw', e'⟩ := hx
  have := pt_injective (e'.trans e1)
  subst this
  rw [e1, value_pt]
  refine ⟨?_, hw'.2⟩
  have h5 : w'.re = 0 ∨ w'.re = I.modulus := by
    by_contra hc
    push Not at hc
    exact hn ⟨⟨lt_of_le_of_ne hw.1.1 (Ne.symm hc.1), lt_of_le_of_ne hw.1.2 hc.2⟩, hw'.2⟩
  have h6 := abs_lt.1 (show |w'.re - e| < I.modulus from hw'.1)
  rcases he with he | he <;> rcases h5 with h5 | h5 <;> rw [he, h5] at h6 <;> first | (exfalso; linarith [h6.1, h6.2]) | (rw [he, h5])

/-- A point a little further out, off a countable set, with the same partial sum. -/
theorem pick {w : Word} (hw : w.ordered) (s : Side) (r : ℝ) {N : Set ℝ} (hN : N.Countable) {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 (s.sign * r), Q x) :
    ∃ z, r < z ∧ s.sign * z ∉ N ∧ Q (s.sign * z) ∧ w.cum s z = w.cum s r := by
  have h1 : ∀ᶠ z in 𝓝[>] r, Q (s.sign * z) :=
    ((continuous_const.mul continuous_id).tendsto r).eventually hQ |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h1.and (N7_3Fin.cum_right_cont hw s r))
  have h3 : ((fun z : ℝ => s.sign * z) ⁻¹' N).Countable := hN.preimage_of_injOn fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
  obtain ⟨z, hz, hz'⟩ := (h3.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
  exact ⟨z, hz'.1, hz, h2 hz'⟩

theorem start_eq : I.start j = pt (mark I j * Complex.I) := by
  cases j <;> simp [AnnularCut.start, mark]

theorem cht_of (hI : 0 < I.modulus) (hη : 0 < η) (hT : T.fits p I m η j) : Cht I m j (2 * η) T.chart :=
  ⟨hI, by linarith, by have := hT.1; rwa [start_eq] at this⟩

theorem breaks_countable (w : Word) : ((w.breaks : Set ℝ) ∪ w.marks).Countable := by
  refine (Finset.countable_toSet _).union ?_
  rw [← N7_1H.coe_marksF]; exact Finset.countable_toSet _

theorem lam_pos (hp : p.good) : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)

theorem ray_abs {s : Side} {z : ℝ} (hz : 0 < z) : s.sign * z ∈ s.ray ∧ |s.sign * z| = z := by
  cases s <;> simp [Side.ray, Side.sign, hz, abs_of_pos hz]

/-- **The sums on the inner edge.** -/
theorem left_cum (hp : p.good) (hI : 0 < I.modulus) (hη : 0 < η) (hR : RibbonFits I m η) (hT : T.fits p I m η j) {s : Side} {r : ℝ} (hr : 0 ≤ r)
    (h1 : (value (T.chart (realPt (s.sign * r)))).re = 0) (h2 : |hg I m j (value (T.chart (realPt (s.sign * r))))| < 2 * η * I.modulus) :
    T.word.cum s r = if j then (if s = .right then p.right else p.left) else 0 := by
  have hC := cht_of hI hη hT
  have ho := hT.2.2.2.1.1
  have hL := lam_pos hp
  obtain ⟨z, hz, hzN, ⟨h3, h4⟩, h5⟩ := pick ho s r (breaks_countable T.word) (hC.near_edge (.inl rfl) h1 h2)
  rw [mem_union, not_or] at hzN
  have hz0 : 0 < z := hr.trans_lt hz
  obtain ⟨hray, habs⟩ := ray_abs (s := s) hz0
  have h6 := N42_1Fin.heights_cum (k := p.q) ho hray hzN.2
  rw [habs, h5] at h6
  obtain ⟨w, -, e⟩ := hC.maps (realPt_mem (s.sign * z))
  rw [e, value_pt] at h3 h4
  have h7 := (hT.2.2.2.2 _ hzN.1).1 w.im (by rw [e]; congr 1; apply Complex.ext <;> simp [h3])
  have h8 : hg I m j w = w.im - mark I j := by unfold hg; rw [h3]; ring
  rw [h8] at h4
  have h9 : (s = .right → w.im < mark I j) ∧ (s = .left → mark I j < w.im) := by
    constructor
    · rintro rfl
      have := hC.right hT.2.1 hT.2.2.1 (x := Side.right.sign * z) (by simpa [Side.sign] using hz0)
      rw [e, value_pt, h8] at this; linarith
    · rintro rfl
      have := hC.left hT.2.1 hT.2.2.1 (x := Side.left.sign * z) (by simpa [Side.sign] using hz0)
      rw [e, value_pt, h8] at this; linarith
  have hb : 0 < 2 * η * I.modulus := by positivity
  cases s
  · have h10 := h9.2 rfl
    rw [left_read hb hR j h4.le h10.ne', ite_eq_left h10, h6] at h7
    simp only [Side.sign] at h7
    cases j
    · simp only [topH, Bool.false_eq_true, ite_false] at h7 ⊢
      have : lam p.q * T.word.cum .left r = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hL.ne'
    · simp only [topH, ite_true, reduceCtorEq, ite_false] at h7 ⊢
      unfold PairParameters.left
      field_simp
      linarith
  · have h10 := h9.1 rfl
    rw [left_read hb hR j h4.le h10.ne, ite_eq_right (not_lt.2 h10.le), h6] at h7
    simp only [Side.sign] at h7
    cases j
    · simp only [lowH, Bool.false_eq_true, ite_false] at h7 ⊢
      have : lam p.q * T.word.cum .right r = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hL.ne'
    · simp only [lowH, ite_true] at h7 ⊢
      unfold PairParameters.right
      field_simp
      linarith

/-- The heights whose place in the period is in a finite set. -/
theorem countable_turns (F : Finset ℝ) : {y : ℝ | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ F}.Countable := by
  refine (countable_iUnion fun n : ℤ => (F.finite_toSet.image fun a => a + fullTurn * n).countable).mono fun y hy => ?_
  exact mem_iUnion.2 ⟨⌊y / fullTurn⌋, _, hy, by simp⟩

/-- **The sums on the outer edge.** -/
theorem right_crit (hp : p.good) (hI : I.marked) (hM : I.outer.matched p) (hη : 0 < η) (hR : RibbonFits I m η) (hT : T.fits p I m η j)
    {s : Side} {r : ℝ} (hr : 0 ≤ r) (h1 : (value (T.chart (realPt (s.sign * r)))).re = I.modulus)
    (h2 : |hg I m j (value (T.chart (realPt (s.sign * r))))| < 2 * η * I.modulus) : crit p.q < T.word.cum s r := by
  have hI0 : 0 < I.modulus := hI.2.2.2.1
  have hC := cht_of hI0 hη hT
  have ho := hT.2.2.2.1.1
  have hL := lam_pos hp
  have hN : ((T.word.breaks : Set ℝ) ∪ T.word.marks ∪ {x : ℝ | (value (T.chart (realPt x))).re = I.modulus ∧
      (value (T.chart (realPt x))).im ∈ {y : ℝ | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ I.rightBank.changes}}).Countable := by
    refine (breaks_countable T.word).union ?_
    refine MapsTo.countable_of_injOn (f := fun x : ℝ => (value (T.chart (realPt x))).im) (fun x hx => hx.2) ?_ (countable_turns I.rightBank.changes)
    intro a ha b hb e
    obtain ⟨wa, -, ea⟩ := hC.maps (realPt_mem a)
    obtain ⟨wb, -, eb⟩ := hC.maps (realPt_mem b)
    simp only [mem_ofPred_eq, ea, eb, value_pt] at ha hb e
    have : wa = wb := Complex.ext (ha.1.trans hb.1.symm) e
    exact realPt_inj (hC.inj (realPt_mem a) (realPt_mem b) (by rw [ea, eb, this]))
  obtain ⟨z, hz, hzN, ⟨h3, h4⟩, h5⟩ := pick ho s r hN (hC.near_edge (.inr rfl) h1 h2)
  rw [mem_union, mem_union, not_or, not_or] at hzN
  have hz0 : 0 < z := hr.trans_lt hz
  obtain ⟨hray, habs⟩ := ray_abs (s := s) hz0
  have h6 := N42_1Fin.heights_cum (k := p.q) ho hray hzN.1.2
  rw [habs, h5] at h6
  obtain ⟨w, -, e⟩ := hC.maps (realPt_mem (s.sign * z))
  have hch : w.im - fullTurn * (⌊w.im / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun hc =>
    hzN.2 ⟨h3, by rw [e, value_pt]; exact hc⟩
  rw [e, value_pt] at h3 h4
  have h7 := (hT.2.2.2.2 _ hzN.1.1).2.1 w.im (by rw [e]; congr 1; apply Complex.ext <;> simp [h3]) hch
  have h8 : hg I m j w = w.im - goal I m j := by unfold hg; rw [h3]; rfl
  rw [h8] at h4
  obtain ⟨c, hc, hc'⟩ := hM.2 j
  obtain ⟨a1, a2, a3⟩ := right_height (p := p) hI hch
  have h9 := hc' _ (hR.1 j w.im h4.le)
  simp only [sub_add_cancel] at h9
  have h10 : I.rightHeight p w.im + turn p j = c := by rw [a3]; exact h9 a1 a2
  rw [h10, h6] at h7
  have hchi : π * chi p.q = lam p.q * (2 - p.q / 2) := by
    have h11 := N42_1Angle.chi_lam_ratio (k := p.q) hp.1.1
    unfold avoid at h11
    have h12 : π * chi p.q = lam p.q * (π * (chi p.q / lam p.q)) := by field_simp
    rw [h12, h11]; ring
  have hq4 := hp.1.2
  have hq0 := hp.1.1
  have key : lam p.q * T.word.cum s r = lam p.q * (-2) ∨ lam p.q * T.word.cum s r = lam p.q * (p.q - 4) := by
    cases s
    · have hx : ¬ 0 < Side.left.sign * z := by simp [Side.sign, hz0.le]
      rw [ite_eq_right hx] at h7
      simp only [Side.sign] at h7
      rcases hc with hc | hc <;> rw [hc] at h7
      · right; linarith
      · left; linarith
    · have hx : 0 < Side.right.sign * z := by simpa [Side.sign] using hz0
      rw [ite_eq_left hx] at h7
      simp only [Side.sign] at h7
      rcases hc with hc | hc <;> rw [hc] at h7
      · left; linarith
      · right; linarith
  unfold crit
  rcases key with h | h <;> rw [mul_left_cancel₀ hL.ne' h] <;> linarith

end IGBlueprint.Lib.N79_1PosLan
