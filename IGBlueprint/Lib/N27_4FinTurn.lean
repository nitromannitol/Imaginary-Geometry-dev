import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N5_3LiftEdge
import IGBlueprint.Lib.N27_2Turn
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-!
# Node 27.4: the argument of the increments with a prescribed diagonal limit

`W` is injective on the closed half-plane and conformal inside, `α` is a continuous argument of `W'`
that is small near one real point `y₀`. Then the increments of `W` have a symmetric continuous
argument whose diagonal limit is `α` and which vanishes at pairs of real points near `y₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint

/-- The quotient of increments. -/
def quot (W : ℂ → ℂ) (z w : ℂ) : ℂ := (W w - W z) / (w - z)

theorem argOf_exp_eq {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) : cis a = cis b := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha.1
  exact mul_left_cancel₀ hn (ha.2.symm.trans hb.2)

theorem cis_sub (a b : ℝ) : cis (a - b) = cis a / cis b := by
  unfold cis
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

theorem cis_ne (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem argOf_shift {a b x : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) (hx : ArgOf x w) :
    ArgOf (x - (a - b)) w := by
  refine ⟨hx.1, ?_⟩
  rw [cis_sub, cis_sub, argOf_exp_eq ha hb, div_self (cis_ne b), div_one]
  exact hx.2

/-- Two continuous arguments of one function differ by a constant on a connected set. -/
theorem lift_diff {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {a b : X → ℝ} {G : X → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (h1 : ∀ x ∈ S, ArgOf (a x) (G x)) (h2 : ∀ x ∈ S, ArgOf (b x) (G x)) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : a x - b x = a y - b y := by
  have h := N29_5Fin.const_of_exp_one hS (d := fun x => ((a x - b x : ℝ) : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn (ha.sub hb)).mul continuousOn_const)
    (fun x hx => by
      show cis (a x - b x) = 1
      rw [cis_sub, argOf_exp_eq (h1 x hx) (h2 x hx), div_self (cis_ne _)]) hx hy
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h

/-- Two symmetric arguments of the increments differ by one constant. -/
theorem pair_const {S : Set ℂ} (hS : ∀ z ∈ S, IsPreconnected (S \ {z}))
    (hinf : ∀ z z' : ℂ, ∃ v ∈ S, v ≠ z ∧ v ≠ z') {W : ℂ → ℂ} {L M : ℂ → ℂ → ℝ}
    (hL : PairLift S W L) (hM : PairLift S W M) :
    ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ∀ z' ∈ S, ∀ w' ∈ S, z' ≠ w' → L z w - M z w = L z' w' - M z' w' := by
  have key : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ∀ w' ∈ S, z ≠ w' → L z w - M z w = L z w' - M z w' := by
    intro z hz w hw hzw w' hw' hzw'
    have hc : ∀ {N : ℂ → ℂ → ℝ}, PairLift S W N → ContinuousOn (N z) (S \ {z}) := fun hN =>
      hN.1.comp (f := fun w => (z, w)) (continuous_const.prodMk continuous_id).continuousOn
        fun w hw => ⟨hz, hw.1, Ne.symm hw.2⟩
    exact lift_diff (hS z hz) (hc hL) (hc hM) (fun w hw => (hL.2 z hz w hw.1 (Ne.symm hw.2)).1)
      (fun w hw => (hM.2 z hz w hw.1 (Ne.symm hw.2)).1) ⟨hw, hzw.symm⟩ ⟨hw', hzw'.symm⟩
  intro z hz w hw hzw z' hz' w' hw' hzw'
  obtain ⟨v, hv, h1, h2⟩ := hinf z z'
  rw [key z hz w hw hzw v hv h1.symm, (hL.2 z hz v hv h1.symm).2, (hM.2 z hz v hv h1.symm).2,
    key v hv z hz h1 z' hz' h2, (hL.2 v hv z' hz' h2).2, (hM.2 v hv z' hz' h2).2,
    key z' hz' v hv h2.symm w' hw' hzw']

/-- A derivative with values in a half-plane: so are the increments. -/
theorem re_quot {W : ℂ → ℂ} {O : Set ℂ} (ho : IsOpen O) (hcv : Convex ℝ O)
    (hd : DifferentiableOn ℂ W O) {u : ℂ} (h : ∀ z ∈ O, 0 < (u * deriv W z).re) {z w : ℂ}
    (hz : z ∈ O) (hw : w ∈ O) (hne : z ≠ w) : 0 < (u * quot W z w).re := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
  let γ : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O := fun t ht => by
    have := hcv.add_smul_sub_mem hz hw ht
    simpa [γ, Complex.real_smul] using this
  let g : ℝ → ℝ := fun t => (u * (W (γ t) / (w - z))).re
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (u * deriv W (γ t)).re t := by
    intro t ht
    have h1 : HasDerivAt W (deriv W (γ t)) (γ t) :=
      ((hd _ (hγ t ht)).differentiableAt (ho.mem_nhds (hγ t ht))).hasDerivAt
    have h2 : HasDerivAt γ (w - z) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
      simpa [γ] using this
    have h3 : HasDerivAt (fun t => u * (W (γ t) / (w - z))) (u * deriv W (γ t)) t := by
      have h4 := ((h1.comp t h2).div_const (w - z)).const_mul u
      rwa [mul_div_assoc, div_self hwz, mul_one] at h4
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g (fun t => (u * deriv W (γ t)).re) one_pos
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) fun t ht => hg t (Ioo_subset_Icc_self ht)
  have h5 : g 1 - g 0 = (u * quot W z w).re := by
    show (u * (W (γ 1) / (w - z))).re - (u * (W (γ 0) / (w - z))).re = _
    rw [← Complex.sub_re, ← mul_sub, ← sub_div]
    simp [γ, quot]
  rw [sub_zero, div_one, h5] at he
  rw [← he]
  exact h _ (hγ c (Ioo_subset_Icc_self hc))

theorem quot_cont {W : ℂ → ℂ} {S : Set ℂ} (hc : ContinuousOn W S) :
    ContinuousOn (fun p : ℂ × ℂ => quot W p.1 p.2) {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} :=
  ((hc.comp continuous_snd.continuousOn fun _ hp => hp.2.1).sub
    (hc.comp continuous_fst.continuousOn fun _ hp => hp.1)).div
    (continuous_snd.sub continuous_fst).continuousOn fun _ hp => sub_ne_zero.2 hp.2.2.symm

theorem quot_symm (W : ℂ → ℂ) (z w : ℂ) : quot W z w = quot W w z := by
  unfold quot
  rw [← neg_sub (W z), ← neg_sub z, neg_div_neg_eq]

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_rot {β : ℝ} {z : ℂ} (hz : z ≠ 0) : ArgOf (β + (cis (-β) * z).arg) z := by
  have h1 := argOf_arg (mul_ne_zero (cis_ne (-β)) hz)
  refine ⟨hz, ?_⟩
  have h2 : ‖cis (-β) * z‖ = ‖z‖ := by
    rw [norm_mul, cis, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h3 := h1.2
  rw [h2] at h3
  have h4 : cis β * cis (-β) = 1 := by
    unfold cis; rw [← Complex.exp_add]; simp
  have h5 : cis (β + (cis (-β) * z).arg) = cis β * cis (cis (-β) * z).arg := by
    unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [h5, ← mul_assoc, mul_comm (‖z‖ : ℂ), mul_assoc, ← h3, ← mul_assoc, h4, one_mul]

/-- The local argument of the increments. -/
theorem local_lift {W : ℂ → ℂ} {O : Set ℂ} (ho : IsOpen O) (hcv : Convex ℝ O)
    (hd : DifferentiableOn ℂ W O) {β : ℝ} (h : ∀ z ∈ O, 0 < (cis (-β) * deriv W z).re) :
    PairLift O W (fun z w => β + (cis (-β) * quot W z w).arg) ∧
      ∀ z ∈ O, Tendsto (fun w => β + (cis (-β) * quot W z w).arg) (𝓝[≠] z)
        (𝓝 (β + (cis (-β) * deriv W z).arg)) := by
  have hne : ∀ {z : ℂ}, 0 < (cis (-β) * z).re → z ≠ 0 := by
    rintro z hz rfl
    simp at hz
  refine ⟨⟨?_, fun z hz w hw hzw => ⟨argOf_rot (hne (re_quot ho hcv hd h hz hw hzw)), ?_⟩⟩,
    fun z hz => ?_⟩
  · intro p hp
    have h1 := ((quot_cont hd.continuousOn) p hp).const_mul (cis (-β))
    have h2 := (Complex.continuousAt_arg (Or.inl (re_quot ho hcv hd h hp.1 hp.2.1 hp.2.2)))
    exact (ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun x : ℂ × ℂ => cis (-β) * quot W x.1 x.2) h2 h1).const_add β
  · show β + _ = β + _
    rw [quot_symm]
  · have h1 : HasDerivAt W (deriv W z) z := ((hd z hz).differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have h2 := h1.tendsto_slope
    have h3 : Tendsto (fun w => cis (-β) * quot W z w) (𝓝[≠] z) (𝓝 (cis (-β) * deriv W z)) := by
      refine (h2.const_mul _).congr fun w => ?_
      rw [slope_def_field]; rfl
    exact ((Complex.continuousAt_arg (Or.inl (h z hz))).tendsto.comp h3).const_add β

theorem punctured {O : Set ℂ} (ho : IsOpen O) (hp : IsPreconnected O) {z : ℂ} (hz : z ∈ O) :
    IsPreconnected (O \ {z}) := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho z hz
  exact InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hp hr h

theorem open_avoid {O : Set ℂ} (ho : IsOpen O) (hn : O.Nonempty) (z z' : ℂ) :
    ∃ v ∈ O, v ≠ z ∧ v ≠ z' := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨v, hv, h⟩ := (infinite_of_mem_nhds x (ho.mem_nhds hx)).exists_notMem_finite
    (toFinite {z, z'})
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  exact ⟨v, hv, h⟩

theorem PairLift.mono' {S T : Set ℂ} {W : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift T W L) (hS : S ⊆ T) :
    PairLift S W L :=
  ⟨h.1.mono fun _ hp => ⟨hS hp.1, hS hp.2.1, hp.2.2⟩, fun z hz w hw => h.2 z (hS hz) w (hS hw)⟩

/-- On a convex open set where the derivative stays in a half-plane, an argument of the increments
has the diagonal limit `α + c`, and `c` is the constant difference from the local argument. -/
theorem local_diag {W : ℂ → ℂ} {O : Set ℂ} (ho : IsOpen O) (hcv : Convex ℝ O) (hn : O.Nonempty)
    (hd : DifferentiableOn ℂ W O) {β : ℝ} (h : ∀ z ∈ O, 0 < (cis (-β) * deriv W z).re)
    {L : ℂ → ℂ → ℝ} (hL : PairLift O W L) {α : ℂ → ℝ}
    (hα : ∀ z ∈ O, α z = β + (cis (-β) * deriv W z).arg) :
    ∃ c : ℝ, (∀ z ∈ O, ∀ w ∈ O, z ≠ w → L z w = β + (cis (-β) * quot W z w).arg + c) ∧
      ∀ z ∈ O, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z + c)) := by
  obtain ⟨hM, hT⟩ := local_lift ho hcv hd h
  obtain ⟨a, ha, -⟩ := open_avoid ho hn 0 0
  obtain ⟨b, hb, hab, -⟩ := open_avoid ho hn a a
  have hc := pair_const (fun z hz => punctured ho hcv.isPreconnected hz) (open_avoid ho hn) hL hM
  refine ⟨L a b - (β + (cis (-β) * quot W a b).arg), fun z hz w hw hzw => ?_, fun z hz => ?_⟩
  · have := hc z hz w hw hzw a ha b hb hab.symm
    linarith
  · rw [hα z hz]
    refine ((hT z hz).add_const _).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz), self_mem_nhdsWithin] with w hw hw'
    have := hc z hz w hw (Ne.symm hw') a ha b hb hab.symm
    linarith

theorem deriv_cont {W : ℂ → ℂ} {O : Set ℂ} (ho : IsOpen O) (hd : DifferentiableOn ℂ W O) :
    ContinuousOn (deriv W) O := (hd.deriv ho).continuousOn

/-- Near every interior point the argument of the derivative is a rotated principal argument. -/
theorem local_alpha {W : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ W QuantumZipper.H)
    (hα : Lift QuantumZipper.H W α) {z₀ : ℂ} (hz₀ : z₀ ∈ QuantumZipper.H) :
    ∃ r > 0, ball z₀ r ⊆ QuantumZipper.H ∧ (∀ z ∈ ball z₀ r, 0 < (cis (-α z₀) * deriv W z).re) ∧
      ∀ z ∈ ball z₀ r, α z = α z₀ + (cis (-α z₀) * deriv W z).arg := by
  have hH := QuantumZipper.isOpen_H
  have hv : cis (-α z₀) * deriv W z₀ = (‖deriv W z₀‖ : ℂ) := by
    have h1 := (hα.2 z₀ hz₀).2
    have h2 : cis (-α z₀) * cis (α z₀) = 1 := by
      unfold cis; rw [← Complex.exp_add]; simp
    calc _ = cis (-α z₀) * ((‖deriv W z₀‖ : ℂ) * cis (α z₀)) := by rw [← h1]
      _ = (cis (-α z₀) * cis (α z₀)) * (‖deriv W z₀‖ : ℂ) := by ring
      _ = _ := by rw [h2, one_mul]
  have hpos : 0 < ‖deriv W z₀‖ := norm_pos_iff.2 (hα.2 z₀ hz₀).1
  have hc : ContinuousAt (fun z => (cis (-α z₀) * deriv W z).re) z₀ :=
    Complex.continuous_re.continuousAt.comp
      (((deriv_cont hH hd).continuousAt (hH.mem_nhds hz₀)).const_mul _)
  have h0 : 0 < (cis (-α z₀) * deriv W z₀).re := by rw [hv]; exact hpos
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (hH.mem_nhds hz₀) (hc.eventually (lt_mem_nhds h0)))
  have hsub : ball z₀ r ⊆ QuantumZipper.H := fun z hz => (hrs hz).1
  refine ⟨r, hr, hsub, fun z hz => (hrs hz).2, fun z hz => ?_⟩
  have h3 := lift_diff (isPreconnected_ball (x := z₀) (r := r)) (hα.1.mono hsub)
    (b := fun z => α z₀ + (cis (-α z₀) * deriv W z).arg) (G := deriv W)
    (continuousOn_const.add fun w hw => ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun z => cis (-α z₀) * deriv W z) (Complex.continuousAt_arg (Or.inl (hrs hw).2))
      (((deriv_cont hH hd).mono hsub w hw).const_mul _))
    (fun w hw => hα.2 w (hsub hw)) (fun w hw => argOf_rot (hα.2 w (hsub hw)).1) hz (mem_ball_self hr)
  rw [hv, Complex.arg_ofReal_of_nonneg hpos.le, add_zero, sub_self] at h3
  exact sub_eq_zero.1 h3

/-- Near a real point where `α` is small the derivative has a positive real part. -/
theorem near_alpha {W : ℂ → ℂ} {α : ℂ → ℝ} (hα : Lift QuantumZipper.H W α) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) (h : |α z| < π / 2) :
    0 < (cis (-0) * deriv W z).re ∧ α z = 0 + (cis (-0) * deriv W z).arg := by
  have h0 : cis (-0) = 1 := by unfold cis; simp
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : 0 < ‖deriv W z‖ := norm_pos_iff.2 (hα.2 z hz).1
  have h4 : (deriv W z).arg = α z := by
    rw [(hα.2 z hz).2, cis, Complex.arg_real_mul _ h3, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [h0, one_mul, zero_add, h4]
  refine ⟨?_, rfl⟩
  rw [(hα.2 z hz).2, cis, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_pos h3 (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)

end IGBlueprint.Lib.N27_4Fin
