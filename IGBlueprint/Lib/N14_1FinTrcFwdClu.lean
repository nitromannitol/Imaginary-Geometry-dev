import IGBlueprint.Lib.N14_1FinTrcFwdDsk
import IGBlueprint.Lib.N14_1FinTrcFwdGte
import IGBlueprint.Lib.N14_1FinTrcCorFn
import IGBlueprint.Lib.N14_1FinTrcTrfRst

/-!
# Marks which are close to each other act like one mark

`cluster_cut`: two words with all marks on one side, in `[x, x + ε]`, with the same total force. Off the ball of radius `5 ε / 2` the laws of the stopped paths are
comparable, with a constant which does not depend on `ε`, `x` and the words. This is the gate lemma for the half plane off a small half disk (`disk_cut`), in the
coordinate in which this ball has the radius `5 / 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N11_3Fin (seg seg_trace run_cont)

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem sgl_at (j : Side) (q r : ℝ) : (sgl j q r).atSide j = [(q, r)] ∧ (sgl j q r).atSide j.opp = [] := by cases j <;> exact ⟨rfl, rfl⟩

theorem cum_nil {w : Word} {i : Side} (h : w.atSide i = []) (z : ℝ) : w.cum i z = 0 := by
  unfold Word.cum; rw [h]; rfl

theorem cum_sgl (j : Side) (q r z : ℝ) : (sgl j q r).cum j z = if |q| ≤ z then r else 0 := by
  have h := (sgl_at j q r).1
  unfold Word.cum; rw [h]
  simp

theorem cum_zero_of {w : Word} {j : Side} {x z : ℝ} (h : ∀ m ∈ w.atSide j, x ≤ |m.1|) (hz : z < x) : w.cum j z = 0 := by
  unfold Word.cum
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h1 => by linarith [h _ (List.get_mem (w.atSide j) i)]

theorem cum_total_of {w : Word} {j : Side} {x z : ℝ} (h : ∀ m ∈ w.atSide j, |m.1| ≤ x) (hz : x ≤ z) : w.cum j z = w.total j := by
  unfold Word.cum Word.total
  exact Finset.sum_congr rfl fun i _ => ite_eq_left ((h _ (List.get_mem (w.atSide j) i)).trans hz)

theorem sgl_legal {j : Side} {q r : ℝ} (hq : 0 ≤ j.sign * q) (hr : -2 < r) : (sgl j q r).legal := by
  refine ⟨?_, fun i z _ => ?_⟩
  · cases j <;> simp only [Side.sign] at hq
    · have s1 : Subsingleton (Fin (sgl .left q r).left.length) := inferInstanceAs (Subsingleton (Fin 1))
      have s2 : Subsingleton (Fin (sgl .left q r).right.length) := inferInstanceAs (Subsingleton (Fin 0))
      refine ⟨Subsingleton.antitone _, fun i => ?_, Subsingleton.monotone _, fun i => Fin.elim0 i⟩
      have : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim _ _
      rw [this]; show q ≤ 0; linarith
    · have s1 : Subsingleton (Fin (sgl .right q r).left.length) := inferInstanceAs (Subsingleton (Fin 0))
      have s2 : Subsingleton (Fin (sgl .right q r).right.length) := inferInstanceAs (Subsingleton (Fin 1))
      refine ⟨Subsingleton.antitone _, fun i => Fin.elim0 i, Subsingleton.monotone _, fun i => ?_⟩
      have : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim _ _
      rw [this]; show 0 ≤ q; linarith
  · by_cases hi : i = j
    · subst hi; rw [cum_sgl]; split_ifs <;> linarith
    · have : i = j.opp := by cases i <;> cases j <;> simp_all [Side.opp]
      rw [this, cum_nil (sgl_at j q r).2]; norm_num

theorem marks_mem {w : Word} {m : ℝ} (h : m ∈ w.marks) : m = 0 ∨ ∃ i, ∃ p ∈ w.atSide i, p.1 = m := by
  rcases h with h | ⟨i, h⟩ | ⟨i, h⟩
  · exact .inl h
  · exact .inr ⟨.left, _, List.get_mem _ i, h⟩
  · exact .inr ⟨.right, _, List.get_mem _ i, h⟩

/-- The path stopped at a closed set which contains the ball of radius `3` has not visited the ball of radius `5 / 2`. -/
theorem stop_out {c : Curve} {V : Set Sph} (hV : IsClosed V) (hb : pt '' closedBall (0 : ℂ) 3 ⊆ V) (h0 : c.start ∉ pt '' closedBall (0 : ℂ) 3)
    (hc : (c.trace ∩ V).Nonempty) : (c.through V).finish ∈ V ∧ Disjoint (c.through V).trace (pt '' closedBall (0 : ℂ) (5 / 2)) := by
  obtain ⟨p, hp, hp'⟩ := hc
  refine ⟨N14_1FinTrc.through_finish hV hp hp', ?_⟩
  obtain ⟨x, hx, h1, -, h2, -⟩ := N14_1FinTrc.through_seg c hV
  have hs : closedBall (0 : ℂ) (5 / 2) ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have ho : IsOpen (pt '' ball (0 : ℂ) 3) := OnePoint.isOpen_image_coe.2 isOpen_ball
  rw [h2, seg_trace (run_cont c) ⟨le_rfl, zero_le_one⟩ hx, uIcc_of_le hx.1]
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ hin
  have hin' : c.run y ∈ pt '' ball (0 : ℂ) 3 := image_mono hs hin
  have key : ∀ z ∈ Ico 0 x, c.run z ∉ pt '' ball (0 : ℂ) 3 := fun z hz h =>
    h1 z ⟨hz.1, hz.2.le.trans hx.2⟩ hz.2 (hb (image_mono ball_subset_closedBall h))
  rcases hy.2.lt_or_eq with h | rfl
  · exact key y ⟨hy.1, h⟩ hin'
  · rcases hy.1.lt_or_eq with h3 | rfl
    · have h4 : y ∈ closure (Ico 0 y) := by rw [closure_Ico h3.ne]; exact ⟨hy.1, le_rfl⟩
      have h5 := ((run_cont c) y hx).mono (show Ico 0 y ⊆ I from fun z hz => ⟨hz.1, hz.2.le.trans hx.2⟩)
      have h6 := h5.mem_closure_image h4
      obtain ⟨_, h7, ⟨z, hz, rfl⟩⟩ := mem_closure_iff.1 h6 _ ho hin'
      exact key z hz h7
    · exact h0 (image_mono ball_subset_closedBall hin')

theorem mono_cost {u : ℂ → ℝ} {E E' : ℝ} (h : Tfn u E) (hE : E ≤ E') : Tfn u E' := ⟨h.smooth, h.supp, h.cost.trans hE⟩

/-- `cutL` for all closed sets `V`. -/
theorem cutLV {k : ℝ} (hk : ordinary k) (N : ℕ) (B E B₁ ρ : ℝ) (hB : 0 < B) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ d d' h e e' u v σ, Cut N B E B₁ ρ d d' h e e' u v σ → ∀ V : Set Sph, IsClosed V →
      ∀ A : Set Curve, MeasurableSet A → (∀ c ∈ A, c.finish ∈ V ∧ ∀ p ∈ c.trace, ext u p = 0) →
        d.law k {c | c.through V ∈ A} ≤ M * d'.law k {c | c.through V ∈ A} := by
  obtain ⟨M, hM, h⟩ := cutLU hk N B E B₁ ρ hB
  exact ⟨M, hM, fun d d' h' e e' u v σ hC V hV A => h d d' h' e e' u (fun p => ext u (h' p)) v σ
    ⟨hC.fst, hC.snd, hC.bdd, hC.bdd', hC.tu, .self hC.fst.semh hC.tu, hC.one, hC.tv, hC.grad, hC.supp, hC.sgn, hC.low, hC.high, hC.mark, hC.mark',
      hC.read, hC.goal⟩ V hV A⟩

/-- **The gate lemma around a cluster.** -/
theorem cluster_cut {k : ℝ} (hk : ordinary k) (N : ℕ) (B : ℝ) (hB : 0 < B) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (w w' : Word) (j : Side) (q x ε : ℝ),
    q = j.sign * x → 0 < ε → 3 * ε ≤ x → w.legal → w'.legal → (∀ b, (⟨w, b⟩ : ChordData).bounded N B) → (∀ b, (⟨w', b⟩ : ChordData).bounded N B) →
    w.atSide j.opp = [] → w'.atSide j.opp = [] → w.total j = w'.total j → (∀ m ∈ w.atSide j, x ≤ |m.1| ∧ |m.1| ≤ x + ε) →
    (∀ m ∈ w'.atSide j, x ≤ |m.1| ∧ |m.1| ≤ x + ε) → ∀ V : Set Sph, IsClosed V → ∀ S : Set Curve, MeasurableSet S →
    (∀ c ∈ S, c.finish ∈ V ∧ Disjoint c.trace (pt '' closedBall (0 : ℂ) (5 / 2))) →
      (⟨w, scq q ε⟩ : ChordData).law k {c | c.through V ∈ S} ≤ M * (⟨w', scq q ε⟩ : ChordData).law k {c | c.through V ∈ S} := by
  -- the two functions
  obtain ⟨u, E₁, u1, u2, u3, -⟩ := N14_1FinTrcCor.smooth_cut (isCompact_closedBall (0 : ℂ) 2) (isOpen_ball (x := (0 : ℂ)) (ε := 5 / 2))
    (closedBall_subset_ball (by norm_num))
  obtain ⟨v, E₂, v1, v2, v3, -⟩ := N14_1FinTrcCor.smooth_cut (K := (fun y : ℝ => (y : ℂ)) '' Icc 2 3) (V := {z : ℂ | 0 < z.re})
    (isCompact_Icc.image Complex.continuous_ofReal) (isOpen_lt continuous_const Complex.continuous_re) (by
      rintro _ ⟨y, hy, rfl⟩; show 0 < (y : ℂ).re; rw [Complex.ofReal_re]; linarith [hy.1])
  obtain ⟨B₁, hB₁⟩ := (v1.supp.fderiv ℝ).exists_bound_of_continuous (v1.smooth.continuous_fderiv (by simp))
  obtain ⟨ρ, hρ⟩ := v1.supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M, hM, h⟩ := cutLV hk N B (max E₁ E₂) B₁ ρ hB
  refine ⟨M, hM, fun w w' j q x ε hq hε hx hw hw' hb hb' ho ho' ht hm hm' V hV S hS hSV => ?_⟩
  have hx0 : 0 < x := by linarith
  have hqa : |q| = x := by rw [hq]; cases j <;> simp [Side.sign, abs_of_pos hx0]
  have hq0 : q ≠ 0 := fun h => by rw [h, abs_zero] at hqa; exact hx0.ne hqa
  obtain ⟨e, s, D⟩ := disk_cut hq0 hε (by rw [hqa]; exact hx)
  have hΦ : Cht (scq q ε) := scq_cht hε
  have hgood : ∀ {w : Word}, w.legal → (⟨w, scq q ε⟩ : ChordData).good := fun hw =>
    ⟨N5_2.ready_of_legal hw, cht_ext hΦ, by rintro _ ⟨p, hp, rfl⟩; exact hΦ.up hp⟩
  have hbey : ∀ {w : Word}, w.legal → Beyond ⟨w, scq q ε⟩ (scq q ε ∘ e) e := fun hw =>
    ⟨hgood hw, hw, ⟨D.cap.cht.cont, D.cap.cht.inj.mono subset_closure, D.cap.cht.up, D.cap.cht.diff⟩, D.cap.cht.inj, fun _ _ => rfl, D.top, D.cap.cut, D.cap.bank⟩
  have hu0 : ∀ z : ℂ, 5 / 2 ≤ ‖z‖ → u z = 0 := fun z hz => u3 z fun h => by rw [mem_ball_zero_iff] at h; linarith
  -- the far points are joined to the start
  obtain ⟨K, k1, k2, k3, k4⟩ := D.out
  have hK0 : ∀ p ∈ K, ext u ((scq q ε ∘ e) p) = 0 := fun p hp => by
    rcases (k4 p (k2 hp)).2 hp with h1 | ⟨z, h1, h2⟩
    · show ext u (scq q ε (e p)) = 0; rw [h1, scq_pole]; rfl
    · show ext u (scq q ε (e p)) = 0
      rw [h1]
      show u ((ε⁻¹ : ℝ) * z + (-(q / ε) : ℝ)) = 0
      refine hu0 _ ?_
      rw [show ((ε⁻¹ : ℝ) : ℂ) * z + ((-(q / ε) : ℝ) : ℂ) = ((ε⁻¹ : ℝ) : ℂ) * (z - q) by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hε)]
      have : 3 ≤ ε⁻¹ * ‖z - q‖ := by rw [inv_mul_eq_div, le_div_iff₀ hε]; exact h2
      linarith
  have hj : ∀ y : ℝ, (e (realPt y) = pole ∨ ∃ z : ℝ, e (realPt y) = realPt z ∧ 3 * ε ≤ |z - q|) → Joined u (scq q ε ∘ e) (realPt y) := fun y hy =>
    ⟨K, k1, k2, k3, (k4 _ (real_closed y)).1 (hy.imp id fun ⟨z, h1, h2⟩ => ⟨z, h1, by
      rw [← Complex.ofReal_sub, Complex.norm_real]; exact h2⟩), hK0⟩
  have habs : ∀ y : ℝ, 1 ≤ y → 1 ≤ |s * y| ∧ 1 ≤ |-(s * y)| := fun y hy => by
    rw [abs_neg]
    have : |s * y| = |y| := by rcases D.sgn with h | h <;> simp [h]
    rw [this]; exact ⟨hy.trans (le_abs_self y), hy.trans (le_abs_self y)⟩
  have hmark : ∀ {w : Word}, w.atSide j.opp = [] → (∀ m ∈ w.atSide j, x ≤ |m.1| ∧ |m.1| ≤ x + ε) → (∀ m ∈ w.atSide j, 0 ≤ j.sign * m.1) → ∀ y : ℝ, 1 ≤ |y| →
      (e (realPt y) = pole ∨ ∃ m ∈ w.marks, e (realPt y) = realPt m) → Joined u (scq q ε ∘ e) (realPt y) := fun {w} ho hm hs y hy h1 => by
    rcases h1 with h1 | ⟨m, hmm, h1⟩
    · exact hj y (.inl h1)
    exfalso
    rcases marks_mem hmm with rfl | ⟨i, p, hp, rfl⟩
    · have : e (realPt y) = e pole := by rw [h1, D.top]; simp [realPt]
      exact OnePoint.coe_ne_infty _ (D.cap.cht.inj (real_closed y) N17_2Chart.pole_mem this)
    · have hi : i = j := by
        by_contra hi
        have : i = j.opp := by cases i <;> cases j <;> simp_all [Side.opp]
        rw [this, ho] at hp; simp at hp
      subst hi
      obtain ⟨a1, a2⟩ := hm p hp
      have a3 := hs p hp
      rcases D.real y hy with h2 | ⟨z, h2, h3⟩
      · rw [h1] at h2; exact OnePoint.coe_ne_infty _ h2
      · rw [h1] at h2
        have : p.1 = z := by exact_mod_cast OnePoint.coe_injective h2
        rw [← this, hq] at h3
        cases i <;> simp only [Side.sign] at a3 h3
        · rw [abs_of_nonpos (by linarith)] at a1 a2
          have := abs_le.2 (⟨by linarith, by linarith⟩ : -ε ≤ p.1 - -1 * x ∧ p.1 - -1 * x ≤ ε)
          linarith
        · rw [abs_of_nonneg (by linarith)] at a1 a2
          have := abs_le.2 (⟨by linarith, by linarith⟩ : -ε ≤ p.1 - 1 * x ∧ p.1 - 1 * x ≤ ε)
          linarith
  have hsg : ∀ {w : Word}, w.legal → ∀ m ∈ w.atSide j, 0 ≤ j.sign * m.1 := fun {w} hw m hm => by
    obtain ⟨⟨-, o1, -, o2⟩, -⟩ := hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    cases j
    · have := o1 ⟨i, hi⟩; show 0 ≤ -1 * _; have h2 : (w.left[i]'hi).1 ≤ 0 := this
      show 0 ≤ -1 * (w.left[i]'hi).1; linarith
    · have h2 : 0 ≤ (w.right[i]'hi).1 := o2 ⟨i, hi⟩
      show 0 ≤ 1 * (w.right[i]'hi).1; linarith
  -- the values of `v`
  have hval : ∀ y : ℝ, 1 ≤ |y| → Joined u (scq q ε ∘ e) (realPt y) ∨ ∃ z : ℝ, e (realPt y) = realPt z ∧ 2 * ε ≤ |z - q| ∧ |z - q| < 3 * ε := fun y hy => by
    rcases D.real y hy with h1 | ⟨z, h1, h2⟩
    · exact .inl (hj y (.inl h1))
    · rcases lt_or_ge |z - q| (3 * ε) with h3 | h3
      · exact .inr ⟨z, h1, h2, h3⟩
      · exact .inl (hj y (.inr ⟨z, h1, h3⟩))
  refine h ⟨w, scq q ε⟩ ⟨w', scq q ε⟩ (scq q ε ∘ e) e e u v s ⟨hbey hw, hbey hw', hb _, hb' _, mono_cost u1 (le_max_left _ _), fun y hy => ?_,
    mono_cost v1 (le_max_right _ _), hB₁, fun z hz => mem_closedBall_zero_iff.1 (hρ hz), D.sgn, fun y hy => ?_, fun y hy => ?_, hmark ho hm (hsg hw),
    hmark ho' hm' (hsg hw'), fun y hy => ?_, ?_⟩ V hV S hS fun c hc => ⟨(hSV c hc).1, fun p hp => ?_⟩
  · obtain ⟨z, h1, h2⟩ := D.one y hy
    show ext u (scq q ε (e _)) = 1
    rw [h2]; exact u2 z (by rw [mem_closedBall_zero_iff, h1])
  · rcases hval _ (habs y hy.le).1 with h1 | ⟨z, h1, h2, h3⟩
    · exact .inr h1
    · left
      have := D.neg y hy.le z h1 h3
      show ext v (scq q ε (e _)) = 0
      rw [h1, scq_real]
      refine v3 _ fun h4 => ?_
      have h4 : 0 < (((z - q) / ε : ℝ) : ℂ).re := h4
      rw [Complex.ofReal_re] at h4
      exact absurd (div_neg_of_neg_of_pos (by linarith) hε) (not_lt.2 h4.le)
  · rcases hval _ (habs y hy.le).2 with h1 | ⟨z, h1, h2, h3⟩
    · exact .inr h1
    · left
      have := D.pos y hy.le z h1 h3
      show ext v (scq q ε (e _)) = 1
      rw [abs_of_pos (by linarith)] at h2 h3
      rw [h1, scq_real]
      exact v2 _ ⟨_, ⟨by rw [le_div_iff₀ hε]; exact h2, by rw [div_le_iff₀ hε]; exact h3.le⟩, rfl⟩
  · rcases D.real y hy with h1 | ⟨z, h1, h2⟩
    · exact .inl ⟨h1, h1⟩
    · rcases ray_or z j with rfl | h3 | h3
      · exact .inr (.inl ⟨by rw [h1]; simp [realPt], by rw [h1]; simp [realPt]⟩)
      · refine .inr (.inr ⟨j, z, h3, z, h3, h1, h1, ?_⟩)
        have h4 : |z| < x ∨ x + ε ≤ |z| := by
          rw [hq] at h2
          cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at h3 h2
          · rw [abs_of_neg (by linarith)]
            rcases le_abs.1 h2 with h5 | h5
            · left; linarith
            · right; linarith
          · rw [abs_of_pos (by linarith)]
            rcases le_abs.1 h2 with h5 | h5
            · right; linarith
            · left; linarith
        rcases h4 with h4 | h4
        · show w.cum j |z| = w'.cum j |z|
          rw [cum_zero_of (fun m hmm => (hm m hmm).1) h4, cum_zero_of (fun m hmm => (hm' m hmm).1) h4]
        · show w.cum j |z| = w'.cum j |z|
          rw [cum_total_of (fun m hmm => (hm m hmm).2) h4, cum_total_of (fun m hmm => (hm' m hmm).2) h4, ht]
      · exact .inr (.inr ⟨j.opp, z, h3, z, h3, h1, h1, by show w.cum _ _ = w'.cum _ _; rw [cum_nil ho, cum_nil ho']⟩)
  · obtain ⟨z, h1, h2⟩ := D.goal
    exact .inl ⟨z, h1, h2, h2⟩
  · induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine hu0 z (le_of_not_gt fun h1 => disjoint_left.1 (hSV c hc).2 hp ⟨z, ?_, rfl⟩)
      rw [mem_closedBall_zero_iff]; exact h1.le

end IGBlueprint.Lib.N14_1FinTrcFwd
