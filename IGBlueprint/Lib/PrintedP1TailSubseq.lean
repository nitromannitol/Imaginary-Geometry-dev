import IGBlueprint.Lib.PrintedP1TailIdent

/-!
# A common subsequence on finitely many balls, and the balls

The bounds of the square integrals of the differences of the grounded means give, for finitely many
balls off the later path, one subsequence along which all of them stay bounded. A compact set off a
closed set is covered by such balls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
  QuantumZipper QuantumZipper.K3 LQGMetric
open scoped NNReal Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint.Lib IGBlueprint.Lib.N22_1 IGBlueprint.PrintedIV.Exhaust
  IGBlueprint.PrintedIV.UpTo IGBlueprint.Lib.N22_1Fin

variable {U : Window}

/-- Along a subsequence the square integrals on finitely many balls off the later path are bounded. -/
lemma ae_exists_subseq (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ)
    (hU : properData U m) (W : ℕ → Window) (hW : Exhausts U W) (J : Measure (MaxPair U))
    (hJ : PrintedMaximal p m W J) (F : MaxPair U → ℕ → ℝ × PlaneRay)
    (Mi : ℕ → MaxPair U → Fld U)
    (σ : Ray → WithTop ℝ)
    (hF : ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      ∀ i, (F x i).1 = (x.1 i).exitTime (W i) ∧
      (F x (i+1)).2.absolute (F x i).1 = (F x i).2 ∧ (F x i).2.grounded p m (F x i).1 (Mi i x))
    (hlift : ExitLiftsEnd p m W J σ F) (i : ℕ) (s : Finset (ℚ × ℚ × ℚ))
    (hs : ∀ b ∈ s, (0 : ℝ) < b.2.2) :
    ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      (∀ b ∈ s, Disjoint (closedBall (⟨b.1, b.2.1⟩ : ℂ) (2 * b.2.2))
        (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
      ∀ g : ℕ → ℂ → ℝ,
        (∀ k, IGBlueprint.Harmonic (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k) ∧
          Represents (Mi k x) (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k)) →
        ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ b ∈ s,
          ∫⁻ w in (points U \ (x.1 i).trace ((x.1 i).exitTime (W i)))
              ∩ ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2,
            ENNReal.ofReal ((g (i + φ n) w - g i w) ^ 2) ≤ B := by
  have h := fun b : s => exists_sq_bound p hp U m hU W hW J hJ F Mi σ hF hlift i
    ⟨b.1.1, b.1.2.1⟩ b.1.2.2 (hs b.1 b.2)
  choose B hB Q hQm hQle hQ using h
  set S : ℕ → MaxPair U → ℝ≥0∞ := fun k x => ∑ b ∈ s.attach, Q b k x with hS
  have hSm : ∀ k, AEMeasurable (S k) J := fun k =>
    Finset.aemeasurable_fun_sum _ fun b _ => hQm b k
  have hfin : ∀ᵐ x ∂J, liminf (fun k => S k x) atTop < ⊤ := by
    refine ae_lt_top' (aem_liminf hSm) (ne_top_of_le_ne_top (b := ∑ b ∈ s.attach, B b)
      (ENNReal.sum_ne_top.2 fun b _ => hB b) ?_)
    refine (lintegral_liminf_le' hSm).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun k => ?_))
    rw [hS, lintegral_finsetSum' (f := fun b x => Q b k x) _ fun b _ => hQm b k]
    exact Finset.sum_le_sum fun b _ => hQle b k
  filter_upwards [hfin, ae_all_iff.2 hQ] with x hx hxQ hσ hdis g hg
  set R : ℝ≥0∞ := liminf (fun k => S k x) atTop + 1 with hR
  have hfreq : ∃ᶠ k in atTop, S k x < R :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hx.ne one_ne_zero)
  obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨R, ENNReal.add_ne_top.2 ⟨hx.ne, ENNReal.one_ne_top⟩, φ, hφ, fun n b hb => ?_⟩
  refine (hxQ ⟨b, hb⟩ hσ (hdis b hb) g hg (φ n)).trans (le_trans ?_ (hφR n).le)
  exact Finset.single_le_sum (f := fun b => Q b (φ n) x) (fun _ _ => zero_le)
    (Finset.mem_attach s ⟨b, hb⟩)

/-- A compact set off a closed set is covered by finitely many rational balls whose doubles miss the
closed set. -/
lemma exists_cover {K L : Set ℂ} (hK : IsCompact K) (hL : IsClosed L)
    (hKL : Disjoint K L) :
    ∃ s : Finset (ℚ × ℚ × ℚ), (∀ b ∈ s, (0 : ℝ) < b.2.2 ∧
        Disjoint (closedBall (⟨b.1, b.2.1⟩ : ℂ) (2 * b.2.2)) L) ∧
      K ⊆ ⋃ b ∈ s, ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2 := by
  have h : ∀ z : K, ∃ b : ℚ × ℚ × ℚ, ((0 : ℝ) < b.2.2 ∧
      Disjoint (closedBall (⟨b.1, b.2.1⟩ : ℂ) (2 * b.2.2)) L) ∧
      (z : ℂ) ∈ ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2 := by
    rintro ⟨z, hz⟩
    obtain ⟨d, hd, hdL⟩ := nhds_basis_closedBall.mem_iff.1
      (hL.isOpen_compl.mem_nhds (disjoint_left.1 hKL hz))
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re < z.re + d / 16 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im < z.im + d / 16 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show d / 8 < d / 4 by linarith)
    have hq : dist z (⟨a, b⟩ : ℂ) ≤ d / 8 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      dsimp only
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    refine ⟨(a, b, r), ⟨show (0 : ℝ) < (r : ℝ) by linarith, ?_⟩,
      mem_ball.2 (hq.trans_lt hr1)⟩
    refine disjoint_left.2 fun w hw => hdL (closedBall_subset_closedBall' ?_ hw)
    show 2 * (r : ℝ) + dist (⟨a, b⟩ : ℂ) z ≤ d
    rw [dist_comm]
    linarith
  choose b hb1 hb2 using h
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : K => ball (⟨(b z).1, (b z).2.1⟩ : ℂ) (b z).2.2) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hb2 ⟨z, hz⟩⟩)
  refine ⟨t.image b, fun c hc => ?_, fun z hz => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
    exact hb1 y
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
  exact mem_iUnion₂.2 ⟨b y, Finset.mem_image_of_mem b hy, hzy⟩

/-- Membership in the zero boundary space only sees the values on the open set. -/
lemma dirichletMember_congr {A : Window} {f g : ℂ → ℝ} (h : EqOn f g (points A))
    (hf : dirichletMember A f) : dirichletMember A g := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun φ => ?_⟩
  have e : ∫ z, g z * φ z = ∫ z, f z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show g z * φ z = f z * φ z
    by_cases hz : z ∈ points A
    · rw [h hz]
    · rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ))
        fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]
  rw [e]
  exact hf φ

end IGBlueprint.PrintedIV.Tail
