import IGBlueprint.Lib.N43_2FinLate

/-!
# Node 43.2: null sets from the steps

`nullStep_of`: `NullStep` from `TailStep` and `ShiftStep`. By `ShiftStep` the seeds which miss the null set inside every
rational half-disc over an interval without changes are dense. If the given ray lands in the null set, then by `TailStep` a ray
from one of these seeds does so too, inside such a half-disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- A dense list inside a set which is dense in the half-plane. -/
theorem exists_list {G : Set ℂ} (hG : G ⊆ H) (hd : H ⊆ closure G) : ∃ d : ℕ → ℂ, denseList hWin d ∧ ∀ i, d i ∈ G := by
  have hne : Nonempty G := by
    have h1 : (closure G).Nonempty := ⟨Complex.I, hd (show (0 : ℝ) < Complex.I.im by simp)⟩
    exact (closure_nonempty_iff.1 h1).to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq G
  refine ⟨fun n => (u n : ℂ), ⟨?_, fun x hx => ?_⟩, fun i => (u i).2⟩
  · rintro _ ⟨n, rfl⟩; exact hG (u n).2
  · refine closure_minimal (fun y hy => ?_) isClosed_closure (hd hx)
    have h2 := image_closure_subset_closure_image continuous_subtype_val
      (mem_image_of_mem (Subtype.val : G → ℂ) (hu ⟨y, hy⟩))
    rwa [← range_comp] at h2

/-- The rational half-discs over intervals without changes. -/
def OkBall (b : Steps) (i : ℚ × ℚ × ℚ) : Prop :=
  (0 : ℝ) < i.2.1 ∧ (i.2.1 : ℝ) < i.2.2 ∧ Disjoint (Metric.ball (i.1 : ℝ) i.2.2) (b.changes : Set ℝ)

theorem exists_okBall (b : Steps) {x : ℝ} (hx : x ∉ (b.changes : Set ℝ)) :
    ∃ i, OkBall b i ∧ x ∈ Metric.ball (i.1 : ℝ) (i.2.1 : ℝ) := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 b.changes.finite_toSet.isClosed.isOpen_compl x hx
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show x < x + ε / 8 by linarith)
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show ε / 8 < ε / 4 by linarith)
  obtain ⟨r', s1, s2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  refine ⟨(c, r, r'), ⟨by dsimp only; linarith, by dsimp only; linarith, disjoint_left.2 fun y hy hyS => h1 ?_ hyS⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
    dsimp only at hy
    constructor <;> linarith [hy.1, hy.2]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only
    constructor <;> linarith

/-- **The ray misses a null set**, from the steps. -/
theorem nullStep_of (h1 : TailStep) (h2 : ShiftStep) : NullStep := by
  intro k θ b z hk hb hz A hA hA0
  let G : Set ℂ := {w | w ∈ H ∧ ∀ i : ℚ × ℚ × ℚ, OkBall b i → w ∈ hBall i.1 i.2.1 → ∀ᵐ h ∂b.law, ∀ x ∈ A,
    ¬ (Lands k θ b w h (realPt x) ∧ ∀ s ∈ Lv k θ b w h, Xr k θ b w h s ∈ hBall i.1 i.2.1)}
  have hGd : H ⊆ closure G := by
    intro w hw
    have h3 : ∀ᵐ t : ℝ, ∀ i : ℚ × ℚ × ℚ, OkBall b i → w + t ∈ hBall i.1 i.2.1 → ∀ᵐ h ∂b.law, ∀ x ∈ A,
        ¬ (Lands k θ b (w + t) h (realPt x) ∧ ∀ s ∈ Lv k θ b (w + t) h, Xr k θ b (w + t) h s ∈ hBall i.1 i.2.1) := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : OkBall b i
      · filter_upwards [h2 k θ b i.1 i.2.1 i.2.2 hk hb hi.1 hi.2.1 hi.2.2 A hA0 w hw] with t ht _
        exact ht
      · exact ae_of_all _ fun t h => absurd h hi
    have h4 := Measure.dense_of_ae h3
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht, h5⟩ := h4.exists_dist_lt 0 hε
    refine ⟨w + t, ⟨?_, ht⟩, ?_⟩
    · show 0 < (w + t).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
    · rw [dist_comm, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real]
      rwa [dist_comm, Real.dist_eq, sub_zero] at h5
  obtain ⟨d, hd, hdG⟩ := exists_list (fun w hw => hw.1) hGd
  have h3 : ∀ᵐ h ∂b.law, ∀ (n : ℕ) (i : ℚ × ℚ × ℚ), OkBall b i → d n ∈ hBall i.1 i.2.1 → ∀ x ∈ A,
      ¬ (Lands k θ b (d n) h (realPt x) ∧ ∀ s ∈ Lv k θ b (d n) h, Xr k θ b (d n) h s ∈ hBall i.1 i.2.1) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hi : OkBall b i ∧ d n ∈ hBall i.1 i.2.1
    · exact ((hdG n).2 i hi.1 hi.2).mono fun h h4 _ _ => h4
    · exact ae_of_all _ fun h a b => absurd ⟨a, b⟩ hi
  have h4 : ∀ᵐ h ∂b.law, ∀ n, N28_2Fin.Fine (around hWin (d n)) (halfRay k θ b (d n) h) :=
    ae_all_iff.2 fun n => ae_fine_half hk hb (hdG n).1
  filter_upwards [h1 k θ b z d hk hb hz hd, h3, h4, ae_fine_half (θ := θ) hk hb hz] with h h5 h6 h7 h8 x hx hL
  obtain ⟨i, hi, hxi⟩ := exists_okBall b (disjoint_left.1 hA hx)
  have hP : Path z (Xr k θ b z h) (Lv k θ b z h) := path_of_fine h8
  -- the end of the ray is in the disc
  have hO : pt '' Metric.ball ((i.1 : ℝ) : ℂ) (i.2.1 : ℝ) ∈ 𝓝 (realPt x) := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.image_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
    rw [Metric.mem_ball, Complex.dist_of_im_eq (by simp)]
    simpa using hxi
  obtain ⟨a, ha, h9⟩ := (mem_late hP.ne).1 ((lands_iff.1 hL) hO)
  obtain ⟨n, h10, h11, h12⟩ := h5 _ Metric.isOpen_ball a ha (fun t ht hat => by
    obtain ⟨v, hv, h10⟩ := h9 ⟨ht, hat⟩
    exact OnePoint.coe_injective h10 ▸ hv) _ hL
  exact h6 n i hi ⟨(hdG n).1, h10⟩ x hx ⟨h12, fun s hs => ⟨(path_of_fine (h7 n)).maps hs, h11 s hs⟩⟩

end IGBlueprint.Lib.N43_2Fin
