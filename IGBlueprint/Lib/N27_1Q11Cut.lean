import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N24_3FinPull

/-!
# Node 27.1, piece Q11: cuts of rays and of their images

`exitRay_absolute`: the cut of a cut. For a walk `γ` through the exhausting windows of `V` (no admissibility is
needed): `Walks.stop_read` reads the clock from the ray stopped at the exit from an inner window, and
`Walks.stop_stop` cuts the stopped ray at a smaller window. `img_cut`: the image of a stopped ray, cut at the
image of a smaller window, is the image of the cut ray, also with another collar (`ell_indep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q11

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (Adm Leaves SamePast exitTime_le exitTime_congr leaves_congr leaves_of absolute_absolute)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- The cut of a cut. -/
theorem exitRay_absolute {e : PlaneRay} {W : Window} {T : ℝ} (hl : Leaves W e) (hT : e.exitTime W ≤ T) :
    (e.absolute T).exitTime W = e.exitTime W ∧ (e.absolute T).exitRay W = e.exitRay W := by
  have h1 := exitTime_congr (SamePast.absolute e T) hl hT
  refine ⟨h1, ?_⟩
  show (e.absolute T).absolute _ = e.absolute _
  rw [h1]
  exact absolute_absolute e hT

section Walk

variable {V W W' : Window} {γ : Ray}

theorem walk_mono (h : N25_6Fin.Walks V γ) {i j : ℕ} (hij : i ≤ j) : points (exhauster V i) ⊆ points (exhauster V j) :=
  monotone_nat_of_le_succ (f := fun n => points (exhauster V n)) h.nested hij

theorem walk_leaves (h : N25_6Fin.Walks V γ) (h0 : (0 : ℂ) ∈ points W) {n : ℕ} (hn : points W ⊆ points (exhauster V n)) :
    Leaves W (γ n) ∧ (γ n).exitTime W ≤ Ray.endTime V γ n := by
  have h1 : (γ n).η (Ray.endTime V γ n) ∉ points W := fun h2 => (h.cons n).1.1 (hn h2)
  exact ⟨leaves_of h0 (h.geo n).1 (h.continuous_η n) ⟨_, h1⟩, exitTime_le h0 (h.geo n).1 h1⟩

theorem walk_exit_const (h : N25_6Fin.Walks V γ) (h0 : (0 : ℂ) ∈ points W) {n m : ℕ}
    (hn : points W ⊆ points (exhauster V n)) (hm : points W ⊆ points (exhauster V m)) :
    (γ n).exitRay W = (γ m).exitRay W := by
  wlog hnm : n ≤ m generalizing n m
  · exact (this hm hn (le_of_not_ge hnm)).symm
  obtain ⟨h1, h2⟩ := walk_leaves h h0 hn
  have h3 := N27_1Fin.past_absolute h hnm (le_refl (Ray.endTime V γ n))
  have hs : SamePast (γ n) (γ m) (Ray.endTime V γ n) := by
    have a1 := SamePast.absolute (γ n) (Ray.endTime V γ n)
    have a2 := (SamePast.absolute (γ m) (Ray.endTime V γ n)).symm
    rw [← h3] at a2
    exact ⟨a1.U.trans a2.U, a1.X.trans a2.X, a1.η.trans a2.η⟩
  show (γ n).absolute _ = (γ m).absolute _
  rw [exitTime_congr hs h1 h2]
  exact hs.absolute_eq h2

/-- The level at which the ray is stopped. -/
theorem walk_level (h : N25_6Fin.Walks V γ) (hc : ⋃ i, points (exhauster V i) = points V) (hW : insideCompactly W V) :
    ∃ n, points W ⊆ points (exhauster V n) ∧ Ray.stop V W γ = (γ n).exitRay W := by
  have hne : {j | insideCompactly W (exhauster V j)}.Nonempty := by
    have hcov : closure (points W) ⊆ ⋃ k, points (exhauster V k) := by rw [hc]; exact hW.2
    obtain ⟨n, hn⟩ := hW.1.elim_directed_cover (fun k => points (exhauster V k))
      (fun k => (exhauster V k).isOpen) hcov
      (directed_of_isDirected_le (monotone_nat_of_le_succ (f := fun n => points (exhauster V n)) h.nested))
    exact ⟨n, hW.1, hn⟩
  exact ⟨_, subset_closure.trans (Nat.sInf_mem hne).2, rfl⟩

/-- **The clock of a walk is read from the stopped ray.** -/
theorem stop_read (h : N25_6Fin.Walks V γ) (hc : ⋃ i, points (exhauster V i) = points V) (h0 : (0 : ℂ) ∈ points W)
    (hW : insideCompactly W V) {t : ℝ} (ht : t ≤ (Ray.stop V W γ).exitTime W) :
    t ∈ Alive V γ ∧ Ray.logPath V γ t = (Ray.stop V W γ).tipLog t ∧ posAt V γ t = (Ray.stop V W γ).η t := by
  obtain ⟨n, hn, e⟩ := walk_level h hc hW
  obtain ⟨h1, h2⟩ := walk_leaves h h0 hn
  have h3 := (exitRay_absolute h1 le_rfl).1
  rw [e] at ht ⊢
  have ht' : t ≤ (γ n).exitTime W := by rw [← h3]; exact ht
  obtain ⟨h4, h5⟩ := h.read (ht'.trans h2)
  refine ⟨⟨n, ht'.trans h2⟩, h4.trans (N29_1.tipLog_absolute ht').symm, h5.trans ?_⟩
  exact (SamePast.absolute (γ n) _).η ht'

/-- **The cut of a stopped walk.** -/
theorem stop_stop (h : N25_6Fin.Walks V γ) (hc : ⋃ i, points (exhauster V i) = points V) (h0 : (0 : ℂ) ∈ points W)
    (hW' : insideCompactly W' V) (hWW : points W ⊆ points W') :
    (Ray.stop V W' γ).exitRay W = Ray.stop V W γ := by
  have hW : insideCompactly W V := ⟨hW'.1.of_isClosed_subset isClosed_closure (closure_mono hWW),
    (closure_mono hWW).trans hW'.2⟩
  obtain ⟨n, hn, e⟩ := walk_level h hc hW
  obtain ⟨m, hm, e'⟩ := walk_level h hc hW'
  obtain ⟨h1, -⟩ := walk_leaves h h0 (hWW.trans hm)
  obtain ⟨h2, -⟩ := walk_leaves h (hWW h0) hm
  rw [e, e', walk_exit_const h h0 hn (hWW.trans hm)]
  exact (exitRay_absolute h1 (exitTime_le h0 (h.geo m).1 fun h3 => h2.1 (hWW h3))).2

end Walk

/-! ### Images -/

open IGBlueprint.Lib.N24_3Fin

section Img

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O C₂ O₂ : Set ℂ} {h h₂ : ℝ} {C' O' C₂' O₂' : Set ℂ} {h' h₂' : ℝ}

/-- The lift on the circle does not depend on the collar. -/
theorem ell_indep (S : Setup U V f g a C O h C' O' h') (S₂ : Setup U V f g a C₂ O₂ h₂ C₂' O₂' h₂') {K : Set ℂ}
    (hK : Hull K) (h1 : K ⊆ C) (h2 : K ⊆ C₂) (h3 : f '' K ⊆ C') (x : ℝ) : ell f a h K x = ell f a h₂ K x := by
  have hK' := S.c.hull hK (S.cl.KU h1)
  refine (ell_strictMono S.c.symm S.cl' hK' h3 (a := fun z => -a (f z))).injective ?_
  rw [ell_symm S.c S.cl hK h1 S.cl' h3, ell_symm S.c S₂.cl hK h2 S.cl' h3]

theorem img_indep (S : Setup U V f g a C O h C' O' h') (S₂ : Setup U V f g a C₂ O₂ h₂ C₂' O₂' h₂') {e : PlaneRay}
    {T : ℝ} (m : Emb f C C' e T) (m₂ : Emb f C₂ C₂' e T) : imgRay f a h e T = imgRay f a h₂ e T := by
  have hl := fun r => back_le S m r
  have key : ∀ r x, ell f a h (e.trace (back f e T r)) x = ell f a h₂ (e.trace (back f e T r)) x := fun r x =>
    ell_indep S S₂ (m.hull (hl r)) (m.sC (hl r)) (m₂.sC (hl r)) (m.sC' (hl r)) x
  unfold imgRay
  simp only [key]

end Img

/-- **The image of a stopped ray, cut at the image of a smaller window**, is the image of the cut ray. -/
theorem img_cut {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O C₂ O₂ : Set ℂ} {h h₂ : ℝ} {C' O' C₂' O₂' : Set ℂ}
    {h' h₂' : ℝ} {B B₂ : Window} (X : Ctx U V f g a C O h C' O' h' B) (X₂ : Ctx U V f g a C₂ O₂ h₂ C₂' O₂' h₂' B₂)
    (hB : points B ⊆ points B₂) {p : Seed} {e : PlaneRay} (hA : Adm p B₂ e) :
    (imgE f a h₂ B₂ e).exitRay (win (f '' points B)) = imgE f a h B (e.exitRay B) := by
  have h0 : (0 : ℂ) ∈ points B := X.exB.1
  have m := emb_of X₂ hA
  have hA' := hA.restrict h0 hB
  have eT := hA.exitTime_restrict h0 hB
  have hτ : e.exitTime B ≤ e.exitTime B₂ := hA.le_exit h0 hB
  have hl := hA.leaves_sub h0 hB
  have m₁ : Emb f C C' (e.exitRay B) (e.exitTime B) := by
    have := emb_of X hA'
    rwa [eT] at this
  have m₂ : Emb f C C' e (e.exitTime B) := m₁.congr (SamePast.absolute e _).symm
  -- the exit time of the image
  have h1 : (imgE f a h₂ B₂ e).exitTime (win (f '' points B)) = clk f e (e.exitTime B) := by
    show sInf {s | (imgE f a h₂ B₂ e).η s ∉ points (win (f '' points B))} = _
    rw [X.pts]
    refine IsLeast.csInf_eq ⟨?_, fun r hr => ?_⟩
    · show (imgRay f a h₂ e _).η _ ∉ _
      rw [img_eta X₂.S m hτ]
      rintro ⟨y, hy, hye⟩
      have hin : e.η (e.exitTime B) ∈ points U :=
        X₂.S.cl.KU (m.sC hτ) (mem_insert_of_mem _ ⟨_, self_mem_Iic, rfl⟩)
      exact hl.1 (X.S.c.bij.injOn (X.le hy) hin hye ▸ hy)
    · by_contra! h3
      obtain ⟨s, hs, rfl⟩ := exists_clk X₂.S (m.mono hτ) h3.le
      have h4 : s < e.exitTime B := lt_of_le_of_ne hs fun h4 => absurd h3 (by rw [h4]; exact lt_irrefl _)
      refine hr ?_
      show (imgRay f a h₂ e _).η _ ∈ _
      rw [img_eta X₂.S m (hs.trans hτ)]
      exact ⟨_, hl.2 s h4, rfl⟩
  show (imgRay f a h₂ e _).absolute ((imgE f a h₂ B₂ e).exitTime (win (f '' points B))) = _
  rw [h1, img_past X₂.S m hτ, img_indep X₂.S X.S (m.mono hτ) m₂]
  show _ = imgRay f a h (e.exitRay B) ((e.exitRay B).exitTime B)
  rw [eT]
  exact (img_congr X.S m₂ (SamePast.absolute e _)).symm

end IGBlueprint.Lib.N27_1Q11
