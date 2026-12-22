import IGBlueprint.Lib.N27_1Q10All
import IGBlueprint.Lib.N27_1Q10Hist
import IGBlueprint.Lib.N27_1Q10Tr
import IGBlueprint.Lib.N27_1FinSees
import IGBlueprint.Lib.N27_3K8

/-!
# Node 27.1, piece Q10: the trials for one choice of windows

`in_disc`: the claim of `FixedTrials` for the outcomes where the receiver stays in the window `V₀` up to `q`,
the visit lies in the disc `ball c ρ` and the helpers with number at least `N` start in this disc. Such an
outcome has the same stopped rays as an outcome over a large disc, for which `FixedDisc` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q10

open IGBlueprint IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_3K8 (Ob Agree agree_of_stop exists_windows)
open IGBlueprint.Lib.N28_2Fin (Fine Std raysOf measurable_raysOf)
open IGBlueprint.Lib.N27_1Fin (FixedDisc)
open IGBlueprint.Lib.N27_1Q1 (Frz ae_frz history_eq hist meas_hist)

theorem points_ball (c : ℂ) (ρ : ℝ) : points (ballWin c ρ) = ball c ρ := Metric.isOpen_ball.interior_eq

/-- The disc around the visit, seen from a helper which starts in it. -/
theorem ob_ball {b : Background} {c z : ℂ} {ρ : ℝ} {O : Window} (h : Ob b c (ballWin 0 ρ) O)
    (hρ : 0 < ρ) (hz : z ∈ ball c ρ) : Ob b z (around (ballWin c ρ) z) O := by
  have e : points (around (ballWin c ρ) z) = ball (c - z) ρ := by
    ext w
    refine mem_around.trans ?_
    rw [points_ball, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
    rw [show w + z - c = w - (c - z) by ring]
  have h1 : closedBall c ρ ⊆ points O := fun w hw => by
    have h2 : w - c ∈ closure (points (ballWin 0 ρ)) := by
      rw [points_ball, closure_ball _ hρ.ne', mem_closedBall_zero_iff, ← dist_eq_norm]; exact hw
    have h3 := mem_around.1 (h.inO.2 h2)
    rwa [sub_add_cancel] at h3
  refine ⟨h1 (ball_subset_closedBall hz), ?_, ?_, ⟨?_, ?_⟩, h.inU⟩
  · rw [mem_around, zero_add, points_ball]; exact hz
  · rw [e]; exact (convex_ball _ _).isConnected ⟨_, mem_ball_self hρ⟩
  · rw [e, closure_ball _ hρ.ne']; exact isCompact_closedBall _ _
  · rw [e, closure_ball _ hρ.ne']
    intro w hw
    refine mem_around.2 (h1 ?_)
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    rwa [show w + z - c = w - (c - z) by ring]

/-- `FixedDisc` for choices which are read from the history by a measurable function. -/
theorem disc_ae {k : ℝ} (H : FixedDisc k) (hk : flowing k) {R : ℝ} (hR : 0 < R)
    {Λ : Measure (Std (ballWin 0 R))} {z : ℕ → ℂ} {θ : ℝ}
    (hf : OrdinaryFamily (.proper (ballWin 0 R) 0) k Λ z (fun _ => θ) Prod.fst raysOf) (q : ℝ) (e : Side)
    {f : Ray → ℝ × (ℕ → ℕ)} (hfm : Measurable f) :
    ∀ᵐ y ∂Λ, ∀ (s : ℝ) (i : ℕ → ℕ), f (Ray.history (around (ballWin 0 R) (z 0)) (raysOf y 0) q) = (s, i) →
      let a := fun j => Passage.ray (ballWin 0 R) (z j) (raysOf y j) k θ
      Ray.live (around (ballWin 0 R) (z 0)) (raysOf y 0) q → s < q → (a 0).isolatedIn ((a 0).I ∩ Iic q) s →
        (a 0).pos s ≠ z 0 → Function.Injective (z ∘ i) → (∀ n, i n ≠ 0) → (a 0).approaching s e (z ∘ i) →
        ∀ O ∈ 𝓝 ((a 0).pos s), ∃ᶠ n in atTop, (a 0).trial (a (i n)) k e q O := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hF : ∀ᵐ y ∂Λ, Frz (around (ballWin 0 R) (z 0)) (raysOf y 0) :=
    ae_frz (b := .proper (ballWin 0 R) 0) hp hf.2.1 (hf.2.2.2.2.1 0)
  have hm : AEMeasurable (fun y => Ray.history (around (ballWin 0 R) (z 0)) (raysOf y 0) q) Λ :=
    ((meas_hist _).comp_aemeasurable (aemeasurable_const.prodMk
      ((measurable_pi_apply 0).comp measurable_raysOf).aemeasurable)).congr
      (hF.mono fun y hy => (history_eq hy q).symm)
  filter_upwards [H R hR Λ z θ hf q
    (fun y => (f (Ray.history (around (ballWin 0 R) (z 0)) (raysOf y 0) q)).1)
    (fun y => (f (Ray.history (around (ballWin 0 R) (z 0)) (raysOf y 0) q)).2) e
    ⟨hm, f, hfm, ae_of_all _ fun y => rfl⟩] with y hy s i he
  obtain rfl : (f (Ray.history (around (ballWin 0 R) (z 0)) (raysOf y 0) q)).1 = s := by rw [he]
  obtain rfl : (f (Ray.history (around (ballWin 0 R) (z 0)) (raysOf y 0) q)).2 = i := by rw [he]
  exact hy

/-- **The trials for one choice of windows.** -/
theorem in_disc {k : ℝ} (H : FixedDisc k) (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {b : Background}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) {q : ℝ} {s : Ω → ℝ} {i : Ω → ℕ → ℕ} {e : Side}
    (hR : Recovers P (fun x => Ray.history (around b.U (z 0)) (γ x 0) q) fun x => (s x, i x))
    {V₀ : Window} (v0 : (0 : ℂ) ∈ points V₀) (vc : IsConnected (points V₀))
    (vK : IsCompact (closure (points V₀))) (vU : ∀ w ∈ closure (points V₀), w + z 0 ∈ points b.U)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hB : closedBall c ρ ⊆ points b.U) (N : ℕ) :
    let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
    ∀ᵐ x ∂P, q < (Ray.stop (around b.U (z 0)) V₀ (γ x 0)).exitTime V₀ → (a x 0).pos (s x) ∈ ball c ρ →
      (∀ n, z (i x (n + N)) ∈ ball c ρ) → s x < q → (a x 0).isolatedIn ((a x 0).I ∩ Iic q) (s x) →
      (a x 0).pos (s x) ≠ z 0 → Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
      (a x 0).approaching (s x) e (z ∘ i x) →
      ∀ O ∈ 𝓝 ((a x 0).pos (s x)), ∃ᶠ n in atTop, (a x 0).trial (a x (i x n)) k e q O := by
  classical
  intro a
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  -- the windows
  have hBc : closure (points (ballWin 0 ρ)) = closedBall 0 ρ := by rw [points_ball, closure_ball _ hρ.ne']
  obtain ⟨O, R, hR0, hO, hO'⟩ := exists_windows (b := b) (z := ![z 0, c]) (V := ![V₀, ballWin 0 ρ])
    (Fin.forall_fin_two.2 ⟨v0, by show (0 : ℂ) ∈ points (ballWin 0 ρ); rw [points_ball]; exact mem_ball_self hρ⟩)
    (Fin.forall_fin_two.2 ⟨vc, by
      show IsConnected (points (ballWin 0 ρ))
      rw [points_ball]; exact (convex_ball _ _).isConnected ⟨_, mem_ball_self hρ⟩⟩)
    (Fin.forall_fin_two.2 ⟨vK, by
      show IsCompact (closure (points (ballWin 0 ρ))); rw [hBc]; exact isCompact_closedBall _ _⟩)
    (Fin.forall_fin_two.2 ⟨vU, fun w hw => by
      have hw' : w ∈ closure (points (ballWin 0 ρ)) := hw
      rw [hBc, mem_closedBall_zero_iff] at hw'
      exact hB (by show dist (w + c) c ≤ ρ; rwa [dist_eq_norm, add_sub_cancel_right])⟩)
  obtain ⟨hW1, hW2, hW3⟩ := N28_2Fin.disc_facts (q := 0) hR0
  set W := ballWin 0 R with hWd
  let J : Set ℕ := {j | j = 0 ∨ z j ∈ ball c ρ}
  let V : ℕ → Window := fun j => if j = 0 then V₀ else around (ballWin c ρ) (z j)
  have obs : ∀ {b' : Background}, Ob b' (z 0) V₀ O → Ob b' c (ballWin 0 ρ) O → ∀ j ∈ J, Ob b' (z j) (V j) O := by
    intro b' h1 h2 j hj
    by_cases h0 : j = 0
    · subst h0; exact h1
    · have h3 : V j = around (ballWin c ρ) (z j) := ite_eq_right h0
      rw [h3]; exact ob_ball h2 hρ (hj.resolve_left h0)
  have hOJ := obs (hO 0) (hO 1)
  have hOJ' := obs (hO' 0) (hO' 1)
  -- the family over the disc
  let z' : ℕ → ℂ := fun j => if j ∈ J then z j else z 0
  have h0J : (0 : ℕ) ∈ J := Or.inl rfl
  have hz' : ∀ j ∈ J, z' j = z j := fun j hj => ite_eq_left hj
  have hz'W : ∀ j, z' j ∈ points W := fun j => by
    by_cases hj : j ∈ J
    · rw [hz' j hj]; exact (hOJ' j hj).le (hOJ' j hj).mem
    · rw [show z' j = z 0 from ite_eq_right hj]; exact (hOJ' 0 h0J).le (hOJ' 0 h0J).mem
  obtain ⟨Λ, hΛ, -⟩ : ∃ Λ : Measure (Std W),
      OrdinaryFamily (.proper W 0) k Λ z' (fun _ => θ) Prod.fst raysOf ∧ True := by
    obtain ⟨Λ, hΛ, -⟩ := N27_5Fin.exists_family hk hW1 hW2 hW3 z' hz'W fun _ => θ
    exact ⟨Λ, hΛ, trivial⟩
  have hz0 : z 0 ∈ points b.U := (hOJ 0 h0J).le (hOJ 0 h0J).mem
  have hW0 : around W (z 0) ≠ ⊤ :=
    (N30_2Around.properData_around (m := 0) (0 : ℝ) hW1 hW2 hW3 (fun _ _ => InnerProductSpace.harmonicAt_const 0)
      ((hOJ' 0 h0J).le (hOJ' 0 h0J).mem)).2.2.2.1
  have hin' : insideCompactly V₀ (around W (z 0)) := (hOJ' 0 h0J).exit.2.2
  have : IsProbabilityMeasure Λ := hΛ.2.2.1
  obtain ⟨n₀, hn₀⟩ : ∃ n, closure (points V₀) ⊆ points (exhauster (around W (z 0)) n) := by
    obtain ⟨y₀, hy₀⟩ := (ae_rg1 (b := .proper W 0) hp hΛ.2.1 (hΛ.2.2.2.2.1 0)).exists
    have h1 := hy₀.ex
    rw [hz' 0 h0J] at h1
    exact exists_level h1 hin'
  -- the choices
  obtain ⟨-, f, hfm, hfe⟩ := hR
  have hgm : Measurable fun u : Ray => ((f (reread (around b.U (z 0)) q n₀ u)).1,
      fun n => (f (reread (around b.U (z 0)) q n₀ u)).2 (n + N)) := by
    have h1 := hfm.comp (measurable_reread (around b.U (z 0)) q n₀)
    exact h1.fst.prodMk (measurable_pi_iff.2 fun n => (measurable_pi_apply (n + N)).comp h1.snd)
  have y1 := disc_ae H hk hR0 hΛ q e hgm
  have y2 : ∀ᵐ y ∂Λ, ∀ j, Rg (.flow k 0 0) (around W (z' j)) (raysOf y j) ∧ Fine (around W (z' j)) (raysOf y j) :=
    ae_all_iff.2 fun j => (ae_rg1 (b := .proper W 0) hp hΛ.2.1 (hΛ.2.2.2.2.1 j)).and
      (N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hΛ.2.1
        (hΛ.2.2.2.2.1 j))
  have x2 : ∀ᵐ x ∂P, ∀ j, Rg (.flow k 0 0) (around b.U (z j)) (γ x j) ∧ Fine (around b.U (z j)) (γ x j) :=
    ae_all_iff.2 fun j => (ae_rg1 hp hf.2.1 (hf.2.2.2.2.1 j)).and
      (N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hf.2.1
        (hf.2.2.2.2.1 j))
  have : Nonempty (Std W) := Measure.nonempty_of_neZero Λ
  filter_upwards [same_all hp hW1 hW2 hW3 hf.2 measurable_fst measurable_raysOf hΛ.2 h0J hz' hOJ hOJ' (y1.and y2),
    hfe, x2, ae_frz hp hf.2.1 (hf.2.2.2.2.1 0)] with x ⟨y, ⟨y1, y2⟩, y3⟩ x1 x2 x3
  intro hq hpos hzN hsq hiso hne hinj hi0 happ Q hQ
  have hiJ : ∀ n, i x (n + N) ∈ J := fun n => Or.inr (hzN n)
  -- the two outcomes have the same stopped rays, so that the passages agree
  have y2' : ∀ j ∈ J, Rg (.flow k 0 0) (around W (z j)) (raysOf y j) ∧ Fine (around W (z j)) (raysOf y j) :=
    fun j hj => by have := y2 j; rwa [hz' j hj] at this
  have agr : ∀ j ∈ J, Agree (a x j) (Passage.ray W (z j) (raysOf y j) k θ)
      ((Ray.stop (around b.U (z j)) (V j) (γ x j)).exitTime (V j)) := fun j hj =>
    agree_of_stop (x2 j).1 (y2' j hj).1 (x2 j).2 (y2' j hj).2 (hOJ j hj).zero (hOJ j hj).exit.2.2
      (hOJ' j hj).exit.2.2 (y3 j hj) k θ
  have A0 := agr 0 h0J
  have e0 : Ray.stop (around W (z 0)) V₀ (raysOf y 0) = Ray.stop (around b.U (z 0)) V₀ (γ x 0) := y3 0 h0J
  have hq0 : q < (Ray.stop (around b.U (z 0)) (V 0) (γ x 0)).exitTime (V 0) := hq
  have hsτ := hsq.trans hq0
  -- the choices of the outcome over the disc
  have hch : ((f (reread (around b.U (z 0)) q n₀ (Ray.history (around W (z' 0)) (raysOf y 0) q))).1,
      fun n => (f (reread (around b.U (z 0)) q n₀ (Ray.history (around W (z' 0)) (raysOf y 0) q))).2 (n + N)) =
      (s x, fun n => i x (n + N)) := by
    rw [hz' 0 h0J, reread_eq (x2 0).1 (y2' 0 h0J).1 x3 hW0 v0 (hOJ 0 h0J).exit.2.2 hin' e0
      (subset_closure.trans hn₀) hq.le, x1]
  have hzz : (z' ∘ fun n => i x (n + N)) = fun n => (z ∘ i x) (n + N) :=
    funext fun n => hz' _ (hiJ n)
  have h1 := y1 _ _ hch
  simp only [hz' 0 h0J, hzz] at h1
  have hBQ : Q ∩ ball c ρ ∈ 𝓝 ((Passage.ray W (z 0) (raysOf y 0) k θ).pos (s x)) := by
    rw [← A0.pos _ hsτ.le]
    exact inter_mem hQ (isOpen_ball.mem_nhds hpos)
  have h2 := h1 ((y2' 0 h0J).1.live_of_le v0 hin' (by rw [e0]; exact hq.le)) hsq (A0.isolated hq0.le hiso)
    (by rw [← A0.pos _ hsτ.le]; exact hne) (fun m n hmn => Nat.add_right_cancel (hinj hmn))
    (fun n => hi0 (n + N)) (approaching_tr A0 hsτ happ N) _ hBQ
  -- the trials are carried back
  refine Filter.Tendsto.frequently (tendsto_add_atTop_nat N) (h2.mono fun n hn => ?_)
  have hj := hiJ n
  rw [hz' _ hj] at hn
  refine trial_tr A0.symm (agr _ hj).symm hq0.le inter_subset_left (fun t ht hsub => ?_) hn
  have h3 : V (i x (n + N)) = around (ballWin c ρ) (z (i x (n + N))) := ite_eq_right (hi0 (n + N))
  have h4 := y3 _ hj
  rw [← h4, h3]
  refine before_exit (y2' _ hj).1 (y2' _ hj).2 ?_ ?_ ht ?_
  · rw [← h3]; exact (hOJ' _ hj).zero
  · rw [← h3]; exact (hOJ' _ hj).exit.2.2
  · rw [points_ball]; exact hsub.trans inter_subset_right

end IGBlueprint.Lib.N27_1Q10
