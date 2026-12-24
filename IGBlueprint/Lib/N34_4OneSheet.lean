import IGBlueprint.Lib.N28_4Simple

/-! Node 34.4: the rule of node 27.5 for a ray from `w` against two rays from `z`, at fresh meetings.
The sheet of the ray from `w` depends only on the meeting point, so ONE lift index of that ray serves
both rays from `z`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_4
open private Code ctr sheetLog sheet both points_both over_sheet exists_disk from
  IGBlueprint.Lib.N28_4Simple

variable {Ω : Type} [MeasurableSpace Ω]

/-- On the sheets of every disk, the rule at all fresh meetings of the two rays. -/
private theorem ae_disk_rule (k θ φ : ℝ) (hk : flowing k) (b : Background) (hu : b.U = ⊤)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (hfit : b.fits (.flow k 0 0)) (hh : HasLawOn P h b.law) (z w : ℂ) (X Y : Ω → Ray)
    (hX : RaySample b (.flow k 0 0) P z θ h X) (hY : RaySample b (.flow k 0 0) P w φ h Y) :
    ∀ᵐ x ∂P, ∀ (i : Code) (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m
      let B := Passage.fromRay b.U z (X x) (.flow k 0 0) θ n
      (0 < min (i.2.2 : ℝ) (min ‖ctr i - w‖ ‖ctr i - z‖)) →
      A.freshAt B s t → A.pos s ∈ points (both w z i) →
      (sheet w i).marked b.U (Y x) s m → (sheet z i).marked b.U (X x) t n →
        LocalRule k (fun _ => univ) ((sheet w i).field (both w z i) (.flow k 0 0) (h x)) A B s t := by
  rw [ae_all_iff]
  intro i
  set p := Seed.flow k 0 0 with hpdef
  have hpg : p.good := flow_good hk
  have hA : p.A = 0 := flow_A hk
  have hb0 : p.b = 0 := rfl
  have hsub : ∀ q : ℂ, (q = w ∨ q = z) →
      points (both w z i) ⊆ Metric.ball (ctr i) ‖ctr i - q‖ := by
    intro q hq
    rw [points_both]
    refine Metric.ball_subset_ball ((min_le_right _ _).trans ?_)
    rcases hq with rfl | rfl
    exacts [min_le_left _ _, min_le_right _ _]
  have hle : both w z i ≤ b.U := by rw [hu]; exact le_top
  have ha : OnSheet P k b p φ h Y (both w z i) (sheet w i) :=
    ⟨hpg, rfl, hfit, hh, hY, hle, over_sheet w i _ (hsub w (Or.inl rfl))⟩
  have hb : OnSheet P k b p θ h X (both w z i) (sheet z i) :=
    ⟨hpg, rfl, hfit, hh, hX, hle, over_sheet z i _ (hsub z (Or.inr rfl))⟩
  have h27 := n27_5 P k (both w z i) b b p p (sheet w i) (sheet z i) φ θ h h Y X hk
    inferInstance ha hb (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => mem_univ _)
  filter_upwards [h27] with x hx m n s t A B _ hf hpos hm hn
  have hfield : (sheet w i).field (both w z i) p (h x) =
      (sheet z i).field (both w z i) p (h x) := by
    have e : ∀ l : Sheet, l.insertion p = 0 := by
      intro l
      funext v
      simp [Sheet.insertion, hA, hb0]
    simp only [Sheet.field, e]
  exact hx hfield m n s t hf hpos hm hn

/-- Every live time of a ray on a disk has a lift index there. -/
private theorem exists_mark {b : Background} (hu : b.U = ⊤) {y : Ray} {q u : ℂ} {p : Seed}
    {θ : ℝ} {i : Code} (O : Window) (hover : (sheet q i).«over» O) (hi : u ∈ points O)
    (hexp : ∀ t, Ray.live (around b.U q) y t →
      Complex.exp (Ray.logPath (around b.U q) y t) = (Ray.atClock (around b.U q) y t).η t)
    {τ : ℝ} (hlive : Ray.live (around b.U q) y τ)
    (hτ : (Passage.fromRay b.U q y p θ 0).pos τ = u) :
    ∃ m : ℤ, (sheet q i).marked b.U y τ m := by
  have hU : around b.U q = ⊤ := by rw [hu]; exact around_top q
  have hyp : (Passage.fromRay b.U q y p θ 0).pos τ = Complex.exp (Ray.logPath ⊤ y τ) + q := by
    change Complex.exp (deck 0 (Ray.logPath (around b.U q) y τ)) + q = _
    rw [hU]
    simp [deck]
  have hat : Ray.atPoint b.U q y τ = u := by
    unfold Ray.atPoint
    rw [← hexp τ hlive, hU, ← hyp, hτ]
  have h1 : Complex.exp (sheetLog q i u) = Complex.exp (Ray.logPath ⊤ y τ) := by
    have h2 := hover.2 u hi
    change Complex.exp (sheetLog q i u) = u - q at h2
    rw [h2, ← hτ, hyp, add_sub_cancel_right]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨m, ?_⟩
  change sheetLog q i (Ray.atPoint b.U q y τ) = deck m (Ray.logPath (around b.U q) y τ)
  rw [hat, hU, hm]
  unfold deck fullTurn
  push_cast
  ring

/-- **One lift for both rays.** At a fresh time of the ray from `w`, one lift of it obeys the rule of
node 27.5 with every fresh time of either ray from `z` through the same point. -/
theorem ae_one_sheet (k θ θ' φ : ℝ) (hk : flowing k) (b : Background) (hu : b.U = ⊤)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (hfit : b.fits (.flow k 0 0)) (hh : HasLawOn P h b.law) (z w : ℂ) (X X' Y : Ω → Ray)
    (hX : RaySample b (.flow k 0 0) P z θ h X) (hX' : RaySample b (.flow k 0 0) P z θ' h X')
    (hY : RaySample b (.flow k 0 0) P w φ h Y) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U w) (Y x) s →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ z →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ w →
      (∀ j, (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ j).fresh s) →
      ∃ (m : ℤ) (O : Window) (l : Sheet),
        (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ∈ points O ∧
        (∀ t, Ray.live (around b.U z) (X x) t →
          (Passage.fromRay b.U z (X x) (.flow k 0 0) θ 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          (∀ j, (Passage.fromRay b.U z (X x) (.flow k 0 0) θ j).fresh t) →
          ∃ n : ℤ, LocalRule k (fun _ => univ) (l.field O (.flow k 0 0) (h x))
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m)
            (Passage.fromRay b.U z (X x) (.flow k 0 0) θ n) s t) ∧
        (∀ t, Ray.live (around b.U z) (X' x) t →
          (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          (∀ j, (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' j).fresh t) →
          ∃ n : ℤ, LocalRule k (fun _ => univ) (l.field O (.flow k 0 0) (h x))
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m)
            (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' n) s t) := by
  have hpg : (Seed.flow k 0 0).good := flow_good hk
  filter_upwards [ae_disk_rule k θ φ hk b hu P h hfit hh z w X Y hX hY,
    ae_disk_rule k θ' φ hk b hu P h hfit hh z w X' Y hX' hY,
    N28_2.ae_line_facts (z := w) hpg hk.2 hfit hY, N28_2.ae_line_facts (z := z) hpg hk.2 hfit hX,
    N28_2.ae_line_facts (z := z) hpg hk.2 hfit hX'] with x h1 h2 hLY hLX hLX' s hs hz hw hf
  obtain ⟨i, hi⟩ := exists_disk hw hz
  have hr : 0 < min (i.2.2 : ℝ) (min ‖ctr i - w‖ ‖ctr i - z‖) := by
    have hi' := hi
    rw [points_both, Metric.mem_ball] at hi'
    exact dist_nonneg.trans_lt hi'
  have hover : ∀ q : ℂ, (q = w ∨ q = z) → (sheet q i).«over» (both w z i) := by
    intro q hq
    refine over_sheet q i _ ?_
    rw [points_both]
    refine Metric.ball_subset_ball ((min_le_right _ _).trans ?_)
    rcases hq with rfl | rfl
    exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨m, hm⟩ := exists_mark hu (both w z i) (hover w (Or.inl rfl)) hi hLY.2.1 hs rfl
  have hpos : ∀ (q : ℂ) (y : Ray) (ψ : ℝ) (n : ℤ),
      (Passage.fromRay b.U q y (.flow k 0 0) ψ n).pos =
        (Passage.fromRay b.U q y (.flow k 0 0) ψ 0).pos := by
    intro q y ψ n
    funext t
    change Complex.exp (deck n (Ray.logPath (around b.U q) y t)) + q =
      Complex.exp (deck 0 (Ray.logPath (around b.U q) y t)) + q
    have hd : ∀ (j : ℤ) (v : ℂ), Complex.exp (deck j v) = Complex.exp v := by
      intro j v
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
      unfold deck fullTurn
      push_cast
      ring
    rw [hd, hd]
  have main : ∀ (Z : Ω → Ray) (ψ : ℝ),
      (∀ (i : Code) (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m
        let B := Passage.fromRay b.U z (Z x) (.flow k 0 0) ψ n
        (0 < min (i.2.2 : ℝ) (min ‖ctr i - w‖ ‖ctr i - z‖)) →
        A.freshAt B s t → A.pos s ∈ points (both w z i) →
        (sheet w i).marked b.U (Y x) s m → (sheet z i).marked b.U (Z x) t n →
          LocalRule k (fun _ => univ)
            ((sheet w i).field (both w z i) (.flow k 0 0) (h x)) A B s t) →
      (∀ t, Ray.live (around b.U z) (Z x) t →
        Complex.exp (Ray.logPath (around b.U z) (Z x) t) =
          (Ray.atClock (around b.U z) (Z x) t).η t) →
      ∀ t, Ray.live (around b.U z) (Z x) t →
        (Passage.fromRay b.U z (Z x) (.flow k 0 0) ψ 0).pos t =
          (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
        (∀ j, (Passage.fromRay b.U z (Z x) (.flow k 0 0) ψ j).fresh t) →
        ∃ n : ℤ, LocalRule k (fun _ => univ)
          ((sheet w i).field (both w z i) (.flow k 0 0) (h x))
          (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m)
          (Passage.fromRay b.U z (Z x) (.flow k 0 0) ψ n) s t := by
    intro Z ψ hrule hexp t ht htu hft
    obtain ⟨n, hn⟩ := exists_mark hu (both w z i) (hover z (Or.inr rfl)) hi hexp ht htu
    refine ⟨n, hrule i m n s t hr ⟨hf m, hft n, ?_⟩ ?_ hm hn⟩
    · rw [hpos w (Y x) φ m, hpos z (Z x) ψ n, htu]
    · rw [hpos w (Y x) φ m]
      exact hi
  exact ⟨m, both w z i, sheet w i, hi, main X θ h1 hLX.2.1, main X' θ' h2 hLX'.2.1⟩

end IGBlueprint.Lib.N34_4
