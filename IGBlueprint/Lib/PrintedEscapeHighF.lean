import IGBlueprint.Lib.PrintedEscapeF

/-!
# The crossing bound for every `κ < 4`

`no_crossing_arcs` asks that the two walls of a mark meet only at the mark, which holds for `κ ≤ 2`.
It is enough that a line of the first family has no stretch on a line of the second one, which is a
clause of `World`: an arc in the union of the two walls then lies in the first wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (past_eq future_eq disj_sides cover_sides tr_closure)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u v x : ℂ}

/-- A line of the first family has no stretch on a line of the second one. -/
theorem no_common_stretch (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S)
    (hi : Function.Injective (pth e u)) (hi' : Function.Injective (pth e' v)) {M p q : ℝ}
    (hpq : p < q) (h : pth e u '' Icc p q ⊆ pth e' v '' Icc (-M) M) : False := by
  have hx : Continuous (pth e u) := (W.ridge hu).cont
  have hy : Continuous (pth e' v) := ((W.nR v hv).ridge v).cont
  have key : ∀ r ∈ Icc p q, ∃ t ∈ Icc (-M) M, pth e' v t = pth e u r := fun r hr =>
    h (mem_image_of_mem _ hr)
  choose! σ hσ hpos using key
  have hcont : ContinuousOn σ (Icc p q) := by
    refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨pth e u ⁻¹' (pth e' v '' (C ∩ Icc (-M) M)),
        (((isCompact_Icc.inter_left hC).image hy).isClosed).preimage hx, ?_⟩
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨σ r, ⟨h1, hσ r h2⟩, hpos r h2⟩, h2⟩
    · rintro ⟨⟨t, ht, et⟩, h2⟩
      have : t = σ r := hi' (et.trans (hpos r h2).symm)
      exact ⟨show σ r ∈ C from this ▸ ht.1, h2⟩
  have hinjσ : InjOn σ (Icc p q) := fun a ha b hb hab =>
    hi (by rw [← hpos a ha, ← hpos b hb, hab])
  have hp : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hnr := W.oL u hu v hv p (σ p) (hpos p hp).symm
  rcases hcont.strictMonoOn_of_injOn_Icc' hpq.le hinjσ with hm | hm
  · exact hnr.out ⟨q, hpq, σ, rfl, hcont, hm, hpos⟩
  · refine hnr.rev ⟨q, hpq, fun r => -σ r, rfl, hcont.neg, fun a ha b hb hab => ?_,
      fun r hr => ?_⟩
    · exact neg_lt_neg (hm ha hb hab)
    · show pth e' v (- -σ r) = pth e u r
      rw [neg_neg]
      exact hpos r hr

/-- **Lemma F, every `κ < 4`.** Arcs of walls of the first family, no two of which share an arc, cannot cross one
annulus infinitely often. -/
theorem no_crossing_arcs_all (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T)
    (hinj : ∀ u ∈ S, Function.Injective (pth e u)) (hinj' : ∀ u ∈ S, Function.Injective (pth e' u))
    (v : ℕ → ℂ) (hv : ∀ n, v n ∈ S) (a b : ℕ → ℝ) (o : ℂ) {r1 r2 R : ℝ} (hr : r1 < r2)
    (ha : ∀ n, dist (pth e (v n) (a n)) o ≤ r1) (hb : ∀ n, r2 ≤ dist (pth e (v n) (b n)) o)
    (hR : ∀ n, ∀ s ∈ uIcc (a n) (b n), dist (pth e (v n) s) o ≤ R)
    (hsh : ∀ m n, m ≠ n → ∀ p q, p < q → Icc p q ⊆ uIcc (a m) (b m) →
      ¬ pth e (v m) '' Icc p q ⊆ pth e (v n) '' uIcc (a n) (b n)) : False := by
  have hc : ∀ n, Continuous (pth e (v n)) := fun n => (W.ridge (hv n)).cont
  -- the times of the marks are bounded
  obtain ⟨A, -, hA⟩ := IGBlueprint.Lib.N37_1Fin.visits F.area.1 o (R + 1)
  have htime : ∀ n, T (v n) ∈ Icc (-A) A := by
    intro n
    obtain ⟨d, hd⟩ := W.alt _ (hv n)
    set x := pth e (v n) (a n) with hx
    have hw : x ∈ walls e e' (v n) := Or.inl (mem_insert_of_mem _ (mem_range_self _))
    have h' := tr_closure W (hv n) hd hw
    have hxb : dist x o < R + 1 := lt_of_le_of_lt (hR n _ left_mem_uIcc) (lt_add_one R)
    obtain ⟨s, hs, es⟩ : x ∈ c.η '' Iic (T (v n)) := by
      rw [past_eq W hS F (hv n) hd]; exact h'.1
    obtain ⟨t, ht, et⟩ : x ∈ c.η '' Ici (T (v n)) := by
      rw [future_eq W hS F (hv n) hd]; exact h'.2
    exact ⟨(hA s (by rw [mem_ball, es]; exact hxb)).1.trans hs,
      le_trans ht (hA t (by rw [mem_ball, et]; exact hxb)).2⟩
  obtain ⟨τ, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq htime
  set p := c.η τ with hp
  set δ := (r2 - r1) / 4 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  -- a smaller annulus away from `p`
  obtain ⟨s1, s2, h11, h12, h22, haway⟩ : ∃ s1 s2 : ℝ, r1 ≤ s1 ∧ s1 < s2 ∧ s2 ≤ r2 ∧
      ∀ y, s1 ≤ dist y o → dist y o ≤ s2 → δ ≤ dist y p := by
    by_cases h : dist p o ≤ (r1 + r2) / 2
    · refine ⟨(r1 + r2) / 2 + δ, r2, by linarith, by rw [hδ]; linarith, le_rfl, fun y h1 _ => ?_⟩
      have := dist_triangle y p o
      linarith
    · refine ⟨r1, (r1 + r2) / 2 - δ, le_rfl, by rw [hδ]; linarith, by linarith, fun y _ h2 => ?_⟩
      have := dist_triangle p y o
      rw [dist_comm p y] at this
      linarith [not_le.1 h]
  have hsub : ∀ n, ∃ a' b', uIcc a' b' ⊆ uIcc (a n) (b n) ∧ dist (pth e (v n) a') o = s1 ∧
      dist (pth e (v n) b') o = s2 ∧ ∀ t ∈ uIcc a' b', dist (pth e (v n) t) o ∈ Icc s1 s2 :=
    fun n => sub_crossing (f := fun t => dist (pth e (v n) t) o) ((hc n).dist continuous_const)
      ((ha n).trans h11) (h22.trans (hb n)) h12
  choose a' b' hJ hfa hfb hmid using hsub
  -- the curve stays near `p` between the late marks
  obtain ⟨ε, ε0, hε⟩ := Metric.continuousAt_iff.1 (F.thru.cont.continuousAt (x := τ)) (δ / 2)
    (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds τ ε0))
  set w := v (φ N) with hw
  have hwS : w ∈ S := hv _
  have hnear : ∀ n ≥ N, ∀ t ∈ uIcc (T (v (φ n))) (T w), dist (c.η t) p < δ / 2 := by
    intro n hn t ht
    have h1 : T (v (φ n)) ∈ ball τ ε := hN n hn
    have h2 : T w ∈ ball τ ε := hN N le_rfl
    rw [Real.ball_eq_Ioo] at h1 h2
    have : t ∈ ball τ ε := by
      rw [Real.ball_eq_Ioo]
      exact (ordConnected_Ioo.uIcc_subset h1 h2) ht
    exact hε this
  have hwp : dist w p < δ / 2 := by
    have := hnear N le_rfl (T w) right_mem_uIcc
    rwa [F.thru.val w hwS] at this
  set ψ : ℕ → ℕ := fun n => φ (N + n) with hψ
  have ψi : Function.Injective ψ := fun m n h => by
    have := hφ.injective h; omega
  have hfar : ∀ n, ∀ s ∈ uIcc (a' (ψ n)) (b' (ψ n)),
      pth e (v (ψ n)) s ∈ walls e e' w ∧ δ / 2 ≤ dist (pth e (v (ψ n)) s) w ∧
        ‖pth e (v (ψ n)) s‖ ≤ ‖o‖ + R := by
    intro n s hs
    set y := pth e (v (ψ n)) s with hy
    have hyp : δ ≤ dist y p := haway y (hmid _ s hs).1 (hmid _ s hs).2
    refine ⟨confined W hS F (hv _) hwS (Or.inl (mem_insert_of_mem _ (mem_range_self _))) ?_, ?_, ?_⟩
    · rintro ⟨t, ht, et⟩
      have := hnear (N + n) (Nat.le_add_right _ _) t ht
      rw [et] at this
      linarith
    · have := dist_triangle y w p
      linarith
    · have h1 := hR (ψ n) s (hJ _ hs)
      have h2 := norm_le_norm_add_norm_sub' y o
      rw [← dist_eq_norm] at h2
      exact h2.trans (add_le_add le_rfl h1)
  obtain ⟨M1, hM1⟩ := ridge_times (W.ridge hwS) (by linarith : 0 < δ / 2) (‖o‖ + R)
  obtain ⟨M2, hM2⟩ := ridge_times ((W.nR w hwS).ridge w) (by linarith : 0 < δ / 2) (‖o‖ + R)
  set X : ℕ → Set ℂ := fun n => pth e (v (ψ n)) '' uIcc (a' (ψ n)) (b' (ψ n)) with hX
  -- an arc of a wall of the first family has no stretch on a wall of the second one
  have hfirst : ∀ n, X n ⊆ pth e w '' Icc (-M1) M1 := by
    intro n
    have hne' : a' (ψ n) ≠ b' (ψ n) := fun h => by
      have h1 := hfa (ψ n)
      rw [h, hfb (ψ n)] at h1
      linarith
    have hlt : min (a' (ψ n)) (b' (ψ n)) < max (a' (ψ n)) (b' (ψ n)) := min_lt_max.2 hne'
    set l := min (a' (ψ n)) (b' (ψ n)) with hl
    set r := max (a' (ψ n)) (b' (ψ n)) with hr'
    have hcl : IsClosed (pth e w '' Icc (-M1) M1) :=
      (isCompact_Icc.image (W.ridge hwS).cont).isClosed
    have hdense : uIcc (a' (ψ n)) (b' (ψ n)) ⊆
        closure ((pth e (v (ψ n))) ⁻¹' (pth e w '' Icc (-M1) M1) ∩ Ioo l r) := by
      have hI : uIcc (a' (ψ n)) (b' (ψ n)) = closure (Ioo l r) := by
        rw [closure_Ioo hlt.ne]
        rfl
      rw [hI]
      refine closure_minimal (fun x hx => ?_) isClosed_closure
      rw [_root_.mem_closure_iff]
      intro O hO hxO
      obtain ⟨p', q', hpq, hsubO⟩ : ∃ p' q' : ℝ, p' < q' ∧ Icc p' q' ⊆ O ∩ Ioo l r := by
        obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioo) x ⟨hxO, hx⟩
        refine ⟨x - ρ / 2, x + ρ / 2, by linarith, fun y hy => hρ ?_⟩
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      by_contra hempty
      have hsubJ : Icc p' q' ⊆ uIcc (a' (ψ n)) (b' (ψ n)) := fun y hy =>
        ⟨(hsubO hy).2.1.le, (hsubO hy).2.2.le⟩
      have hsecond : pth e (v (ψ n)) '' Icc p' q' ⊆ pth e' w '' Icc (-M2) M2 := by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨hwall, hd, hb'⟩ := hfar n s (hsubJ hs)
        have hne : pth e (v (ψ n)) s ≠ w := fun h => by
          rw [h, dist_self] at hd; linarith
        rcases hwall with h | h
        · obtain ⟨t, ht⟩ := h.resolve_left hne
          refine absurd ?_ hempty
          refine ⟨s, (hsubO hs).1, ?_, (hsubO hs).2⟩
          rw [← ht] at hd hb'
          exact ⟨t, hM1 t hd hb', ht⟩
        · obtain ⟨t, ht⟩ := h.resolve_left hne
          rw [← ht] at hd hb' ⊢
          exact ⟨t, hM2 t hd hb', rfl⟩
      exact no_common_stretch W (hv _) hwS (hinj _ (hv _)) (hinj' _ hwS) hpq hsecond
    rintro _ ⟨s, hs, rfl⟩
    have := closure_mono inter_subset_left (hdense hs)
    exact closure_minimal (Subset.refl _) (hcl.preimage (hc _)) this
  have hfin : ∀ (β : ℝ → ℂ), Continuous β → Function.Injective β → ∀ M : ℝ,
      (∃ᶠ n in atTop, X n ⊆ β '' Icc (-M) M) → False := by
    intro β hβ hβi M h
    obtain ⟨χ, hχ, hin⟩ := extraction_of_frequently_atTop h
    refine no_arcs hβ hβi M (fun n => pth e (v (ψ (χ n)))) (fun n => hc _)
      (fun n => hinj _ (hv _)) (fun n => a' (ψ (χ n))) (fun n => b' (ψ (χ n))) hin
      (ρ := s2 - s1) (by linarith) (fun n => ?_) (fun m n hmn p q hpq hsubI hcontra => ?_)
    · have h1 := hfa (ψ (χ n))
      have h2 := hfb (ψ (χ n))
      have := dist_triangle (pth e (v (ψ (χ n))) (b' (ψ (χ n))))
        (pth e (v (ψ (χ n))) (a' (ψ (χ n)))) o
      rw [dist_comm (pth e (v (ψ (χ n))) (b' (ψ (χ n)))) (pth e (v (ψ (χ n))) (a' (ψ (χ n))))] at this
      linarith
    · exact hsh _ _ (fun h => hmn (hχ.injective (ψi h))) p q hpq (hsubI.trans (hJ _))
        (hcontra.trans (image_mono (hJ _)))
  exact hfin _ (W.ridge hwS).cont (hinj w hwS) M1 (Frequently.of_forall hfirst)

end IGBlueprint.Lib.PrintedEscape
