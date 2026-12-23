import IGBlueprint.Lib.N43_3FinPosMea
import IGBlueprint.Lib.N43_3FinMeaI
import IGBlueprint.Lib.N43_3FinCho

/-!
# Node 43.3, the second stage: from the law in the slit to the field

`ae_reach_slit`: given the conditional law of the field in the slit chart, almost surely the chord of the outgoing word reaches
the matching interval and avoids the points of `joinSet`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR decR_encR)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The points of the slit, listed -/

/-- The points of `joinSet`, listed by a fixed finite set. -/
def pointOf (l : ArmSlit) (F : Finset ℝ) : Fin 4 ⊕ F → ℝ :=
  Sum.elim ![0, l.M l.seed, l.M l.other, l.q] fun y =>
    l.M (Classical.epsilon fun r : ℝ => (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt y)

theorem mem_joinSet {l : ArmSlit} {w : Word} {extra : Finset ℝ} {x : ℝ} :
    x ∈ joinSet l w extra ↔ ∃ i, pointOf l (w.breaks ∪ extra) i = x := by
  unfold joinSet
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ((h | h | h | h) | ⟨y, hy, rfl⟩)
    · exact ⟨.inl 0, h.symm⟩
    · exact ⟨.inl 1, h.symm⟩
    · exact ⟨.inl 2, h.symm⟩
    · exact ⟨.inl 3, h.symm⟩
    · exact ⟨.inr ⟨y, Finset.mem_union.2 hy⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases i with i | y
    · fin_cases i
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr (.inl rfl)))
      · exact .inl (.inr (.inr (.inr rfl)))
    · exact .inr ⟨y.1, Finset.mem_union.1 y.2, rfl⟩

theorem pointOf_agree {l l' : ArmSlit} (h : Agree l l') (F : Finset ℝ) (i : Fin 4 ⊕ F) : pointOf l F i = pointOf l' F i := by
  rcases i with i | y
  · fin_cases i
    · rfl
    · show l.M l.seed = l'.M l'.seed; rw [h.M, h.s]
    · show l.M l.other = l'.M l'.other; rw [h.M, h.t]
    · exact h.q
  · show l.M (Classical.epsilon fun r : ℝ => (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt y) =
      l'.M (Classical.epsilon fun r : ℝ => (r < 0 ∨ l'.other < r) ∧ l'.f (realPt r) = realPt y)
    have h1 : (fun r : ℝ => (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt y) =
        fun r : ℝ => (r < 0 ∨ l'.other < r) ∧ l'.f (realPt r) = realPt y := by
      funext r; rw [h.t, h.f (N13_1Fin.realPt_mem r)]
    rw [h1, h.M]

variable {Q : Measure HField} [IsFiniteMeasure Q] {a : HField → ArmInput} {l : HField → ArmSlit} {z₀ : ℂ}

omit [IsFiniteMeasure Q] in
/-- **The points of the slit are measurable.** -/
theorem aem_point (F : Finset ℝ) (hz : ∀ h, (a h).z = z₀) (hc : AEMeasurable (fun h => (a h).first) Q)
    (hA : ∀ᵐ h ∂Q, Arc (a h) ∧ (l h).valid (a h)) (hx : ∀ᵐ h ∂Q, (a h).x ∉ F) (i : Fin 4 ⊕ F) :
    AEMeasurable (fun h => pointOf (l h) F i) Q := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨L, hL, hag⟩ := exists_nice hz hc hA
  have hM : ∀ {u : HField → ℝ}, Measurable u → Measurable fun h => (L h).M (u h) := fun hu =>
    (mea_q hL.o).sub ((hu.sub hL.o).inv)
  have he : (fun h => pointOf (l h) F i) =ᵐ[Q] fun h => pointOf (L h) F i := hag.mono fun h hh => pointOf_agree hh F i
  refine AEMeasurable.congr ?_ he.symm
  rcases i with i | y
  · refine Measurable.aemeasurable ?_
    fin_cases i
    · exact measurable_const
    · exact hM hL.s
    · exact hM hL.t
    · exact mea_q hL.o
  · obtain ⟨N, hN, hNm, hNs⟩ := ((hA.and hx).and hag).exists_measurable_mem
    obtain ⟨g, hg, hgN⟩ := exists_pre hL hNm (y := y.1) fun h hh r r' e e' => by
      obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := hNs h hh
      rw [← h3.f (N13_1Fin.realPt_mem r)] at e
      rw [← h3.f (N13_1Fin.realPt_mem r')] at e'
      exact (marks_unique h1 h2).2.2.2 y (fun e => h4 (e ▸ y.2)) r r' e e'
    refine ⟨_, hM hg, ?_⟩
    filter_upwards [hN] with h hh
    show (L h).M _ = _
    rw [hgN h hh]

/-! ### Functions of the ray -/

variable {R : HField → Ray}

theorem factor_real (hF : AEMeasurable R Q) {v : HField → ℝ} (hv : AEMeasurable v Q) {V : Ray → ℝ}
    (he : ∀ᵐ h ∂Q, v h = V (R h) ∧ decR (encR (R h)) = R h) : ∃ g : Ray → ℝ, Measurable g ∧ ∀ᵐ h ∂Q, v h = g (R h) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (N26_1Fin.stdAe_std Q) (measurable_encR.comp_aemeasurable hF) hv measurable_id
    measurable_id (ae_of_all _ fun _ => rfl) he fun x hx y hy e => by
      rw [hx.1, hy.1, ← hx.2, ← hy.2]
      exact congrArg (fun c => V (decR c)) e
  exact ⟨fun γ => g (encR γ), hg.comp measurable_encR, hge⟩

theorem factor_word (hF : AEMeasurable R Q) {v : HField → Word} (hv : AEMeasurable v Q) {V : Ray → Word}
    (he : ∀ᵐ h ∂Q, v h = V (R h) ∧ decR (encR (R h)) = R h) : ∃ g : Ray → Word, Measurable g ∧ ∀ᵐ h ∂Q, v h = g (R h) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hc : Measurable fun w : Word => (w.left, w.right) := comap_measurable _
  have hd : Measurable fun p : Marks × Marks => Word.mk p.1 p.2 := N42_1Fin.measurable_word measurable_fst measurable_snd
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (N26_1Fin.stdAe_std Q) (measurable_encR.comp_aemeasurable hF) hv hc hd
    (ae_of_all _ fun _ => rfl) he fun x hx y hy e => by
      rw [hx.1, hy.1, ← hx.2, ← hy.2]
      exact congrArg (fun c => V (decR c)) e
  exact ⟨fun γ => g (encR γ), hg.comp measurable_encR, hge⟩

/-! ### The chord in the slit -/

/-- **The chord in the slit reaches the matching interval**, almost surely. -/
theorem ae_reach_slit {k K : ℝ} {w : Word} {extra : Finset ℝ} (hk : flowing k) (ek : ∀ h, (a h).k = k) (e1 : ∀ h, (a h).K = K)
    (e2 : ∀ h, (a h).w = w) (e3 : ∀ h, (a h).z = z₀) {W : Ray → Word} {T : Ray → ArmSlit}
    (hG : Given Q R (fun h => (T (R h)).actual (a h)) fun γ => (W γ).field k)
    (hWT : ∀ᵐ h ∂Q, T (R h) = l h ∧ W (R h) = (l h).word (a h)) (hgood : ∀ᵐ h ∂Q, decR (encR (R h)) = R h)
    (hfst : AEMeasurable (fun h => (a h).first) Q) (hA : ∀ᵐ h ∂Q, Arc (a h) ∧ (l h).valid (a h))
    (hoff : ∀ᵐ h ∂Q, (a h).x ∉ extra)
    (hch : ∀ᵐ h ∂Q, ((l h).steps (a h)).valid ∧ ((l h).word (a h)).ready ∧
      ∀ᵐ y ∂stageLaw k ((l h).word (a h)), ∃ t, Reaches y ((l h).M (l h).other) (l h).q (joinSet (l h) w extra) t) :
    ∀ᵐ h ∂Q, ∃ t, Reaches ((l h).stage (a h)) ((l h).M (l h).other) (l h).q (joinSet (l h) w extra) t := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hx : ∀ᵐ h ∂Q, (a h).x ∉ w.breaks ∪ extra := by
    filter_upwards [hA, hoff] with h h1 h2 h3
    rcases Finset.mem_union.1 h3 with h3 | h3
    · exact h1.1.off (by rw [e2]; exact h3)
    · exact h2 h3
  have hword : AEMeasurable (fun h => (l h).word (a h)) Q :=
    aem_slitWord ⟨K, w, z₀, 0⟩ e1 e2 e3 hfst hA (hch.mono fun _ h => h.1)
  obtain ⟨gw, hgw, hgwe⟩ := factor_word hG.1 hword (V := W) (by filter_upwards [hWT, hgood] with h h1 h2 using ⟨h1.2.symm, h2⟩)
  have hpt := fun i => factor_real hG.1 (aem_point (w.breaks ∪ extra) e3 hfst hA hx i)
    (V := fun γ => pointOf (T γ) (w.breaks ∪ extra) i) (by
      filter_upwards [hWT, hgood] with h h1 h2 using ⟨by rw [h1.1], h2⟩)
  choose gp hgp hgpe using hpt
  have hgpe' := ae_all_iff.2 hgpe
  have hYm : Measurable fun p : Ray × HField => sampleStage (k, gw p.1, p.2) :=
    (N10_7Fin.measurable_sample k).comp ((hgw.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨E, hE, hEs⟩ := exists_reach (Y := fun p : Ray × HField => sampleStage (k, gw p.1, p.2))
    (m := fun p => gp (.inl 2) p.1) (q := fun p => gp (.inl 3) p.1) (p := fun i p => gp i p.1) hYm
    ((hgp _).comp measurable_fst) ((hgp _).comp measurable_fst) fun i => (hgp i).comp measurable_fst
  have hpos : ∀ᵐ h ∂Q, 0 < gp (.inl 3) (R h) ∧ gp (.inl 2) (R h) < gp (.inl 3) (R h) := by
    filter_upwards [hA, hgpe'] with h h1 h2
    obtain ⟨Φ, τ, P, -⟩ := pln_of_valid h1.1 h1.2
    rw [← h2, ← h2]
    exact ⟨Cho.q_pos P, Cho.other_lt P⟩
  have h1 := N8_1Fin.ae_of_given hG hE (by
    filter_upwards [hWT, hgwe, hgpe', hpos, hch] with h e4 e5 e6 e7 e8
    have h3 := N40_1Fin.ae_sample hk e8.2.1 ((N8_1Fin.ae_reg ⟨hk.1, hk.2.le⟩ e8.2.1).and e8.2.2)
    rw [e4.2]
    filter_upwards [h3] with y hy
    refine (hEs (R h, y) e7.1 e7.2).2 ?_ (joinSet (l h) w extra) (fun i => ?_) ?_
    · show sampleStage (k, gw (R h), y) ∈ _
      rw [← e5]; exact hy.1
    · show gp i (R h) ∈ _
      rw [← e6]; exact mem_joinSet.2 ⟨i, rfl⟩
    · show ∃ t, Reaches (sampleStage (k, gw (R h), y)) (gp (.inl 2) (R h)) (gp (.inl 3) (R h)) _ t
      rw [← e5, ← e6, ← e6]; exact hy.2)
  filter_upwards [h1, hWT, hgwe, hgpe', hpos] with h h2 e4 e5 e6 e7
  have h3 := (hEs _ e7.1 e7.2).1 h2 (joinSet (l h) w extra) fun x hx => by
    obtain ⟨i, hi⟩ := mem_joinSet.1 hx
    exact ⟨i, (e6 i).symm.trans hi⟩
  change ∃ t, Reaches (sampleStage (k, gw (R h), (T (R h)).actual (a h))) (gp (.inl 2) (R h)) (gp (.inl 3) (R h)) _ t at h3
  rw [← e5, ← e6, ← e6, e4.1, ← ek h] at h3
  exact h3

end IGBlueprint.Lib.N43_3Fin
