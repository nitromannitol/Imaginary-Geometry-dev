import IGBlueprint.Lib.N16_1FinSub
import IGBlueprint.Lib.N16_1FinTop
import IGBlueprint.Lib.N5_4FinSample

/-!
# Node 16.1: folds near the start do not see a far weight

`noFold_drop`: if the chord with the weights `b` at `0⁻` and `a` at `ℓ > 0` has no fold, then neither has the
chord with the weights `b` and `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N5_4Fin InteractingSLE

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem legal_off {b x a : ℝ} (hb : -2 < b) (ha : -2 < a) (hx : 0 < x) : (offWord b x a).legal := by
  refine ⟨ordered_off hx, fun s r hr => ?_⟩
  cases s
  · have : (offWord b x a).cum .left r = b := by
      show (∑ i : Fin 1, if |([(0, b)].get i).1| ≤ r then ([(0, b)].get i).2 else 0) = b
      simp [hr]
    rw [this]; exact hb
  · have : (offWord b x a).cum .right r = if x ≤ r then a else 0 := by
      show (∑ i : Fin 1, if |([(x, a)].get i).1| ≤ r then ([(x, a)].get i).2 else 0) = _
      simp [abs_of_pos hx]
    rw [this]
    split_ifs <;> linarith

/-- A far mark of weight zero is no mark. -/
theorem off_zero {K b x : ℝ} (hK : 0 < K) (hx : 0 < x) : chordal K (offWord b x 0) = adjLaw K b 0 := by
  have ho : (⟨[(0, b)], []⟩ : Word).ordered := by
    refine ⟨?_, ?_, fun i => i.elim0, fun i => i.elim0⟩
    · intro i j hij
      have hi := Fin.fin_one_eq_zero i
      have hj := Fin.fin_one_eq_zero j
      subst hi; subst hj; exact le_rfl
    · intro i
      have hi := Fin.fin_one_eq_zero i
      subst hi; exact le_rfl
  have key : ∀ y : ℝ, (offWord b y 0).ordered →
      chordal K (offWord b y 0) = chordal K (⟨[(0, b)], []⟩ : Word) := fun y hy => by
    refine N19_4Add.chordal_eq_of_zero hK hy ho (Fin.castLEOrderEmb le_rfl)
      (Fin.castLEOrderEmb (Nat.zero_le _)) (fun j => ?_) (fun j => j.elim0) (fun j => ?_) (fun j => j.elim0)
      (fun i hi => absurd ⟨i, rfl⟩ hi) (fun i _ => ?_)
    · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
    · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
    · have hj := Fin.fin_one_eq_zero i; subst hj; rfl
  rw [key x (ordered_off hx)]
  exact (key 0 (N3_2.ordered_adj b 0)).symm

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Drive} {η : Ω → ℝ≥0 → ℂ}
  {K : ℝ} {w : Word}

/-- **The curves of a sample.** -/
theorem sample_path (hK : 0 < K) (hw : w.legal) (S : Sample K w P X η) :
    ∃ γ : Ω → Curve, Measurable γ ∧ chordal K w = P.map γ ∧
      ∀ᵐ ω ∂P, Nice ⟨X ω, η ω⟩ ∧ γ ω = Stage.path ⟨X ω, η ω⟩ := by
  obtain ⟨F', B, hE⟩ := S.ev
  have hm : Measurable fun ω => (X ω).killed w := N2_1.measurable_killed w S.mX fun ω => S.cont ω
  refine ⟨fun ω => pathOf ((X ω).killed w), measurable_pathOf.comp hm, ?_, ?_⟩
  · rw [N6_1.chordal_eq_of_evolves hK hw.1 hE, Measure.map_map measurable_pathOf hm]
    rfl
  · filter_upwards [S.ae_path, S.frozen] with ω hω hf
    obtain ⟨hg, hW0, b, hp⟩ := hω
    have hl : (X ω).life = ⊤ := N61_1.life_eq_top_of_path hw hp (S.cont ω).1 (S.cont ω).2
    exact ⟨⟨hg, hl, (S.cont ω).1, hW0⟩, pathOf_killed (a := ⟨X ω, η ω⟩) w hg (S.cont ω).1 hW0⟩

end

/-- The complement of the disc of radius `R`. -/
def Far (R : ℝ) : Set Sph := (pt '' ball (0 : ℂ) R)ᶜ

theorem isClosed_far (R : ℝ) : IsClosed (Far R) := by
  refine isClosed_compl_iff.2 ?_
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

theorem lt_firstTime {S : Set Sph} {c : Curve} {t : ℝ} (ht : t ∈ I) (h : t < c.firstTime S) : c.run t ∉ S :=
  fun hS => absurd (ft_le (w := ⟨t, ht⟩) (by rw [← N17_2Chart.run_coe]; exact hS)) (not_le.2 h)

/-- **A fold inside the disc is seen by both laws.** -/
theorem near_drop {K b ℓ a R : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : -2 < a) (hR : 0 < R) (hℓ : 6 * R ≤ ℓ)
    (h : ∀ᵐ c ∂chordal K (offWord b ℓ a), ¬ Fold 0 c) :
    ∀ᵐ c ∂adjLaw K b 0, ¬ Fold 0 (c.through (Far R)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hw : (offWord b ℓ 0).legal := legal_off hb (by norm_num) hℓ0
  have hv : (offWord b ℓ a).legal := legal_off hb ha hℓ0
  rw [← off_zero hK hℓ0]
  obtain ⟨Ω, mΩ, P, X, η, S⟩ := exists_sample hK hw.1
  obtain ⟨Q, X', η', hPQ, S', hag⟩ := S.reweight (v := offWord b ℓ a) hK (N5_2.ready_of_legal hw) hv.1
    rfl rfl
    (fun i => by
      have hi0 := Fin.fin_one_eq_zero i
      subst hi0; rfl)
    (fun i => by
      have hi0 := Fin.fin_one_eq_zero i
      subst hi0; rfl)
    (fun i hi => by
      have hi0 := Fin.fin_one_eq_zero i
      subst hi0; exact absurd rfl hi)
    (fun i _ => by
      have hi0 := Fin.fin_one_eq_zero i
      subst hi0; exact hℓ0.ne') hR (R ^ 2).toNNReal
  obtain ⟨γ, hγ, hγP, hγae⟩ := sample_path hK hw S
  obtain ⟨γ', hγ', hγP', hγae'⟩ := sample_path hK hv S'
  rw [hγP'] at h
  rw [hγP]
  have hM : MeasurableSet {c : Curve | ¬ Fold 0 (c.through (Far R))} :=
    ((N37_3.measurable_through (isClosed_far R)) (measurableSet_fold 0)).compl
  refine (ae_map_iff hγ.aemeasurable hM).2 ?_
  filter_upwards [S.ae_path, hγae, hag, hPQ.ae_le (ae_of_ae_map hγ'.aemeasurable h), hPQ.ae_le hγae']
    with ω hω h1 hagω h2 h3 hfold
  obtain ⟨hn, hpath⟩ := h1
  obtain ⟨hn', hpath'⟩ := h3
  obtain ⟨-, -, B, hp⟩ := hω
  rw [hpath'] at h2
  rw [hpath] at hfold
  set c := Stage.path ⟨X ω, η ω⟩ with hc
  have hτ := ft_mem (Far R) c
  obtain ⟨s, hs, t, ht, hst, y, z, hy, hyz, hyz'⟩ := fold_part mem_I0 hτ hτ.1 hfold
  have hsI : s ∈ I := ⟨hs.1, hs.2.trans hτ.2⟩
  have htI : t ∈ I := ⟨ht.1, ht.2.trans hτ.2⟩
  have e1 : c.run s = realPt (-z) := congrArg Prod.fst hyz'
  have e2 : c.run t = realPt (-y) := congrArg Prod.snd hyz'
  have hst' : s < t := lt_of_le_of_ne hst fun e => by
    rw [e, e2] at e1
    have := N15_5Fin.realPt_injective e1
    linarith
  -- the first point is in the disc, hence so is the second
  have hzR : z < R := by
    have h4 := lt_firstTime hsI (hst'.trans_le ht.2)
    rw [e1] at h4
    obtain ⟨q, hq, hq'⟩ := not_not.1 h4
    have : q = ((-z : ℝ) : ℂ) := OnePoint.coe_injective hq'
    rw [this, mem_ball_zero_iff, Complex.norm_real, norm_neg, Real.norm_eq_abs] at hq
    exact (le_abs_self z).trans_lt hq
  have htτ : t < c.firstTime (Far R) := by
    refine lt_of_le_of_ne ht.2 fun e => ?_
    have h5 : ∃ u : I, c.rep u ∈ Far R := by
      by_contra hn5
      push Not at hn5
      have h6 := hn5 1
      rw [← N17_2Chart.run_coe] at h6
      have h7 : c.run 1 = pole := (hn.halfChord).2.1
      rw [show ((1 : I) : ℝ) = 1 from rfl, h7] at h6
      obtain ⟨q, -, hq⟩ := not_not.1 h6
      exact OnePoint.coe_ne_infty _ hq
    have h6 := rep_ft (isClosed_far R) h5
    rw [← N17_2Chart.run_coe] at h6
    rw [show ((⟨c.firstTime (Far R), ft_mem (Far R) c⟩ : I) : ℝ) = t from e.symm, e2] at h6
    refine h6 ⟨((-y : ℝ) : ℂ), ?_, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos hy]
    linarith
  obtain ⟨S₁, T, hST, hS1, hT1, hbef⟩ := hn.fold_times hsI htI hst e1 e2 (by intro e; linarith)
  have hball : ∀ r < T, η ω r ∈ closedBall (0 : ℂ) R := by
    intro r hr
    obtain ⟨u, hu, hut, hur⟩ := hbef r hr
    have h4 := lt_firstTime hu (hut.trans_lt htτ)
    rw [hur] at h4
    obtain ⟨q, hq, hq'⟩ := not_not.1 h4
    have : q = η ω r := OnePoint.coe_injective hq'
    rw [← this]
    exact ball_subset_closedBall hq
  have hWc := (S.cont ω).1
  have hWc' := (S'.cont ω).1
  have hlife : ∀ r : ℝ≥0, (r : ℝ≥0∞) < (X ω).life := fun r => by
    rw [show (X ω).life = ⊤ from hn.2.1]; exact ENNReal.coe_lt_top
  have hW5 : ∀ r < T, |(X ω).W r| ≤ 5 * R := fun r hr =>
    abs_W_le_of_trace (a := ⟨X ω, η ω⟩) hn.1 hWc hn.2.2.2 (hlife r) hR fun s hs => hball s (hs.trans_lt hr)
  have ht2 : ∀ r < T, (r : ℝ) ≤ R ^ 2 := fun r hr => by
    have := time_le_of_trace (a := ⟨X ω, η ω⟩) hn.1 hWc hn.2.2.2 (hlife r) hR
      fun s hs => hball s (hs.trans_lt hr)
    linarith [r.coe_nonneg]
  have hTR : T ≤ (R ^ 2).toNNReal := by
    by_contra hlt
    obtain ⟨r, h2, h3⟩ := exists_between (not_le.1 hlt)
    exact absurd (ht2 r h3) (not_le.2 (Real.toNNReal_lt_iff_lt_coe (sq_nonneg R) |>.1 h2))
  have hpu := hp.isSLEPathUpTo (le_refl (X ω).life)
  obtain ⟨hl', hW'⟩ := hagω T hTR (hlife T).le fun r hr => by
    have hWt := abs_le.1 (hW5 r hr)
    refine ⟨fun i hi => ?_, fun i _ => ?_⟩
    · have hi0 := Fin.fin_one_eq_zero i
      subst hi0; exact absurd rfl hi
    · have h2 : (offWord b ℓ 0).xR i ≤ (X ω).right (offWord b ℓ 0) i r := LocalExt.le_vR_of_lt hpu i (hlife r)
      have h3 : (offWord b ℓ 0).xR i = ℓ := by
        have hi0 := Fin.fin_one_eq_zero i
        subst hi0; rfl
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have he := eta_congr (a := ⟨X' ω, η' ω⟩) (b := ⟨X ω, η ω⟩) hn'.1 hWc' hn'.2.2.2 hn.1 hWc hn.2.2.2 hl'
    (hlife T).le hW'
  exact h2 (hn'.fold_of hST hy hyz ((he S₁ hST).trans hS1) ((he T le_rfl).trans hT1))

/-- **The far weight does not matter.** -/
theorem noFold_drop {K b ℓ a : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : -2 < a) (hℓ : 0 < ℓ)
    (h : ∀ᵐ c ∂chordal K (offWord b ℓ a), ¬ Fold 0 c) : ∀ᵐ c ∂adjLaw K b 0, ¬ Fold 0 c := by
  have h1 := near_drop hK hb ha (R := ℓ / 6) (by linarith) (by linarith) h
  have hn : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have h2 := ae_all_iff.2 fun n : ℕ => ae_dil hK (hn n) h1
  filter_upwards [h2, ae_halfChord hK hb (by norm_num : (-2 : ℝ) < 0),
    ae_end hK hb (by norm_num : (-2 : ℝ) < 0)] with c h3 h4 h5 hf
  obtain ⟨s, hs, t, ht, hst, y, z, hy, hyz, hyz'⟩ := hf
  have e1 : c.run s = realPt (-z) := congrArg Prod.fst hyz'
  have e2 : c.run t = realPt (-y) := congrArg Prod.snd hyz'
  -- the part up to the second point is bounded
  have hK' : IsCompact (c.run '' Icc 0 t) := isCompact_Icc.image_of_continuousOn
    ((N1_2.continuousOn_run c).mono (Icc_subset_Icc_right ht.2))
  have hcov : c.run '' Icc 0 t ⊆ ⋃ m : ℕ, (Far ((m : ℝ) + 1))ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    have hne : c.run r ≠ pole := fun e => by
      have h6 := h5 r ⟨hr.1, hr.2.trans ht.2⟩ e
      have h7 : t = r := le_antisymm (h6 ▸ ht.2) hr.2
      rw [← h7, e2] at e
      exact OnePoint.coe_ne_infty _ e
    obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 hne
    obtain ⟨m, hm⟩ := exists_nat_gt ‖q‖
    refine mem_iUnion.2 ⟨m, not_not.2 ⟨q, ?_, hq⟩⟩
    rw [mem_ball_zero_iff]; linarith
  obtain ⟨m, hm⟩ := hK'.elim_directed_cover (fun m : ℕ => (Far ((m : ℝ) + 1))ᶜ)
    (fun m => (isClosed_far _).isOpen_compl) hcov (directed_of_isDirected_le fun m m' hmm => by
      refine compl_subset_compl.2 (compl_subset_compl.2 (image_mono (ball_subset_ball ?_)))
      have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
      linarith)
  obtain ⟨n, hn1⟩ := exists_nat_gt (((m : ℝ) + 1) * 6 / ℓ)
  have hn0 : 0 < (n : ℝ) + 1 := by positivity
  set u := ((n : ℝ) + 1)⁻¹ with hu
  have hu0 : 0 < u := hn n
  have hum : u * ((m : ℝ) + 1) < ℓ / 6 := by
    rw [hu, inv_mul_eq_div, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hℓ] at hn1
    nlinarith
  apply h3 n
  have hdc := N61_1.continuous_dilation hu0.ne'
  have hDc : ContinuousOn (dilation u ∘ c.run) I := hdc.comp_continuousOn (N1_2.continuousOn_run c)
  have hdr : ∀ v : ℝ, dilation u (realPt v) = realPt (u * v) := fun v => by
    show pt ((u : ℂ) * (v : ℂ)) = pt ((u * v : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
  have g1 : (dilation u ∘ c.run) s = realPt (-(u * z)) := by
    rw [Function.comp_apply, e1, hdr, mul_neg]
  have g2 : (dilation u ∘ c.run) t = realPt (-(u * y)) := by
    rw [Function.comp_apply, e2, hdr, mul_neg]
  have hDL : 0 < Curve.clock (N5_2.rawOf (dilation u ∘ c.run)) 1 := by
    refine clock_of_ne hDc hs ht fun h => ?_
    rw [g1, g2] at h
    have h6 := N15_5Fin.realPt_injective h
    have h7 := mul_lt_mul_of_pos_left hyz hu0
    linarith
  have hr := N5_2.run_Phi hDc hDL
  set φ := N4_3Rep.Phi (N5_2.rawOf (dilation u ∘ c.run)) with hφ
  have hmono : Monotone φ := N4_3Rep.Phi_mono _
  have hle : (φ ⟨t, ht⟩ : ℝ) ≤ (c.map (dilation u)).firstTime (Far (ℓ / 6)) := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro r (rfl | ⟨hrI, hrF⟩)
    · exact (φ ⟨t, ht⟩).2.2
    · obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj (N5_2.rawOf (dilation u ∘ c.run)) hDL ⟨r, hrI⟩
      have hv' : φ v = ⟨r, hrI⟩ := hv
      have h6 : (dilation u ∘ c.run) v ∈ Far (ℓ / 6) := by
        rw [← hr v, hv']; exact hrF
      have h7 : (⟨t, ht⟩ : I) ≤ v := by
        by_contra hlt
        obtain ⟨q, hq, hq'⟩ := not_not.1 (hm ⟨v, ⟨v.2.1, (not_le.1 hlt).le⟩, rfl⟩)
        refine h6 ⟨(u : ℂ) * q, ?_, ?_⟩
        · rw [mem_ball_zero_iff] at hq ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
          exact (mul_lt_mul_of_pos_left hq hu0).trans hum
        · rw [Function.comp_apply, ← hq']; rfl
      have h8 := hmono h7
      rw [hv'] at h8
      exact h8
  have hst' : φ ⟨s, hs⟩ ≤ φ ⟨t, ht⟩ := hmono hst
  refine fold_part_of (s := φ ⟨s, hs⟩) (t := φ ⟨t, ht⟩) mem_I0 (ft_mem _ _)
    ⟨(φ ⟨s, hs⟩).2.1, le_trans hst' hle⟩ ⟨(φ ⟨t, ht⟩).2.1, hle⟩ hst' ?_
  refine ⟨u * y, u * z, mul_pos hu0 hy, mul_lt_mul_of_pos_left hyz hu0, ?_⟩
  show ((Curve.ofFun (dilation u ∘ c.run)).run _, (Curve.ofFun (dilation u ∘ c.run)).run _) = _
  rw [hr, hr, ← g1, ← g2]

end IGBlueprint.Lib.N16_1Fin
