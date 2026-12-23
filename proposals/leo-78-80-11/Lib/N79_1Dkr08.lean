import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr05
import IGBlueprint.Lib.N79_1Dkr06
import IGBlueprint.Lib.N79_1Dkr07

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 7417 to 7901. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! The proof of `FullFromStopped`. Nothing above this line is changed. -/
section FullStoppedProof

noncomputable section

namespace IGBlueprint.FullStopped
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_congr ofFun_reparam ofFun_run)
open IGBlueprint.RefRoot
open scoped NNReal ENNReal Real Classical

/-- a graph of the field in coordinates -/
theorem graph_coord (p : PairParameters) (I : AnnularCut) (hI : I.marked) (h : Fld I.window) (G : Curve)
    (hG : I.graphAt p h false G) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (g t) ∧ (g t).re ∈ Icc 0 I.modulus) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (g t).re < I.modulus) ∧ (g 1).re = I.modulus ∧
      g 0 = I.driver * Complex.I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨Gs, Gst, Gf, Gft, Gtr, -⟩ := hG
  set g : ℝ → ℂ := fun t => value (G.run t) with hg
  have gco : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (g t) ∧ (g t).re ∈ Icc 0 I.modulus := by
    intro t ht
    rcases Gtr ⟨t, ht, rfl⟩ with (⟨w, hw, e⟩ | ⟨w, hw, e⟩) | ⟨w, hw, e⟩
    · simp only [hg, ← e, IGBlueprint.Lib.N79_2.value_pt]; exact ⟨trivial, Ioo_subset_Icc_self hw⟩
    · simp only [hg, ← e, IGBlueprint.Lib.N79_2.value_pt]
      have e0 : w.re = 0 := hw
      exact ⟨trivial, by rw [e0]; exact ⟨le_rfl, hm.le⟩⟩
    · simp only [hg, ← e, IGBlueprint.Lib.N79_2.value_pt]
      have e0 : w.re = I.modulus := hw
      exact ⟨trivial, by rw [e0]; exact ⟨hm.le, le_rfl⟩⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zer : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨g, ?_, ?_, gco, ?_, ?_, ?_⟩
  · exact value_cont.comp (IGBlueprint.Lib.N17_2Window.continuous_run G).continuousOn
      fun t ht => ⟨_, (gco t ht).1.symm⟩
  · intro x hx y hy e
    exact Gs hx hy (by rw [(gco x hx).1, (gco y hy).1, e])
  · intro t ht
    have t1 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    refine lt_of_le_of_ne (gco t t1).2.2 fun e => before_one Gft ht ?_
    rw [(gco t t1).1]
    exact ⟨_, e, rfl⟩
  · obtain ⟨w, hw, e⟩ := Gf
    have : g 1 = w := by
      show value (G.run 1) = w
      rw [show G.run 1 = pt w from e.symm, IGBlueprint.Lib.N79_2.value_pt]
    rw [this]; exact hw
  · show value (G.run 0) = _
    rw [show G.run 0 = pt ((I.driver : ℂ) * Complex.I) from Gst, IGBlueprint.Lib.N79_2.value_pt]

/-- the initial part of a graph is the path of its coordinates -/
theorem part_coord (G : Curve) (g : ℝ → ℂ) (hg : ContinuousOn g (Icc 0 1))
    (gco : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (g t)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    G.part a b = Curve.ofFun fun v => pt (g (a + (b - a) * v)) := by
  have mt : MapsTo (fun v => a + (b - a) * v) (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro v hv
    have h1 := mul_nonneg (sub_nonneg.2 hab) hv.1
    have h2 := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.2 hab)
    exact ⟨by linarith, by linarith [mul_one (b - a)]⟩
  show Curve.ofFun (fun v => G.run (a + (b - a) * v)) = _
  refine ofFun_congr (g := fun v => pt (g (a + (b - a) * v))) ?_ fun v hv => (gco _ (mt hv)).symm
  exact OnePoint.continuous_coe.comp_continuousOn
    (hg.comp (by fun_prop : Continuous fun v : ℝ => a + (b - a) * v).continuousOn mt)

/-- the second direction of the gluing: a graph of `I` goes on as a graph of `J` -/
theorem dir_one (p : PairParameters) (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (h : Fld I.window) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (LI : LinesAt p I h)
    (LJ : LinesAt p J (restrictField J.window h))
    (hstop : ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ T₁ ∈ Ioo T 1,
      ∃ T₂ ∈ Ico T₁ 1, ∃ B : Curve, J.lineBefore p (restrictField J.window h) false B ∧
        phys J B = phys I (A.part T T₂) ∧ interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅)
    (hA : I.lineBefore p h false A) (gr : GrownAt I A T J) (hR : Reads I (A.part 0 T) J Φ)
    (G : Curve) (hG : I.graphAt p h false G) :
    ∃ H, J.graphAt p (restrictField J.window h) false H ∧ Continues I J Φ G H := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  set h' := restrictField J.window h with hh'
  obtain ⟨-, L2, -, -⟩ := LI
  obtain ⟨-, -, L3, -⟩ := LJ
  obtain ⟨lam, hlam, elam⟩ := L2 A G hA hG
  obtain ⟨g, gc, gi, gco, glt, g1, g0⟩ := graph_coord p I hI h G hG
  obtain ⟨Gs, Gst, -, -, -, Gfo⟩ := hG
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zer : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hT : T ∈ Ioo (0 : ℝ) 1 := gr.1
  have hTm : T ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hT
  have Afin : A.run 1 = G.run lam := by
    rw [← elam]; exact IGBlueprint.Lib.N47_3Fin.run_part_one G 0 lam
  have lam1 : lam < 1 := by
    refine lt_of_le_of_ne hlam.2 fun e => ?_
    obtain ⟨w, hw, ew⟩ := hA.2.2.1
    have : pt w = pt (g 1) := by
      rw [← (gco 1 one).1, ← e, ← Afin]; exact ew
    rw [OnePoint.coe_injective this] at hw
    exact hw.2.ne g1
  have lam0 : 0 < lam := by
    refine lt_of_le_of_ne hlam.1 fun e => ?_
    have a0 : A.run 0 = G.run 0 := by
      rw [← elam]; exact IGBlueprint.Lib.N47_3Fin.run_part_zero G 0 lam
    exact zero_ne_one (hA.1 zer one (by rw [a0, Afin, ← e]))
  set T₀ : ℝ := lam * T with hT₀
  have T00 : 0 < T₀ := mul_pos lam0 hT.1
  have T0lam : T₀ < lam := mul_lt_of_lt_one_right lam0 hT.2
  have T01 : T₀ < 1 := T0lam.trans lam1
  have T0m : T₀ ∈ Icc (0 : ℝ) 1 := ⟨T00.le, T01.le⟩
  have AT : A.part 0 T = G.part 0 T₀ := by
    rw [← elam, part_of_prefix G hlam le_rfl hT.1.le hT.2.le, mul_zero]
  have ATrun : A.run T = G.run T₀ :=
    (IGBlueprint.Lib.N47_3Fin.run_part_one A 0 T).symm.trans
      ((congrArg (fun c : Curve => c.run 1) AT).trans (IGBlueprint.Lib.N47_3Fin.run_part_one G 0 T₀))
  obtain ⟨Ψ, ⟨cΨ, ΨO, ΨS, Ψd⟩, ΨΦ⟩ := reading I J hI hJ A hA.2.1 hA.2.2.2.1 T hT Φ hR
  have Ψstart : Ψ (J.driver * Complex.I) = g T₀ := by
    have e : pt (Ψ (J.driver * Complex.I)) = pt (g T₀) := by
      rw [Ψd, ATrun, (gco T₀ T0m).1]
    exact OnePoint.coe_injective e
  -- lines of `J` which draw the graph beyond the cut
  have claim : ∀ u₀ < (1 : ℝ), ∃ σ ∈ Ioo u₀ 1, T₀ < σ ∧ ∃ B : Curve, J.lineBefore p h' false B ∧
      interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅ ∧ phys J B = phys I (G.part T₀ σ) := by
    intro u₀ hu₀
    obtain ⟨σ₀, hσ₀, pos⟩ : ∃ σ₀ < (1 : ℝ), ∀ t ∈ Ioc σ₀ 1, t ∈ Icc (0 : ℝ) 1 → 0 < (g t).re := by
      have c : ContinuousWithinAt (fun t => (g t).re) (Icc 0 1) 1 :=
        (Complex.continuous_re.comp_continuousOn gc) 1 one
      have ev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, 0 < (g t).re :=
        c.eventually (lt_mem_nhds (by show (0 : ℝ) < (g 1).re; rw [g1]; exact hm))
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 ev
      refine ⟨1 - ε / 2, by linarith, fun t ht ht' => hb ⟨?_, ht'⟩⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    set M := max (max σ₀ u₀) (max lam 0) with hM
    have M1 : M < 1 := max_lt (max_lt hσ₀ hu₀) (max_lt lam1 one_pos)
    set σ := (1 + M) / 2 with hσ
    have σM : M < σ := by rw [hσ]; linarith
    have σ1 : σ < 1 := by rw [hσ]; linarith
    have σσ₀ : σ₀ < σ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) σM
    have σu₀ : u₀ < σ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) σM
    have σlam : lam < σ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) σM
    have σ0 : 0 < σ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) σM
    have σm : σ ∈ Icc (0 : ℝ) 1 := ⟨σ0.le, σ1.le⟩
    have inS : ∀ t ∈ Icc (0 : ℝ) σ, G.run t ∈ I.strip ∪ I.base := by
      intro t ht
      have t1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt σ1⟩
      have tm := Ico_subset_Icc_self t1
      rw [(gco t tm).1]
      rcases (gco t tm).2.1.eq_or_lt with e | e
      · exact Or.inr ⟨g t, e.symm, rfl⟩
      · exact Or.inl ⟨g t, ⟨e, glt t t1⟩, rfl⟩
    have lbI : I.lineBefore p h false (G.part 0 σ) := by
      have rn : ∀ s ∈ Icc (0 : ℝ) 1, (G.part 0 σ).run s = G.run (σ * s) := fun s hs =>
        IGBlueprint.Lib.N27_1.CurveSplit.run_part0 G σm hs
      refine ⟨?_, ?_, ?_, ?_, follows_prefix p I h false G Gfo σ0 σ1.le⟩
      · intro x hx y hy e
        have mx : ∀ z ∈ Icc (0 : ℝ) 1, σ * z ∈ Icc (0 : ℝ) 1 := fun z hz =>
          ⟨mul_nonneg σ0.le hz.1, (mul_le_of_le_one_right σ0.le hz.2).trans σ1.le⟩
        rw [rn x hx, rn y hy] at e
        exact mul_left_cancel₀ σ0.ne' (Gs (mx x hx) (mx y hy) e)
      · show (G.part 0 σ).run 0 = I.start false
        rw [rn 0 zer, mul_zero]; exact Gst
      · show (G.part 0 σ).run 1 ∈ I.strip
        rw [rn 1 one, mul_one, (gco σ σm).1]
        exact ⟨g σ, ⟨pos σ ⟨σσ₀, σ1.le⟩ σm, glt σ ⟨σ0.le, σ1⟩⟩, rfl⟩
      · rw [IGBlueprint.Lib.N47_3Fin.trace_part G le_rfl σ0.le σ1.le]
        rintro _ ⟨t, ht, rfl⟩
        exact inS t ht
    have q0 : 0 ≤ T₀ / σ := div_nonneg T00.le σ0.le
    have q1 : T₀ / σ < 1 := (div_lt_one σ0).2 (T0lam.trans σlam)
    have part_q : (G.part 0 σ).part 0 (T₀ / σ) = A.part 0 T := by
      rw [part_of_prefix G σm le_rfl q0 q1.le, mul_zero, mul_div_cancel₀ _ σ0.ne', AT]
    have gr' : GrownAt I (G.part 0 σ) (T₀ / σ) J := by
      refine ⟨⟨div_pos T00 σ0, q1⟩, ?_⟩
      rw [part_q]; exact gr.2
    set T₁ := (1 + max (T₀ / σ) (u₀ / σ)) / 2 with hT₁
    have m1 : max (T₀ / σ) (u₀ / σ) < 1 := max_lt q1 ((div_lt_one σ0).2 σu₀)
    have T1m : max (T₀ / σ) (u₀ / σ) < T₁ := by rw [hT₁]; linarith
    have T11 : T₁ < 1 := by rw [hT₁]; linarith
    obtain ⟨T₂, hT₂, B, lbB, eB, thin⟩ := hstop (G.part 0 σ) (T₀ / σ) lbI gr' T₁
      ⟨(le_max_left _ _).trans_lt T1m, T11⟩
    have T2q : T₀ / σ < T₂ := ((le_max_left _ _).trans_lt T1m).trans_le hT₂.1
    have T2u : u₀ / σ < T₂ := ((le_max_right _ _).trans_lt T1m).trans_le hT₂.1
    rw [div_lt_iff₀ σ0] at T2q T2u
    have e2 : (G.part 0 σ).part (T₀ / σ) T₂ = G.part T₀ (σ * T₂) := by
      rw [part_of_prefix G σm q0 ?_ hT₂.2.le, mul_div_cancel₀ _ σ0.ne']
      rw [div_le_iff₀ σ0]; exact T2q.le
    refine ⟨σ * T₂, ⟨by linarith, ?_⟩, by linarith, B, lbB, thin, by rw [eB, e2]⟩
    exact (mul_le_of_le_one_right σ0.le hT₂.2.le).trans_lt σ1
  -- the coordinates of the continued line
  set Good : ℝ → (ℝ → ℂ) → Prop := fun σ f => T₀ < σ ∧ σ < 1 ∧ ∃ B : Curve, J.lineBefore p h' false B ∧
    ∃ k : ℝ → ℝ, Clk k ∧ StrictMonoOn k (Icc 0 1) ∧ (∀ t, f t = value (B.run (k ((t - T₀) / (σ - T₀))))) ∧
      ∀ t ∈ Icc T₀ σ, Ψ (f t) = g t with hGood
  have good : ∀ u₀ < (1 : ℝ), ∃ σ f, u₀ < σ ∧ Good σ f := by
    intro u₀ hu₀
    obtain ⟨σ, hσ, T0σ, B, lbB, thin, eB⟩ := claim u₀ hu₀
    have mt : MapsTo (fun v => T₀ + (σ - T₀) * v) (Icc (0 : ℝ) 1) (Icc T₀ σ) := by
      intro v hv
      have h1 := mul_nonneg (sub_nonneg.2 T0σ.le) hv.1
      have h2 := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.2 T0σ.le)
      exact ⟨by linarith, by linarith [mul_one (σ - T₀)]⟩
    have sub : Icc T₀ σ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc T00.le hσ.2.le
    set G' : ℝ → ℂ := fun v => g (T₀ + (σ - T₀) * v) with hG'
    have G'c : ContinuousOn G' (Icc 0 1) :=
      gc.comp (by fun_prop : Continuous fun v : ℝ => T₀ + (σ - T₀) * v).continuousOn fun v hv => sub (mt hv)
    have G'i : InjOn G' (Icc 0 1) := by
      intro x hx y hy e
      have := gi (sub (mt hx)) (sub (mt hy)) e
      exact mul_left_cancel₀ (sub_pos.2 T0σ).ne' (by linarith)
    have G'm : ∀ v ∈ Icc (0 : ℝ) 1, (G' v).re ∈ Ico 0 I.modulus := by
      intro v hv
      exact ⟨(gco _ (sub (mt hv))).2.1,
        glt _ ⟨(sub (mt hv)).1, (mt hv).2.trans_lt hσ.2⟩⟩
    have eq : phys J B = Curve.ofFun fun v => I.logPoint (G' v) := by
      rw [eB, part_coord G g gc (fun t ht => (gco t ht).1) T00.le T0σ.le hσ.2.le]
      exact phys_ofFun I hI G' G'c fun v hv => Ico_subset_Icc_self (G'm v hv)
    have h0 : G' 0 = Ψ (value B.start) := by
      have e : value B.start = J.driver * Complex.I := by
        rw [lbB.2.1]; exact IGBlueprint.Lib.N79_2.value_pt _
      rw [e, Ψstart]
      simp only [hG', mul_zero, add_zero]
    obtain ⟨k, kk, ks, ek⟩ := lift_line I J hI hJ Ψ cΨ ΨO (fun w hw => (ΨS w hw).2) B lbB.1 lbB.2.2.2.1 thin
      G' G'c G'i G'm eq h0
    refine ⟨σ, fun t => value (B.run (k ((t - T₀) / (σ - T₀)))), hσ.1, T0σ, hσ.2, B, lbB, k, kk, ks,
      fun t => rfl, fun t ht => ?_⟩
    have pos : 0 < σ - T₀ := sub_pos.2 T0σ
    set v := (t - T₀) / (σ - T₀) with hv
    have vm : v ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 ht.1) pos.le, (div_le_one pos).2 (by linarith [ht.2])⟩
    have := ek v vm
    have e : T₀ + (σ - T₀) * v = t := by
      rw [hv, mul_div_cancel₀ _ pos.ne']; ring
    simp only [hG', e] at this
    exact this.symm
  -- facts on one piece
  have facts : ∀ σ f, Good σ f → f T₀ = J.driver * Complex.I ∧ ContinuousOn f (Icc T₀ σ) ∧
      ∀ t ∈ Icc T₀ σ, (f t).re ∈ Ico 0 J.modulus := by
    rintro σ f ⟨T0σ, σ1, B, lbB, k, kk, ks, ef, -⟩
    obtain ⟨bco, bc⟩ := coord J hJ B lbB.2.2.2.1
    have pos : 0 < σ - T₀ := sub_pos.2 T0σ
    have mt : MapsTo (fun t => (t - T₀) / (σ - T₀)) (Icc T₀ σ) (Icc 0 1) := by
      intro t ht
      exact ⟨div_nonneg (sub_nonneg.2 ht.1) pos.le, (div_le_one pos).2 (by linarith [ht.2])⟩
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · have k0 : k 0 = 0 := kk.zero
      rw [ef, sub_self, zero_div, k0]
      show value B.start = _
      rw [lbB.2.1]; exact IGBlueprint.Lib.N79_2.value_pt _
    · have c1 : ContinuousOn (fun t => value (B.run (k ((t - T₀) / (σ - T₀))))) (Icc T₀ σ) :=
        bc.comp (kk.cont.comp (by fun_prop : Continuous fun t : ℝ => (t - T₀) / (σ - T₀)).continuousOn mt)
          fun t ht => kk.maps (mt ht)
      exact c1.congr fun t _ => ef t
    · rw [ef]; exact (bco _ (kk.maps (mt ht))).2
  have incl : ∀ σ f σ' f', Good σ f → Good σ' f' → ∀ t ∈ Icc T₀ σ, t ∈ Icc T₀ σ' →
      (∀ x ∈ Icc T₀ σ, ∃ y ∈ Icc T₀ σ', f x = f' y) → f t = f' t := by
    rintro σ f σ' f' ⟨-, σ1, -, -, -, -, -, -, e⟩ ⟨-, σ'1, -, -, -, -, -, -, e'⟩ t ht ht' inc
    obtain ⟨y, hy, ey⟩ := inc t ht
    have : g t = g y := by rw [← e t ht, ey, e' y hy]
    have : t = y := gi ⟨T00.le.trans ht.1, ht.2.trans σ1.le⟩ ⟨T00.le.trans hy.1, hy.2.trans σ'1.le⟩ this
    rw [ey, ← this]
  have image : ∀ (σ : ℝ) (f : ℝ → ℂ) (σ' : ℝ) (f' : ℝ → ℂ) (B B' : Curve), T₀ < σ → T₀ < σ' → ∀ k k' : ℝ → ℝ, Clk k → Clk k' →
      (∀ t, f t = value (B.run (k ((t - T₀) / (σ - T₀))))) →
      (∀ t, f' t = value (B'.run (k' ((t - T₀) / (σ' - T₀))))) → B.Prefix B' →
      ∀ x ∈ Icc T₀ σ, ∃ y ∈ Icc T₀ σ', f x = f' y := by
    intro σ f σ' f' B B' T0σ T0σ' k k' kk kk' ef ef' pre x hx
    obtain ⟨μ, hμ, eμ⟩ := pre
    have pos : 0 < σ - T₀ := sub_pos.2 T0σ
    have pos' : 0 < σ' - T₀ := sub_pos.2 T0σ'
    have vm : (x - T₀) / (σ - T₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hx.1) pos.le, (div_le_one pos).2 (by linarith [hx.2])⟩
    set s := k ((x - T₀) / (σ - T₀)) with hs
    have sm : s ∈ Icc (0 : ℝ) 1 := kk.maps vm
    have run : B.run s = B'.run (μ * s) := by
      rw [← eμ]; exact IGBlueprint.Lib.N27_1.CurveSplit.run_part0 B' hμ sm
    have m : μ * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hμ.1 sm.1, mul_le_one₀ hμ.2 sm.1 sm.2⟩
    obtain ⟨z, hz, ez⟩ := kk'.surj m
    have h1 := mul_nonneg pos'.le hz.1
    have h2 := mul_le_mul_of_nonneg_left hz.2 pos'.le
    refine ⟨T₀ + (σ' - T₀) * z, ⟨by linarith, by linarith [mul_one (σ' - T₀)]⟩, ?_⟩
    rw [ef, ef', ← hs, run, add_sub_cancel_left, mul_div_cancel_left₀ _ pos'.ne', ez]
  have agree : ∀ σ f σ' f', Good σ f → Good σ' f' → ∀ t ∈ Icc T₀ σ, t ∈ Icc T₀ σ' → f t = f' t := by
    intro σ f σ' f' g1' g2' t ht ht'
    have g1'' := g1'
    have g2'' := g2'
    obtain ⟨T0σ, σ1, B, lbB, k, kk, ks, ef, -⟩ := g1''
    obtain ⟨T0σ', σ'1, B', lbB', k', kk', ks', ef', -⟩ := g2''
    rcases L3 B B' lbB lbB' with pre | pre
    · exact incl σ f σ' f' g1' g2' t ht ht' (image σ f σ' f' B B' T0σ T0σ' k k' kk kk' ef ef' pre)
    · exact (incl σ' f' σ f g2' g1' t ht' ht (image σ' f' σ f B' B T0σ' T0σ k' k kk' kk ef' ef pre)).symm
  have pick : ∀ t : ℝ, t < 1 → ∃ σ f, t < σ ∧ Good σ f := fun t ht => good t ht
  choose Sg Fg hSg hFg using pick
  set hh : ℝ → ℂ := fun t => if ht : t < 1 then Fg t ht t else 0 with hhh
  have hh_eq : ∀ σ f, Good σ f → ∀ t ∈ Icc T₀ σ, hh t = f t := by
    intro σ f gf t ht
    have t1 : t < 1 := ht.2.trans_lt gf.2.1
    simp only [hhh, dif_pos t1]
    exact agree _ _ _ _ (hFg t t1) gf t ⟨ht.1, (hSg t t1).le⟩ ht
  have around : ∀ t ∈ Ico T₀ 1, ∃ σ f, t < σ ∧ Good σ f := fun t ht => good t ht.2
  have hhΨ : ∀ t ∈ Ico T₀ 1, Ψ (hh t) = g t := by
    intro t ht
    obtain ⟨σ, f, tσ, gf⟩ := around t ht
    rw [hh_eq σ f gf t ⟨ht.1, tσ.le⟩]
    obtain ⟨-, -, -, -, -, -, -, -, e⟩ := gf
    exact e t ⟨ht.1, tσ.le⟩
  have hhm : ∀ t ∈ Ico T₀ 1, (hh t).re ∈ Ico 0 J.modulus := by
    intro t ht
    obtain ⟨σ, f, tσ, gf⟩ := around t ht
    rw [hh_eq σ f gf t ⟨ht.1, tσ.le⟩]
    exact (facts σ f gf).2.2 t ⟨ht.1, tσ.le⟩
  have hh0 : hh T₀ = J.driver * Complex.I := by
    obtain ⟨σ, f, tσ, gf⟩ := good T₀ T01
    rw [hh_eq σ f gf T₀ ⟨le_rfl, tσ.le⟩]
    exact (facts σ f gf).1
  have hhi : InjOn hh (Ico T₀ 1) := by
    intro x hx y hy e
    refine gi ⟨T00.le.trans hx.1, hx.2.le⟩ ⟨T00.le.trans hy.1, hy.2.le⟩ ?_
    rw [← hhΨ x hx, ← hhΨ y hy, e]
  -- the end of the continued line
  set η : ℝ := (g 1).im with hη
  have g1e : g 1 = I.modulus + η * Complex.I := by
    apply Complex.ext <;> simp [g1, hη]
  have gO : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico T₀ 1 ∧ g t ∈ I.openStrip ∧ hh t ∈ J.openStrip := by
    obtain ⟨c', hc', low⟩ := read_low I J hI hJ Ψ cΨ ΨO ΨS 0 hmJ
    have c : ContinuousWithinAt (fun t => (g t).re) (Icc 0 1) 1 :=
      (Complex.continuous_re.comp_continuousOn gc) 1 one
    have ev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, max c' 0 < (g t).re :=
      c.eventually (lt_mem_nhds (by show max c' 0 < (g 1).re; rw [g1]; exact max_lt hc' hm))
    have le : 𝓝[Ico T₀ 1] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
      nhdsWithin_mono _ fun t ht => ⟨T00.le.trans ht.1, ht.2.le⟩
    rw [← nhdsWithin_Ico_eq_nhdsLT T01]
    filter_upwards [le ev, self_mem_nhdsWithin] with t ht tm
    have t1 : t ∈ Ico (0 : ℝ) 1 := ⟨T00.le.trans tm.1, tm.2⟩
    refine ⟨tm, ⟨(le_max_right _ _).trans_lt ht, glt t t1⟩, ?_, (hhm t tm).2⟩
    refine lt_of_le_of_ne (hhm t tm).1 fun e => ?_
    have := low (hh t) (by rw [← e]; exact ⟨le_rfl, le_rfl⟩)
    rw [hhΨ t tm] at this
    exact absurd ((le_max_left _ _).trans_lt ht) (not_lt.2 this)
  have gt : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝[I.openStrip] (I.modulus + η * Complex.I)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (gO.mono fun t ht => ht.2.1)
    rw [← g1e, ← nhdsWithin_Ico_eq_nhdsLT T01]
    exact ((gc 1 one).mono fun t ht => ⟨T00.le.trans ht.1, ht.2.le⟩).tendsto
  obtain ⟨y, hy⟩ := edge_surj J hJ (I.edgeAngle η)
  have liftJ : ∀ w ∈ J.openStrip, J.diskLift w = I.diskLift (Φ w) :=
    lift_reads I J hI hJ ho Φ hR.1 hR.2.1 hR.2.2.1
  have hlim : Tendsto hh (𝓝[<] (1 : ℝ)) (𝓝 (J.modulus + y * Complex.I)) := by
    refine edge_proper J hJ (𝓝[<] (1 : ℝ)) hh y (gO.mono fun t ht => ht.2.2) ?_
    rw [hy]
    refine ((edge_lim I hI η).comp gt).congr' ?_
    filter_upwards [gO] with t ht
    show I.diskLift (g t) = J.diskLift (hh t)
    rw [liftJ _ ht.2.2, ← ΨΦ ht.2.2, hhΨ t ht.1]
  -- the line
  set a : ℝ → ℝ := fun s => T₀ + (1 - T₀) * s with ha
  have am : ∀ s ∈ Ico (0 : ℝ) 1, a s ∈ Ico T₀ 1 := by
    intro s hs
    have h1 := mul_nonneg (sub_nonneg.2 T01.le) hs.1
    have h2 := mul_lt_mul_of_pos_left hs.2 (sub_pos.2 T01)
    exact ⟨by simp only [ha]; linarith, by simp only [ha]; linarith [mul_one (1 - T₀)]⟩
  set F : ℝ → ℂ := fun s => if s < 1 then hh (a s) else J.modulus + y * Complex.I with hF
  have Flt : ∀ s < (1 : ℝ), F s = hh (a s) := fun s hs => by simp only [hF, if_pos hs]
  have F1 : F 1 = J.modulus + y * Complex.I := by simp only [hF, lt_irrefl, if_false]
  have F1re : (F 1).re = J.modulus := by rw [F1]; simp
  have Fm : ∀ s ∈ Ico (0 : ℝ) 1, (F s).re ∈ Ico 0 J.modulus := by
    intro s hs; rw [Flt s hs.2]; exact hhm _ (am s hs)
  have Fc : ContinuousOn F (Icc 0 1) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with s1 | s1
    · obtain ⟨σ, f, tσ, gf⟩ := good (a s) (am s ⟨hs.1, s1⟩).2
      have fc := (facts σ f gf).2.1
      have asm : a s ∈ Icc T₀ σ := ⟨(am s ⟨hs.1, s1⟩).1, tσ.le⟩
      have near : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] s, x < 1 ∧ a x ∈ Icc T₀ σ := by
        have c : Continuous a := by simp only [ha]; fun_prop
        have h1 : ∀ᶠ x in 𝓝 s, x < 1 := gt_mem_nhds s1
        have h2 : ∀ᶠ x in 𝓝 s, a x < σ := c.continuousAt.eventually (gt_mem_nhds tσ)
        filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with x x1 x2 x3
        exact ⟨x1, (am x ⟨x3.1, x1⟩).1, x2.le⟩
      have comp : ContinuousWithinAt (fun x => f (a x)) (Icc 0 1) s := by
        have c : ContinuousWithinAt a (Icc 0 1) s := by
          have : Continuous a := by simp only [ha]; fun_prop
          exact this.continuousWithinAt
        refine (fc (a s) asm).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ c.tendsto
          (near.mono fun x hx => hx.2))
      refine comp.congr_of_eventuallyEq (near.mono fun x hx => ?_) ?_
      · rw [Flt x hx.1, hh_eq σ f gf _ hx.2]
      · rw [Flt s s1, hh_eq σ f gf _ asm]
    · subst s1
      have e : Icc (0 : ℝ) 1 = insert 1 (Ico 0 1) := (Ico_insert_right zero_le_one).symm
      rw [e, continuousWithinAt_insert_self]
      show Tendsto F (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (F 1))
      rw [F1]
      have at_ : Tendsto a (𝓝[Ico (0 : ℝ) 1] 1) (𝓝[<] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have c : Continuous a := by simp only [ha]; fun_prop
          have e1 : a 1 = 1 := by simp only [ha]; ring
          have := c.tendsto 1
          rw [e1] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact (am x hx).2
      refine (hlim.comp at_).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Flt x hx.2).symm
  have Fi : InjOn F (Icc 0 1) := by
    intro x hx z hz e
    rcases lt_or_eq_of_le hx.2 with x1 | x1 <;> rcases lt_or_eq_of_le hz.2 with z1 | z1
    · rw [Flt x x1, Flt z z1] at e
      have := hhi (am x ⟨hx.1, x1⟩) (am z ⟨hz.1, z1⟩) e
      simp only [ha] at this
      exact mul_left_cancel₀ (sub_pos.2 T01).ne' (by linarith)
    · have := (Fm x ⟨hx.1, x1⟩).2
      rw [e, z1, F1re] at this
      exact absurd this (lt_irrefl _)
    · have := (Fm z ⟨hz.1, z1⟩).2
      rw [← e, x1, F1re] at this
      exact absurd this (lt_irrefl _)
    · rw [x1, z1]
  have F0 : F 0 = J.driver * Complex.I := by
    rw [Flt 0 one_pos]
    have : a 0 = T₀ := by simp only [ha]; ring
    rw [this, hh0]
  have cpF : ContinuousOn (fun s => pt (F s)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn Fc
  obtain ⟨φ, hφ, φs⟩ := drawn cpF fun x hx z hz e => Fi hx hz (OnePoint.coe_injective e)
  have parts : ∀ s₀ < (1 : ℝ), ∃ s ∈ Ioo s₀ 1, 0 < s ∧
      J.follows p h' false (Curve.ofFun fun r => pt (F (s * r))) := by
    intro s₀ hs₀
    set s₁ := max s₀ 0 with hs₁
    have s11 : s₁ < 1 := max_lt hs₀ one_pos
    have as1 := am s₁ ⟨le_max_right _ _, s11⟩
    obtain ⟨σ, f, tσ, gf⟩ := good (a s₁) as1.2
    have gf' := gf
    obtain ⟨T0σ, σ1, B, lbB, k, kk, ks, ef, -⟩ := gf'
    have pos : 0 < 1 - T₀ := sub_pos.2 T01
    set s := (σ - T₀) / (1 - T₀) with hs
    have s1s : s₁ < s := by
      rw [hs, lt_div_iff₀ pos]
      simp only [ha] at tσ
      nlinarith
    have s1 : s < 1 := by rw [hs, div_lt_one pos]; linarith
    have s0 : 0 < s := (le_max_right _ _).trans_lt s1s
    refine ⟨s, ⟨(le_max_left _ _).trans_lt s1s, s1⟩, s0, ?_⟩
    obtain ⟨bco, -⟩ := coord J hJ B lbB.2.2.2.1
    have e : (Curve.ofFun fun r => pt (F (s * r))) = B := by
      have h := ofFun_reparam (g := B.run) (f := fun r => pt (F (s * r)))
        (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn kk (fun u hu => ?_)
      · exact h.trans (ofFun_run B)
      have su : s * u ∈ Ico (0 : ℝ) 1 :=
        ⟨mul_nonneg s0.le hu.1, (mul_le_of_le_one_right s0.le hu.2).trans_lt s1⟩
      have eas : a (s * u) = T₀ + (σ - T₀) * u := by
        simp only [ha, hs]; field_simp
      have m : T₀ + (σ - T₀) * u ∈ Icc T₀ σ := by
        have h1 := mul_nonneg (sub_nonneg.2 T0σ.le) hu.1
        have h2 := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 T0σ.le)
        exact ⟨by linarith, by linarith [mul_one (σ - T₀)]⟩
      rw [(bco _ (kk.maps hu)).1, Flt _ su.2, eas, hh_eq σ f gf _ m, ef, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (sub_pos.2 T0σ).ne']
    rw [e]
    exact lbB.2.2.2.2
  have graph : J.graphAt p h' false (Curve.ofFun fun s => pt (F s)) :=
    graph_of p J hJ h' F Fc Fi Fm F1re F0 φ hφ φs parts
  refine ⟨_, graph, ⟨T₀, ⟨T00.le, T01⟩, ?_⟩, ?_⟩
  · have mF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).re ∈ Icc 0 J.modulus := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with s1 | s1
      · exact Ico_subset_Icc_self (Fm s ⟨hs.1, s1⟩)
      · rw [s1, F1re]; exact ⟨hmJ.le, le_rfl⟩
    have mt : MapsTo a (Icc (0 : ℝ) 1) (Icc 0 1) := by
      intro s hs
      have h1 := mul_nonneg (sub_nonneg.2 T01.le) hs.1
      have h2 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 T01.le)
      exact ⟨by simp only [ha]; linarith, by simp only [ha]; linarith [mul_one (1 - T₀)]⟩
    have cga : ContinuousOn (fun s => g (a s)) (Icc 0 1) :=
      gc.comp (by simp only [ha]; fun_prop : Continuous a).continuousOn mt
    have mg : ∀ s ∈ Icc (0 : ℝ) 1, (g (a s)).re ∈ Icc 0 I.modulus := fun s hs => (gco _ (mt hs)).2
    have eI : phys I (G.part T₀ 1) = Curve.ofFun fun s => I.logPoint (g (a s)) := by
      rw [part_coord G g gc (fun t ht => (gco t ht).1) T00.le T01.le le_rfl]
      exact phys_ofFun I hI (fun s => g (a s)) cga mg
    rw [phys_ofFun J hJ F Fc mF, eI]
    have cJ : ContinuousOn (fun s => J.logPoint (F s)) (Icc 0 1) :=
      (IGBlueprint.QGrow.strip_facts J hJ).cont.comp Fc fun s hs => mF s hs
    have cI : ContinuousOn (fun s => I.logPoint (g (a s))) (Icc 0 1) :=
      (IGBlueprint.QGrow.strip_facts I hI).cont.comp cga fun s hs => mg s hs
    have inner : EqOn (fun s => J.logPoint (F s)) (fun s => I.logPoint (g (a s))) (Ico 0 1) := by
      intro s hs
      show J.logPoint (F s) = I.logPoint (g (a s))
      rw [← (ΨS _ (Fm s hs)).2, Flt s hs.2, hhΨ _ (am s hs)]
    have all : EqOn (fun s => J.logPoint (F s)) (fun s => I.logPoint (g (a s))) (Icc 0 1) :=
      inner.of_subset_closure cJ cI Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one])
    exact ofFun_congr cI fun s hs => (all hs).symm
  · have vH : value (Curve.ofFun fun s => pt (F s)).finish = J.modulus + y * Complex.I := by
      have e : (Curve.ofFun fun s => pt (F s)).finish = pt (F 1) := hφ.finish
      rw [e, IGBlueprint.Lib.N79_2.value_pt, F1]
    have vG : value G.finish = I.modulus + η * Complex.I := by
      have e : G.finish = pt (g 1) := (gco 1 one).1
      rw [e, IGBlueprint.Lib.N79_2.value_pt, g1e]
    obtain ⟨η', e', t'⟩ := read_edge I J hI hJ ho Φ hR.1 hR.2.1 hR.2.2.1 y
    have : η' = η := (edge_base I hI).2.1.injective (e'.trans hy)
    rw [vH, vG, ← this]
    exact t'

end IGBlueprint.FullStopped

end

end FullStoppedProof

end

end

end

end RemainderPart

end Part_FullFromStopped

end
