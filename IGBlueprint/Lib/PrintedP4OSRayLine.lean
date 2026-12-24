import IGBlueprint.Lib.PrintedP4OSLine
import IGBlueprint.Lib.PrintedP4OSLife
import IGBlueprint.Lib.PrintedP4K5Mixed

/-!
# An arc of an interior ray is apart from an arc of a boundary line

A contact of the two is inside a shared stretch, or is one of the at most one crossings, or is seen from one side by a
flattening of the line.  The times at which the ray is on the line have at most one end of an interval, since the rule
against the line makes a ray which arrives along the line leave along it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.OneSidedRays

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
  IGBlueprint.Lib.P4K4 IGBlueprint.Lib.N30_1Fin IGBlueprint.PrintedIV.OneSidedCore
  IGBlueprint.PrintedIV.OneSidedLife

/-- The separation, from the rule against the line. -/
theorem apart_ray_line {A B : Passage} {k x : ℝ} {f : ℝ → ℂ} {β : ℝ → ℝ} (hB : LogLineOf B x f β) (pB : IsPath B)
    (pA : IsPath A) (hH : ∀ s ∈ A.I, A.pos s ∈ H)
    (hrule : ∀ s t, A.pairedAt B s t → A.pos s ∈ H → s ∈ A.I → t ∈ B.I → RuleAt k A B s t ∧ RuleAt k B A t s)
    (hcross : (B.crossPairs A).encard ≤ 1) {a : ℝ → ℝ} (ha : Continuous a) (ham : StrictMono a)
    (haI : ∀ r, a r ∈ A.I) {X α β' : ℝ → ℂ} (hXA : ∀ r, X r = A.pos (a r)) {g : ℝ → ℝ} {z0 : ℂ} {c : ℝ}
    (Ar : ArcOf α (fun r => (X r - z0)⁻¹) g) (Br : LineData B.pos z0 c β') (hne : ∀ r, X r ≠ z0) :
    Apart α β' := by
  have hX : Continuous X := by
    rw [funext hXA]
    exact pA.cont.comp_continuous ha haI
  set q : ℝ → ℂ := fun r => Complex.log (X r - x) with hq
  have hup : ∀ r, 0 < (X r - x).im := fun r => by
    have : 0 < (A.pos (a r)).im := hH _ (haI r)
    simpa [hXA r] using this
  have hne0 : ∀ r, X r - x ≠ 0 := fun r h => by
    have := hup r
    rw [h] at this
    exact lt_irrefl _ this
  have hXq : ∀ r, X r = Complex.exp (q r) + x := fun r => by
    rw [hq]
    simp only [Complex.exp_log (hne0 r), sub_add_cancel]
  have him : ∀ r, (q r).im ∈ Ioo 0 π := fun r => by
    rw [hq]
    simp only [Complex.log_im]
    have h0 : 0 ≤ Complex.arg (X r - x) := Complex.arg_nonneg_iff.2 (hup r).le
    refine ⟨h0.lt_of_ne fun e => ?_, (Complex.arg_le_pi _).lt_of_ne fun e => ?_⟩
    · exact (hup r).ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact (hup r).ne' (Complex.arg_eq_pi_iff.1 e).2
  have hqc : Continuous q := (hX.sub continuous_const).clog fun r => Or.inr (hup r).ne'
  have hL : LogPathOf A x q a :=
    ⟨pA, hqc, ham, ha, haI, fun r => by rw [← hXA r, hXq r], him⟩
  have hP : IGBlueprint.Lib.N29_11.Persists f q := persists_of_rule hB pB hL fun u hu s hs he => by
    have R := (hrule s u ⟨pA.arc s hs, pB.arc u hu, he.symm⟩ (hH s hs) hs hu).2
    exact ⟨fun c => (R.1 c).2, R.2⟩
  set S := X ⁻¹' (B.pos '' Ioo 0 1) with hS
  have hSq : S = q ⁻¹' range f := by
    ext r
    constructor
    · rintro ⟨u, hu, he⟩
      refine ⟨β u, ?_⟩
      have h1 : Complex.exp (f (β u)) = Complex.exp (q r) := by
        refine add_right_cancel (b := (x : ℂ)) ?_
        rw [← hB.pos u hu, ← hXq r, he]
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi ((neg_lt_zero.2 Real.pi_pos).trans_le (hB.im u hu).1)
        (hB.im u hu).2 ((neg_lt_zero.2 Real.pi_pos).trans (him r).1) (him r).2.le h1
    · rintro ⟨σ, hσ⟩
      obtain ⟨u, hu, rfl⟩ := hB.strip σ (hσ ▸ him r)
      exact ⟨u, hu, by rw [hB.pos u hu, hσ, ← hXq r]⟩
  have hSc : IsClosed S := hSq ▸ (IGBlueprint.Lib.N29_11.isClosed_range_line hB.proper).preimage hqc
  have hfr : (frontier (interior (univ ∩ X ⁻¹' (B.pos '' Ioo 0 1)))).Finite := by
    rw [univ_inter]
    exact (frontier_interior_of_persists hSc fun t h => by rw [hSq] at h ⊢; exact hP t h).finite
  have hBad : ((fun p : ℝ × ℝ => B.pos p.1) '' B.crossPairs A).Finite :=
    (Set.finite_of_encard_le_coe (k := 1) (by exact_mod_cast hcross)).image _
  refine apart_line isOpen_univ hX.continuousOn (mapsTo_univ _ _) Ar Br (fun r _ => hne r) hfr hBad
    fun r _ u hu he hnb => ?_
  have hs : a r ∈ A.I := haI r
  have huI : u ∈ B.I := hB.times ▸ hu
  have hpos : A.pos (a r) = B.pos u := (hXA r).symm.trans he
  -- a shared stretch on either side of the contact puts the time in the closure of the times on the line
  have inner : ∀ U : Set ℝ, IsOpen U → r ∈ closure U → U ⊆ S →
      r ∈ closure (interior (univ ∩ X ⁻¹' (B.pos '' Ioo 0 1))) := fun U hU hr hUS => by
    rw [univ_inter]
    exact closure_mono (interior_maximal hUS hU) hr
  by_cases hout : Co A.pos B.pos (a r) u
  · left
    obtain ⟨v, hv, σ, hσ0, hσ⟩ := hout
    have h1 : ∀ᶠ s in 𝓝[Icc (a r) v] (a r), σ s ∈ Ioo (0 : ℝ) 1 :=
      (hσ.cont (a r) (left_mem_Icc.2 hv.le)).eventually_mem (isOpen_Ioo.mem_nhds (hσ0 ▸ hu))
    obtain ⟨d, hd, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h3 : ∀ᶠ r' in 𝓝 r, a r' < min v (a r + d) :=
      ha.continuousAt.eventually_lt_const (lt_min hv (by linarith))
    obtain ⟨e, he0, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine inner (Ioo r (r + e)) isOpen_Ioo ?_ fun r' hr' => ?_
    · rw [closure_Ioo (by linarith : r ≠ r + e)]
      exact left_mem_Icc.2 (by linarith)
    have hlt := h4 (show dist r' r < e by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2])
    have hgt := ham hr'.1
    have hI : a r' ∈ Icc (a r) v := ⟨hgt.le, (hlt.trans_le (min_le_left _ _)).le⟩
    have hb : a r' ∈ Metric.ball (a r) d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hlt.trans_le (min_le_right v (a r + d))]
    refine ⟨σ (a r'), h2 ⟨hb, hI⟩, ?_⟩
    rw [hσ.pos _ hI, hXA r']
  by_cases hin : Co (neg A.pos) (neg B.pos) (-(a r)) (-u)
  · left
    obtain ⟨v, hv, σ, hσ0, hσ⟩ := hin
    have h1 : ∀ᶠ s in 𝓝[Icc (-(a r)) v] (-(a r)), -(σ s) ∈ Ioo (0 : ℝ) 1 :=
      ((hσ.cont (-(a r)) (left_mem_Icc.2 hv.le)).neg).eventually_mem
        (isOpen_Ioo.mem_nhds (show -(σ (-(a r))) ∈ Ioo (0 : ℝ) 1 by rw [hσ0, neg_neg]; exact hu))
    obtain ⟨d, hd, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h3 : ∀ᶠ r' in 𝓝 r, max (-v) (a r - d) < a r' :=
      ha.continuousAt.eventually_const_lt (max_lt (by linarith) (by linarith))
    obtain ⟨e, he0, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine inner (Ioo (r - e) r) isOpen_Ioo ?_ fun r' hr' => ?_
    · rw [closure_Ioo (by linarith : r - e ≠ r)]
      exact right_mem_Icc.2 (by linarith)
    have hlt := h4 (show dist r' r < e by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2])
    have hgt := ham hr'.2
    have hI : -(a r') ∈ Icc (-(a r)) v := ⟨by linarith, by linarith [le_max_left (-v) (a r - d)]⟩
    have hb : -(a r') ∈ Metric.ball (-(a r)) d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (-v) (a r - d)]
    refine ⟨-(σ (-(a r'))), h2 ⟨hb, hI⟩, ?_⟩
    have := hσ.pos _ hI
    simp only [neg, neg_neg] at this
    rw [this, hXA r']
  right
  have R := (hrule (a r) u ⟨pA.arc _ hs, pB.arc u huI, hpos⟩ (hH _ hs) hs huI).2
  have hns : ¬ B.sameIn A u (a r) := fun ⟨v, hv, w, hw, h1, h2, h3⟩ =>
    hin ((sameIn_iff pA pB hs huI).1 ⟨w, hw, v, hv, h2, h1, h3.symm⟩)
  have hrl := R.2 hns
  obtain ⟨e, d, hsig⟩ := hrl.1
  have hsg := hrl.2.1 e d hsig
  rcases lt_trichotomy (e.sign * d) 0 with hneg | hzero | hposd
  · have hcr := hsg.2.2.1.1 hneg
    exact absurd ⟨(u, a r), ⟨e, hcr⟩, (he.symm : B.pos u = X r)⟩ hnb
  · obtain ⟨v, hv, w, hw, h1, h2, h3⟩ := hsg.2.2.2.1.1 hzero
    exact absurd ((sameOut_iff pA pB hs huI).1 ⟨w, hw, v, hv, h2, h1, h3.1.symm⟩) hout
  · obtain ⟨-, F, hst, hside⟩ := (hsg.2.2.2.2.1 hposd).1
    obtain ⟨-, h0, N, hN, -, h00⟩ := hst
    refine ⟨F.F, ⟨h0, Filter.mem_of_superset hN h00⟩, noSwitch_of_side ?_⟩
    have h5 : ∀ᶠ r' in 𝓝 r, 0 ≤ F.height e A (a r') := ha.continuousAt.eventually hside
    have h6 : ∀ r', F.height e A (a r') = -e.sign * (F.F (X r')).im := fun r' => by
      rw [hXA r']; rfl
    cases e
    · exact Or.inl (h5.mono fun r' h => by rw [h6] at h; simpa [Side.sign] using h)
    · exact Or.inr (h5.mono fun r' h => by rw [h6] at h; simpa [Side.sign] using h)

/-- **An arc of a ray and an arc of a boundary line are apart.** -/
theorem ae_apart_ray_line (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ (z0 : ℂ) (a : ℝ → ℝ), Continuous a → StrictMono a → (∀ r, a r ∈ life (γ ω) z) →
      (∀ r, rpos (γ ω) z (a r) ≠ z0) → ∀ (α : ℝ → ℂ) (g : ℝ → ℝ), ArcOf α (fun r => (rpos (γ ω) z (a r) - z0)⁻¹) g →
      ∀ (c : ℝ) (β : ℝ → ℂ), LineData (boundaryPassage k φ (completedTrace (η ω) (ζ ω))).pos z0 c β →
        Apart α β := by
  have hprob : IsProbabilityMeasure b.law := isProb_law hlaw
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  have hline : ∀ᵐ ω ∂P, completedTrace (η ω) (ζ ω) = b.line k x φ (h ω) := by
    filter_upwards [IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hη] with ω e
    exact e.symm
  have pull : ∀ p : HField → Prop, (∀ᵐ g ∂b.law, p g) → ∀ᵐ ω ∂P, p (h ω) := fun p hp =>
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hp)
  by_cases hr : (b.word k x φ).ready
  · have hX : BoundaryLine k b x φ P h (fun ω => completedTrace (η ω) (ζ ω)) :=
      ⟨((measurable_line hk b x φ).comp_aemeasurable hlaw.1).congr
        (hline.mono fun ω e => e.symm), η, ζ, hη, EventuallyEq.refl _ _⟩
    filter_upwards [hF, rule_ray_line_all hcov P k x θ φ z hk b hb hr h hh hlaw γ hγ _ hX,
      mixed_cross_once hcov P k x θ φ z hk b hb h hh hlaw γ hγ _ hX, hline,
      pull _ (ae_simple_line hk hb x φ hr)] with ω fa h1 h2 h3 h4
      z0 a ha ham haI hne α g Ar c β Br
    obtain ⟨f, βc, hB, pB⟩ := h4
    rw [← h3] at hB pB
    have fa' : Fine (around hWin z) (γ ω) := fa
    have hp : ∀ r, rpos (γ ω) z (a r) = (Passage.ray hWin z (γ ω) k θ).pos (a r) := fun r =>
      (fa'.pos_eq (haI r)).symm
    exact apart_ray_line hB pB (fa'.isPath) (ray_in_H fa' k θ) h1 h2.2 ha ham haI hp Ar Br hne
  · filter_upwards [hF, hline, pull _ (line_threshold_still k hk b hb x φ hr)] with ω fa h3 h4
      z0 a ha ham haI hne α g Ar c β Br
    have fa' : Fine (around hWin z) (γ ω) := fa
    set A := Passage.ray hWin z (γ ω) k θ with hA
    set X : ℝ → ℂ := fun r => rpos (γ ω) z (a r) with hXd
    have hp : ∀ r, X r = A.pos (a r) := fun r => (fa'.pos_eq (haI r)).symm
    have hXc : Continuous X := by
      rw [funext hp]
      exact (show IsPath A from fa'.isPath).cont.comp_continuous ha haI
    have no : ∀ r, ∀ u ∈ Ioo (0 : ℝ) 1, X r ≠ (boundaryPassage k φ (completedTrace (η ω) (ζ ω))).pos u := by
      intro r u hu he
      rw [h3] at he
      have := ray_in_H fa' k θ (a r) (haI r)
      rw [← hA, ← hp r, he] at this
      exact h4 u hu this
    have he : univ ∩ X ⁻¹' ((boundaryPassage k φ (completedTrace (η ω) (ζ ω))).pos '' Ioo 0 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun r => ?_
      rintro ⟨-, u, hu, e⟩
      exact no r u hu e.symm
    exact apart_line isOpen_univ hXc.continuousOn (mapsTo_univ _ _) Ar Br (fun r _ => hne r)
      (by rw [he, interior_empty, frontier_empty]; exact finite_empty) finite_empty
      fun r _ u hu e _ => absurd e (no r u hu)

end IGBlueprint.PrintedIV.OneSidedRays
