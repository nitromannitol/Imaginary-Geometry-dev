import IGBlueprint.Lib.N72_7FinCcpDefs
import IGBlueprint.Lib.N72_7FinAbfMap

/-!
# Node 72.7, `CapStep`: the assembly

`capStep_of`: `CapStep` from its five parts. `heights_countable`: the unmarked arcs have countably many heights, so one null set for each height is enough.
`Corner.past`: the positive line near `0` goes to the bank's own earlier piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_5Fin (passageField mE)
open IGBlueprint.Lib.N47_2Fin (tipPlan)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

variable {p : ConeProfile}

/-! ### Countably many heights -/

theorem cum_countable (w : Word) (s : Side) : (range (w.cum s)).Countable := by
  let g : (Fin (w.atSide s).length → Bool) → ℝ := fun b => ∑ i, if b i then ((w.atSide s).get i).2 else 0
  refine (countable_range g).mono ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨fun i => decide (|((w.atSide s).get i).1| ≤ r), by simp [g, Word.cum]⟩

/-- **The heights are countable.** -/
theorem heights_countable (p : ConeProfile) : (range p.coverHeight).Countable := by
  set E : Set ℝ := range (p.word.cum .right) ∪ (fun c => p.c - c) '' range (p.word.cum .left) with hE
  have hEc : E.Countable := (cum_countable _ _).union ((cum_countable _ _).image _)
  have h1 : ∀ y, p.clockwiseSum y ∈ E := fun y => by
    unfold ConeProfile.clockwiseSum
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, ⟨_, rfl⟩, rfl⟩
  have h2 : ∀ x : ℝ, (x : ℂ).arg ∈ ({0, π} : Set ℝ) := fun x => by
    rcases le_or_gt 0 x with h | h
    · exact Or.inl (Complex.arg_ofReal_of_nonneg h)
    · exact Or.inr (Complex.arg_ofReal_of_neg h)
  have h3 : ((E ×ˢ (univ : Set ℤ)) ×ˢ ({0, π} : Set ℝ)).Countable := (hEc.prod countable_univ).prod ((countable_singleton _).insert _)
  refine (h3.image fun q : (ℝ × ℤ) × ℝ => (-lam (dual p.K)) - q.1.1 * lam p.K - q.1.2 * p.r - chi (dual p.K) * (π / 2 - 2 * q.2)).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨((_, _), _), ⟨⟨h1 _, mem_univ _⟩, h2 x⟩, rfl⟩

/-! ### The turns are allowed -/

theorem hdc_neg : ∃ m : ℝ, m < 0 ∧ -1 < m ∧ hdc (realPt (-1)) = m := by
  have e : exchange (translate 2 (dilation 16 (exchange (realPt (-1))))) = pt ((-(1 / 18) : ℝ) : ℂ) := by
    show exchange (translate 2 (dilation 16 (exchange (pt ((-1 : ℝ) : ℂ))))) = _
    rw [N33_1Fin.exchange_pt (by norm_num)]
    show exchange (pt (((16 : ℝ) : ℂ) * (-((-1 : ℝ) : ℂ)⁻¹) + 2)) = _
    rw [N33_1Fin.exchange_pt (by norm_num)]
    congr 1; push_cast; norm_num
  obtain ⟨h1, h2⟩ := Abf.mu_real (t := -(1 / 18)) (by rw [abs_neg, abs_of_pos] <;> norm_num)
  have h3 := (Abf.mu_sE (z := ((-(1 / 18) : ℝ) : ℂ)) (by simp)).1
  set m := (Abf.mu ((-(1 / 18) : ℝ) : ℂ)).re with hm
  have h4 : Abf.mu ((-(1 / 18) : ℝ) : ℂ) = (m : ℂ) := Complex.ext rfl (h1.trans (Complex.ofReal_im _).symm)
  refine ⟨m, ?_, (abs_lt.1 h2).1, by unfold hdc; rw [e]; exact h4⟩
  rw [h4, N72_5Fin.sE_eq] at h3
  have h5 : m / (1 + m ^ 2) = -(1 / 18) := by exact_mod_cast h3
  by_contra! h6
  have : 0 ≤ m / (1 + m ^ 2) := by positivity
  linarith

theorem left_θ : Side.left.θ = π / 2 := by simp [Side.θ, Side.sign]

/-- The value `h` of a legal word allows the turn of the left bank. -/
theorem corner_permits (hK : 4 < p.K) {h : ℝ} {w : Word} {ρ τ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hw : w.legal) (hC : CorClean p h w ρ τ) :
    (cornerSteps (dual p.K) h).permits (dual p.K) [foreverTurn (π / 2) .left] := by
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨m, m0, m1, e⟩ := hdc_neg
  set t := Real.tan (ρ * m / 2) with ht
  have ht0 : t < 0 := Real.tan_neg_of_neg_of_pi_div_two_lt (by nlinarith) (by nlinarith [Real.pi_gt_three])
  have hd : 0 < 1 - τ * t := hC.1 m ⟨m1.le, by linarith⟩
  have e1 : kc ρ τ (realPt (-1)) = realPt (t / (1 - τ * t)) := by
    show pt (Complex.tan (ρ * hdc (realPt (-1)) / 2) / (1 - τ * Complex.tan (ρ * hdc (realPt (-1)) / 2))) = pt _
    rw [e, ht]; push_cast; rfl
  obtain ⟨c1, c2⟩ := hC.2 (-1) ⟨by norm_num, by norm_num⟩ (by norm_num) _ e1
  have hneg : t / (1 - τ * t) < 0 := div_neg_of_neg_of_pos ht0 hd
  have h3 : (w.outerSteps p.K).value (t / (1 - τ * t)) = h := by rw [c2]; exact ite_eq_left (by norm_num)
  have h4 := outer_permits' hK hw (foreverTurn (Side.θ .left) .left) (by simp [tipPlan]) .left _ (show 0 < Side.left.sign * _ by simpa [Side.sign] using hneg) c1
  have hθ : (foreverTurn (Side.θ .left) .left).θ = π / 2 := left_θ
  rw [hθ] at h4
  intro i hi s x hx hxc
  obtain rfl := List.mem_singleton.1 hi
  show _ < Steps.reading _ _ (π / 2) s x
  cases s with
  | left =>
    have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    unfold Steps.reading at h4 ⊢
    rw [h3] at h4
    rw [show (cornerSteps (dual p.K) h).value x = h from ite_eq_left hx']
    exact h4
  | right =>
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    unfold Steps.reading
    rw [show (cornerSteps (dual p.K) h).value x = wallHeight (dual p.K) from ite_eq_right hx'.not_gt, wall_right hk.1]
    linarith [avoid_neg hk]

/-! ### The assembly -/

/-- **`CapStep` from its parts.** -/
theorem capStep_of (h1 : CcpPic) (h2 : CcpField) (h3 : CcpCut) (h4 : CcpNear) (h5 : CcpBank) : CapStep := by
  intro p hp hc S S' hS hS'
  have hK : 4 < p.K := hp.1.1
  have h4' : ∀ (h : ℝ) (ρ : ℚ), ∃ (A : Set HField) (Q : Set ((Word × ℝ) × HField)), (∀ᵐ G ∂(cornerSteps (dual p.K) h).law, G ∈ A) ∧ (0 < ρ → ρ < 1 → Wide p.K Q ∧
      (∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) ∧
      ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → CorClean p h w ρ τ → ((w, τ), g) ∈ Q →
        Tri (twk p.K .left ((w, τ), g)) (twk p.K .right ((w, τ), g)) (crd p.K w g) →
        ∀ G ∈ A, CorReads (dual p.K) ρ τ (restrictField capWin G) g →
          ∀ c ∈ Ioo (0 : ℝ) 1, ((twk p.K .left ((w, τ), g)).part 0 c).trace ⊆ kc ρ τ '' (pt '' Metric.ball 0 1 ∩ closure half) →
            ∃ σ ∈ Ioo (0 : ℝ) 1, ((cornerWalk (dual p.K) h G).part 0 σ).trace ⊆ pt '' Metric.ball 0 2 ∩ closure half ∧
              ((cornerWalk (dual p.K) h G).part 0 σ).map (kc ρ τ) = (twk p.K .left ((w, τ), g)).part 0 c) := fun h ρ => by
    by_cases hr : 0 < ρ ∧ ρ < 1
    · obtain ⟨A, hA, Q, hQ⟩ := h4 p hp hc h ρ hr.1 hr.2
      exact ⟨A, Q, hA, fun _ _ => hQ⟩
    · exact ⟨univ, ∅, ae_of_all _ fun _ => mem_univ _, fun a b => absurd ⟨a, b⟩ hr⟩
  choose A Q hA hQ using h4'
  set C := range p.coverHeight with hCdef
  have hCc : C.Countable := heights_countable p
  -- one full set for each height
  have k1 : ∀ᵐ x ∂markedLaw p, ∀ h ∈ C, (cornerSteps (dual p.K) h).permits (dual p.K) [foreverTurn (π / 2) .left] →
      ∀ (v : ℚ≥0) (ρ : ℚ) (a : ℂ → ℝ), (v : ℝ≥0) < T p x.1 → ArcAt p x v ρ → FlatArg (corF p x v ρ) a → ArcHeight p (corF p x v ρ) h →
      ∃ G ∈ (⋂ ρ, A h ρ) ∩ S' (cornerSteps (dual p.K) h) [foreverTurn (π / 2) .left], restrictField capWin G = restrictField capWin (passageField p x (corF p x v ρ) a) := by
    refine (ae_ball_iff hCc).2 fun h _ => ?_
    by_cases hv : (cornerSteps (dual p.K) h).permits (dual p.K) [foreverTurn (π / 2) .left]
    · refine (h2 p hp hc h _ ?_).mono fun x hx _ => hx
      filter_upwards [ae_all_iff.2 (hA h), hS' _ _ corner_valid (left_θ ▸ N47_2Fin.side_valid .left) hv] with G g1 g2 using ⟨mem_iInter.2 g1, g2⟩
    · exact ae_of_all _ fun x h' => absurd h' hv
  -- the chord
  have k2 : ∀ᵐ x ∂markedLaw p, ∀ h ∈ C, ∀ ρ : ℚ, 0 < ρ → ρ < 1 → x.1.fullFusion (markedWord p) (T p x.1) → ∀ v : ℚ≥0, (v : ℝ≥0) < T p x.1 → ArcAt p x v ρ →
      Kept p x v ρ → ArcHeight p (corF p x v ρ) h → ∃ (w : Word) (τ : ℝ) (g : HField), w.legal ∧ CorClean p h w ρ τ ∧
        ((w, τ), g) ∈ Q h ρ ∩ {q | Tri (twk p.K .left q) (twk p.K .right q) (crd p.K q.1.1 q.2)} ∧ Whole p x v τ w g ∧
        ∀ a, FlatArg (corF p x v ρ) a → CorReads (dual p.K) ρ τ (restrictField capWin (passageField p x (corF p x v ρ) a)) g := by
    refine (ae_ball_iff hCc).2 fun h _ => ae_all_iff.2 fun ρ => ?_
    by_cases hr : 0 < ρ ∧ ρ < 1
    · obtain ⟨q1, q2, -⟩ := hQ h ρ hr.1 hr.2
      refine (h3 p hp hc h ρ hr.1 hr.2 _ (fun μ m1 m2 => (q1 μ m1 m2).inter (wide_tri hK μ m1 m2)) fun w τ hw hC => ?_).mono fun x hx _ _ => hx
      filter_upwards [q2 w τ hw hC, tri_ae hK hw τ] with g g1 g2 using ⟨g1, g2⟩
    · exact ae_of_all _ fun x a b => absurd ⟨a, b⟩ hr
  filter_upwards [k1, k2, h1 p hp hc S hS, h5 p hp hc S hS] with x a1 a2 a3 a4 hf hg hs d hd t ht t₀ e e' hfr
  obtain ⟨v₁, hv₁, b1⟩ := a3 hf hg hs d hd t ht t₀ e e' hfr
  obtain ⟨v₂, hv₂, b2⟩ := a4 hf hg hs d hd t ht t₀ e e' hfr
  -- a rational time and a rational radius
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ((max v₁ v₂ : ℝ≥0) : ℝ) < T p x.1 from NNReal.coe_lt_coe.2 (max_lt hv₁ hv₂))
  have hq0 : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg _).trans hq1.le
  lift q to ℚ≥0 using hq0
  have hq1' : max v₁ v₂ < (q : ℝ≥0) := NNReal.coe_lt_coe.1 (by exact_mod_cast hq1)
  have hq2' : (q : ℝ≥0) < T p x.1 := NNReal.coe_lt_coe.1 (by exact_mod_cast hq2)
  obtain ⟨ρ₁, hρ₁, c1⟩ := b1 q ⟨(le_max_left _ _).trans_lt hq1', hq2'⟩
  obtain ⟨ρ₂, hρ₂, c2⟩ := b2 q ⟨(le_max_right _ _).trans_lt hq1', hq2'⟩
  obtain ⟨ρ, hr0, hr1⟩ := exists_rat_btwn (lt_min hρ₁ hρ₂)
  obtain ⟨hA', hKe, a, h, hP⟩ := c1 ρ ⟨hr0, hr1.trans_le (min_le_left _ _)⟩
  have hC : h ∈ C := by obtain ⟨y, -, -, h'⟩ := hP.arc (-1) (by norm_num); exact ⟨y, h'⟩
  obtain ⟨w, τ, g, hw, hcl, ⟨hg1, hg2⟩, hwh, hrd⟩ := a2 h hC ρ (by exact_mod_cast hr0) (by exact_mod_cast hA'.one) hf q hq2' hA' hKe hP.arc
  have hperm := corner_permits hK hr0 hA'.one hw hcl
  obtain ⟨G, ⟨hG1, hG2⟩, hG⟩ := a1 h hC hperm q ρ a hq2' hA' hP.arg hP.arc
  obtain ⟨c, hc', d1, d2⟩ := c2 ρ ⟨hr0, hr1.trans_le (min_le_right _ _)⟩ hA' hKe h w τ g hw hcl hwh _ _ hg2
  obtain ⟨σ, hσ, m1, m2⟩ := (hQ h ρ (by exact_mod_cast hr0) (by exact_mod_cast hA'.one)).2.2 w τ g hw hcl hg1 hg2 G (mem_iInter.1 hG1 ρ) (hG ▸ hrd a hP.arg) c hc' d1
  obtain ⟨r, hr, m3⟩ := d2 _ σ hσ m1 m2
  exact ⟨corF p x q ρ, _, a, h, G, ⟨hP.chart, hP.inj, hP.fin, hP.sub, hP.cone, hP.arg.1, hP.arc, hP.arg.2, hP.wall, hperm, hP.down, hG2, hG,
    σ, hσ, m1.trans inter_subset_left, r, hr, m3⟩⟩

/-- **The positive line near the corner goes to the bank's own earlier piece.** (For `SeenP` of 72.8.) -/
theorem Corner.past {S : WalkTests} {x : DiskPair} {B : Curve} {t t₀ h : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}
    (hC : Corner p S x B t t₀ Φ U a h G) : ∃ l ∈ Ioo (0 : ℝ) t, ∀ y ∈ Icc (0 : ℝ) 1, Φ (realPt y) ∈ (B.part l t).trace := by
  obtain ⟨l, hl, e⟩ := hC.down
  refine ⟨l, hl, fun y hy => ?_⟩
  rw [← e, map_tr (hC.chart.1.2.mono (line_sub _ _)), N62_7Fin.Slit.line_trace]
  exact ⟨_, ⟨y, by rwa [uIcc_of_ge zero_le_one], rfl⟩, rfl⟩

end IGBlueprint.Lib.N72_7Fin
