import IGBlueprint.Lib.N72_8FinTsrOne
import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_7FinCcpAsm
import IGBlueprint.Lib.N72_6FinCelHgt

/-!
# Node 72.8: `SeenReal` from its parts

`seenReal_of`: **`SeenReal`** from `HgtStep`, `RestStep`, `WalkStep` and two known facts on the banks before the seam: `InnerOpen` (at a time over the open disk the bank follows a clear walk)
and the first half of `Inn.LandRun` (a landing is a limit of such times). They are needed for one thing: the ride gives the argument of the chart up to a multiple `n` of `2π` only, and
`n = 0` is seen at an inner time, where the walk is compared with a clear walk (`Inn.runUniq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw markedWord)
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur seam chord_fin)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair}

/-- The heights which can occur at a landing, for the angle of the side `s`. -/
def hts (p : ConeProfile) (s : Side) : Set ℝ :=
  (fun q : ℝ × ℤ => q.1 + s.θ * chi (dual p.K) - chi (dual p.K) * (q.2 * (2 * π))) '' (range p.coverHeight ×ˢ univ)

theorem hts_countable (p : ConeProfile) (s : Side) : (hts p s).Countable := ((N72_7Fin.heights_countable p).prod countable_univ).image _

/-- The parts for one side. -/
theorem side_sets {k : ℝ} {P : Side → Set StS → Prop} (h : ∀ s, ∃ E, FullS k E ∧ P s E) (hP : ∀ s E E', E' ⊆ E → P s E → P s E') : ∃ E, FullS k E ∧ ∀ s, P s E := by
  obtain ⟨E, h1, h2⟩ := h .left
  obtain ⟨E', h1', h2'⟩ := h .right
  refine ⟨E ∩ E', h1.inter h1', fun s => ?_⟩
  cases s
  · exact hP _ _ _ inter_subset_left h2
  · exact hP _ _ _ inter_subset_right h2'

/-- **`SeenReal`** from its parts. -/
theorem seenReal_of (h42 : N72_2Fin.Open42_2L) (hI : InnerOpen) (hL : Inn.LandRun) (g1 : HgtStep) (g2 : RestStep) (g3 : WalkStep) : SeenReal := by
  intro hTP hLG hTE p hp S' hS'
  have hk : flowing (dual p.K) := N19_1Cor.dual_flow hp.1.1
  obtain ⟨S₀, hS₀, hU⟩ := Inn.runUniq p hp
  have f1 := full_inter hS' hS₀
  obtain ⟨E₃, hE₃, h3⟩ := side_sets (fun s => g3 hTP hLG hTE _ hk (hts p s) (hts_countable p s) _ f1 s) fun s E E' hE h v Z g hv => h v Z g (hE hv)
  obtain ⟨E₂, hE₂, h2⟩ := g2 _ hk E₃ hE₃
  obtain ⟨E₁, hE₁, h1⟩ := side_sets (fun s => g1 p hp s) fun s E E' hE h => h.mono fun x hx W hW hi w Y g hw => hx W hW hi w Y g (hE hw)
  refine ⟨E₂ ∩ E₁, hE₂.inter hE₁, fun S hS => ?_⟩
  have f2 := full_inter hS₀ (tameT_full hk)
  filter_upwards [h1 .left, h1 .right, facts_all h42 hp f2, hI p hp _ f2, hL p hp S hS] with x a1 a1' a2 a3 a4 hf hs d hd s t ht hRL hm hRA
  have a1 : ∀ s, _ := fun s => Side.casesOn (motive := fun s => ∀ W : Window, points W ⊆ H → InjOn (localCoord coneProjection) (points W) →
    ∀ w Y h, (w, (Y, h)) ∈ E₁ → ∀ A t Φ a a₀ x₀ ρ ε κ, RealRide (dual p.K) (shift (Goi.plane p x W) (s.θ * chi (dual p.K))) A t w Y h Φ a a₀ x₀ ρ ε κ → ¬p.realMark (Φ x₀).re →
      (∃ n : ℤ, a₀ = n * (2 * π)) ∧ w.heights (dual p.K) x₀ = p.coverHeight (Φ x₀).re + s.θ * chi (dual p.K) - chi (dual p.K) * a₀) s a1 a1'
  obtain ⟨c, hc, ec, htc, y, z, ey, ez, hcp⟩ := hRL
  obtain ⟨hXs, hXh⟩ := bank_half hs s
  set X := banks p x s with hXd
  obtain ⟨W, hWH, hWi, w, Y, h, hwE, Φ, a, a₀, x₀, ρ, ε, κ, R⟩ := hRA
  have xp : (x₀ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ := ⟨by simp, mem_ball_self R.rad⟩
  have hΦ : Φ x₀ = z := by
    obtain ⟨u, -, u2, u3⟩ := R.run t ⟨by linarith [R.eps], by linarith [R.eps]⟩
    have e1 : u = (x₀ : ℂ) := OnePoint.coe_injective (u2.symm.trans R.at_)
    rw [← e1, ← u3, ez]; rfl
  -- a half disc without marks
  have hz := N72_6Fin.Cel.cover_loc hp.1 (hm z ez)
  have cΦ : ContinuousWithinAt (fun u => (Φ u).re) ({z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ) x₀ := Complex.continuous_re.continuousAt.comp_continuousWithinAt (R.cont _ xp)
  have ev := cΦ.eventually (show ∀ᶠ q in 𝓝 ((Φ x₀).re), p.coverHeight q = p.coverHeight z ∧ ¬p.realMark q by rw [hΦ, Complex.ofReal_re]; exact hz)
  obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhdsWithin_iff.1 ev
  obtain ⟨ε', R'⟩ := R.shrink (lt_min hδ R.rad) (min_le_right δ ρ)
  have hmk : ¬p.realMark (Φ x₀).re := by rw [hΦ, Complex.ofReal_re]; exact hm z ez
  obtain ⟨⟨m, hm'⟩, hη⟩ := a1 s W hWH hWi w Y h hwE.2 _ _ _ _ _ _ _ _ _ R' hmk
  rw [hΦ, Complex.ofReal_re] at hη
  -- the restart, the tube and the walk
  obtain ⟨v, Z, h', hvE, Ψ, α, N, κ', l, r, D, hN⟩ := h2 w Y h hwE.1 hWH _ _ _ _ _ _ _ _ _ _ ht R'
  obtain ⟨τ, b, G, σ, hG, B⟩ := h3 s v Z h' hvE _ ⟨(p.coverHeight z, m), ⟨mem_range_self _, mem_univ _⟩, by rw [hη, hm']⟩ N _ D.toStem
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := B.ext
  have E : Ext τ N F := ⟨F1, F2, F3, F4, F5⟩
  have hA : ∀ o ∈ Icc l r, X.run o = pt (value (X.run o)) := fun o ho =>
    (N17_2Chart.pt_value (chord_fin hXs hXh ⟨D.low.le.trans ho.1, ho.2.trans_lt D.high⟩)).symm
  -- an inner time
  obtain ⟨t', ht', hi⟩ := (a4 hf hs d hd s c hc ec t htc y ey fun h => hcp.2 h).1 (t - l) (by linarith [D.left])
  have t1 : t' ∈ Ioo l r := ⟨by linarith [ht'.1], ht'.2.trans D.right⟩
  obtain ⟨l', hl', r', hr', hC⟩ := a3 hf hs d (Cur.of_facts (a2 hf) hd) s c hc ec t' ⟨D.low.trans t1.1, ht'.2.trans htc.2⟩ hi
  obtain ⟨n, hcal, hrun⟩ := runs_of (S := S₀) D B E hWH hWi hA hG.2 hXs hXh t1 (Inn.ins_half hd.rcd hi)
  have hn := const_zero hU hXs hXh (Inn.ins_open hd.rcd) (Inn.ins_half hd.rcd) D.low D.high hrun t1 hi hl' hr'
    (fun _ _ => inter_subset_left) (fun _ _ => inter_subset_right) hC
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hn0 : (n : ℝ) = 0 := by
    rcases mul_eq_zero.1 hn with h | h
    · exact (mul_eq_zero.1 h).resolve_right hF.ne'
    · exact absurd h (N65_1Fin.chi_pos hk).ne'
  simp only [hn0, zero_mul, add_zero] at hcal
  refine ⟨l, ⟨D.low, D.left⟩, r, ⟨D.right, D.high⟩, clear_of (S := S') D B E hWH hWi hA hG.1 hη (fun u hu hu0 q hq => ?_) hcal⟩
  obtain ⟨u', hu', e⟩ := hN u hu hu0
  rw [hq] at e
  have h6 : u'.im = 0 := by
    by_contra h7
    have h8 : 0 < (Φ u').im := hWH (R'.maps ⟨lt_of_le_of_ne hu'.1 (Ne.symm h7), hu'.2⟩)
    rw [e, Complex.ofReal_im] at h8; exact lt_irrefl _ h8
  have h7 := h5 ⟨ball_subset_ball (min_le_left _ _) hu'.2, hu'.1, ball_subset_ball (min_le_right _ _) hu'.2⟩
  have h8 : p.coverHeight (Φ u').re = p.coverHeight z ∧ ¬p.realMark (Φ u').re := h7
  rw [e, Complex.ofReal_re] at h8
  exact ⟨h8.2, h8.1⟩

end IGBlueprint.Lib.N72_8Fin.Tsn
