import MoT.S03A1BZC
import MoT.S03A1BZE

/-!
# A1b, part ZD: circles centred at the edge, for an even field (`length_circle`)

The averaged rule for `H|_U` uses `edgeBump` in the upper half-disk, the circles are whole circles in `V`. Both are profiles of the same
field `H` with the kernel `-log|z-w| - log|z-w̄| + g`, so the comparison `alt_exists` holds between them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

theorem localLength_cd (γ : ℝ) {V : Window} (h : Fld V) {J K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) {s : ℝ}
    (hb : ∀ t ∈ K, Metric.closedBall (rl t) (Real.exp (-s)) ⊆ points V) :
    (localLength γ J h (Real.exp (-s))).restrict K = (volume.restrict K).withDensity fun x => ENNReal.ofReal (cd (γ / 2) 1 rl h s x) := by
  unfold localLength weight
  have e : K ∩ {x ∈ J | Metric.closedBall (x : ℂ) (Real.exp (-s)) ⊆ points V} = K := inter_eq_left.2 fun x hx => ⟨hKJ hx, hb x hx⟩
  rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict hK.measurableSet, e]
  congr 1; funext z
  unfold cd
  rw [← Real.exp_mul]
  simp only [rl]
  congr 3 <;> ring

/-- **Circles at the edge**: `length_circle`. -/
theorem length_circle_aux {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {J : Set ℝ}
    {g : ℂ → ℂ → ℝ} {H : Ω → Fld V} (hUV : U ≤ V) (hJ : FlatEdge U J) (hJV : onLine J ⊆ points V) (hg : LipOn2 g (points V))
    (hH : IsGauss V (edgeKer g) P H) :
    ∀ᵐ ω ∂P, dyadicVague J (localLength γ J (H ω)) (edgeLen γ J (restrictField U (H ω))) := by
  obtain ⟨h, hm, he, hG⟩ := gauss_mk hH
  have := hG.prob
  rw [← lk_one] at hG
  suffices ∀ᵐ ω ∂P, dyadicVague J (localLength γ J (h ω)) (edgeLen γ J (restrictField U (h ω))) by
    filter_upwards [this, he] with ω h1 h2; rw [h2]; exact h1
  have h0 : γ / 2 ≠ 0 := by have := hγ.1; positivity
  obtain ⟨r, hr, A⟩ := alt_exists (X := ℝ) (ν := volume) (σ := 1) h0 zero_le_one (by simp) (by
    simp only [Module.finrank_self, Nat.cast_one]; nlinarith [hγ.1, hγ.2])
  have hir : (1 : ℝ) = 0 ∨ ∀ t, star (rl t) = rl t := Or.inr fun t => Complex.conj_ofReal t
  have hiso : Isometry rl := Complex.isometry_ofReal
  -- the averaged rule and the mollified circles, on a compact part of the edge
  have key : ∀ K ⊆ J, IsCompact K → ∃ (s₀ N C C' : ℝ) (D : Ω → ℝ → ℝ → ℝ), 0 ≤ C' ∧ Dn P volume K s₀ N C r D ∧
      (∀ ω s t, t ∈ K → s₀ ≤ s → edgeDens γ (restrictField U (h ω)) s t = D ω s t) ∧
      ∀ s ≥ s₀, ∀ a, 0 < a → a ≤ 1 → Alt P volume K C' r s (fun ω t => nd (γ / 2) 1 rl K (ck a) (h ω) s t)
        fun ω t => edgeDens γ (restrictField U (h ω)) s t := fun K hKJ hK => by
    have hKV : ∀ t ∈ K, rl t ∈ points V := fun t ht => hJV ⟨t, hKJ ht, rfl⟩
    obtain ⟨Λ, s₀, B, G, hR, hb, adm⟩ := bulk_geo hiso hir zero_le_one le_rfl hg hK hKV
    obtain ⟨s₁, h1⟩ := edgeDens_window (γ := γ) hUV hJ hK hKJ
    have hle : ∀ z, edgeBump z ≠ 0 → ‖z‖ ≤ 3 := fun z hz => (edgeBump_ne hz).2.le.trans (by norm_num)
    have a0 := adm edgeBump S10.edgeBump_smooth fun z hz => (hle z hz).trans (by norm_num)
    obtain ⟨⟨N, C, h2⟩, h3⟩ := A V g rl K Λ s₀ B edgeBump G hR a0 isEdgeMoll_edgeBump.dns hle
    obtain ⟨C', hC', h4⟩ := h3 204
    have e : ∀ s ≥ max s₀ s₁, ∀ ω, ∀ t ∈ K, edgeDens γ (restrictField U (h ω)) s t = nd (γ / 2) 1 rl K edgeBump (h ω) s t := fun s hs ω t ht =>
      h1 (h ω) s ((le_max_right _ _).trans hs) t ht
    have D := (h2 Ω _ P h hG hm).mono (le_max_left s₀ s₁)
    refine ⟨max s₀ s₁, N, C, C', _, hC', D, fun ω s t ht hs => ?_, fun s hs a ha ha1 => ?_⟩
    · exact (e s hs ω t ht).trans (nc_eq ht ((le_max_left _ _).trans hs)).symm
    · have hs0 := (le_max_left _ _).trans hs
      have a1 := adm (ck a) (ck_smooth ha) fun z hz => (ck_three ha ha1 z hz).trans (by norm_num)
      have h5 := h4 Ω _ P h hG hm (ck a) a1 (ck_prof ha ha1) (ck_three ha ha1) s hs0
      refine ⟨h5.meas, h5.int, fun f hf hf1 => le_of_eq_of_le (lintegral_congr fun ω => ?_) (h5.close f hf hf1)⟩
      congr 1
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      show f x * (_ - edgeDens γ (restrictField U (h ω)) s x) = _
      rw [e s hs ω x hx]
  have R : Rep P volume J r fun ω => edgeDens γ (restrictField U (h ω)) := fun K hKJ hK => by
    obtain ⟨s₀, N, C, C', D, -, h1, h2, -⟩ := key K hKJ hK
    exact ⟨s₀, N, C, D, h1, h2⟩
  have hA := edge_avg γ J fun ω => restrictField U (h ω)
  have hL : ∀ᵐ ω ∂P, LocalVague J (edgeSeq γ (restrictField U (h ω))) (edgeLen γ J (restrictField U (h ω))) := by
    filter_upwards [(R.loc hA).vague hJ.1] with ω ⟨μ, hμ⟩
    exact localVague_of_R hμ (edgeLen_eq (localVague_R hμ))
  refine dyadic_of hJ.1 hr R hA hL (cdens := fun ω s x => cd (γ / 2) 1 rl (h ω) s x) (fun ω s t => by unfold cd; positivity)
    (loc := fun ω => localLength γ J (h ω)) fun K hKJ hK => ?_
  obtain ⟨s₀, -, -, C', -, hC', -, -, h1⟩ := key K hKJ hK
  obtain ⟨s₂, h2⟩ := R.int hKJ hK
  obtain ⟨s₃, h3⟩ := alt_cd (s₁ := max s₀ s₂) (ν := volume) hiso hir zero_le_one le_rfl hg hK (fun t ht => hJV ⟨t, hKJ ht, rfl⟩) hG hm (lam := γ / 2)
    (dens := fun ω => edgeDens γ (restrictField U (h ω))) (fun s hs => h2 s ((le_max_right _ _).trans hs)) fun s hs a ha ha1 =>
      h1 s ((le_max_left _ _).trans hs) a ha ha1
  exact ⟨C', s₃, hC', fun s hs => ⟨(h3 s hs).1, fun ω => localLength_cd γ (h ω) hK hKJ (h3 s hs).2⟩⟩

end MoT.S03A1B
