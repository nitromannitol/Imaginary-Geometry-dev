import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_7FinFst
import IGBlueprint.Lib.N72_7FinFmk

/-!
# Node 72.7, the foot at the critical weight: the assembly

`walkedP_ae`: the tested walks from `SideP` and `AngleStep`. `spotP_ae`: the picture near the copy of the foot from the four parts. `footCrit_of_parts`: **`FootCrit` from the eight parts**.
`footStep_of_crit`: **`FootStep` from `FlankStep` and `FootCrit`** (the proofs of `spotStep_of`, `nearStep_of`, `footStep_of_partsH` for one profile above the critical weight).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fkr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut Sees one)
open IGBlueprint.Lib.N72_5Fin (bs bs_valid lp_valid lp_permits)
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu)

theorem wc_legal {K : ℝ} (hK : 4 < K) : (Wc K).legal := ExtMillerWu.legal_right (by unfold crit; linarith)

/-- **Each outer curve has its tested walk**, almost surely. -/
theorem walkedP_ae (h1 : SideP) (h2 : AngleStep) {K : ℝ} (hK : 4 < K) {S : WalkTests} (hS : Full (dual K) S) :
    ∀ᵐ g ∂(Wc K).field K, ∀ Q v₀ v₁ : ℝ, ExtremeP (cp K g) Q v₀ v₁ → ∀ A, OuterP (cp K g) Q v₁ A → WalkedP K S g Q A := by
  obtain ⟨B, hBc, hB, hBg⟩ := h1 K hK
  have hθ : (Side.left).θ - π = (Side.right).θ := by simp only [Side.θ, Side.sign]; ring
  have key : ∀ᵐ g ∂(Wc K).field K, ∀ d ∈ B, ∃ (b' : Steps) (u' : BoundaryPlan), b'.valid ∧ (up u' (Side.right).θ .left).valid ∧
      b'.permits (dual K) (up u' (Side.right).θ .left) ∧ shift (slitField d K g) (π * chi (dual K)) ∈ S b' (up u' (Side.right).θ .left) ∧
      cu (dual K) b' u' (shift (slitField d K g) (π * chi (dual K))) = cu (dual K) (bs d K (Wc K)) d.plan (slitField d K g) ∧
      cu (dual K) b' (up u' (Side.right).θ .left) (shift (slitField d K g) (π * chi (dual K))) =
        cu (dual K) (bs d K (Wc K)) (up d.plan (Side.left).θ .left) (slitField d K g) := by
    refine (ae_ball_iff hBc).2 fun d hd => ?_
    obtain ⟨he, hv⟩ := hB d hd
    have hleg : N72_2Fin.Ch.Leg d (Wc K) := ⟨wc_legal hK, he⟩
    have hb := bs_valid d K (Wc K)
    obtain ⟨u', a1, a2, a3⟩ := h2 (dual K) (bs d K (Wc K)) d.plan (Side.left).θ π .left (N47_2Fin.dual_flowing hK) hb (lp_valid hv .left) (lp_permits hK hleg hv .left)
    rw [hθ] at a1 a2 a3
    have hb' := N42_4Fin.height_valid hb (π * chi (dual K))
    have a4 := hS _ _ hb' a1 a2
    rw [← N42_4Fin.law_height hb] at a4
    have a5 := ae_of_ae_map (N42_4Fin.meas_shift _).aemeasurable a4
    filter_upwards [N72_2Fin.Ch.slit_ae hK hleg hv (a3.and a5)] with g hg
    exact ⟨_, u', hb', a1, a2, hg.2, hg.1.1, hg.1.2⟩
  filter_upwards [hBg, key] with g hg hk Q v₀ v₁ hQ A hA
  obtain ⟨d, hd, h3⟩ := hg Q v₀ v₁ hQ A hA
  obtain ⟨b', u', c1, c2, c3, c4, c5, c6⟩ := hk d hd
  rw [Fot.slit_bare (hB d hd).1 g] at c4 c5 c6 h3
  refine ⟨d.x, b', u', c1, c2, c3, c4, ?_⟩
  rw [c5, c6]; exact h3

/-- **The start of a pair is read from its driver and its field.** -/
theorem startsAt_sees {p : ConeProfile} {𝒢 : Set HField} {δ ρ : ℝ} {u : DiskPair} (h : Sees (StartsAt p 𝒢 δ ρ) u) : StartsAt p 𝒢 δ ρ u := by
  obtain ⟨⟨r, f⟩, h1, -, h3, g, hg, m, e, V, O, κ, h⟩ := h
  have hc : cv r = cv u.1 := by funext t; unfold cv; rw [show r.W = u.1.W from h1]
  have h3' : f = u.2 := h3
  have h1' : r.W 0 = u.1.W 0 := congrFun h1 0
  refine ⟨g, hg, m, e, V, O, κ, h.ext, h.inj, h.sub, h.small, h.zero, h.pos, h.real, h.near, h.onto, h.upper, h.new, ?_, h.turn, h.flat, h.opn, h.win, h.here, ?_⟩
  · have := h.path; rwa [show cv (r, f).1 = cv u.1 from hc] at this
  · have := h.field; rwa [show (r, f).1.W 0 = u.1.W 0 from h1', show (r, f).2 = u.2 from h3'] at this

/-- **The picture near the copy of the foot**, almost surely, in each neighbourhood. -/
theorem spotP_ae (s1 : FlankP) (s2 : StartP) (s3 : MarkovP) (s4 : GlueP) {p : ConeProfile} (hp : Fit p) (hc : p.c = crit p.K) {𝒢 : Set HField}
    (h𝒢 : ∀ᵐ g ∂(Wc p.K).field p.K, g ∈ 𝒢) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d →
      ∀ N ∈ 𝓝 (realPt (1 + d.foot)), ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (Q v₀ v₁ σ₀ σ₁ : ℝ),
        SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N := by
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ρ hρ 𝒜 hm hu hA using fun n : ℕ => s2 p hp hc 𝒢 h𝒢 _ (hn n)
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), s1 p hp hc, ae_all_iff.2 fun n : ℕ => s3 p hp (𝒜 n) (hm n) (hu n)]
    with x h1 h2 h3 hf d hd N hN
  have hF := h2 hf d hd
  have h4 := s4 p hp 𝒢 x (h1 hf) d hd hF (fun n => ⟨ρ n, hρ n, fun s hs t ht => ?_⟩) N hN
  · have e : (fut p x).1.W 0 = x.1.W (T p x.1) := by
      show x.1.W (_ + 0) = _
      rw [add_zero]; rfl
    rwa [e] at h4
  · obtain ⟨-, l, -, hl⟩ := hF
    obtain ⟨v, a, b, c, h⟩ := h3 n hf s hs.1 t ht (hl s hs t ht).gap
    exact startsAt_sees ⟨v, a, b, c, hA n v h⟩

/-- **`FootCrit` from the eight parts.** -/
theorem footCrit_of_parts (s1 : FlankP) (s2 : StartP) (s3 : MarkovP) (s4 : GlueP) (s5 : SideP) (s6 : AngleStep) (s7 : WallCopy) (s8 : CarryP) : FootCrit := fun p hp hc S hS => by
  have hK : 4 < p.K := hp.1.1
  have hG : ∀ᵐ g ∂(Wc p.K).field p.K, g ∈ {g | (∀ Q v₀ v₁ : ℝ, ExtremeP (cp p.K g) Q v₀ v₁ → ∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) ∧
      (cp p.K g).trace ⊆ closure half} := by
    filter_upwards [walkedP_ae s5 s6 hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) (wc_legal hK)] with g a1 a2 using ⟨a1, a2.2.2⟩
  filter_upwards [spotP_ae s1 s2 s3 s4 hp hc hG, s7 p hp hc, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x h1 h2 h3 hf hs d hd t ht e
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  obtain ⟨N, hN, h4⟩ := s8 p S x d hp hc (h3 hf) hs hd (h2 hf d hF)
  obtain ⟨g, hg, φ, e', V, O, Q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := h1 hf d hF N hN
  exact h4 g φ e' V O Q v₀ v₁ σ₀ σ₁ hg.2 h5 h6 (hg.1 Q v₀ v₁ h5.extr) t ht e

/-! ### All weights -/

/-- `Fot.NearStep` for one profile above the critical weight. -/
theorem near_ae (s1 : Fnr.FlankStep) (s2 : Fnr.StartStep) (s3 : Fnr.MarkovStep) {p : ConeProfile} (hp : Fit p) (hc : crit p.K < p.c) {𝒢 : Set HField}
    (h𝒢 : ∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) (S : WalkTests) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
      ∀ d : ConeCollision, Cur p S x d → ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (a : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ), Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁ := by
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ρ hρ 𝒜 hm hu hA using fun n : ℕ => s2 p hp 𝒢 h𝒢 _ (hn n)
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), s1 p hp hc, ae_all_iff.2 fun n : ℕ => s3 p hp _ (hn n) (𝒜 n) (hm n) (hu n)]
    with x h1 h2 h3 hf hs d hd
  have hg := h1 hf
  obtain ⟨N, hN, n1, n2, n3⟩ := Fnr.small_nhd hg hd
  obtain ⟨g, hg𝒢, φ, e, V, O, q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := Fnr.glueStep p hp 𝒢 x hg d (N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl) (h2 hf).1 (h2 hf).2
    (fun n => ⟨ρ n, hρ n, fun s hs t ht hg => by
      obtain ⟨v, a, b, c, h⟩ := h3 n hf s hs t ht hg
      exact Fnr.starts_sees ⟨v, a, b, c, hA n v h⟩⟩) N hN
  have e1 : (fut p x).1.W 0 = x.1.W (T p x.1) := by
    show x.1.W (_ + 0) = _
    rw [add_zero]; rfl
  rw [e1] at h5
  exact ⟨g, hg𝒢, φ, _, V, O, q, v₀, v₁, σ₀, σ₁, Fnr.near_of hp hg hs hd n1 n2 n3 h5 h6⟩

/-- **`FootStep` from `FlankStep` (above the critical weight) and `FootCrit`.** -/
theorem footStep_of_crit (h42 : N72_2Fin.Open42_2L) (s1 : Fnr.FlankStep) (h : FootCrit) : FootStep := fun p hp S hS => by
  rcases (N72_3Fin.crit_le hp).eq_or_lt with hc | hc
  · exact h p hp hc.symm S hS
  have hK : 4 < p.K := hp.1.1
  have hG : ∀ᵐ g ∂(Word.bare).field p.K, g ∈ {g | (∀ q v₀ v₁ : ℝ, Fot.Extreme (Fot.bp p.K g) q v₀ v₁ → ∀ A, Fot.Outer (Fot.bp p.K g) q v₁ A → Fot.Walked p.K S g q A) ∧
      (Fot.bp p.K g).trace ⊆ closure half} := by
    filter_upwards [Fot.walked_ae Fot.turnStep (Fot.sideStep h42) hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) Fot.bare_ok] with g a1 a2 using ⟨a1, a2.2.2⟩
  filter_upwards [near_ae s1 Fst.startStep Fmk.markovStep hp hc hG S, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hg hf hs d hd t ht e
  obtain ⟨g, hG, φ, a, V, O, q, v₀, v₁, σ₀, σ₁, hN⟩ := hx hf hs d hd
  exact Fca.carryStepH p S x d hp (hg hf) hs hd g φ a V O q v₀ v₁ σ₀ σ₁ hG.2 hN (hG.1 q v₀ v₁ hN.extr) t ht e

end IGBlueprint.Lib.N72_7Fin.Fkr
