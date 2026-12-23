import IGBlueprint.Lib.N72_8FinFtrMap
import IGBlueprint.Lib.N72_8FinFtrAsm
import IGBlueprint.Lib.N72_7FinFsi
import IGBlueprint.Lib.N72_7FinFca
import IGBlueprint.Lib.N72_7FinFkrAsm

/-!
# Node 72.8, B2: the right bank rides through the foot

`stage_of_near`: for one profile, the picture at the foot (72.7) gives the stage at the foot. `footStage_of_near`: `NearStep` gives `FootStage`. `footStage_of_two`: `NearStep` is needed
only above the critical weight, where it is `FlankStep`; `FootStageCrit` is the rest. `footRid_of_near`, `footRid_of_parts`: `FootRid` from the rays `OldRay`, `WallRay` and these parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full bs bs_valid lp_valid lp_permits lc fr turn_fr)
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N65_4Fin (LaunchAt)
open IGBlueprint.Lib.N72_7Fin (Cur)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu bp Arrives Extreme Outer bare_ok bare_reading slit_bare NearStep)
open IGBlueprint.Lib.N72_7Fin (map_tr)
open IGBlueprint.Lib.N72_7Fin.Fca (near_outer)

/-- The program of `d` for the right side, all of its strands launched in `E`. -/
def Prog (K : ℝ) (E : Set (Word × (Stage × HField))) (g : HField) (d : Candidate) : Prop :=
  d.e = pole ∧ d.valid K .bare ∧ N42_1Fin.Path (dual K) (bs d K .bare) (up d.plan (Side.right).θ .right) (slitField d K g) ∧
    ∀ n, LaunchAt (dual K) (Side.right).θ E (Outward.atStage (dual K) (bs d K .bare) (up d.plan (Side.right).θ .right) (slitField d K g) n)

/-- **Each outer curve of the bare path is followed by such a program**, almost surely. -/
theorem prog_ae (h42 : N72_2Fin.Open42_2L) {K : ℝ} (hK : 4 < K) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual K) w, (w, q) ∈ E) :
    ∀ᵐ g ∂(Word.bare).field K, (bp K g).trace ⊆ closure half ∧ ∀ q v₀ v₁ : ℝ, Extreme (bp K g) q v₀ v₁ → ∀ A, Outer (bp K g) q v₁ A →
      ∃ d, Prog K E g d ∧ N72_7Fin.Fot.Follows K g d q A := by
  obtain ⟨B, hBc, hB, hBg⟩ := N72_7Fin.Fot.sideStep h42 K hK
  have key : ∀ᵐ g ∂(Word.bare).field K, ∀ d ∈ B, Prog K E g d := by
    refine (ae_ball_iff hBc).2 fun d hd => ?_
    obtain ⟨he, hv⟩ := hB d hd
    have hleg : N72_2Fin.Ch.Leg d .bare := ⟨bare_ok, he⟩
    have fk := N47_2Fin.dual_flowing hK
    have b1 := bs_valid d K .bare
    have b2 := lp_valid hv .right
    have b3 := lp_permits hK hleg hv .right
    filter_upwards [N72_2Fin.Ch.slit_ae hK hleg hv (N42_1Fin.ae_path fk b1 b2 b3), N72_2Fin.Ch.slit_ae hK hleg hv (N65_4Fin.ae_launchAt (φ := (Side.right).θ) fk b1 b2 b3 hE hf)]
      with g h1 h2 using ⟨he, hv, h1, h2⟩
  filter_upwards [N49_3Fin.graph_side (by linarith : (0 : ℝ) < K) bare_ok, hBg, key] with g h1 h2 h3
  exact ⟨h1.2.2, fun q v₀ v₁ hq A hA => let ⟨d, hd, h4⟩ := h2 q v₀ v₁ hq A hA; ⟨d, h3 d hd, h4⟩⟩

/-- **The stage at the foot from the picture at the foot**, for one profile. -/
theorem stage_of_near (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : Fit p) (hK6 : p.K < 6)
    (h : ∀ 𝒢 : Set HField, (∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
      ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (a : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ), N72_7Fin.Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁)
    {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E) (hf : ∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual p.K) w, (w, q) ∈ E) {S : WalkTests} (hS : Full (dual p.K) S) :
    AtCur p S fun x d => ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → FootAt p x d E (banks p x .right) t := by
  have hK : 4 < p.K := hp.1.1
  filter_upwards [h _ (prog_ae h42 hK hE hf) S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hg hfu hs d hd t ht e
  obtain ⟨g, ⟨hX, hG⟩, φ, a, V, O, q, v₀, v₁, σ₀, σ₁, hN⟩ := hx hfu hs d hd
  have hg := hg hfu
  obtain ⟨A, hO, hAw⟩ := near_outer hd.root hX hN
  obtain ⟨D, ⟨he, hv, hP, hL⟩, c, m₀, q', hm, hmx, hmq, eq', harr, r, hr, r', hr', eP⟩ := hG q v₀ v₁ hN.extr A hO
  have hk2 : 2 < dual p.K := by
    show 2 < 16 / p.K
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hF : N72_7Fin.Fot.Tu.Far (dual p.K) (Side.right).θ m₀ (bs D p.K .bare) := fun y hy => bare_reading hK he (by linarith)
  have hA := harr m₀ le_rfl hmq
  obtain ⟨w, Z, G, f, η, y, ρ, r₁, hmem, hT⟩ := stg_of (N47_2Fin.dual_flowing hK) hk2 (bs_valid D p.K .bare) (lp_valid hv .right) hm hF hP hA hL
  rw [slit_bare he] at hT
  have hqx : q' + D.x = -q⁻¹ := by
    have h1 : fr D.x (realPt q') = pt (-((q' : ℂ) + D.x)⁻¹) := by
      show exchange (pt ((q' : ℂ) + D.x)) = _
      refine N33_1Fin.exchange_pt ?_
      have : (0 : ℝ) < q' + D.x := by linarith
      exact_mod_cast this.ne'
    have h2 : ((-(q' + D.x)⁻¹ : ℝ) : ℂ) = (q : ℂ) := by push_cast; exact OnePoint.coe_injective (h1.symm.trans eq')
    have h3 : -(q' + D.x)⁻¹ = q := by exact_mod_cast h2
    rw [← h3, inv_neg, neg_neg, inv_inv]
  -- the wall is on the bank before the foot
  set X := banks p x .right with hXd
  have Bs : X.Simple := (hs.2.2.1.1.1 .right).1
  obtain ⟨t₀, ht₀, t₁, ht₁, B1, B2, -⟩ := N72_7Fin.Fnr.bank_split hg hs hd
  have ett : t = t₀ := Bs (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht₀) (e.trans B1.symm)
  have hEc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have wallB : ∀ y ∈ (d.walls .right).trace, d.embed y ∈ X.run '' Icc 0 t := fun y hy => by
    rw [ett, ← N15_1.trace_part X le_rfl ht₀.1.le ht₀.2.le, B2, map_tr (hEc.mono fun z hz => by obtain ⟨s, hs, rfl⟩ := hz; exact N72_7Fin.Fca.wall_cl hd.root hs)]
    exact ⟨y, hy, rfl⟩
  obtain ⟨R, W, l, σ, ν, hfin⟩ := foot_of_stg hg hs hd hN hqx hT ht e ⟨r', hr', fun s hs => by
    refine wallB _ (hAw _ ?_)
    have h1 : fr D.x s ∈ (A.part r 1).trace := by
      rw [← eP, map_tr (turn_fr D.x).cont.continuousOn]
      refine ⟨s, ?_, rfl⟩
      rw [N15_1.trace_part _ hr'.1 hr'.2.le le_rfl]
      rw [← slit_bare (K := p.K) he g] at hs; exact hs
    rw [N15_1.trace_part A hr.1 hr.2.le le_rfl] at h1
    exact image_mono (Icc_subset_Icc hr.1 le_rfl) h1⟩
  exact ⟨w, Z, G, R, W, l, σ, ν, hmem, hfin⟩

/-- **`FootStage` from the picture at the foot.** -/
theorem footStage_of_near (h42 : N72_2Fin.Open42_2L) (h : NearStep) : FootStage := fun p hp hK6 _ hE hf _ hS =>
  stage_of_near h42 hp hK6 (h p hp) hE hf hS

/-- `FootStage` at the critical weight. There the foot has no landings with a free line on the left, and `Near` is not known. -/
def FootStageCrit : Prop := ∀ p, Fit p → p.c = crit p.K → p.K < 6 → ∀ E : Set (Word × (Stage × HField)), MeasurableSet E →
  (∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual p.K) w, (w, q) ∈ E) → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → FootAt p x d E (banks p x .right) t

/-- **`FootStage` from `FlankStep` (above the critical weight) and `FootStageCrit`.** -/
theorem footStage_of_two (h42 : N72_2Fin.Open42_2L) (h : N72_7Fin.Fnr.FlankStep) (hc : FootStageCrit) : FootStage := fun p hp hK6 E hE hf S hS => by
  rcases (N72_3Fin.crit_le hp).eq_or_lt with h1 | h1
  · exact hc p hp h1.symm hK6 E hE hf S hS
  · exact stage_of_near h42 hp hK6 (fun _ hG S _ => N72_7Fin.Fkr.near_ae h N72_7Fin.Fst.startStep N72_7Fin.Fmk.markovStep hp h1 hG S) hE hf hS

/-- **The right bank rides through the foot**, from the rays and the picture at the foot. -/
theorem footRid_of_near (h42 : N72_2Fin.Open42_2L) (h : NearStep) (h1 : OldRay) (h2 : WallRay) : FootRid :=
  footRid_of_stage h1 h2 (footStage_of_near h42 h)

/-- **The right bank rides through the foot**, from the rays, `FlankStep` and the critical weight. -/
theorem footRid_of_parts (h42 : N72_2Fin.Open42_2L) (h : N72_7Fin.Fnr.FlankStep) (hc : FootStageCrit) (h1 : OldRay) (h2 : WallRay) : FootRid :=
  footRid_of_stage h1 h2 (footStage_of_two h42 h hc)

end IGBlueprint.Lib.N72_8Fin.Ftr
