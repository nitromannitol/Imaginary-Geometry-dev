import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4RefData
import IGBlueprint.Lib.N27_4_NestSpec
import IGBlueprint.Lib.N27_4_PostRead

/-!
# Node 27.4: the reference cap pair has no common subarc

On the corridor event the two cap segments of the reference pair have no common time interval. The
chart carries each segment into its flow line by an increasing clock, so a time where one flow line
misses the other gives a rational time where the segments differ.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

theorem noSub_of_reads {S_a S_b : Stage} {s_a s_b : ℝ≥0} {x y : ℝ} {B : Set ℂ}
    {f F : ℂ → ℂ} {a₀ : ℂ → ℝ} {w_a w_b : Word} {N_a N_b : Nest} {c_a c_b : Curve}
    (hSa : S_a.generated ∧ Continuous S_a.W ∧ S_a.W 0 = 0 ∧ S_a.life = ⊤ ∧
      S_a.path.Simple ∧ halfChord S_a.path ∧ MapsTo S_a.path.run (Ioo 0 1) half)
    (hSb : S_b.generated ∧ Continuous S_b.W ∧ S_b.W 0 = 0 ∧ S_b.life = ⊤ ∧
      S_b.path.Simple ∧ halfChord S_b.path ∧ MapsTo S_b.path.run (Ioo 0 1) half)
    (hsa : 0 < s_a) (hsb : 0 < s_b)
    (haB : InteractingSLE.fillH (S_a.track s_a) ⊆ B) (hbB : InteractingSLE.fillH (S_b.track s_b) ⊆ B)
    (hf : MapsTo f H (H \ B)) (hi : InjOn f H) (he : EqOn F f H) (hc : ContinuousOn F Hbar)
    (hx : F x = S_a.η s_a) (hy : F y = S_b.η s_b) (hna : N_a.valid) (hnb : N_b.valid)
    (hva : (postCutLaunch w_a S_a s_a f F a₀ x).valid N_a)
    (hvb : (postCutLaunch w_b S_b s_b f F a₀ y).valid N_b)
    (hra : c_a = ((postCutLaunch w_a S_a s_a f F a₀ x).segment N_a (S_a.liftedFuture s_a)).map
      (translate x))
    (hrb : c_b = ((postCutLaunch w_b S_b s_b f F a₀ y).segment N_b (S_b.liftedFuture s_b)).map
      (translate y))
    (hn : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v →
      ∃ t ∈ Ioo u v, S_a.path.run t ∉ S_b.path.trace) :
    ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
      ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ c_a.run q ∉ c_b.trace := by
  obtain ⟨-, -, -, τ, hτc, hτm, hτi, -, hτr⟩ := post_read hSa hsa haB hf hi he hc hx hna hva hra
  obtain ⟨-, -, -, σ, -, -, hσi, -, hσr⟩ := post_read hSb hsb hbB hf hi he hc hy hnb hvb hrb
  refine rational_gap (F := fun p => pt (F (value p))) hτm hτc hτi hτr ?_ hn
  rintro _ ⟨v, hv, rfl⟩
  show pt (F (value (c_b.run v))) ∈ S_b.path.trace
  rw [hσr v hv]
  exact ⟨σ v, ⟨(hσi hv).1.le, (hσi hv).2.le⟩, rfl⟩

/-- Almost surely on the corridor event the two visible segments share no rational time interval. -/
theorem ae_ref_corridor_noSub {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
    {E_cor_m : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (p : CorridorNestSpec g δ_col) {Ψ : Fld p.obsWin → Curve × Curve}
    (hEcor_geom : RefGeom k e g t_L t_R E_cor_m f₀ a₀ uL_of uR_of)
    (hΨ_ref : RefGraph k e g p Ψ t_L t_R E_cor_m f₀ a₀) :
    ∀ᵐ h ∂refLaw k e g E_cor_m,
      let w := refVisible k e g p f₀ a₀ h
      ∀ (q₁ q₂ : ℚ), 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
        ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ (Ψ w).1.run q ∉ (Ψ w).2.trace := by
  have hno := ae_noCommonSubarc_refPair hk hg.2.2
  unfold RefGeom at hEcor_geom
  unfold RefGraph at hΨ_ref
  unfold refLaw
  filter_upwards [hEcor_geom, hΨ_ref, ae_restrict_of_ae hno] with h hp hΨ hsub
  obtain ⟨-, -, -, -, -, hfb, -, -, hgL, hWL, h0L, hlL, hsL, hhL, hiL,
    hgR, hWR, h0R, hlR, hsR, hhR, hiR, -, -⟩ := hp
  obtain ⟨F, hFc, hFe, hFx, hFy, hvx, hvy, hΨ1, hΨ2⟩ := hΨ
  have hsL0 : 0 < (t_L : ℝ).toNNReal := Real.toNNReal_pos.2 htL
  have hsR0 : 0 < (t_R : ℝ).toNNReal := Real.toNNReal_pos.2 htR
  intro w
  cases e with
  | left =>
    exact noSub_of_reads ⟨hgR, hWR, h0R, hlR, hsR, hhR, hiR⟩ ⟨hgL, hWL, h0L, hlL, hsL, hhL, hiL⟩
      hsR0 hsL0 (InteractingSLE.fillH_mono fun _ hu => Or.inr hu)
      (InteractingSLE.fillH_mono fun _ hu => Or.inl hu) hfb.mapsTo hfb.injOn hFe hFc hFx hFy
      p.nx.toNest_valid p.ny.toNest_valid hvx hvy hΨ1 hΨ2 hsub.2
  | right =>
    exact noSub_of_reads ⟨hgL, hWL, h0L, hlL, hsL, hhL, hiL⟩ ⟨hgR, hWR, h0R, hlR, hsR, hhR, hiR⟩
      hsL0 hsR0 (InteractingSLE.fillH_mono fun _ hu => Or.inl hu)
      (InteractingSLE.fillH_mono fun _ hu => Or.inr hu) hfb.mapsTo hfb.injOn hFe hFc hFx hFy
      p.nx.toNest_valid p.ny.toNest_valid hvx hvy hΨ1 hΨ2 hsub.1

end IGBlueprint.Lib.N27_4
