import IGBlueprint.Lib.N36_2FinReaCel
import IGBlueprint.Lib.N48_1FinTurn

/-!
# Node 53.1, `HostStep`: the disk of the future for `2 < k`, from 34.4 only

`cel_four`: the data of the chosen disk (`N36_2Fin.cel_of`), `cell_reach4`: the curves from a fixed point of the disk (`N36_2Fin.cell_reach`). The proofs are those of
node 36.2; here `2 < k`, so 34.3 is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5FinPrj (chartAt_pt points_window)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N36_2Fin hiding cell_reach geo_ae cel_of
open IGBlueprint.Lib.N48_1Fin (geo4)

variable {k : ℝ} {z w x : ℂ} {L R : PlaneField → Ray} {u : ℕ → ℂ}

theorem cel_four (h2 : 2 < k) (h4 : Open34_4) (hk : flowing k) (T : Two k z L R) (w : ℂ) : Cel k z w L R := by
  have hP := isProb_plaw (good hk)
  have hc : cellLaw (plaw (sd k)) k z (wallData L R) (wallSection k L id) (ctr k) := (h4 k (plaw (sd k)) z id L R h2 hk.2 hP T.1 T.2).2
  obtain ⟨⟨h1, f, hf, h3⟩, -, h5⟩ := hc w
  have hp := N34_5FinDsk.prob_plain k
  exact ⟨N36_2Fin.given_less h5 measurable_fst, (hf.comp_aemeasurable h1).congr h3⟩

/-- **The curves from `x` in the disk of the future.** -/
theorem cell_reach4 (h2 : 2 < k) (h4 : Open34_4) (hk : flowing k) {q : ℕ → ℂ} {u₀ : ℂ} (hq : Sites q u₀) {L R : ℕ → PlaneField → Ray}
    (T : ∀ i, Two k (q i) (L i) (R i)) (i : ℕ) (w : ℂ) {B : TravelDisk} (hB : B.allowed hWin) (hx : x ∈ points B.inside)
    (hu : DenseRange u) {LL RR : ℕ → PlaneField → Ray} (TT : ∀ n, Two k (u n) (LL n) (RR n)) :
    ∀ᵐ h ∂plaw (sd k), h ∈ inR k (q i) w → ∃ n, ∀ e : Side,
      (B.launch k (ang e) x (rwa' k (q i) w (L i) (R i) h)).trace ⊆ closure half ∧
      ((B.launch k (ang e) x (rwa' k (q i) w (L i) (R i) h)).map ((dsa k (q i) w (L i h) (R i h)).chartAt (q i))).sharesEarly
        (planeBranch (u n) (e.select (LL n h) (RR n h))) ((dsa k (q i) w (L i h) (R i h)).chartAt (q i) '' onSphere B.inside) := by
  have hP := isProb_plaw (good hk)
  have hE := inR_null hk (T i) w
  have C := cel_four h2 h4 hk (T i) w
  have hp := N34_5FinDsk.prob_plain k
  have : IsFiniteMeasure (lawR k (q i) w) := by unfold lawR; infer_instance
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : Nonempty PlaneField := ⟨0⟩
  have hD : points B.inside ⊆ H := by
    obtain ⟨pB, -⟩ := launch_code hk (plain_hrm (dual k)) hB hx 0
    exact subset_closure.trans (pB.ins.2.trans (subset_closure.trans pB.sub))
  rw [← ae_restrict_iff'₀ hE]
  show ∀ᵐ h ∂lawR k (q i) w, _
  have G : ∀ᵐ h ∂lawR k (q i) w, Geo k q (L · h) (R · h) (ctr k h) ∧ h ∈ inR k (q i) w :=
    (ae_restrict_of_ae (geo4 h4 hk h2 hq T)).and (ae_restrict_mem₀ hE)
  have F : ∀ᵐ h ∂lawR k (q i) w, Fit k (L i h) (R i h) (dsa k (q i) w (L i h) (R i h)) ∧
      InjOn (dsa k (q i) w (L i h) (R i h)).project H ∧ ContinuousOn ((dsa k (q i) w (L i h) (R i h)).chartAt (q i)) (closure half) :=
    G.mono fun h hh => ⟨(disk_ex hh.1 hh.2).1, (prj_bij hh.1 (disk_ex hh.1 hh.2).1).injOn, disk_cont hh.1 (disk_ex hh.1 hh.2).1⟩
  -- the event holds under the geometric condition
  have key : ∀ (i₁ : Wh) (i₂ : Wp), ∀ᵐ h ∂lawR k (q i) w, Nch k (q i) x u (points B.inside) i₁ i₂ (dsa k (q i) w (L i h) (R i h)) →
      h ∈ repE k (q i) w x (L i) (R i) u i₁ i₂ := fun i₁ i₂ => by
    by_cases hx1 : x ∈ points (ratW (points hWin) i₁).1
    · refine N36_2Fin.hold C.given (fun Q => N26_1Fin.stdAe_std Q) (enc := N36_2Fin.enc)
        meas_enc (dec := dcd)
        (G.mono fun h hh => dcd_enc (walls_codd hh.1 i))
        (Good := fun h g => ∀ h' : PlaneField, g = (dsa k (q i) w (L i h) (R i h)).unsigned k (q i) h' → ∃ n, u n ∈ points (ratW _ i₂).1 ∧
          Rep k (dsa k (q i) w (L i h) (R i h)) (q i) x u i₁ i₂ n g h')
        (ae_of_all _ fun h hh => hh.2.2.2.2) (repE_null hk C (F.mono fun h hh => hh.2.2) hx1) (ae_of_all _ fun y h' hZ hG => ?_)
      have e : dsa k (q i) w (L i h') (R i h') = dsa k (q i) w (L i y) (R i y) := by unfold dsa; rw [hZ]
      rw [e] at hG
      exact hG _ rfl
    · exact ae_of_all _ fun h hh => absurd hh.1 hx1
  -- the curve of the travel disk
  have lau : ∀ᵐ h ∂lawR k (q i) w, ∀ (i₁ : Wh) (e : Side), x ∈ points (ratW (points hWin) i₁).1 → points (ratW (points hWin) i₁).1 ⊆ points B.inside →
      (codeO (sd k) x (ang e * (sd k).σ) (ratW _ i₁).1 (ratW _ i₁).2 (restrictField (ratW _ i₁).2 (rwa' k (q i) w (L i) (R i) h))).Prefix
        (B.launch k (ang e) x (rwa' k (q i) w (L i) (R i) h)) ∧
        (B.launch k (ang e) x (rwa' k (q i) w (L i) (R i) h)).trace ⊆ pt '' closure (points B.inside) := by
    refine ae_all_iff.2 fun i₁ => ae_all_iff.2 fun e => ?_
    by_cases hc : x ∈ points (ratW (points hWin) i₁).1 ∧ points (ratW (points hWin) i₁).1 ⊆ points B.inside
    · exact (C.ae hk (launch_half hk (plain_hrm (dual k)) hB hx ((ratW_basis (points hWin)).pair i₁) hc.1 hc.2 (ang e))).mono
        fun h hh _ _ => hh
    · exact ae_of_all _ fun h a b => absurd ⟨a, b⟩ hc
  -- the rays in the plane
  have phy : ∀ᵐ h ∂lawR k (q i) w, ∀ (i₂ : Wp) (n : ℕ), u n ∈ points (ratW (univ : Set ℂ) i₂).1 → ∀ e : Side,
      (codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 (wallSection k (L i) id h))).Prefix
        (planeBranch (u n) (e.select (LL n h) (RR n h))) := by
    refine ae_restrict_of_ae (ae_all_iff.2 fun i₂ => ae_all_iff.2 fun n => ?_)
    by_cases hn : u n ∈ points (ratW (univ : Set ℂ) i₂).1
    · have hA : ∀ e : Side, Smp k (u n) (ang e) fun h => e.select (LL n h) (RR n h) := fun e => by
        cases e with
        | left => exact (TT n).1
        | right => exact (TT n).2
      exact (code_branch hk hA ((ratW_basis (univ : Set ℂ)).pair i₂) hn).mono fun h hh _ e => hh e _ (field_congr k (L i) h)
    · exact ae_of_all _ fun h a => absurd a hn
  have key' : ∀ᵐ h ∂lawR k (q i) w, ∀ (i₁ : Wh) (i₂ : Wp), Nch k (q i) x u (points B.inside) i₁ i₂ (dsa k (q i) w (L i h) (R i h)) →
      h ∈ repE k (q i) w x (L i) (R i) u i₁ i₂ := ae_all_iff.2 fun i₁ => ae_all_iff.2 fun i₂ => key i₁ i₂
  filter_upwards [F, key', lau, phy] with h ⟨f1, f2, f3⟩ g1 g2 g3
  have hv := fit_valid f1
  obtain ⟨i₁, i₂, c1, c2, c3, c4, c5⟩ := near_chart hk (plain_hrm (dual k)) hv f2 (z := q i) hu B.inside.isOpen hD hx
  obtain ⟨n, hn, hr⟩ := g1 i₁ i₂ ⟨c1, c2, c3, c4, c5⟩
  refine ⟨n, fun e => ?_⟩
  obtain ⟨d1, d2⟩ := g2 i₁ e c1 c2
  have d3 : (B.launch k (ang e) x (rwa' k (q i) w (L i) (R i) h)).trace ⊆ closure half := by
    obtain ⟨pB, -⟩ := launch_code hk (plain_hrm (dual k)) hB hx 0
    exact d2.trans (cl_half pB)
  refine ⟨d3, shares (OnePoint.isOpenEmbedding_coe.isOpenMap _ (ratW (univ : Set ℂ) i₂).1.isOpen) ?_ (hr e) (N11_1Rep.prefix_map d1 (f3.mono d3)) (g3 i₂ n hn e)⟩
  rintro _ ⟨v, hv', rfl⟩
  obtain ⟨ζ, hζ, rfl⟩ := c4 hv'
  exact ⟨pt ζ, ⟨ζ, hζ, rfl⟩, chartAt_pt hv _ (hD hζ)⟩

end IGBlueprint.Lib.N53_1Fin
