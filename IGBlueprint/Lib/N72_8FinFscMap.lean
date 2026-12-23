import IGBlueprint.Lib.N72_8FinFscDefs
import IGBlueprint.Lib.N72_8FinFscFld
import IGBlueprint.Lib.N65_3FinRul
import IGBlueprint.Lib.N65_3FinCvm

/-!
# Node 72.8: a stage in the plane of the banks

`rode_of` (not random): a stage `StgS` which follows a bank to a point over the open disc, seen through a chart `Φ` with the passage field, gives `Rode`. It serves the foot and its copy.
The proof is that of `Ftr.foot_of_stg`, for a chart on a half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Fsc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (real_cl)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N65_3Fin (rim_pt inv_clock)
open IGBlueprint.Lib.N7_3Fin (realPt_inj)

variable {p : ConeProfile} {x : DiskPair} {Φ : SphereMap} {a : ℂ → ℝ} {V : Window} {O : Region} {g₀ : HField} {X : Curve}
  {θ y₀ x₀ q' y ρ₀ r₁ t ε : ℝ} {w : Word} {Z : Stage} {G : HField} {f : ℂ → ℂ} {η : ℂ → ℝ} {P : Curve}

/-- **The stage in the plane of the banks.** -/
theorem rode_of (cΦ : N9_3Fin.Cht Φ) (harg : Lift H (localCoord Φ) a) (hcone : InjOn coneProjection (Φ '' half)) (hO : IsOpen O) (hwin : onSphere V = O ∩ half) (hin : realPt y₀ ∈ O)
    (hfld : restrictField V g₀ = restrictField V (passageField p x Φ a)) (Xs : X.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (Φ0 : Φ (realPt y₀) = X.run t)
    (hup : ∃ P₀ ∈ H, X.run t = pt P₀) (hqx : q' + x₀ = y₀) (hε : 0 < ε)
    (T : StgS (dual p.K) θ (moveField hWin (x₀ : ℂ) 0 g₀) w Z G f η y q' ρ₀ r₁ P)
    (wall : ∃ r' ∈ Ico (0 : ℝ) 1, ∀ s ∈ P.run '' Icc r' 1, Φ (translate (x₀ : ℂ) s) ∈ X.run '' Icc 0 t) :
    ∃ R W l σ u, Rode p x Φ θ y₀ ε X t w Z G R W l σ u := by
  obtain ⟨P₀, hP₀, eP⟩ := hup
  obtain ⟨r₀, hr₀, b1, b2⟩ := Ftr.proj_ball hP₀
  -- the small half disc
  set K : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - y‖ ≤ ρ₀} with hK
  have K0 : ∀ z ∈ K, 0 ≤ (f z).im := fun z hz => by
    rcases hz.1.eq_or_lt with h1 | h1
    · have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
      have h2 := hz.2
      rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
      obtain ⟨u, h4⟩ := T.real z.re ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rw [h3, h4, Complex.ofReal_im]
    · exact le_of_lt (T.up z h1 hz.2)
  have fy : f (y : ℂ) + (x₀ : ℂ) = ((y₀ : ℝ) : ℂ) := by rw [T.at_, ← hqx]; push_cast; rfl
  have fK : ∀ z ∈ K, 0 ≤ (f z + (x₀ : ℂ)).im := fun z hz => by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact K0 z hz
  have cf : ContinuousOn (fun z => f z + (x₀ : ℂ)) K := T.cont.add continuousOn_const
  have yK : (y : ℂ) ∈ K := ⟨by simp, by rw [sub_self, norm_zero]; exact T.rad.le⟩
  have c1 : Tendsto (fun z => f z + (x₀ : ℂ)) (𝓝[K] (y : ℂ)) (𝓝 ((y₀ : ℝ) : ℂ)) := fy ▸ cf _ yK
  have clK : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N14_1.mem_closure_half_of_im hz
  have cF₀ : ContinuousOn (fun z => Φ (pt (f z + (x₀ : ℂ)))) K :=
    cΦ.cont.comp (OnePoint.continuous_coe.comp_continuousOn cf) fun z hz => clK _ (fK z hz)
  have n1 : ∀ᶠ z in 𝓝[K] (y : ℂ), pt (f z + (x₀ : ℂ)) ∈ O := ((OnePoint.continuous_coe.tendsto _).comp c1).eventually (hO.mem_nhds hin)
  have n2 : ∀ᶠ z in 𝓝[K] (y : ℂ), Φ (pt (f z + (x₀ : ℂ))) ∈ pt '' ball P₀ r₀ := (cF₀ _ yK).eventually
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by show Φ (pt (f (y : ℂ) + (x₀ : ℂ))) ∈ _; rw [fy]; exact ⟨P₀, mem_ball_self hr₀, (Φ0.trans eP).symm⟩))
  have n3 : ∀ᶠ z in 𝓝[K] (y : ℂ), (f z + (x₀ : ℂ)).re ∈ Ioo (y₀ - ε) (y₀ + ε) := by
    have h1 : Tendsto (fun z => (f z + (x₀ : ℂ)).re) (𝓝[K] (y : ℂ)) (𝓝 y₀) := by
      have := (Complex.continuous_re.tendsto _).comp c1
      rwa [Complex.ofReal_re] at this
    exact h1.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, n4⟩ := Metric.mem_nhdsWithin_iff.1 (n1.and (n2.and n3))
  set ρ := min ρ₀ (δ / 2) with hρd
  have hρ : 0 < ρ := lt_min T.rad (half_pos hδ)
  have ρ1 : ρ ≤ ρ₀ := min_le_left _ _
  have key : ∀ z : ℂ, 0 ≤ z.im → ‖z - y‖ ≤ ρ → pt (f z + (x₀ : ℂ)) ∈ O ∧ Φ (pt (f z + (x₀ : ℂ))) ∈ pt '' ball P₀ r₀ ∧
      (f z + (x₀ : ℂ)).re ∈ Ioo (y₀ - ε) (y₀ + ε) := fun z h1 h2 => n4 ⟨by rw [mem_ball, dist_eq_norm]; linarith [min_le_right ρ₀ (δ / 2)], h1, h2.trans ρ1⟩
  have rs : ∀ v ∈ Icc (y - ρ) (y + ρ), v ∈ Icc (y - ρ₀) (y + ρ₀) := fun v hv => ⟨by linarith [hv.1, min_le_left ρ₀ (δ / 2)], by linarith [hv.2, min_le_left ρ₀ (δ / 2)]⟩
  have rn : ∀ v ∈ Icc (y - ρ) (y + ρ), ‖(v : ℂ) - y‖ ≤ ρ := fun v hv => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hv.1, hv.2]
  set F : SphereMap := fun s => Φ (pt (f (value s) + (x₀ : ℂ))) with hF
  let R : Receiver := ⟨y, ρ, .right, F, fun z => a (f z + (x₀ : ℂ)) + η z⟩
  have rim : ∀ s ∈ R.rim, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z - y‖ ≤ ρ ∧ s = pt z := fun s hs => rim_pt hs
  have cap : points R.cap = H ∩ ball (y : ℂ) ρ := N62_8Fin.cap_points R
  have capH : points R.cap ⊆ H := fun z hz => (cap ▸ hz).1
  have capn : ∀ z ∈ points R.cap, 0 ≤ z.im ∧ ‖z - y‖ ≤ ρ := fun z hz => by
    rw [cap] at hz; exact ⟨le_of_lt hz.1, by have := hz.2; rw [mem_ball, dist_eq_norm] at this; exact this.le⟩
  have cR : ContinuousOn R.F R.rim := fun s hs => by
    obtain ⟨z, h1, h2, rfl⟩ := rim s hs
    have h3 : ContinuousWithinAt value R.rim (pt z) := (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt
    exact ContinuousWithinAt.comp (t := K) (f := value) (g := fun z => Φ (pt (f z + (x₀ : ℂ)))) (cF₀ z ⟨h1, h2.trans ρ1⟩) h3 fun s hs => by
      obtain ⟨z', h4, h5, rfl⟩ := rim s hs; exact ⟨h4, h5.trans ρ1⟩
  have iR : InjOn R.F R.rim := fun s hs s' hs' h1 => by
    obtain ⟨z, h2, h3, rfl⟩ := rim s hs
    obtain ⟨z', h4, h5, rfl⟩ := rim s' hs'
    have h6 : pt (f z + (x₀ : ℂ)) = pt (f z' + (x₀ : ℂ)) := cΦ.inj (clK _ (fK z ⟨h2, h3.trans ρ1⟩)) (clK _ (fK z' ⟨h4, h5.trans ρ1⟩)) h1
    rw [T.inj ⟨h2, h3.trans ρ1⟩ ⟨h4, h5.trans ρ1⟩ (add_right_cancel (OnePoint.coe_injective h6))]
  have capb : points R.cap ⊆ H ∩ ball (y : ℂ) ρ₀ := fun z hz => by rw [cap] at hz; exact ⟨hz.1, ball_subset_ball ρ1 hz.2⟩
  have fm : MapsTo f (points R.cap) H := fun z hz => T.up z (capH hz) ((capn z hz).2.trans ρ1)
  have ψH : MapsTo (fun z => f z + (x₀ : ℂ)) (points R.cap) H := fun z hz => by
    have h1 : 0 < (f z).im := fm hz
    show 0 < (f z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have fd : DifferentiableOn ℂ f (points R.cap) := T.hol.mono capb
  have ψd : DifferentiableOn ℂ (fun z => f z + (x₀ : ℂ)) (points R.cap) := fd.add_const _
  have pW : points (win (ball P₀ r₀)) = ball P₀ r₀ := isOpen_ball.interior_eq
  have hV : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := hwin ▸ ⟨z, hz, rfl⟩
    show z ∈ points hWin
    rw [N4_1.points_hWin]; exact N17_2Chart.mem_half.1 h1.2
  -- the base
  have bI : R.base ⊆ Icc (y - ρ) (y + ρ) := Ioo_subset_Icc_self
  have uc : ContinuousOn (fun v : ℝ => (f (v : ℂ) + (x₀ : ℂ)).re) R.base :=
    Complex.continuous_re.comp_continuousOn (cf.comp Complex.continuous_ofReal.continuousOn fun v hv => ⟨by simp, (rn v (bI hv)).trans ρ1⟩)
  have um : StrictMonoOn (fun v : ℝ => (f (v : ℂ) + (x₀ : ℂ)).re) R.base := fun v hv v' hv' hvv => by
    show (f (v : ℂ) + (x₀ : ℂ)).re < (f (v' : ℂ) + (x₀ : ℂ)).re
    rw [Complex.add_re, Complex.add_re]
    linarith [T.mono v (rs v (bI hv)) v' (rs v' (bI hv')) hvv]
  have em : ∀ v ∈ R.base, R.F (realPt v) = Φ (realPt (f (v : ℂ) + (x₀ : ℂ)).re) := fun v hv => by
    obtain ⟨u, hu⟩ := T.real v (rs v (bI hv))
    show Φ (pt (f (v : ℂ) + (x₀ : ℂ))) = Φ (pt (((f (v : ℂ) + (x₀ : ℂ)).re : ℝ) : ℂ))
    rw [hu, ← Complex.ofReal_add, Complex.ofReal_re]
  -- the clock of the path
  obtain ⟨r', hr', wall⟩ := wall
  have cp := N17_2Window.continuous_run Z.path
  have k1 : ∀ᶠ r in 𝓝[<] r₁, Z.path.run r ∈ pt '' ball (y : ℂ) ρ := (cp.continuousAt.eventually_mem
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [T.tip]; exact ⟨_, mem_ball_self hρ, rfl⟩))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r₂, hr₂, k2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' T.time.1).1 ((T.tail r' hr').and k1)
  set b₀ := (max r₂ 0 + r₁) / 2 with hb₀
  have b3 : b₀ < r₁ := by have := max_lt hr₂ T.time.1; linarith
  have b4 : max r₂ 0 < b₀ := by have := max_lt hr₂ T.time.1; linarith
  have b5 : 0 < b₀ := (le_max_right _ _).trans_lt b4
  have sI : Icc b₀ r₁ ⊆ Ioo 0 1 := fun r hr => ⟨b5.trans_le hr.1, hr.2.trans_lt T.time.2⟩
  have rm : ∀ r ∈ Icc b₀ r₁, Z.path.run r ∈ R.rim ∧ R.F (Z.path.run r) ∈ X.run '' Icc 0 t := fun r hr => by
    rcases hr.2.eq_or_lt with rfl | h1
    · rw [T.tip]
      refine ⟨N62_8Fin.real_mem_rim (d := R) ⟨by show y - ρ ≤ y; linarith, by show y ≤ y + ρ; linarith⟩ hρ, t, ⟨ht.1.le, le_rfl⟩, ?_⟩
      show _ = Φ (pt (f (y : ℂ) + (x₀ : ℂ)))
      rw [fy, ← Φ0]; rfl
    · obtain ⟨h2, z, hz, h3⟩ := k2 ⟨(le_max_left _ _).trans_lt (b4.trans_le hr.1), h1⟩
      refine ⟨?_, wall _ h2⟩
      have h4 := N27_4Fin.closure_half_im' (z := z) (h3 ▸ T.sub ⟨r, Ioo_subset_Icc_self (sI hr), rfl⟩)
      rw [← h3]; exact N62_8Fin.mem_rim (d := R) hρ h4 (by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le)
  set J := Function.invFunOn X.run (Icc 0 1) with hJ
  have cJ : ContinuousOn J (X.run '' Icc 0 1) := N66_1Fin.cont_inv isCompact_Icc (N17_2Window.continuous_run X).continuousOn Xs
  have J1 : ∀ s ∈ X.run '' Icc 0 1, J s ∈ Icc (0 : ℝ) 1 ∧ X.run (J s) = s := fun s hs => ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩
  have s01 : X.run '' Icc 0 t ⊆ X.run '' Icc 0 1 := image_mono (Icc_subset_Icc le_rfl ht.2.le)
  have J2 : ∀ s ∈ X.run '' Icc 0 t, J s ≤ t := fun s hs => by
    obtain ⟨o, ho, rfl⟩ := id hs
    rw [Xs (J1 _ (s01 hs)).1 ⟨ho.1, ho.2.trans ht.2.le⟩ (J1 _ (s01 hs)).2]; exact ho.2
  set χ : ℝ → ℝ := fun r => J (R.F (Z.path.run r)) with hχ
  have cχ : ContinuousOn χ (Icc b₀ r₁) := cJ.comp (cR.comp cp.continuousOn fun r hr => (rm r hr).1) fun r hr => s01 (rm r hr).2
  have iχ : InjOn χ (Icc b₀ r₁) := fun r hr s hs h1 => by
    refine T.simple (Ioo_subset_Icc_self (sI hr)) (Ioo_subset_Icc_self (sI hs)) (iR (rm r hr).1 (rm s hs).1 ?_)
    rw [← (J1 _ (s01 (rm r hr).2)).2, ← (J1 _ (s01 (rm s hs).2)).2]; exact congrArg X.run h1
  have m1 : r₁ ∈ Icc b₀ r₁ := ⟨b3.le, le_rfl⟩
  have m0 : b₀ ∈ Icc b₀ r₁ := ⟨le_rfl, b3.le⟩
  have χ1 : χ r₁ = t := by
    refine Xs (J1 _ (s01 (rm r₁ m1).2)).1 (Ioo_subset_Icc_self ht) ((J1 _ (s01 (rm r₁ m1).2)).2.trans ?_)
    rw [T.tip]
    show Φ (pt (f (y : ℂ) + (x₀ : ℂ))) = _
    rw [fy, ← Φ0]; rfl
  have mχ : StrictMonoOn χ (Icc b₀ r₁) := by
    rcases cχ.strictMonoOn_of_injOn_Icc' b3.le iχ with h1 | h1
    · exact h1
    · have h2 := h1 m0 m1 b3
      rw [χ1] at h2; exact absurd h2 (not_lt.2 (J2 _ (rm b₀ m0).2))
  obtain ⟨κ, i1, i2, -, i4, i5⟩ := inv_clock b3.le cχ mχ
  rw [χ1] at i1 i2 i4 i5
  have χ0 : 0 ≤ χ b₀ := (J1 _ (s01 (rm b₀ m0).2)).1.1
  have χt : χ b₀ < t := χ1 ▸ mχ m0 m1 b3
  have sub : Icc ((χ b₀ + t) / 2) t ⊆ Icc (χ b₀) t := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨R, win (ball P₀ r₀), (χ b₀ + t) / 2, κ, fun v => (f (v : ℂ) + (x₀ : ℂ)).re, rfl, hρ,
    ⟨isOpen_Ioo, isConnected_Ioo (by show y - ρ < y + ρ; linarith), fun v hv => ?_, fun v hv => T.read v (rs v (bI hv))⟩, cR, iR,
    cΦ.diff.comp ψd fun z hz => ψH hz, ?_, by rw [pW]; exact b1, by rw [pW]; exact b2, ⟨fun s hs => ?_, ?_⟩, ⟨by linarith [ht.1], by linarith⟩, i1.mono sub, i2.mono sub,
    fun v hv => sI (i5 v (sub hv)).1, by rw [i4]; exact T.tip, fun v hv => ?_, uc, um, by show (f (y : ℂ) + (x₀ : ℂ)).re = y₀; rw [fy, Complex.ofReal_re],
    fun v hv => (key v (by simp) (rn v (bI hv))).2.2, em⟩
  · have h1 : y - ρ < v := hv.1
    show 0 < (1 : ℝ) * v
    linarith [T.pos]
  · refine N14_1.lift_comp_on (R.cap).isOpen N59_2Fin.isOpen_uh cΦ.diff ψd (fun z hz => ψH hz) harg ⟨T.lift.1.mono capb, fun z hz => ?_⟩
    rw [deriv_add_const]; exact T.lift.2 z (capb hz)
  · obtain ⟨z, h1, h2, rfl⟩ := rim s hs
    obtain ⟨z', h3, h4⟩ := (key z h1 h2).2.1
    exact ⟨z', by rw [pW]; exact h3, h4⟩
  · show restrictField R.cap G = _
    rw [T.fld R.cap capb]
    have ic : InjOn f (points R.cap) := fun z hz z' hz' h1 => T.inj ⟨(capn z hz).1, (capn z hz).2.trans ρ1⟩ ⟨(capn z' hz').1, (capn z' hz').2.trans ρ1⟩ h1
    refine local_fld cΦ harg hcone fd ic fm (T.lift.1.mono capb) hfld hV (fun z hz => ?_) (by rw [pW]; exact b1)
      (by rw [pW]; exact b2) fun z hz => ?_
    · obtain ⟨z', h3, h4⟩ : pt (f z + (x₀ : ℂ)) ∈ onSphere V := by
        rw [hwin]; exact ⟨(key z (capn z hz).1 (capn z hz).2).1, ⟨_, ψH hz, rfl⟩⟩
      have h5 : z' = f z + (x₀ : ℂ) := OnePoint.coe_injective h4
      show f z + (x₀ : ℂ) ∈ _
      rw [← h5]; exact h3
    · obtain ⟨z', h3, h4⟩ := (key z (capn z hz).1 (capn z hz).2).2.1
      rw [pW]
      have h5 : localCoord Φ (f z + (x₀ : ℂ)) = z' := by show value (Φ (pt _)) = _; rw [← h4]; rfl
      show localCoord Φ (f z + (x₀ : ℂ)) ∈ _
      rw [h5]; exact h3
  · obtain ⟨h1, h2⟩ := i5 v (sub hv)
    refine ⟨(rm _ h1).1, ?_⟩
    have h3 := (J1 _ (s01 (rm _ h1).2)).2
    rw [← h3]; exact congrArg X.run h2

end IGBlueprint.Lib.N72_8Fin.Fsc
