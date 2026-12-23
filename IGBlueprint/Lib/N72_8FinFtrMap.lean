import IGBlueprint.Lib.N72_8FinFtrFld
import IGBlueprint.Lib.N72_8FinFtrStg
import IGBlueprint.Lib.N72_8FinFtrOld
import IGBlueprint.Lib.N72_8FinFtrDefs
import IGBlueprint.Lib.N72_7FinFcaPhi
import IGBlueprint.Lib.N72_8FinWid
import IGBlueprint.Lib.N65_3FinRul
import IGBlueprint.Lib.N65_3FinCvm

/-!
# Node 72.8, B2: the stage at the foot, in the plane of the banks

`foot_of_stg` (not random): from the picture `Near` at the foot (72.7) and a stage `Stg` which comes to the foot, to `FootOn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests fr)
open IGBlueprint.Lib.N72_7Fin (Cur)
open IGBlueprint.Lib.N72_7Fin.Fca (oc_cht oc_cone near_line)
open IGBlueprint.Lib.N65_3Fin (rim_pt inv_clock)
open IGBlueprint.Lib.N7_3Fin (realPt_inj)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {g : HField} {φ : SphereMap} {a : ℂ → ℝ} {V : Window} {O : Region}
  {q v₀ v₁ σ₀ σ₁ x₀ q' y ρ₀ r₁ t : ℝ} {w : Word} {Z : Stage} {G : HField} {f : ℂ → ℂ} {η : ℂ → ℝ} {P : Curve}

/-- **The stage comes along the right bank to the foot.** -/
theorem foot_of_stg (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (h : N72_7Fin.Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) (hqx : q' + x₀ = -q⁻¹)
    (T : Stg (dual p.K) Side.right.θ (moveField hWin (x₀ : ℂ) 0 (centeredOut (dual p.K) g)) w Z G f η y q' ρ₀ r₁ P) (ht : t ∈ Ioo (0 : ℝ) 1)
    (e : (banks p x .right).run t = d.embed (realPt d.foot))
    (wall : ∃ r' ∈ Ico (0 : ℝ) 1, ∀ s ∈ P.run '' Icc r' 1, d.embed (φ (fr x₀ s)) ∈ (banks p x .right).run '' Icc 0 t) :
    ∃ R W l σ ν, FootOn p x d (banks p x .right) t w Z G R W l σ ν := by
  set X := banks p x .right with hX
  obtain ⟨Xs, -, -, Xsub⟩ := bank_half hs .right
  set Φ := N72_7Fin.Fot.oc d φ with hΦ
  have cΦ := oc_cht hg hd.rcd h
  have hq0 : q < 0 := h.extr.neg
  have hq1 : 0 < -q⁻¹ := neg_pos.2 (inv_lt_zero.2 hq0)
  have Φr : ∀ u : ℝ, 0 < u → Φ (realPt u) = d.embed (φ (realPt (-u⁻¹))) := fun u hu => by
    show d.embed (φ (exchange (pt (u : ℂ)))) = _
    rw [N33_1Fin.exchange_pt (by exact_mod_cast hu.ne')]
    congr 2; show pt _ = pt _; push_cast; rfl
  have Φ0 : Φ (realPt (-q⁻¹)) = X.run t := by rw [Φr _ hq1, inv_neg, neg_neg, inv_inv, h.foot, e]
  -- the point over the foot
  obtain ⟨P₀, hP₀, eP⟩ : ∃ P₀ ∈ H, X.run t = pt P₀ := by
    rcases N7_3Fin.closed_cases (Xsub ⟨t, Ioo_subset_Icc_self ht, rfl⟩) with ⟨z, hz, h1⟩ | h1 | ⟨u, h1⟩
    · exact ⟨z, hz, h1.symm⟩
    · obtain ⟨-, hf⟩ := N72_7Fin.bank_ends hs .right
      exact absurd (Xs (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ (h1.trans hf.symm)) ht.2.ne
    · exact absurd ⟨u, by rw [← h1, e, ← h.foot]⟩ (h.free _ (real_cl q))
  obtain ⟨r₀, hr₀, b1, b2⟩ := proj_ball hP₀
  obtain ⟨ε, hε, Q, l1, l2, -, l4⟩ := near_line h
  -- the small half disc
  set K : Set ℂ := {z | 0 ≤ z.im} with hK
  have fy : f (y : ℂ) + (x₀ : ℂ) = ((-q⁻¹ : ℝ) : ℂ) := by rw [T.at_, ← hqx]; push_cast; rfl
  have fK : MapsTo (fun z => f z + (x₀ : ℂ)) K K := fun z hz => by
    have h1 : 0 ≤ (f z).im := T.plate.maps hz
    show 0 ≤ (f z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have cf : ContinuousOn (fun z => f z + (x₀ : ℂ)) K := T.plate.cont.add continuousOn_const
  have yK : (y : ℂ) ∈ K := by show 0 ≤ (y : ℂ).im; simp
  have c1 : Tendsto (fun z => f z + (x₀ : ℂ)) (𝓝[K] (y : ℂ)) (𝓝 ((-q⁻¹ : ℝ) : ℂ)) := fy ▸ cf _ yK
  have clK : ∀ z ∈ K, pt z ∈ closure half := fun z hz => N14_1.mem_closure_half_of_im hz
  have cF₀ : ContinuousOn (fun z => Φ (pt (f z + (x₀ : ℂ)))) K :=
    cΦ.cont.comp (OnePoint.continuous_coe.comp_continuousOn cf) fun z hz => clK _ (fK hz)
  have n1 : ∀ᶠ z in 𝓝[K] (y : ℂ), pt (f z + (x₀ : ℂ)) ∈ O := ((OnePoint.continuous_coe.tendsto _).comp c1).eventually (h.opn.mem_nhds h.here)
  have n2 : ∀ᶠ z in 𝓝[K] (y : ℂ), Φ (pt (f z + (x₀ : ℂ))) ∈ pt '' ball P₀ r₀ := (cF₀ _ yK).eventually
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by show Φ (pt (f (y : ℂ) + (x₀ : ℂ))) ∈ _; rw [fy]; exact ⟨P₀, mem_ball_self hr₀, (Φ0.trans eP).symm⟩))
  have n3 : ∀ᶠ z in 𝓝[K] (y : ℂ), 0 < (f z + (x₀ : ℂ)).re ∧ -(f z + (x₀ : ℂ)).re⁻¹ ∈ Ioo (q - ε) (q + ε) := by
    have h1 : Tendsto (fun z => (f z + (x₀ : ℂ)).re) (𝓝[K] (y : ℂ)) (𝓝 (-q⁻¹)) := by
      have := (Complex.continuous_re.tendsto _).comp c1
      rwa [Complex.ofReal_re] at this
    refine (h1.eventually (lt_mem_nhds hq1)).and ((h1.inv₀ hq1.ne').neg.eventually (Ioo_mem_nhds ?_ ?_)) <;> rw [inv_neg, neg_neg, inv_inv] <;> linarith
  obtain ⟨δ, hδ, n4⟩ := Metric.mem_nhdsWithin_iff.1 (n1.and (n2.and n3))
  set ρ := min ρ₀ (δ / 2) with hρd
  have hρ : 0 < ρ := lt_min T.rad (half_pos hδ)
  have key : ∀ z : ℂ, 0 ≤ z.im → ‖z - y‖ ≤ ρ → pt (f z + (x₀ : ℂ)) ∈ O ∧ Φ (pt (f z + (x₀ : ℂ))) ∈ pt '' ball P₀ r₀ ∧ 0 < (f z + (x₀ : ℂ)).re ∧
      -(f z + (x₀ : ℂ)).re⁻¹ ∈ Ioo (q - ε) (q + ε) := fun z h1 h2 => n4 ⟨by rw [mem_ball, dist_eq_norm]; linarith [min_le_right ρ₀ (δ / 2)], h1⟩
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
    exact ContinuousWithinAt.comp (t := K) (f := value) (g := fun z => Φ (pt (f z + (x₀ : ℂ)))) (cF₀ z h1) h3 fun s hs => by
      obtain ⟨z', h4, -, rfl⟩ := rim s hs; exact h4
  have fi : ∀ z z' : ℂ, 0 ≤ z.im → ‖z - y‖ ≤ ρ → 0 ≤ z'.im → ‖z' - y‖ ≤ ρ → f z = f z' → z = z' := by
    have hr : ∀ z : ℂ, z.im = 0 → ‖z - y‖ ≤ ρ → z.re ∈ Icc (y - ρ₀) (y + ρ₀) ∧ z = ((z.re : ℝ) : ℂ) := fun z h1 h2 => by
      have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
      refine ⟨rs _ ?_, h3⟩
      rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
      constructor <;> linarith [h2.1, h2.2]
    have hr' : ∀ z : ℂ, z.im = 0 → ‖z - y‖ ≤ ρ → (f z).im = 0 := fun z h1 h2 => by
      obtain ⟨h3, h4⟩ := hr z h1 h2
      obtain ⟨u, h5⟩ := T.real _ h3
      rw [h4, h5, Complex.ofReal_im]
    intro z z' h1 h2 h3 h4 h5
    rcases h1.eq_or_lt with h6 | h6 <;> rcases h3.eq_or_lt with h7 | h7
    · obtain ⟨m1, m2⟩ := hr z h6.symm h2
      obtain ⟨m3, m4⟩ := hr z' h7.symm h4
      rw [m2, m4] at h5
      rcases lt_trichotomy z.re z'.re with h8 | h8 | h8
      · exact absurd (congrArg Complex.re h5) (T.mono _ m1 _ m3 h8).ne
      · rw [m2, m4, h8]
      · exact absurd (congrArg Complex.re h5) (T.mono _ m3 _ m1 h8).ne'
    · have h8 : 0 < (f z').im := T.plate.up h7
      rw [← h5, hr' z h6.symm h2] at h8; exact absurd h8 (lt_irrefl _)
    · have h8 : 0 < (f z).im := T.plate.up h6
      rw [h5, hr' z' h7.symm h4] at h8; exact absurd h8 (lt_irrefl _)
    · exact T.plate.inj h6 h7 h5
  have iR : InjOn R.F R.rim := fun s hs s' hs' h1 => by
    obtain ⟨z, h2, h3, rfl⟩ := rim s hs
    obtain ⟨z', h4, h5, rfl⟩ := rim s' hs'
    have h6 : pt (f z + (x₀ : ℂ)) = pt (f z' + (x₀ : ℂ)) := cΦ.inj (clK _ (fK h2)) (clK _ (fK h4)) h1
    rw [fi z z' h2 h3 h4 h5 (add_right_cancel (OnePoint.coe_injective h6))]
  have ψH : MapsTo (fun z => f z + (x₀ : ℂ)) H H := fun z hz => by
    have h1 : 0 < (f z).im := T.plate.up hz
    show 0 < (f z + (x₀ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have ψd : DifferentiableOn ℂ (fun z => f z + (x₀ : ℂ)) H := T.plate.hol.add_const _
  have pW : points (win (ball P₀ r₀)) = ball P₀ r₀ := isOpen_ball.interior_eq
  have hV : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := h.win ▸ ⟨z, hz, rfl⟩
    show z ∈ points hWin
    rw [N4_1.points_hWin]; exact N17_2Chart.mem_half.1 h1.2
  -- the lap
  set m : ℝ → ℝ := fun v => Q (-(f (v : ℂ) + (x₀ : ℂ)).re⁻¹) with hm
  have bI : R.base ⊆ Icc (y - ρ) (y + ρ) := Ioo_subset_Icc_self
  have bk : ∀ v ∈ R.base, 0 < (f (v : ℂ) + (x₀ : ℂ)).re ∧ -(f (v : ℂ) + (x₀ : ℂ)).re⁻¹ ∈ Ioo (q - ε) (q + ε) := fun v hv => (key v (by simp) (rn v (bI hv))).2.2
  have cm : ContinuousOn m R.base := by
    have h1 : ContinuousOn (fun v : ℝ => (f (v : ℂ) + (x₀ : ℂ)).re) R.base :=
      Complex.continuous_re.comp_continuousOn (cf.comp Complex.continuous_ofReal.continuousOn fun v _ => by show 0 ≤ (v : ℂ).im; simp)
    exact l1.comp (h1.inv₀ fun v hv => (bk v hv).1.ne').neg fun v hv => (bk v hv).2
  have mm : StrictMonoOn m R.base := fun v hv v' hv' hvv => by
    refine l2 (bk v hv).2 (bk v' hv').2 (neg_lt_neg (inv_strictAnti₀ (bk v hv).1 ?_))
    rw [Complex.add_re, Complex.add_re]
    linarith [T.mono v (rs v (bI hv)) v' (rs v' (bI hv')) hvv]
  obtain ⟨ν, o1, o2, o3, o4⟩ := old_clock hg hd cm mm fun v hv => (l4 _ (bk v hv).2).2
  have em : ∀ v ∈ R.base, R.F (realPt v) = d.embed (realPt (m v)) := fun v hv => by
    obtain ⟨u, hu⟩ := T.real v (rs v (bI hv))
    have h2 : f (v : ℂ) + (x₀ : ℂ) = ((u + x₀ : ℝ) : ℂ) := by rw [hu]; push_cast; rfl
    have h1 := bk v hv
    show Φ (pt (f (v : ℂ) + (x₀ : ℂ))) = d.embed (realPt (Q (-(f (v : ℂ) + (x₀ : ℂ)).re⁻¹)))
    rw [← (l4 _ h1.2).1]
    rw [h2, Complex.ofReal_re] at h1 ⊢
    exact Φr _ h1.1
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
  refine ⟨R, win (ball P₀ r₀), (χ b₀ + t) / 2, κ, ν, hρ, ⟨isOpen_Ioo, isConnected_Ioo (by show y - ρ < y + ρ; linarith), fun v hv => ?_, fun v hv => T.read v (rs v (bI hv))⟩, cR, iR,
    cΦ.diff.comp (ψd.mono capH) fun z hz => ψH (capH hz), ?_, by rw [pW]; exact b1, by rw [pW]; exact b2, ⟨fun s hs => ?_, ?_⟩, ⟨by linarith [ht.1], by linarith⟩, i1.mono sub, i2.mono sub,
    fun v hv => sI (i5 v (sub hv)).1, by rw [i4]; exact T.tip, fun v hv => ?_, o1, fun v hv v' hv' hvv => ?_, o3, fun v hv => (em v hv).trans (o4 v hv).symm⟩
  · have h1 : y - ρ < v := hv.1
    show 0 < (1 : ℝ) * v
    linarith [T.pos, min_le_left ρ₀ (δ / 2)]
  · refine N14_1.lift_comp_on (R.cap).isOpen N59_2Fin.isOpen_uh cΦ.diff (ψd.mono capH) (fun z hz => ψH (capH hz)) h.arg ⟨T.plate.lift.1.mono capH, fun z hz => ?_⟩
    rw [deriv_add_const]; exact T.plate.lift.2 z (capH hz)
  · obtain ⟨z, h1, h2, rfl⟩ := rim s hs
    obtain ⟨z', h3, h4⟩ := (key z h1 h2).2.1
    exact ⟨z', by rw [pW]; exact h3, h4⟩
  · show restrictField R.cap G = _
    rw [T.fld]
    refine stage_fld cΦ h.arg (oc_cone hd.rcd h) T.plate h.field hV (fun z hz => by show z ∈ points hWin; rw [N4_1.points_hWin]; exact capH hz) (fun z hz => ?_) (by rw [pW]; exact b1)
      (by rw [pW]; exact b2) fun z hz => ?_
    · obtain ⟨z', h3, h4⟩ : pt (f z + (x₀ : ℂ)) ∈ onSphere V := by
        rw [h.win]; exact ⟨(key z (capn z hz).1 (capn z hz).2).1, ⟨_, ψH (capH hz), rfl⟩⟩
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
  · exact o2 hv hv' (by have : (1 : ℝ) * v < 1 * v' := hvv; linarith)

end IGBlueprint.Lib.N72_8Fin.Ftr
