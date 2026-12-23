import IGBlueprint.Lib.N72_4FinVieLoc
import IGBlueprint.Lib.N72_4FinVieStr
import IGBlueprint.Lib.N72_4FinVieTyp

/-!
# Node 72.4, part 4 of `Merge`

`laterStep`: at a contact of a gate pair which has an earlier contact the second line is the path of the strand of the pocket, before and after the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb_mono)
open IGBlueprint.Lib.N27_4Fin (Scene rim bank_inj)
open IGBlueprint.Lib.N52_1Fin (Ride)
open QuantumZipper (Hbar)

variable {k : ℝ} {g : GatePair} {G : HField} {x r : ℝ} {f : Fld (hb x r)} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}
  {Γ Δ : ℝ≥0 → ℂ} {σ₁ σ₂ : ℝ → ℝ≥0} {s₁ t₁ : ℝ} {W : ℂ → ℂ} {αW : ℂ → ℝ} {a : Stage} {ρS : ℝ≥0 → ℝ≥0} {s₀ t₀ : ℝ≥0} {w : Word}

/-- The height at `x` in a small half disc. -/
theorem small_height {b ε : ℝ} (h : RdAt f (fun y => y) (fun _ => 0) x b) (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ e ∈ Ioc 0 ε, boundaryValue (restrictField (HB x e) f) (Ioo (x-e) (x+e)) b := by
  obtain ⟨e, he, -, -, -, -, h1⟩ := h.small hε
  have hle : HB x e ≤ hb x r := by rw [hb_eq]; exact HB_le (hb_mono (he.2.trans hεr))
  exact ⟨e, he, by rwa [N27_3Fin.pullAdd_self hle] at h1⟩

/-- **The wall near the contact**, in a small half disc. -/
theorem wall_near (M : Match k g G x r f A t φ α u v ρ τ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) :
    ∃ η > 0, Icc (t-η) (t+η) ⊆ Ioo 0 1 ∧ ContinuousOn τ (Icc (t-η) (t+η)) ∧ StrictMonoOn τ (Icc (t-η) (t+η)) ∧
      ∀ q ∈ Icc (t-η) (t+η), |τ q - v| < d ∧ ∃ z ∈ hbc x δ, A.run q = pt z ∧ φ z = (g.second k G).pos (τ q) := by
  obtain ⟨η, hη, h1, h2, h3, h4⟩ := M.wall
  obtain ⟨-, m2, m3⟩ := M.time
  have ht : t ∈ Icc (t-η) (t+η) := ⟨by linarith, by linarith⟩
  have c1 : ContinuousAt τ t := h2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have e1 : ∀ᶠ q in 𝓝 t, |τ q - v| < d := by
    have := Metric.continuousAt_iff'.1 c1 d hd
    filter_upwards [this] with q hq
    rwa [Real.dist_eq, m3] at hq
  have e2 : ∀ᶠ q in 𝓝 t, A.run q ∈ pt '' ball (x : ℂ) δ := by
    refine (N62_6Fin.run_c A).continuousAt.eventually ?_
    rw [m2]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨η', hη', h5⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  have hm : 0 < min η η' := lt_min hη hη'
  have hsub : Icc (t - min η η' / 2) (t + min η η' / 2) ⊆ Icc (t-η) (t+η) := by
    have := min_le_left η η'
    exact Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min η η' / 2, by positivity, hsub.trans h1, h2.mono hsub, h3.mono hsub, fun q hq => ?_⟩
  obtain ⟨h6, z, hz, e⟩ := h5 (y := q) (by
    rw [Real.dist_eq, abs_lt]
    have := min_le_right η η'
    constructor <;> linarith [hq.1, hq.2])
  obtain ⟨-, ⟨z', hz', e'⟩, h8⟩ := h4 q (hsub hq)
  have e3 : z' = z := OnePoint.coe_injective (e'.trans e.symm)
  subst e3
  refine ⟨h6, z', ⟨hz'.1, by rwa [mem_ball, dist_eq_norm] at hz⟩, e'.symm, ?_⟩
  rw [← e', N59_2Fin.value_pt] at h8
  exact h8

/-- **At a later contact the wall is a chord of the pocket.** -/
theorem later_view {m : ℝ} {U' : TestFamily} {O : Set ℂ} {T : HField} (hk : 0 < chi k) (M : Match k g G x r f A t φ α u v ρ τ)
    (R : Ride g.x (g.first k G) Γ σ₁ s₁) (R' : Ride g.y (g.second k G) Δ σ₂ t₁) (S : Scene .right Γ Δ g.y W αW s₀ t₀ w a ρS)
    (hu : u ∈ Ioo 0 s₁) (hv : v ∈ Ioo 0 t₁) (h3 : s₀ < σ₁ u) (h4 : t₀ < σ₂ v) (hOo : IsOpen O) (hO : (g.first k G).pos u ∈ O)
    (hT : ∀ φ : HTest, tsupport φ ⊆ O → T φ = 0) (hmem : (Word.one .left 0 m, a.path, coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) ∈ U')
    (hF : boundaryValue (coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) (Iio 0) (fh k m))
    (hR : RdAt f (fun y => y) (fun _ => 0) x (fh k m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ta tb, t ∈ Ioo ta tb ∧ HasView k m 0 U' f A ta tb ε fun J _ => x ∈ J := by
  have hr := M.pos
  have hB := S.wedge.bank
  have hbar : ∀ ξ : ℝ, (ξ : ℂ) ∈ Hbar := fun ξ => (Complex.ofReal_im ξ).ge
  obtain ⟨-, b2, b3, b4⟩ := M.bank
  obtain ⟨X, x1, -, x3, x4⟩ := rim_clock S
  obtain ⟨κ, κ1, κ2, κ3, κ4⟩ := strand_clock S
  -- the size of the half disc
  obtain ⟨δ₁, hδ₁, d1, d2⟩ := off_rim M R R' S hu hv h3 h4
  obtain ⟨e, he, e1⟩ := small_height hR (lt_min hε hr) (min_le_right _ _)
  have hxb : (x : ℂ) ∈ hbc x r := real_hbc.2 (by rw [sub_self, abs_zero]; exact hr)
  obtain ⟨δ₂, hδ₂, d3⟩ := Metric.mem_nhdsWithin_iff.1 (M.cont _ hxb (hOo.mem_nhds (by rw [M.at_]; exact hO)))
  set δ := min (min δ₁ e) δ₂ with hδd
  have hδ : 0 < δ := lt_min (lt_min hδ₁.1 he.1) hδ₂
  have i1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have i2 : δ ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have i3 : δ ≤ δ₂ := min_le_right _ _
  have i4 : δ ≤ r := i1.trans hδ₁.2
  have i5 : δ ≤ ε := i2.trans (he.2.trans (min_le_left _ _))
  have i6 : e ≤ r := he.2.trans (min_le_right _ _)
  -- the real points
  have hreal : ∀ y ∈ Ioo (x-δ) (x+δ), ρ y ∈ Ioo 0 s₁ ∧ s₀ < σ₁ (ρ y) ∧ W (X (σ₁ (ρ y))) = φ y := fun y hy => by
    have h5 := abs_Ioo.2 hy
    obtain ⟨h6, h7⟩ := d1 y (h5.trans_le i1)
    refine ⟨h6, h7, ?_⟩
    rw [x4 _ h7.le, (b4 y (abs_Ioo.1 (h5.trans_le i4))).2, R.pos _ ⟨h6.1.le, h6.2.le⟩]
  -- the wall
  have hvI : v ∈ Icc 0 t₁ := ⟨hv.1.le, hv.2.le⟩
  obtain ⟨d, hd, k1⟩ : ∃ d > 0, ∀ v', |v' - v| < d → v' ∈ Ioo 0 t₁ ∧ t₀ < σ₂ v' := by
    have c1 : ContinuousAt σ₂ v := R'.cont.continuousAt (Icc_mem_nhds hv.1 hv.2)
    obtain ⟨d, hd, h5⟩ := Metric.eventually_nhds_iff.1 ((show ∀ᶠ v' in 𝓝 v, v' ∈ Ioo 0 t₁ from Ioo_mem_nhds hv.1 hv.2).and (c1.eventually (lt_mem_nhds h4)))
    exact ⟨d, hd, fun v' hv' => h5 (by rwa [Real.dist_eq])⟩
  obtain ⟨η, hη, w1, w2, w3, w4⟩ := wall_near M hδ hd
  have hmaps : MapsTo τ (Icc (t-η) (t+η)) (Icc 0 t₁) := fun q hq => Ioo_subset_Icc_self (k1 _ (w4 q hq).1).1
  have hst : ∀ q ∈ Icc (t-η) (t+η), t₀ < σ₂ (τ q) := fun q hq => (k1 _ (w4 q hq).1).2
  have hcS : ContinuousOn (fun q => σ₂ (τ q)) (Icc (t-η) (t+η)) := R'.cont.comp w2 hmaps
  have hmS : StrictMonoOn (fun q => σ₂ (τ q)) (Icc (t-η) (t+η)) := fun q hq q' hq' h => R'.mono (hmaps hq) (hmaps hq') (w3 hq hq' h)
  have hwall : ∀ q ∈ Icc (t-η) (t+η), ∃ z ∈ hbc x δ, A.run q = pt z ∧ φ z = Δ (σ₂ (τ q)) := fun q hq => by
    obtain ⟨-, z, hz, h5, h6⟩ := w4 q hq
    exact ⟨z, hz, h5, by rw [h6, R'.pos _ (hmaps hq)]⟩
  have hl : t-η ∈ Icc (t-η) (t+η) := ⟨le_rfl, by linarith⟩
  have hr' : t+η ∈ Icc (t-η) (t+η) := ⟨by linarith, le_rfl⟩
  -- the half disc goes into the pocket
  have hin : ∀ z ∈ points (hb x δ), φ z ∈ W '' H := by
    have hcon : IsPreconnected (points (hb x δ)) := by
      have h5 : points (hb x δ) = QuantumZipper.H ∩ ball (x : ℂ) δ := by
        ext z; rw [mem_hb, mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
      rw [h5]; exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have h12 : φ '' points (hb x δ) ⊆ W '' H := in_pocket hB (hcon.image φ (M.cont.mono (hb_sub.trans (hb_hbc_mono i4)))) ?_ ?_
    · exact fun z hz => h12 ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; exact d2 z (hb_pts_mono i1 hz)
    · obtain ⟨T₁, hT₁, z, hz, h5⟩ := strand_thin S (hst _ hl).le (hmS hl hr' (by linarith))
      obtain ⟨q, hq, h6⟩ := intermediate_value_Icc (by linarith) hcS hT₁
      obtain ⟨z', hz', -, h7⟩ := hwall q hq
      have h8 : φ z' = W z := by rw [h7, h5]; exact congrArg Δ h6
      rcases hbc_cases hz' with h9 | ⟨y, hy, rfl⟩
      · exact ⟨_, ⟨z', h9, rfl⟩, z, up_bar hz, h8.symm⟩
      · obtain ⟨-, -, h9⟩ := hreal y hy
        have h10 := bank_inj hB (hbar _) (up_bar hz) (h9.trans h8)
        have h11 : 0 < z.im := hz
        rw [← h10, Complex.ofReal_im] at h11
        exact absurd h11 (lt_irrefl _)
  have hneg : ∀ y ∈ Ioo (x-δ) (x+δ), X (σ₁ (ρ y)) < 0 := fun y hy => by
    rw [← x3]; exact x1 self_mem_Ici (hreal y hy).2.1.le (hreal y hy).2.1
  have hxJ : x ∈ Ioo (x-δ) (x+δ) := ⟨by linarith, by linarith⟩
  have hV : points (hb x δ) ⊆ points (hb x r) := hb_pts_mono i4
  have hcrd := crd_pl (ε := e) hk (flt_hb (x := x) hδ) hV (Ioo_subset_Ioo (by linarith) (by linarith)) i6 M.cont M.inj M.diff M.maps M.lift M.field hB S.wedge.plate
    hT (O := O) (fun z hz => d3 ⟨by rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans_le i3, hb_sub (hV hz)⟩) hin
    (fun y hy => ⟨_, hneg y hy, (hreal y hy).2.2⟩) (fun y hy y' hy' hyy ξ ξ' h5 h6 => by
      obtain ⟨g1, g2, g3⟩ := hreal y hy
      obtain ⟨g1', g2', g3'⟩ := hreal y' hy'
      have h7 := Complex.ofReal_injective (bank_inj hB (hbar _) (hbar _) (h5.trans g3.symm))
      have h8 := Complex.ofReal_injective (bank_inj hB (hbar _) (hbar _) (h6.trans g3'.symm))
      rw [h7, h8]
      refine x1 g2'.le g2.le (R.mono (Ioo_subset_Icc_self g1') (Ioo_subset_Icc_self g1) ?_)
      exact b3 (Ioo_subset_Ioo (by linarith) (by linarith) hy) (Ioo_subset_Ioo (by linarith) (by linarith) hy') hyy) hF e1
  have hsI : Ioc (t-η) (t+η) ⊆ Icc (t-η) (t+η) := Ioc_subset_Icc_self
  refine ⟨t-η, t+η, ⟨by linarith, by linarith⟩, hb x δ, Ioo (x-δ) (x+δ), a.path, _, _, _, fun q => κ (σ₂ (τ q)), hV, fun z hz => ?_, Ioo_subset_Ioo (by linarith) (by linarith), hxJ,
    ⟨Or.inl rfl, by simpa using hmem, hcrd, fun y hy => ?_, (w1 hl).1.le, by linarith, (w1 hr').2, ?_, fun q hq q' hq' h => ?_, fun q hq => ?_⟩⟩
  · rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans_le i5
  · rw [pl_of hB (hbar _) (hreal y hy).2.2, neg_zero]
    exact hneg y hy
  · exact κ2.comp (hcS.mono hsI) fun q hq => (hst q (hsI hq)).le
  · exact κ1 (hst q (hsI hq)).le (hst q' (hsI hq')).le (hmS (hsI hq) (hsI hq') h)
  · have h5 := hst q (hsI hq)
    obtain ⟨h6, z, hz, h7, h8⟩ := κ4 _ h5.le
    obtain ⟨z', hz', h9, h10⟩ := hwall q (hsI hq)
    refine ⟨⟨by rw [← κ3]; exact κ1 self_mem_Ici h5.le h5, h6.2⟩, z', ?_, h9, ?_⟩
    · rcases hbc_cases hz' with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, h⟩
    · rw [pl_of hB hz (h7.trans h10.symm)]; exact h8

/-- **Part 4 of `Merge`.** -/
theorem laterStep : LaterStep := by
  intro k hk U' hU'
  have hχ : 0 < chi k := InteractingSLE.Sec4.chiC_pos hk.1 hk.2
  have hlam : 0 < lam k := N9_5Fin.lam_pos hk.1
  obtain ⟨S, hS, hSh⟩ := one_height hk.1
  obtain ⟨T', hT', hseen⟩ := exists_typ hk (hU'.inter hS)
  refine ⟨T', hT', fun g G x r f A t φ α u v ρ τ hg hh hG M hR _ _ ⟨q, hq, hqv⟩ ε hε => ?_⟩
  have hfh : lam k - g.height k = fh k (g.height k / lam k - 2) := by unfold fh; field_simp; ring
  rw [hfh] at hR
  have hp := M.con
  obtain ⟨O, Γ, Δ, σ₁, σ₂, hO, s₁, hs, t₁, ht, R, R', o1, -, hD⟩ := hseen g G hg hh hG (max u q.1) v (by
    rcases max_choice u q.1 with h1 | h1 <;> rw [h1]
    exacts [hp.1, hq.1]) hp.2.1
  have hs' : u < s₁ := (le_max_left _ _).trans_lt hs
  have i1 : u ∈ Icc 0 s₁ := ⟨hp.1.1.le, hs'.le⟩
  have i2 : v ∈ Icc 0 t₁ := ⟨hp.2.1.1.le, ht.le⟩
  have j1 : q.1 ∈ Icc 0 s₁ := ⟨hq.1.1.le, (le_max_right _ _).trans hs.le⟩
  have j2 : q.2 ∈ Icc 0 t₁ := ⟨hq.2.1.1.le, (hqv.trans ht).le⟩
  have h2 : Γ (σ₁ u) = Δ (σ₂ v) := by rw [← R.pos _ i1, ← R'.pos _ i2]; exact hp.2.2
  have h2' : Γ (σ₁ q.1) = Δ (σ₂ q.2) := by rw [← R.pos _ j1, ← R'.pos _ j2]; exact hq.2.2
  obtain ⟨s₀, t₀, hP⟩ := hD ⟨_, _, h2⟩
  have h4 : t₀ < σ₂ v := (hP.first _ _ h2').2.trans_lt (R'.mono j2 i2 hqv)
  have h3 : s₀ < σ₁ u := lt_of_le_of_ne (hP.first _ _ h2).1 fun e => by
    rw [← e, hP.meet] at h2
    exact h4.ne (R'.proper.2.1 h2)
  obtain ⟨W, αW, a, ρS, T, hSc, hT, hmem⟩ := hP.one
    (fun s hs' => R.upΓ hs'.1 (hs'.2.trans (h3.le.trans (R.mono.monotoneOn i1 ⟨R.pos₁.le, le_rfl⟩ i1.2))))
    (fun s hs' => R'.upΓ hs'.1 (hs'.2.trans (h4.le.trans (R'.mono.monotoneOn i2 ⟨R'.pos₁.le, le_rfl⟩ i2.2))))
  exact later_view hχ M R R' hSc ⟨hp.1.1, hs'⟩ ⟨hp.2.1.1, ht⟩ h3 h4 hO (o1 u ⟨hp.1.1, le_max_left _ _⟩) hT hmem.1 (hSh _ _ _ hmem.2) hR hε

end IGBlueprint.Lib.N72_4Fin.Mg
