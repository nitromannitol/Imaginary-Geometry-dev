import IGBlueprint.Lib.N53_1FinKFlo

/-!
# Node 53.1, `HostStep`: the path of a label is a flow path
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N28_4Fin (Ridge Mat crv)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)

local notation "I" => unitInterval

variable {ι : Type} {K : ℝ} {S₀ : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {s : Side} {V : Set ℂ} {c : Curve}
  {ζ : ℝ → ℂ} {T T₁ tT : ℝ} {β : ℝ → ℂ} {κ : ℝ → ℝ} {r₀ r₁ ρ₁ : ℝ} {E E' : ℂ → PlaneRay} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {qq : ℕ → ℂ} {i m : ℕ}
  {bb : ℝ → ℂ} {M : Set ℂ} {g : PlaneField} {R : Side → ℂ → Passage} {B : ℂ → ℝ}

/-- The ray in the disk is covered by the curves of the list. -/
def Cvr (K : ℝ) (q : ℕ → ℂ) (w : ι → Window × Window) (h : HField) (s : Side) (Φ : SphereMap) (y b : ℝ → ℂ) (D : Set ℂ) : Prop :=
  ∀ r, b r ∈ D → ∃ p : Ix q w, ∃ t₁ < r, ∃ t₂ > r, ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc t₁ t₂) ∧ StrictMonoOn σ (Icc t₁ t₂) ∧
    ∀ ρ ∈ Icc t₁ t₂, σ ρ ∈ Ioo (0 : ℝ) 1 ∧ Φ ((cds (dual K) (ang s) q w h p).run (σ ρ)) = pt (y ρ)

namespace Bet
variable {G : Pln (dual K) E E' (range qq) δ A P s₀ s₁ t₀ t₁ l (qq i) (qq m)} (b : Bet ζ T V c β κ r₀ r₁ ρ₁) (Z : G.Zet s bb M T T₁ ζ) (hb : G.Lft s bb)
include b Z hb

/-- Near each time on the ray the path is simple. -/
theorem inj_at {t : ℝ} (h0 : r₀ < t) (ht : t < fin T r₁ ρ₁) : ∃ ε > 0, InjOn β (Icc (t - ε) (t + ε)) := by
  obtain ⟨d, hd, -, hi⟩ := (G.ridge s).arc (κ t)
  have hkc : ContinuousAt κ t := b.kc.continuousAt (Ici_mem_nhds h0)
  have h1 : ∀ᶠ r in 𝓝 t, r₀ ≤ r ∧ r ≤ fin T r₁ ρ₁ ∧ κ r ∈ Icc (κ t - d) (κ t + d) :=
    Filter.Eventually.and (Ici_mem_nhds h0) (Filter.Eventually.and (Iic_mem_nhds ht) (hkc (Icc_mem_nhds (by linarith) (by linarith))))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ r ∈ Icc (t - ε / 2) (t + ε / 2), r₀ ≤ r ∧ r ≤ fin T r₁ ρ₁ ∧ κ r ∈ Icc (κ t - d) (κ t + d) := fun r hr => h2 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  refine ⟨ε / 2, half_pos hε, fun r hr r' hr' e => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h3 r hr
  obtain ⟨c1, c2, c3⟩ := h3 r' hr'
  rw [b.two r a1, b.two r' c1] at e
  have e1 := congrArg l.liftMap e
  rw [Z.val _ ((b.k_le a1 a2).trans Z.lt.le), Z.val _ ((b.k_le c1 c2).trans Z.lt.le)] at e1
  exact b.km.injOn a1 c1 (hi a3 c3 (by rw [← hb.val, ← hb.val, e1]))

/-- The path is covered by the curves of the list along the ray. -/
theorem cov_two (hC : Cvr K q w h s (l.chartAt (qq i)) (G.ray s) bb (points l.dom)) (hcd : ∀ p : Ix q w, (cds (dual K) (ang s) q w h p).trace ⊆ half)
    {t : ℝ} (h0 : r₁ ≤ t) (ht : t < fin T r₁ ρ₁) (hH : β t ∈ H) :
    ∃ u ∈ Ioo 0 t, ∃ v ∈ Ioo t (fin T r₁ ρ₁), ∃ p : Ix q w, ∃ σ, 0 < σ u ∧ Along (cds (dual K) (ang s) q w h p) β u v σ := by
  have h0' : r₀ < t := b.r01.trans_le h0
  have hv := Z.val _ ((b.k_lt h0'.le ht).le.trans Z.lt.le)
  rw [← b.two t h0'.le] at hv
  obtain ⟨p, a, ha, a', ha', σ, σc, σm, hσ⟩ := hC (κ t) (hv ▸ G.lm_bij.mapsTo hH)
  have hkc : ContinuousAt κ t := b.kc.continuousAt (Ici_mem_nhds h0')
  have hbc : ContinuousAt β t := (b.cont' Z.lt Z.cont).continuousAt (Icc_mem_nhds (b.r0.trans h0') (ht.trans_le (by unfold fin; linarith [Z.lt])))
  have h1 : ∀ᶠ r in 𝓝 t, r₀ < r ∧ r < fin T r₁ ρ₁ ∧ κ r ∈ Icc a a' ∧ β r ∈ H :=
    Filter.Eventually.and (Ioi_mem_nhds h0') (Filter.Eventually.and (Iio_mem_nhds ht) (Filter.Eventually.and (hkc (Icc_mem_nhds ha ha')) (hbc (N29_7Fin.H_open.mem_nhds hH))))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ r ∈ Icc (t - ε / 2) (t + ε / 2), r₀ < r ∧ r < fin T r₁ ρ₁ ∧ κ r ∈ Icc a a' ∧ β r ∈ H := fun r hr => h2 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have m0 : t - ε / 2 ∈ Icc (t - ε / 2) (t + ε / 2) := ⟨le_rfl, by linarith⟩
  have m1 : t + ε / 2 ∈ Icc (t - ε / 2) (t + ε / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨t - ε / 2, ⟨b.r0.trans (h3 _ m0).1, by linarith⟩, t + ε / 2, ⟨by linarith, (h3 _ m1).2.1⟩, p, fun r => σ (κ r), (hσ _ (h3 _ m0).2.2.1).1.1,
    σc.comp (b.kc.mono fun r hr => (h3 r hr).1.le) fun r hr => (h3 r hr).2.2.1, fun r hr r' hr' hrr => σm (h3 r hr).2.2.1 (h3 r' hr').2.2.1 (b.km (h3 r hr).1.le (h3 r' hr').1.le hrr), fun r hr => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h3 r hr
  obtain ⟨c1, c2⟩ := hσ _ a3
  refine ⟨⟨c1.1.le, c1.2⟩, G.chart_inj ⟨_, a4, rfl⟩ (hcd p ⟨_, ⟨c1.1.le, c1.2.le⟩, rfl⟩) ?_⟩
  have hT1 := (b.k_lt a1.le a2).le.trans Z.lt.le
  rw [c2, b.two r a1.le, G.at_cl (Z.cl _ hT1), Z.val _ hT1, hb.val]

/-- **The clauses of `Flow`.** -/
theorem flow_of (hV : V ⊆ H) (L : Lnc K q w h x s V c) (hT : Mat (G.ray s) (G.wall s) T tT) (hl : ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ tT ≤ t')
    (hC : Cvr K q w h s (l.chartAt (qq i)) (G.ray s) bb (points l.dom)) (hcd : ∀ p : Ix q w, (cds (dual K) (ang s) q w h p).trace ⊆ half)
    (D : Cdt (dual K) S₀ E E' (range qq) l (qq i) h g R B) (hRg : Rigid (dual K) S₀) (hRd : ∀ p ∈ S₀, Reads (dual K) p.1 p.2.2) :
    Flow K S₀ q w h x s β (fin T r₁ ρ₁) := by
  have hk := G.W.flow
  have hcT : ContinuousOn β (Icc 0 (fin T₁ r₁ ρ₁)) := b.cont' Z.lt Z.cont
  have hTT : fin T r₁ ρ₁ < fin T₁ r₁ ρ₁ := by unfold fin; linarith [Z.lt]
  have hz : ∀ t ∈ Icc 0 r₁, β t ∈ H := fun t ht => hV (b.inV t ht)
  have him : ∀ {t}, 0 ≤ t → (β t).im = 0 → r₁ < t := fun {t} h0 h1 => by
    by_contra hc
    have h2 : 0 < (β t).im := hz t ⟨h0, not_lt.1 hc⟩
    exact h2.ne' h1
  have hv : ∀ {t}, r₁ ≤ t → β t = ζ (t + (ρ₁ - r₁)) := fun {t} ht => by rw [b.two t (b.r01.le.trans ht), b.lin t ht]
  have hend : β (fin T r₁ ρ₁) = ζ T := by rw [b.two _ (b.r01.le.trans b.end_gt.le), b.k_end]
  -- a contact before the end
  have ctc : ∀ t ∈ Ioo 0 (fin T r₁ ρ₁), (β t).im = 0 → ∃ (y₀ : ℝ) (d : Receiver) (AA C : Passage) (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ), ∃ v₀ ∈ Ico 0 t,
      ∃ v₁ ∈ Ioc t (fin T r₁ ρ₁), ∃ D', Vis (dual K) (ang s) S₀ h β t v₀ v₁ y₀ g d AA C s' t' O σ ∧ AA.signed C (dual K) s' t' d.s.opp D' ∧ 0 < d.s.opp.sign * D' ∧
        InjOn β (Icc v₀ v₁) := fun t ht h1 => by
    have h2 := him ht.1.le h1
    obtain ⟨ε, hε, hi⟩ := b.inj_at Z hb (b.r01.trans h2) ht.2
    have a1 : max r₁ (t - ε) < t := max_lt h2 (by linarith)
    have a2 : t < min (fin T r₁ ρ₁) (t + ε) := lt_min ht.2 (by linarith)
    have a3 : min (fin T r₁ ρ₁) (t + ε) + (ρ₁ - r₁) ≤ T := by have := min_le_left (fin T r₁ ρ₁) (t + ε); unfold fin at this ⊢; linarith
    obtain ⟨y₀, d, AA, C, s', t', O, σ, v₀, hv₀, ⟨e, -⟩ | ⟨-, v₁, hv₁, D', V', hsg, hpos⟩⟩ := G.vis_at hb Z hT hl D a1 a2 (fun r hr => hv ((le_max_left _ _).trans hr.1))
      (a3.trans Z.lt.le) (by linarith) h1
    · linarith
    · exact ⟨y₀, d, AA, C, s', t', O, σ, v₀, ⟨b.r1_pos.le.trans ((le_max_left _ _).trans hv₀.1), hv₀.2⟩, v₁, ⟨hv₁.1, hv₁.2.trans (min_le_left _ _)⟩, D', V', hsg, hpos,
        hi.mono (Icc_subset_Icc ((le_max_right _ _).trans hv₀.1) (hv₁.2.trans (min_le_right _ _)))⟩
  -- the end
  have hlast : (β (fin T r₁ ρ₁)).im = 0 ∧ 0 < s.sign * (β (fin T r₁ ρ₁)).re := hend ▸ Z.last
  obtain ⟨y₀, d, AA, C, s', t', O, σ, v₀, hv₀, ⟨-, V', hM⟩ | ⟨hlt, -⟩⟩ := G.vis_at hb Z hT hl D b.end_gt hTT (fun r hr => hv hr.1) (by unfold fin; linarith) (by unfold fin; linarith) hlast.1
  swap
  · unfold fin at hlt; linarith
  refine { pos := b.r1_pos.trans b.end_gt, cont := hcT.mono (Icc_subset_Icc_right hTT.le), loc := fun t ht => ?_, start := ?_, mem := fun t ht => ?_, ini := b.init L,
           cover := fun t ht hH => ?_, con := fun t ht h1 N hN => ?_, goE := fun t ht h1 => ?_, last := hlast, stopL := V'.stopL hk (hcT.mono (Icc_subset_Icc_right hTT.le)) hM,
           stopE := ⟨univ, univ_mem, fun r₀ hr₀ s' ρ X g' f α C₀ t₁ ht₁ σ _ hσ => V'.stopE hk hRg hRd hM C₀ ht₁ hσ⟩ }
  · rcases lt_or_ge t r₁ with h1 | h1
    · obtain ⟨d, hd, hi⟩ := L.loc t ⟨ht.1, h1.trans b.r1⟩
      have hs : ∀ r ∈ Icc t (min d r₁), pt (β r) = c.run r := fun r hr => b.one r ⟨ht.1.le.trans hr.1, hr.2.trans (min_le_right _ _)⟩
      exact ⟨min d r₁, lt_min hd h1, fun r hr r' hr' e => hi ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩
        ((hs r hr).symm.trans ((congrArg pt e).trans (hs r' hr')))⟩
    · obtain ⟨ε, hε, hi⟩ := b.inj_at Z hb (b.r01.trans_le h1) ht.2
      exact ⟨t + ε, by linarith, hi.mono (Icc_subset_Icc_left (by linarith))⟩
  · have h1 := b.one 0 ⟨le_rfl, b.r1_pos.le⟩
    rw [L.start] at h1; exact OnePoint.coe_injective h1
  · rcases le_or_gt t r₁ with h1 | h1
    · exact .inl (hz t ⟨ht.1, h1⟩)
    · have h2 := b.k_lt (b.r01.le.trans h1.le) ht.2
      have h3 := Z.cl _ (h2.le.trans Z.lt.le)
      have h4 := Z.ne _ (h2.le.trans Z.lt.le)
      rw [← b.two t (b.r01.le.trans h1.le)] at h3 h4
      rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0] at h3
      rcases (show 0 ≤ (β t).im from h3).lt_or_eq with h5 | h5
      · exact .inl h5
      · exact .inr ⟨h5.symm, fun h6 => h4 (Complex.ext h6 h5.symm)⟩
  · rcases lt_or_ge t r₁ with h1 | h1
    · exact b.cov_one L ⟨ht.1, h1⟩
    · exact b.cov_two Z hb hC hcd h1 ht.2 hH
  · obtain ⟨y₀, d, AA, C, s', t', O, σ, v₀, hv₀, v₁, hv₁, D', V', hsg, hpos, hi⟩ := ctc t ht h1
    obtain ⟨r₀', hr₀, s₂, ρ, X, g', f, α, C₀, t₁, ht₁, t₂, ht₂, τ, τ0, τ1, τ2, hR⟩ := V'.cap hv₀.1 hv₁.1 hi hsg hpos hN
    refine ⟨r₀', ⟨hv₀.1.trans_lt hr₀.1, hr₀.2⟩, s₂, ρ, X, g', f, α, C₀, ?_⟩
    have ht2 : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨ht₁.1.trans_lt ht₂.1, ht₂.2⟩
    rcases ht₁.1.eq_or_lt with h0 | h0
    · rw [← h0, τ0] at τ1
      exact .inr ⟨τ1, t₂, ht2, τ, by rw [τ0, τ1], τ2.trans hv₁.2, hR⟩
    · refine .inl ⟨?_, t₁, ⟨h0, ht₁.2⟩, τ, τ0, τ1, hR.cont.mono (Icc_subset_Icc_right ht₂.1.le), hR.mono.mono (Icc_subset_Icc_right ht₂.1.le),
        fun u hu => hR.along u ⟨hu.1, hu.2.trans ht₂.1.le⟩⟩
      rw [← τ0, ← τ1]; exact hR.mono ⟨le_rfl, ht2.1.le⟩ ⟨h0.le, ht₂.1.le⟩ h0
  · obtain ⟨y₀, d, AA, C, s', t', O, σ, v₀, hv₀, v₁, hv₁, D', V', hsg, hpos, hi⟩ := ctc t ht h1
    refine ⟨univ, univ_mem, fun r₀ hr₀ s₂ ρ X g' f α C₀ t₁ ht₁ σ _ hσ hR => ?_⟩
    obtain ⟨t₂, ht₂, τ, a1, a2, a3⟩ := V'.goE hk hRg hRd hv₁.1 C₀ ht₁ hσ hR
    exact ⟨t₂, ht₂, τ, a1, a2.trans hv₁.2, a3⟩

end Bet
end IGBlueprint.Lib.N53_1Fin
