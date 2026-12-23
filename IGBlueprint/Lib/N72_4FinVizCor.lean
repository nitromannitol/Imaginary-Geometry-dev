import IGBlueprint.Lib.N72_4FinVizPul
import IGBlueprint.Lib.N72_4FinVieStr
import IGBlueprint.Lib.N72_4FinVieLoc
import IGBlueprint.Lib.N72_4FinVieTyp

/-!
# Node 72.4, part 6: the corner of the pocket at the first contact

`exists_first`: a typical field has at the first contact of the gate pair a pocket whose corner is this contact (`Cor`). `Cor.near`: the wall right after the contact
is the strand of the pocket. `Cor.slt`: a half disc at the corner of the pocket is seen in each half disc at `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Scene bank_inj)
open IGBlueprint.Lib.N52_1Fin (Ride bank_pull)
open QuantumZipper (Hbar)

variable {k : ℝ} {g : GatePair} {G : HField} {x r : ℝ} {f : Fld (hb x r)} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}
  {Γ Δ : ℝ≥0 → ℂ} {σ₁ σ₂ : ℝ → ℝ≥0} {s₁ t₁ : ℝ} {W : ℂ → ℂ} {αW : ℂ → ℝ} {a : Stage} {ρS : ℝ≥0 → ℝ≥0} {w : Word}

/-- The pocket starts at the contact `(u, v)`. -/
structure Cor (g : GatePair) (k : ℝ) (G : HField) (u v : ℝ) (Γ Δ : ℝ≥0 → ℂ) (σ₁ σ₂ : ℝ → ℝ≥0) (s₁ t₁ : ℝ) (W : ℂ → ℂ) (αW : ℂ → ℝ) (w : Word) (a : Stage)
    (ρS : ℝ≥0 → ℝ≥0) : Prop where
  R : Ride g.x (g.first k G) Γ σ₁ s₁
  R' : Ride g.y (g.second k G) Δ σ₂ t₁
  S : Scene .right Γ Δ g.y W αW (σ₁ u) (σ₂ v) w a ρS
  hu : u ∈ Ioo 0 s₁
  hv : v ∈ Ioo 0 t₁

/-- **The pocket at the first contact.** -/
theorem exists_first {U : TestFamily} (hg : g.ordered k .right) (hS : Seen4 k U g G) (hc : (u, v) ∈ (g.first k G).gateContacts (g.second k G))
    (hmin : ∀ q ∈ (g.first k G).gateContacts (g.second k G), v ≤ q.2) : ∃ (O : Set ℂ) (Γ Δ : ℝ≥0 → ℂ) (σ₁ σ₂ : ℝ → ℝ≥0) (s₁ t₁ : ℝ) (W : ℂ → ℂ)
      (αW : ℂ → ℝ) (a : Stage) (ρS : ℝ≥0 → ℝ≥0) (T : HField), IsOpen O ∧ (g.first k G).pos u ∈ O ∧ (∀ φ : HTest, tsupport φ ⊆ O → T φ = 0) ∧
      Cor g k G u v Γ Δ σ₁ σ₂ s₁ t₁ W αW (Word.one .left 0 (g.height k / lam k - 2)) a ρS ∧
      (Word.one .left 0 (g.height k / lam k - 2), a.path, coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) ∈ U := by
  obtain ⟨O, Γ, Δ, σ₁, σ₂, hO, s₁, hs, t₁, ht, R, R', hO1, -, hP⟩ := hS u v hc.1 hc.2.1
  have hu0 : 0 < u := hc.1.1
  have hv0 : 0 < v := hc.2.1.1
  have hxy : g.x ≠ g.y := hg.1.2.1
  have i1 : u ∈ Icc 0 s₁ := ⟨hu0.le, hs.le⟩
  have i2 : v ∈ Icc 0 t₁ := ⟨hv0.le, ht.le⟩
  have h2 : Γ (σ₁ u) = Δ (σ₂ v) := by rw [← R.pos _ i1, ← R'.pos _ i2]; exact hc.2.2
  obtain ⟨s₀, t₀, hP⟩ := hP ⟨_, _, h2⟩
  obtain ⟨h3, h4⟩ := hP.first _ _ h2
  have j1 : s₁ ∈ Icc 0 s₁ := ⟨R.pos₁.le, le_rfl⟩
  have j2 : t₁ ∈ Icc 0 t₁ := ⟨R'.pos₁.le, le_rfl⟩
  have k1 : s₀ ≤ σ₁ s₁ := h3.trans (R.mono.monotoneOn i1 j1 hs.le)
  have k2 : t₀ ≤ σ₂ t₁ := h4.trans (R'.mono.monotoneOn i2 j2 ht.le)
  obtain ⟨-, -, u', hu', v', hv', eu, ev, huv⟩ := R.contact R' hxy k1 k2 hP.meet
  have e1 : v' = v := le_antisymm ((R'.mono.le_iff_le ⟨hv'.1.le, hv'.2⟩ i2).1 (ev ▸ h4)) (hmin _ huv)
  subst e1
  have e2 : s₀ = σ₁ u := R.proper.2.1 (by rw [hP.meet, ← ev, h2])
  obtain ⟨W, αW, a, ρS, T, a1, a2, a3⟩ := hP.one (fun s hs' => R.upΓ hs'.1 (hs'.2.trans k1)) fun s hs' => R'.upΓ hs'.1 (hs'.2.trans k2)
  rw [e2, ← ev] at a1
  exact ⟨O, Γ, Δ, σ₁, σ₂, s₁, t₁, W, αW, a, ρS, T, hO, hO1 u ⟨hu0, le_rfl⟩, a2, ⟨R, R', a1, ⟨hu0, hs⟩, hv0, ht⟩, a3⟩

namespace Cor
variable (C : Cor g k G u v Γ Δ σ₁ σ₂ s₁ t₁ W αW w a ρS) (M : Match k g G x r f A t φ α u v ρ τ)
include C M

theorem zero : W 0 = φ x := by
  obtain ⟨X, -, -, h3, h4⟩ := rim_clock C.S
  have h5 := h4 _ le_rfl
  rw [h3, Complex.ofReal_zero] at h5
  rw [h5, M.at_, C.R.pos u ⟨C.hu.1.le, C.hu.2.le⟩]

theorem zero' : W 0 = Δ (σ₂ v) := by
  rw [C.zero M, M.at_, C.R.pos u ⟨C.hu.1.le, C.hu.2.le⟩]; exact C.S.meet

/-- **The wall right after the contact**: near `x`, on the second line, and its points in the pocket are near the corner. -/
theorem near {ε : ℝ} (hε : 0 < ε) : ∃ b > t, b < 1 ∧ ContinuousOn τ (Icc t b) ∧ StrictMonoOn τ (Icc t b) ∧ ∀ q ∈ Icc t b, τ q ∈ Icc v t₁ ∧
    value (A.run q) ∈ hbc x ε ∧ value (A.run q) ∈ hbc x r ∧ A.run q = pt (value (A.run q)) ∧ φ (value (A.run q)) = Δ (σ₂ (τ q)) ∧
    ∀ z ∈ Hbar, W z = Δ (σ₂ (τ q)) → ‖z‖ < ε := by
  obtain ⟨η, hη, w1, w2, w3, w4⟩ := M.wall
  obtain ⟨-, ht2, ht3⟩ := M.time
  have htm : t ∈ Icc (t-η) (t+η) := ⟨by linarith, by linarith⟩
  have hnb : Icc (t-η) (t+η) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hτ : Tendsto τ (𝓝 t) (𝓝 v) := by have := w2.continuousAt hnb; rwa [ContinuousAt, ht3] at this
  have hval : Tendsto (fun q => value (A.run q)) (𝓝 t) (𝓝 (x:ℂ)) := by
    have h1 : Tendsto A.run (𝓝 t) (𝓝 (pt x)) := by
      have := (N17_2Window.continuous_run A).tendsto t
      rwa [ht2] at this
    exact (N1_1.continuousAt_value _).tendsto.comp h1
  have hb0 : (0:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (0:ℂ).im; simp
  have hΔ : Tendsto (fun q => Δ (σ₂ (τ q))) (𝓝 t) (𝓝 (W 0)) := by
    rw [C.zero' M]
    have h1 : ContinuousAt σ₂ v := C.R'.cont.continuousAt (Icc_mem_nhds C.hv.1 C.hv.2)
    exact (C.S.Δc.tendsto _).comp (h1.tendsto.comp hτ)
  obtain ⟨N, hN, hNb⟩ := mem_inf_principal.1 (bank_pull C.S.wedge.bank hb0 (ball_mem_nhds 0 hε)) |> fun h => mem_comap.1 h
  have hev : ∀ᶠ q in 𝓝 t, q ∈ Icc (t-η) (t+η) ∧ τ q < t₁ ∧ value (A.run q) ∈ ball (x:ℂ) ε ∧ Δ (σ₂ (τ q)) ∈ N :=
    (eventually_mem_set.2 hnb).and ((hτ.eventually_lt_const C.hv.2).and ((hval.eventually (ball_mem_nhds _ hε)).and (hΔ.eventually_mem hN)))
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.1 hev
  have hsub : ∀ q ∈ Icc t (t + d/2), q ∈ Icc (t-η) (t+η) ∧ τ q < t₁ ∧ value (A.run q) ∈ ball (x:ℂ) ε ∧ Δ (σ₂ (τ q)) ∈ N := fun q hq => hdb (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
  have hs' : Icc t (t + d/2) ⊆ Icc (t-η) (t+η) := fun q hq => (hsub q hq).1
  refine ⟨t + d/2, by linarith, (w1 (hs' ⟨by linarith, le_rfl⟩)).2, w2.mono hs', w3.mono hs', fun q hq => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hsub q hq
  obtain ⟨b1, ⟨z, hz, ez⟩, b3⟩ := w4 q a1
  have ev : value (A.run q) = z := by rw [← ez]; rfl
  have hv1 : v ≤ τ q := by rw [← ht3]; exact w3.monotoneOn htm a1 hq.1
  refine ⟨⟨hv1, a2.le⟩, ⟨by rw [ev]; exact hz.1, by rw [← dist_eq_norm]; exact a3⟩, by rw [ev]; exact hz, by rw [ev]; exact ez.symm, ?_, fun z' hz' e => ?_⟩
  · rw [b3, C.R'.pos _ ⟨b1.1.le, a2.le⟩]
  · exact mem_ball_zero_iff.1 (hNb (show W z' ∈ N by rw [e]; exact a4) hz')

/-- **A half disc at the corner is seen near `x`.** -/
theorem slt {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) : ∃ (R : ℝ) (Ψ : ℂ → ℂ), Slt Ψ R ∧ Ψ ((0:ℝ):ℂ) = x ∧
    ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ R → Ψ z ∈ hbc x ε ∧ φ (Ψ z) = W z := by
  obtain ⟨b1, b2, b3, b4⟩ := M.bank
  have hr := M.pos
  have hcr : ContinuousAt ρ x := b2.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.1 (hcr.eventually_lt_const (show ρ x < s₁ by rw [b1]; exact C.hu.2))
  set e := min ε d with he
  have he0 : 0 < e := lt_min hε hd
  have he1 : e ≤ ε := min_le_left _ _
  have hI : ∀ y ∈ Ioo (x-e) (x+e), y ∈ Ioo (x-r) (x+r) ∧ ρ y ∈ Ioo 0 s₁ ∧ φ y = Γ (σ₁ (ρ y)) := fun y hy => by
    have h1 : y ∈ Ioo (x-r) (x+r) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : ρ y < s₁ := hdb (by rw [Real.dist_eq]; exact (abs_Ioo.2 hy).trans_le (min_le_right _ _))
    refine ⟨h1, ⟨(b4 y h1).1.1, h2⟩, ?_⟩
    rw [(b4 y h1).2, C.R.pos _ ⟨(b4 y h1).1.1.le, h2.le⟩]
  have hsub : hbc x e ⊆ hbc x r := hb_hbc_mono (he1.trans hεr)
  obtain ⟨X, x1, x2, x3, x4⟩ := rim_clock C.S
  -- the left bank in the coordinate of the pocket
  set y₁ := x - e/2 with hy₁
  have hy1x : y₁ < x := by linarith
  have hJ : Icc y₁ x ⊆ Ioo (x-e) (x+e) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hge : ∀ y ∈ Icc y₁ x, u ≤ ρ y := fun y hy => by
    rw [← b1]; exact b3.antitoneOn (hI y (hJ hy)).1 (hI x (hJ ⟨hy1x.le, le_rfl⟩)).1 hy.2
  have hmu : u ∈ Icc 0 s₁ := ⟨C.hu.1.le, C.hu.2.le⟩
  have hm : ∀ y ∈ Icc y₁ x, ρ y ∈ Icc 0 s₁ := fun y hy => Ioo_subset_Icc_self (hI y (hJ hy)).2.1
  have hσ : ∀ y ∈ Icc y₁ x, σ₁ (ρ y) ∈ Ici (σ₁ u) := fun y hy => C.R.mono.monotoneOn hmu (hm y hy) (hge y hy)
  have hYc : ContinuousOn (fun y => X (σ₁ (ρ y))) (Icc y₁ x) :=
    x2.comp (C.R.cont.comp (b2.mono fun y hy => (hI y (hJ hy)).1) hm) hσ
  have hYx : X (σ₁ (ρ x)) = 0 := by rw [b1, x3]
  have hY1 : X (σ₁ (ρ y₁)) < 0 := by
    have h1 : u < ρ y₁ := by rw [← b1]; exact b3 (hI y₁ (hJ ⟨le_rfl, hy1x.le⟩)).1 (hI x (hJ ⟨hy1x.le, le_rfl⟩)).1 hy1x
    rw [← x3]; exact x1 self_mem_Ici (hσ y₁ ⟨le_rfl, hy1x.le⟩) (C.R.mono hmu (hm y₁ ⟨le_rfl, hy1x.le⟩) h1)
  suffices H : (∀ s ∈ Ioo (-(-X (σ₁ (ρ y₁)))) 0, ∃ y ∈ Ioo (x-e) x, W ((s:ℝ):ℂ) = φ ((y:ℝ):ℂ)) ∧
      (∀ y ∈ Ioo (x-e) (x+e), ∀ z ∈ H, W z ≠ φ ((y:ℝ):ℂ)) ∧ ∀ ε' > 0, ∃ z ∈ H, ‖z‖ < ε' ∧ ∃ w ∈ hbc x ε', W z = φ w by
    obtain ⟨R, Ψ, h1, h2, h3⟩ := exists_slt C.S.wedge.bank he0 (by linarith) (M.cont.mono hsub) (M.inj.mono hsub)
      (M.diff.mono (hb_pts_mono (he1.trans hεr))) (C.zero M) H.1 H.2.1 H.2.2
    exact ⟨R, Ψ, h1, h2, fun z hz hz' => ⟨hb_hbc_mono he1 (h3 z hz hz').1, (h3 z hz hz').2⟩⟩
  refine ⟨fun s hs => ?_, fun y hy z hz e' => ?_, fun ε' hε' => ?_⟩
  · obtain ⟨y, hy, e'⟩ := intermediate_value_Ioo hy1x.le hYc (show s ∈ Ioo (X (σ₁ (ρ y₁))) (X (σ₁ (ρ x))) by
      rw [hYx]; exact ⟨by linarith [hs.1], hs.2⟩)
    have hy' : y ∈ Icc y₁ x := Ioo_subset_Icc_self hy
    refine ⟨y, ⟨(hJ hy').1, hy.2⟩, ?_⟩
    rw [(hI y (hJ hy')).2.2, ← x4 _ (hσ y hy')]
    exact congrArg (fun q : ℝ => W q) e'.symm
  · exact C.S.wedge.avoid z hz _ (e'.trans (hI y hy).2.2)
  · obtain ⟨b, hb, -, c1, c2, c3⟩ := C.near M hε'
    have m1 : t ∈ Icc t b := ⟨le_rfl, hb.le⟩
    have m2 : b ∈ Icc t b := ⟨hb.le, le_rfl⟩
    have hvm : v ∈ Icc 0 t₁ := ⟨C.hv.1.le, C.hv.2.le⟩
    have hmt : MapsTo τ (Icc t b) (Icc 0 t₁) := fun q hq => ⟨hvm.1.trans (c3 q hq).1.1, (c3 q hq).1.2⟩
    have htv : τ t = v := M.time.2.2
    have h4 : σ₂ v < σ₂ (τ b) := C.R'.mono hvm (hmt m2) (by rw [← htv]; exact c2 m1 m2 hb)
    obtain ⟨t', ht', z, hz, e'⟩ := strand_thin C.S le_rfl h4
    obtain ⟨q, hq, eq⟩ := intermediate_value_Icc hb.le (C.R'.cont.comp c1 hmt) (show t' ∈ Icc _ _ by
      simp only [Function.comp, htv]; exact ht')
    have eq' : σ₂ (τ q) = t' := eq
    obtain ⟨-, d2, -, -, d5, d6⟩ := c3 q hq
    rw [eq'] at d5 d6
    exact ⟨z, hz, d6 z (up_bar hz) e', _, d2, e'.trans d5.symm⟩

end Cor

end IGBlueprint.Lib.N72_4Fin.Mg
