import IGBlueprint.Lib.N72_8FinRidHul
import IGBlueprint.Lib.N72_8FinRidMap
import IGBlueprint.Lib.N72_8FinRidRes

/-!
# Node 72.8, `Goi.TwinStep`: two rides at the end of a common past

`Link`: two strands `X`, `Y` which run before the times `s₁`, `μ s₁` along one path, seen through a conformal map `Ψ` between their planes; the hulls agree near the tips. It is
`exists_link` for two rides of two curves with one past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N72_8Fin.Goi (Ride)

/-- At the time `s` the rest of the strand is a sample in `C`. -/
def Good (C : Set Sample) (k : ℝ) (v : Word) (X : Stage) (h : HField) (s : ℝ≥0) : Prop :=
  Rst X (later X v s) s ∧ (X.reword v s, (X.liftedFuture s, X.active k h s)) ∈ C

/-- **Two strands with a common past** near the times `s₁` and `μ s₁`. -/
structure Link (C : Set Sample) (k : ℝ) (v w : Word) (X Y : Stage) (h₁ h₂ : HField) (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (s₀ s₁ δ : ℝ) (μ : ℝ → ℝ) : Prop where
  rX : Reg v X
  rY : Reg w Y
  lowX : 0 < s₀
  lt : s₀ < s₁
  highX : ENNReal.ofReal s₁ < X.life
  lowY : 0 < μ s₀
  highY : ENNReal.ofReal (μ s₁) < Y.life
  goodX : ∀ᵐ s : ℝ, s ∈ Ioo s₀ s₁ → Good C k v X h₁ s.toNNReal
  goodY : ∀ᵐ s : ℝ, s ∈ Ioo (μ s₀) (μ s₁) → Good C k w Y h₂ s.toNNReal
  pos : 0 < δ
  up : ball (tr X s₁) δ ⊆ H
  diff : DifferentiableOn ℂ Ψ (ball (tr X s₁) δ)
  inj : InjOn Ψ (ball (tr X s₁) δ)
  maps : MapsTo Ψ (ball (tr X s₁) δ) H
  lift : Lift (ball (tr X s₁) δ) Ψ α
  fld : restrictField (win (ball (tr X s₁) δ)) h₁ = coordField (win (ball (tr X s₁) δ)) Ψ α (chi k) h₂
  cont : ContinuousOn μ (Icc s₀ s₁)
  mono : StrictMonoOn μ (Icc s₀ s₁)
  run : ∀ s ∈ Icc s₀ s₁, tr X s ∈ ball (tr X s₁) δ ∧ tr Y (μ s) = Ψ (tr X s)
  hulls : ∀ s ∈ Icc s₀ s₁, ∀ z ∈ ball (tr X s₁) δ, (z ∈ hul X s.toNNReal ↔ Ψ z ∈ hul Y (μ s).toNNReal)
  grow : ∀ s ∈ Icc s₀ s₁, ∀ s' ∈ Icc s₀ s₁, s ≤ s' → ∀ z ∈ hul Y (μ s').toNNReal, z ∉ hul Y (μ s).toNNReal → ∃ q ∈ Ioc s s', z = tr Y (μ q)

theorem exists_ae {P : ℝ → Prop} {a b c d : ℝ} (h : ∀ᵐ s : ℝ, s ∈ Ioo a b → P s) (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) : ∃ s ∈ Ioo c d, P s := by
  by_contra hn
  push Not at hn
  have h1 : volume (Ioo c d) = 0 := measure_mono_null (t := {s | ¬ (s ∈ Ioo a b → P s)}) (fun s hs hP => hn s hs (hP ⟨hac.trans_lt hs.1, hs.2.trans_le hdb⟩)) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1; linarith

theorem tr_cont {v : Word} {X : Stage} (hX : Reg v X) : Continuous (tr X) := hX.cont.comp continuous_real_toNNReal

/-- The strand is injective on real times. -/
theorem tr_inj {v : Word} {X : Stage} (hX : Reg v X) {a b : ℝ} (ha : 0 ≤ a) (hb : ENNReal.ofReal b < X.life) : InjOn (tr X) (Icc a b) := fun s hs s' hs' e => by
  have h1 : ∀ o ∈ Icc a b, ((o.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun o ho => ((ENNReal.ofReal_le_ofReal ho.2).trans_lt hb).le
  exact (Real.toNNReal_eq_toNNReal_iff (ha.trans hs.1) (ha.trans hs'.1)).1 (hX.inj (h1 s hs) (h1 s' hs') e)

variable {C : Set Sample} {k θ : ℝ} {W : Window} {g : Fld W} {A B : Curve} {t t' : ℝ} {v w : Word} {X Y : Stage} {h₁ h₂ : HField} {φ₁ φ₂ : ℂ → ℂ} {a₁ a₂ : ℂ → ℝ}
  {s₁ s₂ ρ₁ ρ₂ ε₁ ε₂ : ℝ} {κ₁ κ₂ : ℝ → ℝ}

/-- The two clocks before the tip. -/
theorem exists_mu (r₁ : Ride C k θ g A t v X h₁ φ₁ a₁ s₁ ρ₁ ε₁ κ₁) (r₂ : Ride C k θ g B t' w Y h₂ φ₂ a₂ s₂ ρ₂ ε₂ κ₂) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : A.part 0 t = B.part 0 t') {δ : ℝ} (hδ : 0 < δ) {Ψ : ℂ → ℂ} (hi : InjOn Ψ (ball (tr X s₁) δ)) (hc : ContinuousOn Ψ (ball (tr X s₁) δ))
    (hm : MapsTo Ψ (ball (tr X s₁) δ) (ball (tr Y s₂) ρ₂)) (he : ∀ z ∈ ball (tr X s₁) δ, φ₂ (Ψ z) = φ₁ z) (hp : Ψ (tr X s₁) = tr Y s₂) :
    ∃ a ∈ Ioo (s₁ - ε₁) s₁, ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc a s₁) ∧ StrictMonoOn μ (Icc a s₁) ∧ μ s₁ = s₂ ∧
      ∀ s ∈ Icc a s₁, μ s ∈ Icc (s₂ - ε₂) s₂ ∧ tr X s ∈ ball (tr X s₁) δ ∧ tr Y (μ s) = Ψ (tr X s) := by
  have hε₁ := r₁.eps
  have hε₂ := r₂.eps
  have m1 : s₁ ∈ Icc (s₁ - ε₁) (s₁ + ε₁) := ⟨by linarith, by linarith⟩
  have m2 : s₂ ∈ Icc (s₂ - ε₂) (s₂ + ε₂) := ⟨by linarith, by linarith⟩
  have m3 : s₂ - ε₂ ∈ Icc (s₂ - ε₂) (s₂ + ε₂) := ⟨le_rfl, by linarith⟩
  have himg := N59_1Fin.arc_image le_rfl ht.1.le ht.2.le le_rfl ht'.1.le ht'.2.le h
  have hAB : A.run t = B.run t' := (N59_1Fin.arc_run h).2
  set v₀ := κ₂ (s₂ - ε₂) with hv₀
  have hv0 : 0 < v₀ := (r₂.mem m3).1
  have hv1 : v₀ < t' := by rw [← r₂.at_]; exact r₂.mono m3 m2 (by linarith)
  -- the end is not in the far past
  have hK : IsClosed (B.run '' Icc 0 v₀) := (isCompact_Icc.image (N17_2Window.continuous_run B)).isClosed
  have hoff : A.run (κ₁ s₁) ∉ B.run '' Icc 0 v₀ := by
    rintro ⟨u, hu, e⟩
    rw [r₁.at_, hAB] at e
    have := hB ⟨hu.1, hu.2.trans (hv1.le.trans ht'.2.le)⟩ (Ioo_subset_Icc_self ht') e
    rw [this] at hu; exact absurd hu.2 (not_le.2 hv1)
  have c1 : ContinuousAt κ₁ s₁ := r₁.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have c2 : ContinuousAt (fun s => A.run (κ₁ s)) s₁ := (N17_2Window.continuous_run A).continuousAt.comp c1
  have e1 : ∀ᶠ s in 𝓝 s₁, A.run (κ₁ s) ∉ B.run '' Icc 0 v₀ ∧ tr X s ∈ ball (tr X s₁) δ :=
    (c2.eventually (hK.isOpen_compl.mem_nhds hoff)).and ((tr_cont r₁.reg).continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  obtain ⟨d, hd, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set a := s₁ - min ε₁ d / 2 with ha
  have hmin : 0 < min ε₁ d := lt_min hε₁ hd
  have ha1 : a ∈ Ioo (s₁ - ε₁) s₁ := ⟨by linarith [min_le_left ε₁ d], by linarith⟩
  have e3 : ∀ s ∈ Icc a s₁, A.run (κ₁ s) ∉ B.run '' Icc 0 v₀ ∧ tr X s ∈ ball (tr X s₁) δ := fun s hs =>
    e2 s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1, min_le_right ε₁ d], by linarith [hs.2]⟩)
  have hI : Icc a s₁ ⊆ Icc (s₁ - ε₁) (s₁ + ε₁) := Icc_subset_Icc ha1.1.le (by linarith)
  have hJ : Icc (s₂ - ε₂) s₂ ⊆ Icc (s₂ - ε₂) (s₂ + ε₂) := Icc_subset_Icc le_rfl (by linarith)
  have hmem : ∀ s ∈ Icc a s₁, Ψ (tr X s) ∈ tr Y '' Icc (s₂ - ε₂) s₂ := fun s hs => by
    have h1 : A.run (κ₁ s) ∈ B.run '' Icc 0 t' := by
      rw [← himg]
      exact mem_image_of_mem _ ⟨(r₁.mem (hI hs)).1.le, by rw [← r₁.at_]; exact r₁.mono.monotoneOn (hI hs) m1 hs.2⟩
    obtain ⟨u, hu, e⟩ := h1
    have h2 : v₀ < u := by
      by_contra hn
      exact (e3 s hs).1 ⟨u, ⟨hu.1, not_lt.1 hn⟩, e⟩
    obtain ⟨o, ho, h3⟩ := intermediate_value_Icc (by linarith : s₂ - ε₂ ≤ s₂) (r₂.cont.mono hJ) (show u ∈ Icc (κ₂ (s₂ - ε₂)) (κ₂ s₂) from ⟨h2.le, by rw [r₂.at_]; exact hu.2⟩)
    obtain ⟨h4, h5⟩ := r₂.run o (hJ ho)
    refine ⟨o, ho, r₂.inj h4 (hm (e3 s hs).2) ?_⟩
    rw [he _ (e3 s hs).2]
    refine OnePoint.coe_injective (?_ : pt _ = pt _)
    rw [← h5, h3, e]; exact (r₁.run s (hI hs)).2
  have h0a : 0 ≤ a := by linarith [r₁.low, ha1.1]
  have hX₁ : ENNReal.ofReal s₁ < X.life := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r₁.high
  have hY₁ : ENNReal.ofReal s₂ < Y.life := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r₂.high
  obtain ⟨μ, k1, k2, k3, k4⟩ := exists_clock_on ha1.2.le (tr_cont r₂.reg).continuousOn (tr_inj r₂.reg (by linarith [r₂.low]) hY₁) (γ := fun s => Ψ (tr X s))
    (hc.comp (tr_cont r₁.reg).continuousOn fun s hs => (e3 s hs).2) (fun s hs s' hs' e => tr_inj r₁.reg h0a hX₁ hs hs' (hi (e3 s hs).2 (e3 s' hs').2 e)) hmem hp.symm
  exact ⟨a, ha1, μ, k1, k2, k3, fun s hs => ⟨(k4 s hs).1, (e3 s hs).2, (k4 s hs).2⟩⟩

/-- **Two rides at the end of a common past are linked.** -/
theorem exists_link (r₁ : Ride C k θ g A t v X h₁ φ₁ a₁ s₁ ρ₁ ε₁ κ₁) (r₂ : Ride C k θ g B t' w Y h₂ φ₂ a₂ s₂ ρ₂ ε₂ κ₂) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : A.part 0 t = B.part 0 t') : ∃ (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (s₀ δ : ℝ) (μ : ℝ → ℝ), Link C k v w X Y h₁ h₂ Ψ α s₀ s₁ δ μ ∧ μ s₁ = s₂ ∧ δ ≤ ρ₁ ∧ s₁ - ε₁ < s₀ ∧ s₂ - ε₂ < μ s₀ ∧
      ∀ z ∈ ball (tr X s₁) δ, Ψ z ∈ ball (tr Y s₂) ρ₂ ∧ φ₂ (Ψ z) = φ₁ z := by
  have hε₁ := r₁.eps
  have hε₂ := r₂.eps
  have m1 : s₁ ∈ Icc (s₁ - ε₁) (s₁ + ε₁) := ⟨by linarith, by linarith⟩
  have m2 : s₂ ∈ Icc (s₂ - ε₂) (s₂ + ε₂) := ⟨by linarith, by linarith⟩
  have hAB : A.run t = B.run t' := (N59_1Fin.arc_run h).2
  have hp : φ₁ (tr X s₁) = φ₂ (tr Y s₂) := by
    refine OnePoint.coe_injective (?_ : pt _ = pt _)
    have e1 := (r₁.run s₁ m1).2
    have e2 := (r₂.run s₂ m2).2
    rw [r₁.at_] at e1; rw [r₂.at_] at e2
    exact e1.symm.trans (hAB.trans e2)
  obtain ⟨δ₀, hδ₀, hδρ, Ψ, α, hd, hi, hm, he, hp0, hl, hf⟩ := exists_map r₁.rad r₂.rad r₁.up r₂.up r₁.diff r₂.diff r₁.inj r₂.inj r₁.maps r₂.maps r₁.lift r₂.lift r₁.fld r₂.fld hp
  obtain ⟨a, ha, μ, k1, k2, k3, k4⟩ := exists_mu r₁ r₂ hB ht ht' h hδ₀ hi hd.continuousOn hm he hp0
  have h0a : 0 < a := by linarith [r₁.low, ha.1]
  have hX₁ : ENNReal.ofReal s₁ < X.life := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r₁.high
  have hY₁ : ENNReal.ofReal s₂ < Y.life := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r₂.high
  have mb : s₁ ∈ Icc a s₁ := ⟨ha.2.le, le_rfl⟩
  have hY0 : 0 < s₂ - ε₂ := by linarith [r₂.low]
  have tn : ∀ q : ℝ≥0, tr X q = X.η q := fun q => by show X.η (q : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have tn' : ∀ q : ℝ≥0, tr Y q = Y.η q := fun q => by show Y.η (q : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have lX : ∀ s ∈ Icc a s₁, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := fun s hs => (ENNReal.ofReal_le_ofReal hs.2).trans_lt hX₁
  have lY : ∀ s ≤ s₂, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < Y.life := fun s hs => (ENNReal.ofReal_le_ofReal hs).trans_lt hY₁
  have uX : ∀ s ∈ Icc a s₁, tr X s ∈ H := fun s hs => r₁.up (ball_subset_ball hδρ (k4 s hs).2.1)
  have uY : ∀ s ∈ Icc (s₂ - ε₂) s₂, tr Y s ∈ H := fun s hs => r₂.up (r₂.run s ⟨hs.1, by linarith [hs.2]⟩).1
  -- good times
  obtain ⟨r₀, hr₀, R₀⟩ := exists_ae (c := a) (d := s₁) r₁.good ha.2 ha.1.le (by linarith)
  have mr : r₀ ∈ Icc a s₁ := Ioo_subset_Icc_self hr₀
  have hμr : μ r₀ < s₂ := by rw [← k3]; exact k2 mr mb hr₀.2
  obtain ⟨e₀, he₀, S₀⟩ := exists_ae (c := μ r₀) (d := s₂) r₂.good hμr (k4 r₀ mr).1.1 (by linarith)
  have h0r : 0 < r₀ := h0a.trans hr₀.1
  have h0e : 0 < e₀ := hY0.trans ((k4 r₀ mr).1.1.trans_lt he₀.1)
  obtain ⟨δ₁, hδ₁, q1, q2⟩ := exists_disc R₀.1 ((Real.toNNReal_lt_toNNReal_iff (h0r.trans hr₀.2)).2 hr₀.2) (lX _ mb) (uX _ mb)
  obtain ⟨δ₂, hδ₂, q3, q4⟩ := exists_disc S₀.1 ((Real.toNNReal_lt_toNNReal_iff (h0e.trans he₀.2)).2 he₀.2) (lY _ le_rfl) (uY _ ⟨by linarith, le_rfl⟩)
  have cΨ : ContinuousAt Ψ (tr X s₁) := (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).continuousAt
  obtain ⟨δ₃, hδ₃, q5⟩ := Metric.eventually_nhds_iff_ball.1 (cΨ.eventually (isOpen_ball.mem_nhds (show Ψ (tr X s₁) ∈ ball (tr Y s₂) δ₂ by rw [show Ψ (tr X s₁) = tr Y s₂ from hp0]; exact mem_ball_self hδ₂)))
  set δ := min δ₀ (min δ₁ δ₃) with hδd
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₃)
  have b0 : ball (tr X s₁) δ ⊆ ball (tr X s₁) δ₀ := ball_subset_ball (min_le_left _ _)
  have b1 : ball (tr X s₁) δ ⊆ ball (tr X s₁) δ₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : ball (tr X s₁) δ ⊆ ball (tr X s₁) δ₃ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  -- the start
  have c3 : ContinuousWithinAt μ (Icc a s₁) s₁ := k1 _ mb
  have e1 : ∀ᶠ s in 𝓝[Icc a s₁] s₁, e₀ < μ s ∧ tr X s ∈ ball (tr X s₁) δ ∧ r₀ < s := by
    filter_upwards [c3.eventually (lt_mem_nhds (show e₀ < μ s₁ by rw [k3]; exact he₀.2)), nhdsWithin_le_nhds ((tr_cont r₁.reg).continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))),
      nhdsWithin_le_nhds (lt_mem_nhds hr₀.2)] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨d, hd0, e2⟩ := Metric.mem_nhdsWithin_iff.1 e1
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ Ioo (max a (s₁ - d)) s₁ := exists_between (max_lt ha.2 (by linarith))
  have hs0a : a < s₀ := (le_max_left _ _).trans_lt hs₀.1
  have hI : Icc s₀ s₁ ⊆ Icc a s₁ := Icc_subset_Icc hs0a.le le_rfl
  have e3 : ∀ s ∈ Icc s₀ s₁, e₀ < μ s ∧ tr X s ∈ ball (tr X s₁) δ ∧ r₀ < s := fun s hs => e2 ⟨by
    rw [Real.ball_eq_Ioo]; exact ⟨((le_max_right _ _).trans_lt hs₀.1).trans_le hs.1, by linarith [hs.2]⟩, hI hs⟩
  have m0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs₀.2.le⟩
  -- the strands are in their hulls
  have tX : ∀ q ∈ Icc a s₁, ∀ s ∈ Icc a s₁, q ≤ s → tr X q ∈ hul X s.toNNReal := fun q hq s hs hqs =>
    trace_hul r₁.reg.gen (lX s hs) (Real.toNNReal_le_toNNReal hqs) (uX q hq)
  have tY : ∀ q ∈ Icc (s₂ - ε₂) s₂, ∀ s ≤ s₂, q ≤ s → tr Y q ∈ hul Y s.toNNReal := fun q hq s hs hqs =>
    trace_hul r₂.reg.gen (lY s hs) (Real.toNNReal_le_toNNReal hqs) (uY q hq)
  have gY : ∀ s ≤ s₂, e₀ ≤ s → ∀ z ∈ hul Y s.toNNReal, z ∉ hul Y e₀.toNNReal → ∃ q ∈ Ioc e₀ s, z = tr Y q := fun s hs hes z hz hn => by
    obtain ⟨q, hq, e⟩ := hull_back S₀.1 (rst_inj r₂.reg S₀.1) (Real.toNNReal_le_toNNReal hes) (lY s hs) (fun q hq => by
      rw [← tn' q]
      exact uY q ⟨by have := Real.toNNReal_lt_iff_lt_coe h0e.le |>.1 hq.1; linarith [(k4 r₀ mr).1.1, he₀.1], (Real.le_toNNReal_iff_coe_le (h0e.le.trans hes)).1 hq.2 |>.trans hs⟩) hz hn
    exact ⟨q, ⟨(Real.toNNReal_lt_iff_lt_coe h0e.le).1 hq.1, (Real.le_toNNReal_iff_coe_le (h0e.le.trans hes)).1 hq.2⟩, by rw [e, tn' q]⟩
  have back : ∀ s ∈ Icc a s₁, ∀ s' ∈ Icc a s₁, s ≤ s' → ∀ q ∈ Icc (μ s) (μ s'), ∃ o ∈ Icc s s', μ o = q := fun s hs s' hs' hss q hq =>
    intermediate_value_Icc hss (k1.mono (Icc_subset_Icc hs.1 hs'.2)) hq
  refine ⟨Ψ, α, s₀, δ, μ, ⟨r₁.reg, r₂.reg, h0a.trans hs0a, hs₀.2, hX₁, hY0.trans_le (k4 s₀ (hI m0)).1.1, by rw [k3]; exact hY₁, ?_, ?_, hδ, (b0.trans (ball_subset_ball hδρ)).trans r₁.up,
    hd.mono b0, hi.mono b0, fun z hz => r₂.up (hm (b0 hz)), ⟨hl.1.mono b0, fun z hz => hl.2 z (b0 hz)⟩, ?_, k1.mono hI, k2.mono hI, fun s hs => ⟨(e3 s hs).2.1, (k4 s (hI hs)).2.2⟩, ?_, ?_⟩,
    k3, (min_le_left _ _).trans hδρ, ha.1.trans hs0a, ?_, fun z hz => ⟨hm (b0 hz), he z (b0 hz)⟩⟩
  · filter_upwards [r₁.good] with s hs hs'
    exact hs ⟨by linarith [hs'.1, ha.1], by linarith [hs'.2]⟩
  · filter_upwards [r₂.good] with s hs hs'
    rw [k3] at hs'
    exact hs ⟨(k4 s₀ (hI m0)).1.1.trans_lt hs'.1, by linarith [hs'.2]⟩
  · have hf' : restrictField (win (ball (tr X s₁) δ₀)) h₁ = coordField (win (ball (tr X s₁) δ₀)) Ψ α (chi k) h₂ := hf
    have := congrArg (restrictField (win (ball (tr X s₁) δ))) hf'
    rw [N21_2.restrictField_trans (ball_le b0) (ball_up ((ball_subset_ball hδρ).trans r₁.up)) h₁] at this
    rw [this]
    exact N21_2.restrictField_pullAdd (ball_le b0) (by rw [ball_pts]; exact hd) (by rw [ball_pts]; exact hi) (by rw [ball_pts]; exact fun z hz => r₂.up (hm hz))
      (by rw [ball_pts]; exact continuousOn_const.mul hl.1) h₂
  · intro s hs z hz
    have hs' := hI hs
    constructor
    · intro hz'
      obtain ⟨q, hq, e⟩ := hull_back R₀.1 (rst_inj r₁.reg R₀.1) (Real.toNNReal_le_toNNReal (e3 s hs).2.2.le) (lX s hs') (fun q hq => by
        rw [← tn q]
        exact uX q ⟨by have := Real.toNNReal_lt_iff_lt_coe h0r.le |>.1 hq.1; linarith [hr₀.1], ((Real.le_toNNReal_iff_coe_le (h0a.le.trans hs'.1)).1 hq.2).trans hs'.2⟩) hz' (disjoint_left.1 q2 (b1 hz))
      have h1 := (Real.toNNReal_lt_iff_lt_coe h0r.le).1 hq.1
      have h2 := (Real.le_toNNReal_iff_coe_le (h0a.le.trans hs'.1)).1 hq.2
      have h3 : (q : ℝ) ∈ Icc a s₁ := ⟨by linarith [hr₀.1], h2.trans hs'.2⟩
      rw [e, ← tn q, ← (k4 q h3).2.2]
      exact tY _ (k4 q h3).1 _ (k4 s hs').1.2 (k2.monotoneOn h3 hs' h2)
    · intro hz'
      obtain ⟨q, hq, e⟩ := gY _ (k4 s hs').1.2 (e3 s hs).1.le _ hz' (disjoint_left.1 q4 (q5 z (b3 hz)))
      obtain ⟨o, ho, h1⟩ := back r₀ mr s hs' (e3 s hs).2.2.le q ⟨he₀.1.le.trans hq.1.le, hq.2⟩
      have h2 : o ∈ Icc a s₁ := ⟨mr.1.trans ho.1, ho.2.trans hs'.2⟩
      rw [← h1, (k4 o h2).2.2] at e
      rw [hi (b0 hz) (k4 o h2).2.1 e]
      exact tX o h2 s hs' ho.2
  · intro s hs s' hs' hss z hz hn
    obtain ⟨q, hq, e⟩ := gY _ (k4 s' (hI hs')).1.2 (e3 s' hs').1.le z hz fun h1 => hn (hul_mono (Real.toNNReal_le_toNNReal (e3 s hs).1.le) h1)
    have h1 : μ s < q := by
      by_contra hc
      refine hn ?_
      rw [e]
      exact tY q ⟨by linarith [(k4 r₀ mr).1.1, he₀.1, hq.1], hq.2.trans (k4 s' (hI hs')).1.2⟩ _ (k4 s (hI hs)).1.2 (not_lt.1 hc)
    obtain ⟨o, ho, h2⟩ := back s (hI hs) s' (hI hs') hss q ⟨h1.le, hq.2⟩
    exact ⟨o, ⟨lt_of_le_of_ne ho.1 fun e' => h1.ne (by rw [← h2, ← e']), ho.2⟩, by rw [h2, e]⟩
  · exact ((k4 r₀ mr).1.1.trans_lt he₀.1).trans (e3 s₀ m0).1

end IGBlueprint.Lib.N72_8Fin.Rid
