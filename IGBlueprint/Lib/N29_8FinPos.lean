import IGBlueprint.Lib.N29_8FinTip
import IGBlueprint.Lib.N29_8FinEdge
import IGBlueprint.Lib.N29_7FinLoc

/-!
# Node 29.8: the new banks of a crossed lens in the chart of the second ray

`Cross`: a half path in the chart of a lens which is a stretch of the tip line of a plane ray. The
hydrodynamic chart of the half path and the chart of the ray differ by a conformal map which extends across
the interval between the edges. `Cross.right`, `Cross.left`: the points on the right (left) of the driver
are on the bank after (before) the tip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_4Fin

/-- A half path in the chart of a lens which follows the tip line of a plane ray. -/
structure Cross (e : PlaneRay) (l : Lens) (X : HalfPath) (κ : ℝ≥0 → ℝ) : Prop where
  fine : Fine e
  val : X.valid
  inj : Function.Injective X.η
  diff : DifferentiableOn ℂ l.liftMap H
  cont : ContinuousOn l.liftMap (closure H \ {0})
  injL : InjOn l.liftMap (closure H \ {0})
  pair : PairLift (closure H \ {0}) l.liftMap l.turn
  mono : StrictMonoOn κ (Ioi 0)
  on : ∀ u, 0 < u → l.liftMap (X.η u) = e.tipLog (κ u)
  ext : ∀ s, 0 < s → ∀ z ∈ H \ Kf X s, cexp (l.liftMap z) ∈ e.exterior (κ s)
  sep : ∀ z ∈ H, ∀ c : ℝ, ∀ k : ℤ, k ≠ 0 → l.liftMap z ≠ e.tipLog c + 2 * π * k * I
  start : Tendsto (fun z => (l.liftMap z).re) (𝓝[H] 0) atBot ∨
    ∃ τ, (∀ u, 0 < u → τ < κ u) ∧ Tendsto l.liftMap (𝓝[H] 0) (𝓝 (e.tipLog τ))
  up : ∀ s s', 0 < s → s < s' → X.η s ∈ H → X.η s' ∈ H → ∃ R : ℝ → ℝ, ContinuousOn R (Icc 0 (s : ℝ)) ∧
    (∀ u ∈ Icc 0 (s : ℝ), ArgOf (R u) (X.η s' - X.η u.toNNReal)) ∧ R 0 = (X.η s' - X.η 0).arg ∧
    arc e (κ s) (κ s') = R s + l.turn (X.η s) (X.η s')

variable {e : PlaneRay} {l : Lens} {X : HalfPath} {κ : ℝ≥0 → ℝ} {s : ℝ≥0}

theorem pt_cl {q : ℂ} (hq : q ∈ closure D) : pt q ∈ closure disc :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨q, hq, rfl⟩

theorem exterior_track {z : ℂ} (hz : z ∈ H \ Kf X s) : z ∉ X.track s := fun h =>
  hz.2 ⟨hz.1, Or.inl (subset_closure h)⟩

theorem H_sub_dom {z : ℂ} (hz : z ∈ H) : z ∈ closure H \ {0} :=
  ⟨subset_closure hz, fun h => by rw [h] at hz; exact absurd (show 0 < (0 : ℂ).im from hz) (by simp)⟩

/-- The lifted map in the hydrodynamic chart. -/
def gl (l : Lens) (X : HalfPath) (s : ℝ≥0) (y : ℂ) : ℂ := l.liftMap (Fi X s y)

theorem gl_diff (h : Cross e l X κ) (s : ℝ≥0) : DifferentiableOn ℂ (gl l X s) H :=
  h.diff.comp (Fi_conf h.val s).1 fun _ hz => ((Fi_conf h.val s).2.mapsTo hz).1

theorem gl_inj (h : Cross e l X κ) (s : ℝ≥0) : InjOn (gl l X s) H := fun _ hy _ hz hyz =>
  (Fi_conf h.val s).2.injOn hy hz (h.injL (H_sub_dom ((Fi_conf h.val s).2.mapsTo hy).1)
    (H_sub_dom ((Fi_conf h.val s).2.mapsTo hz).1) hyz)

theorem gl_ext (h : Cross e l X κ) (hs : 0 < s) {y : ℂ} (hy : y ∈ H) :
    cexp (gl l X s y) ∈ e.exterior (κ s) :=
  h.ext s hs _ ((Fi_conf h.val s).2.mapsTo hy)

theorem kappa_le (h : Cross e l X κ) {u : ℝ≥0} (hu : 0 < u) (hus : u ≤ s) : κ u ≤ κ s :=
  h.mono.monotoneOn hu (hu.trans_le hus) hus

/-- The lifted map at a point which goes to a positive time of the path. -/
theorem gl_lim (h : Cross e l X κ) {x : ℝ} {u : ℝ≥0} (hu : 0 < u) (hx : Fi X s x = X.η u) :
    Tendsto (gl l X s) (𝓝[H] (x : ℂ)) (𝓝 (e.tipLog (κ u))) := by
  have h0 : X.η u ∈ closure H \ {0} := ⟨H_mem_closure (h.val.2.2.1 u), fun h0 => hu.ne' (h.inj (by
    rw [h.val.2.1]; exact h0))⟩
  have h1 := h.cont _ h0
  rw [ContinuousWithinAt, h.on u hu] at h1
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · rw [← hx]; exact Fi_lim h.val s x
  · filter_upwards [self_mem_nhdsWithin] with y hy using H_sub_dom ((Fi_conf h.val s).2.mapsTo hy).1

/-- The lifted map at a point between the edges. -/
theorem gl_bank (h : Cross e l X κ) (hs : 0 < s) {x : ℝ} (hx : Fi X s x ∈ X.track s) :
    Tendsto (fun y => (gl l X s y).re) (𝓝[H] (x : ℂ)) atBot ∨
      ∃ c ≤ κ s, Tendsto (gl l X s) (𝓝[H] (x : ℂ)) (𝓝 (e.tipLog c)) := by
  obtain ⟨u, hu, hxu⟩ := hx
  rcases eq_or_lt_of_le (zero_le (a := u)) with h0 | h0
  · have h1 : Tendsto (Fi X s) (𝓝[H] (x : ℂ)) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Fi_lim h.val s x
        rwa [← hxu, ← h0, h.val.2.1] at this
      · filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf h.val s).2.mapsTo hy).1
    rcases h.start with h2 | ⟨τ, hτ, h2⟩
    · exact Or.inl (h2.comp h1)
    · exact Or.inr ⟨τ, (hτ s hs).le, h2.comp h1⟩
  · exact Or.inr ⟨κ u, kappa_le h h0 hu.2, gl_lim h h0 hxu.symm⟩

theorem gl_exp (h : Cross e l X κ) (hs : 0 < s) {x : ℝ} (hx : Fi X s x ∈ X.track s) :
    ∃ a ∈ e.trace (κ s), Tendsto (fun y => cexp (gl l X s y)) (𝓝[H] (x : ℂ)) (𝓝 a) := by
  rcases gl_bank h hs hx with h1 | ⟨c, hc, h1⟩
  · refine ⟨0, mem_insert _ _, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    exact Real.tendsto_exp_atBot.comp h1
  · refine ⟨e.η c, mem_insert_of_mem _ ⟨c, hc, rfl⟩, ?_⟩
    rw [← h.fine.exp c]
    exact (Complex.continuous_exp.tendsto _).comp h1

/-- The value of the cover map at a real limit point. -/
theorem psi_lim (h : Fine e) {t : ℝ} {ζ g : ℂ → ℂ} {F : Filter ℂ} [F.NeBot] (hF : ∀ᶠ y in F, ζ y ∈ H ∧ Psi e t (ζ y) = g y)
    {θ : ℝ} (hz : Tendsto ζ F (𝓝 (θ : ℂ))) {G : ℂ} (hg : Tendsto g F (𝓝 G)) :
    Vis e t (θ : ℂ) ∧ Psi e t (θ : ℂ) = G := by
  have hz' : Tendsto ζ F (𝓝[{z : ℂ | 0 ≤ z.im}] (θ : ℂ)) := tendsto_nhdsWithin_iff.2
    ⟨hz, hF.mono fun y hy => le_of_lt (show 0 < (ζ y).im from hy.1)⟩
  have h1 : Tendsto (fun y => e.inv t (pt (cexp (I * ζ y)))) F (𝓝 (e.inv t (pt (cexp (I * (θ : ℂ)))))) := by
    have h2 := ((gen_disk h.gen t).1.2 (pt (cexp (I * (θ : ℂ)))) (pt_cl (exp_mem_cl (by simp)))).tendsto
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto _).comp ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _ |>.comp hz)
    · filter_upwards [hF] with y hy using subset_closure ⟨_, exp_mem_D hy.1, rfl⟩
  have h3 : Tendsto (fun y => e.inv t (pt (cexp (I * ζ y)))) F (𝓝 (pt (cexp G))) := by
    refine Tendsto.congr' ?_ ((OnePoint.continuous_coe.tendsto _).comp ((Complex.continuous_exp.tendsto G).comp hg))
    filter_upwards [hF] with y hy
    show pt (cexp (g y)) = _
    rw [inv_exp h.gen (vis_of_pos h.gen t hy.1), hy.2]
  have h4 := tendsto_nhds_unique h1 h3
  have hv : Vis e t (θ : ℂ) := ⟨by simp, by
    rw [h4]; exact fun h5 => Complex.exp_ne_zero G (OnePoint.coe_injective h5)⟩
  refine ⟨hv, tendsto_nhds_unique (f := fun y => Psi e t (ζ y)) (l := F) ((Psi_cont h.gen hv).tendsto.comp hz') ?_⟩
  exact hg.congr' (hF.mono fun y hy => hy.2.symm)

/-- **No interval between the edges goes to the real line.** -/
theorem no_real (ha : X.valid) (hi : Function.Injective X.η) {W : ℝ≥0 → ℝ} (hW : X.driven W) {p q : ℝ} (hpq : p < q)
    (hsub : Ioo p q ⊆ Ioo (X.edge .left s) (X.edge .right s)) : ∃ x ∈ Ioo p q, Fi X s x ∈ H := by
  by_contra hcon
  push Not at hcon
  have htr : ∀ x ∈ Ioo p q, Fi X s x ∈ X.track s := fun x hx => Fi_mid ha hi hW (hsub hx)
  have him : ∀ x ∈ Ioo p q, (Fi X s x).im = 0 := fun x hx => by
    obtain ⟨u, -, hu⟩ := htr x hx
    refine le_antisymm (not_lt.1 (hcon x hx)) ?_
    rw [← hu]; exact ha.2.2.1 u
  obtain ⟨r, hr⟩ := exists_edge (Fi_nearId ha s).diff (fun y hy => ((Fi_conf ha s).2.mapsTo hy).1)
    (Fi_nearId ha s).inj (a := p) (b := q) fun x hx => by
      have := (Complex.continuous_im.tendsto _).comp (Fi_lim ha s x)
      rwa [him x hx] at this
  have hrF : ∀ x ∈ Ioo p q, Fi X s x = r x := fun x hx => by
    have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
    exact tendsto_nhds_unique (Fi_lim ha s x) (hr.lim x hx)
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ : ∃ x₁ ∈ Ioo p q, ∃ x₂ ∈ Ioo p q, x₁ < x₂ := by
    obtain ⟨x₁, h1⟩ := exists_between hpq
    obtain ⟨x₂, h2⟩ := exists_between h1.2
    exact ⟨x₁, h1, x₂, ⟨h1.1.trans h2.1, h2.2⟩, h2.1⟩
  have hIcc : Icc x₁ x₂ ⊆ Ioo p q := fun x hx => ⟨hx₁.1.trans_le hx.1, hx.2.trans_lt hx₂.2⟩
  choose! u hu hue using htr
  let η' : Icc (0 : ℝ≥0) s → ℂ := fun v => X.η v
  have hemb : IsClosedEmbedding η' :=
    (ha.1.comp continuous_subtype_val).isClosedEmbedding fun v w h => Subtype.ext (hi h)
  let φ : Icc x₁ x₂ → Icc (0 : ℝ≥0) s := fun x => ⟨u x, hu x (hIcc x.2)⟩
  have hφ : Continuous φ := by
    rw [hemb.isEmbedding.continuous_iff]
    have h1 : η' ∘ φ = fun x : Icc x₁ x₂ => ((r x : ℝ) : ℂ) := by
      funext x
      show X.η (u x) = _
      rw [hue x (hIcc x.2), hrF x (hIcc x.2)]
    rw [h1]
    exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.1 (hr.cont.mono hIcc))
  have hconn : IsPreconnected (range fun x => (φ x : ℝ≥0)) := by
    have : PreconnectedSpace (Icc x₁ x₂) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    exact isPreconnected_range (continuous_subtype_val.comp hφ)
  have hne : u x₁ ≠ u x₂ := fun h => by
    have h1 := hue x₁ hx₁
    rw [h, hue x₂ hx₂, hrF x₁ hx₁, hrF x₂ hx₂] at h1
    exact h12.ne' (hr.mono.injOn hx₂ hx₁ (Complex.ofReal_injective h1))
  have hreal : ∀ v ∈ uIcc (u x₁) (u x₂), X.η v ∉ H := fun v hv => by
    have h1 : v ∈ range fun x => (φ x : ℝ≥0) := by
      refine hconn.ordConnected.uIcc_subset ?_ ?_ hv
      · exact ⟨⟨x₁, left_mem_Icc.2 h12.le⟩, rfl⟩
      · exact ⟨⟨x₂, right_mem_Icc.2 h12.le⟩, rfl⟩
    obtain ⟨x, rfl⟩ := h1
    show X.η (u x) ∉ H
    rw [hue x (hIcc x.2)]; exact hcon x (hIcc x.2)
  have hlt : min (u x₁) (u x₂) < max (u x₁) (u x₂) := min_lt_max.2 hne
  obtain ⟨v, hvH, hv⟩ := ha.2.2.2.2.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
  exact hreal v (Ioo_subset_Icc_self hv) hvH

end IGBlueprint.Lib.N29_8Fin
