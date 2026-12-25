import IGBlueprint.Lib.N29_13FinNoIn
import IGBlueprint.Lib.N29_13FinNoSelfDefs

/-!
# Node 29.13: a simple loop is not run again

`no_co_in`: at the two ends of a simple loop of a flow path the incoming strands have no common arc. `loop_shift`: if the
strands after the two ends had one, the loop could be moved along it, and then the incoming strands would have one too.
`noCoStep`: so there is no common directed arc at the two ends of a simple loop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable {z : ℝ → ℂ} {a b : ℝ}

/-- **The incoming strands at the ends of a simple loop.** -/
theorem no_co_in {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
    {φ : ℝ} {w : ℂ} {H : PlaneField} (h1 : ∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) → ∃ f δ, Fam hk hG φ H s f δ)
    (h2 : ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F φ w g ∧ Fits p.q p H L g) (hz : Continuous z)
    (hfl : ∀ t, Fl hk hG F φ w p H z t) (hab : a < b) (he : z a = z b) (hinj : InjOn z (Ico a b)) :
    ¬ Co (neg (ex z)) (neg (ex z)) (-a) (-b) := by
  intro hco
  obtain ⟨s, hs, hcov⟩ := exists_labels hz hfl a b
  obtain ⟨f, δ, hF⟩ := h1 s hs
  obtain ⟨ℓ, hℓ, heℓ⟩ := exists_secant hab hz.continuousOn he hinj
  obtain ⟨N, hN⟩ := exists_phase hF hs hab hz hℓ heℓ fun t ht => by
    obtain ⟨L, hL, ho⟩ := hcov t ht
    obtain ⟨g, hg, hfit⟩ := h2 L (hs L hL)
    exact ⟨L, hL, ho, exists_fw hF hL (hs L hL) hg hfit (hfl t) ho⟩
  obtain ⟨L, hL, ho, n, v, hv, hPa⟩ := hN a ⟨le_rfl, hab.le⟩
  obtain ⟨L', hL', ho', n', v', hv', hPb⟩ := hN b ⟨hab.le, le_rfl⟩
  obtain ⟨O, T, hr⟩ := fw_rule hF hL hL' hv hv' he ho (he.symm ▸ ho')
  have h3 : Co (neg (cp p.q φ L n (δ L n)).pos) (neg (cp p.q φ L' n' (δ L' n')).pos) (-v) (-v') :=
    ((Germ.symm hv.germ).co_neg.trans hco).trans hv'.germ.co_neg
  have hin := (sameIn_iff (fw_isPath hF hL hv) (fw_isPath hF hL' hv') hv.fresh.2.1.1 hv'.fresh.2.1.1).2 h3
  exact no_matchedIn (chi_pos' hk).ne' hz hab he hinj hℓ heℓ hPa hPb rfl hv.fresh.1 h3.symm (hr.1 hin).1

/-- **A loop which is run again can be moved along itself.** -/
theorem loop_shift (hz : Continuous z) (hab : a < b) (he : z a = z b) (hinj : InjOn z (Ico a b))
    (hco : Co (ex z) (ex z) a b) : ∃ a' b', a' < b' ∧ z a' = z b' ∧ InjOn z (Ico a' b') ∧
      Co (neg (ex z)) (neg (ex z)) (-a') (-b') := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := hco
  have hu : a < u := hu
  have ma : a ∈ Icc a u := ⟨le_rfl, hu.le⟩
  have hc : ContinuousWithinAt σ (Icc a u) a := hσ.cont a ma
  have e1 : ∀ᶠ r in 𝓝[Icc a u] a, z (σ r) ∈ ball (z a) 1 := by
    have h3 : Tendsto (fun r => z (σ r)) (𝓝[Icc a u] a) (𝓝 (z a)) := by
      have := (hz.tendsto (σ a)).comp hc
      rwa [h0, ← he] at this
    exact h3.eventually (ball_mem_nhds _ one_pos)
  have e2 : ∀ᶠ r in 𝓝[Icc a u] a, z r ∈ ball (z a) 1 :=
    (hz.continuousAt.eventually (ball_mem_nhds _ one_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e2)
  set a' := min (min u (a + η / 2)) ((a + b) / 2) with ha'
  have q0 : a < a' := lt_min (lt_min hu (by linarith)) (by linarith)
  have q1 : a' ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : a' ≤ a + η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : a' ≤ (a + b) / 2 := min_le_right _ _
  -- on this piece the second strand is the first one in the log plane
  have key : ∀ r ∈ Icc a a', z (σ r) = z r := fun r hr => by
    have m : r ∈ Icc a u := ⟨hr.1, hr.2.trans q1⟩
    have h3 := hηs (a := r) ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2], m⟩
    exact N29_1.exp_injOn_ball (z a) h3.1 h3.2 (hσ.pos r m)
  have ma' : a' ∈ Icc a a' := ⟨q0.le, le_rfl⟩
  have hF : Fol (ex z) (ex z) a a' σ := hσ.mono' le_rfl q1
  have hb : b < σ a' := h0 ▸ hF.mono ⟨le_rfl, q0.le⟩ ma' q0
  refine ⟨a', σ a', by linarith, (key a' ma').symm, ?_, ?_⟩
  · -- the moved loop is simple
    have hsur : ∀ x ∈ Ico b (σ a'), ∃ r ∈ Ico a a', σ r = x := fun x hx => by
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc q0.le hF.cont ⟨h0 ▸ hx.1, hx.2.le⟩
      exact ⟨r, ⟨hr.1, lt_of_le_of_ne hr.2 fun h => hx.2.ne (h ▸ rfl)⟩, rfl⟩
    have hmod : ∀ x ∈ Ico a' (σ a'), ∃ r ∈ Ico a b, z r = z x ∧ (x < b → r = x) ∧ (b ≤ x → r < a' ∧ σ r = x) :=
      fun x hx => by
        rcases lt_or_ge x b with h | h
        · exact ⟨x, ⟨q0.le.trans hx.1, h⟩, rfl, fun _ => rfl, fun h' => absurd h (not_lt.2 h')⟩
        · obtain ⟨r, hr, rfl⟩ := hsur x ⟨h, hx.2⟩
          exact ⟨r, ⟨hr.1, by linarith [hr.2]⟩, (key r ⟨hr.1, hr.2.le⟩).symm, fun h' => absurd h' (not_lt.2 h),
            fun _ => ⟨hr.2, rfl⟩⟩
    intro x hx y hy hxy
    obtain ⟨r, hr, hr1, hr2, hr3⟩ := hmod x hx
    obtain ⟨q, hq, hq1, hq2, hq3⟩ := hmod y hy
    have hrq : r = q := hinj hr hq (by rw [hr1, hq1, hxy])
    rcases lt_or_ge x b with h | h <;> rcases lt_or_ge y b with h' | h'
    · rw [← hr2 h, ← hq2 h', hrq]
    · have := hr2 h; have := (hq3 h').1; linarith [hx.1]
    · have := hq2 h'; have := (hr3 h).1; linarith [hy.1]
    · rw [← (hr3 h).2, ← (hq3 h').2, hrq]
  · exact ⟨-a, by show -a' < -a; linarith, fun r => -σ (-r), by simp, fol_neg hF⟩

/-- **The step `NoCoStep`.** -/
theorem noCoStep {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay}
    {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) (hS : ∀ α, Smp p Φ α (S α)) : NoCoStep p hk hG F φ w := by
  have h1 : ∀ᵐ H ∂plaw p, ∀ j : ℤ, (∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) →
      ∃ f δ, Fam hk hG (φ + j * p.r / p.σ) H s f δ) ∧
      ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F (φ + j * p.r / p.σ) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => (ae_fam frozen27_5 hp hk hG hS _).and
      (ae_lift hk hp (fits_conic hp) (ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF _ w))
  filter_upwards [h1] with H h1 j u₀ z hz a b hab he hinj hco
  obtain ⟨a', b', h2, h3, h4, h5⟩ := loop_shift hz.cont hab he hinj hco
  exact no_co_in (h1 j).1 (h1 j).2 hz.cont hz.fl h2 h3 h4 h5

end IGBlueprint.Lib.N29_13Fin
