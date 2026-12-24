import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N1_4
import IGBlueprint.Lib.N1_2Mark

/-!
The boundary values of a disk chart along a free arc of a line.

`f` is an extended uniformization of the disc onto a component `U` of the complement of the trace of a curve `c` and a
closed set `B`; `J = (α, β)` is a time interval on which `c` is simple, visited once and off `B`; `c` ends at `pole`.
Then, for the circle map `F y = f (cpt y)`:
* at every `y` with `F y ∈ c.run '' J` the line time is a strictly monotone function of the angle (`up_or_down`);
* two angles with the same direction and the same value differ by full turns (`same_dir`);
* the angles of one direction are the turns of one arc of length at most a turn, which shows all of `J` (`one_arc`);
* a path in `U` which tends to a point of the free arc lands at an angle of the circle (`lands`).
All deterministic; the Jordan curve theorem is applied to the image of a chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.E4Side

open IGBlueprint.Lib.ArcNonconstancy

/-- The circle map. -/
def cm (f : SphereMap) (y : ℝ) : Sph := f (cpt y)

structure Setting (f : SphereMap) (U : Region) (c : Curve) (B : Set Sph) (α β : ℝ) : Prop where
  ext : Extended f disc U
  zero : f (pt 0) = pt 0
  zeroU : pt 0 ∈ U
  off : ∀ p ∈ U, p ∉ c.trace ∧ p ∉ B
  bdry : ∀ y, cm f y ∈ c.trace ∨ cm f y ∈ B
  closedB : IsClosed B
  α0 : 0 < α
  β1 : β < 1
  free : ∀ t ∈ Ioo α β, ∀ s ∈ unitInterval, c.run s = c.run t → s = t
  offB : ∀ t ∈ Ioo α β, c.run t ∉ B
  finish : c.run 1 = pole
  last : ∀ s ∈ unitInterval, c.run s = pole → s = 1

/-- The line time increases with the angle near `x`. -/
def Up (f : SphereMap) (c : Curve) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ c.run (τ y) = cm f y

def Down (f : SphereMap) (c : Curve) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ c.run (τ y) = cm f y

/-- `true`: the line time decreases. -/
def Dir (f : SphereMap) (c : Curve) (s : Bool) (x : ℝ) : Prop := if s then Down f c x else Up f c x

/-! ### Periodicity -/

lemma cpt_turn (y : ℝ) (k : ℤ) : cpt (y + 2 * π * k) = cpt y := by
  unfold cpt cis
  have h : (((y + 2 * π * (k : ℝ) : ℝ)) : ℂ) * Complex.I
      = (y : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cm_turn (f : SphereMap) (y : ℝ) (k : ℤ) : cm f (y + 2 * π * k) = cm f y := by
  unfold cm
  rw [cpt_turn]

lemma dir_turn {f : SphereMap} {c : Curve} {s : Bool} {x : ℝ} (h : Dir f c s x) (k : ℤ) :
    Dir f c s (x + 2 * π * k) := by
  have hmem : ∀ (ε y : ℝ), y ∈ Ioo (x + 2 * π * k - ε) (x + 2 * π * k + ε) →
      y - 2 * π * k ∈ Ioo (x - ε) (x + ε) := fun ε y hy => by
    constructor <;> linarith [hy.1, hy.2]
  have hcm : ∀ y, cm f (y - 2 * π * k) = cm f y := fun y => by
    have := cm_turn f (y - 2 * π * k) k
    rwa [sub_add_cancel, eq_comm] at this
  cases s
  · obtain ⟨ε, hε, τ, hm, hτ⟩ := (show Up f c x from h)
    refine (show Up f c _ from ⟨ε, hε, fun y => τ (y - 2 * π * k), ?_, ?_⟩)
    · intro a ha b hb hab
      exact hm (hmem ε a ha) (hmem ε b hb) (by linarith)
    · intro y hy
      have := hτ _ (hmem ε y hy)
      exact ⟨this.1, this.2.trans (hcm y)⟩
  · obtain ⟨ε, hε, τ, hm, hτ⟩ := (show Down f c x from h)
    refine (show Down f c _ from ⟨ε, hε, fun y => τ (y - 2 * π * k), ?_, ?_⟩)
    · intro a ha b hb hab
      exact hm (hmem ε a ha) (hmem ε b hb) (by linarith)
    · intro y hy
      have := hτ _ (hmem ε y hy)
      exact ⟨this.1, this.2.trans (hcm y)⟩

/-! ### The chart on the closed disc -/

variable {f : SphereMap} {U : Region} {c : Curve} {B : Set Sph} {α β : ℝ}

lemma closure_disc_sub : closure disc ⊆ pt '' closedBall (0 : ℂ) 1 :=
  closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

lemma chartCont (hf : Extended f disc U) : ContinuousOn (fun z => f (pt z)) (closedBall (0 : ℂ) 1) :=
  hf.2.comp OnePoint.continuous_coe.continuousOn
    (fun _ hz => image_closedBall_subset (mem_image_of_mem pt hz))

lemma chart_mem (hf : Extended f disc U) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f (pt z) ∈ U :=
  hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz)

lemma chart_inj (hf : Extended f disc U) {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz' : z' ∈ ball (0 : ℂ) 1)
    (h : f (pt z) = f (pt z')) : z = z' :=
  OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') h)

lemma norm_cis' (y : ℝ) : ‖cis y‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I y

lemma cis_closed (y : ℝ) : cis y ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_cis']

lemma continuous_cis' : Continuous cis := by
  unfold cis
  fun_prop

lemma continuous_cm (hf : Extended f disc U) : Continuous (cm f) :=
  (chartCont hf).comp_continuous continuous_cis' cis_closed

lemma cm_notMem (h : Setting f U c B α β) (y : ℝ) : cm f y ∉ U := fun hU => by
  rcases h.bdry y with h1 | h1
  · exact (h.off _ hU).1 h1
  · exact (h.off _ hU).2 h1

/-- A circle point is not the image of a disc point. -/
lemma disc_ne_cm (h : Setting f U c B α β) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (y : ℝ) : f (pt z) ≠ cm f y :=
  fun he => cm_notMem h y (he ▸ chart_mem h.ext hz)

lemma pole_notMem (h : Setting f U c B α β) : pole ∉ U := fun hU =>
  (h.off _ hU).1 ⟨1, ⟨zero_le_one, le_rfl⟩, h.finish⟩

lemma pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

lemma continuousOn_value {X : Type} [TopologicalSpace X] {g : X → Sph} {S : Set X} (hg : ContinuousOn g S)
    (hne : ∀ x ∈ S, g x ≠ pole) : ContinuousOn (fun x => value (g x)) S := by
  intro x hx
  have hv : ContinuousAt value (g x) := by
    rw [← pt_value (hne x hx)]
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
  exact hv.comp_continuousWithinAt (hg x hx)

/-! ### The line time -/

/-- Near an angle of the free arc the line time is a continuous function of the angle. -/
lemma param (h : Setting f U c B α β) {y0 t0 : ℝ} (ht0 : t0 ∈ Ioo α β) (h0 : cm f y0 = c.run t0) :
    ∃ δ > 0, ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo (y0 - δ) (y0 + δ)) ∧
      ∀ y ∈ Ioo (y0 - δ) (y0 + δ), τ y ∈ Ioo α β ∧ c.run (τ y) = cm f y := by
  have hIcc : Ioo α β ⊆ unitInterval := fun t ht => ⟨h.α0.le.trans ht.1.le, ht.2.le.trans h.β1.le⟩
  have hK : IsCompact (c.run '' (unitInterval \ Ioo α β)) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
      ((IGBlueprint.Lib.N1_2.continuousOn_run c).mono diff_subset)
  set N := cm f ⁻¹' (B ∪ c.run '' (unitInterval \ Ioo α β))ᶜ with hN
  have hNo : IsOpen N := (h.closedB.union hK.isClosed).isOpen_compl.preimage (continuous_cm h.ext)
  have hy0 : y0 ∈ N := by
    rintro (hb | ⟨s, hs, hse⟩)
    · exact h.offB t0 ht0 (h0 ▸ hb)
    · exact hs.2 (by rw [h.free t0 ht0 s hs.1 (hse.trans h0)]; exact ht0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hNo y0 hy0
  rw [Real.ball_eq_Ioo] at hball
  have hex : ∀ y ∈ Ioo (y0 - δ) (y0 + δ), ∃ s ∈ Ioo α β, c.run s = cm f y := by
    intro y hy
    have hyN := hball hy
    rcases h.bdry y with ⟨s, hs, hse⟩ | hb
    · refine ⟨s, ?_, hse⟩
      by_contra hsJ
      exact hyN (Or.inr ⟨s, ⟨hs, hsJ⟩, hse⟩)
    · exact absurd (Or.inl hb) hyN
  choose! τ hτ1 hτ2 using hex
  refine ⟨δ, hδ, τ, ?_, fun y hy => ⟨hτ1 y hy, hτ2 y hy⟩⟩
  intro y1 hy1
  refine ContinuousAt.continuousWithinAt ?_
  have hnb : Ioo (y0 - δ) (y0 + δ) ∈ 𝓝 y1 := isOpen_Ioo.mem_nhds hy1
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Icc (0 : ℝ) 1) (f := τ) (l := 𝓝 y1) (y := τ y1)
    (eventually_of_mem hnb fun y hy => hIcc (hτ1 y hy)) fun s hs hcl => ?_
  have hmap : MapClusterPt (c.run s) (𝓝 y1) (c.run ∘ τ) := by
    have hcw : Tendsto c.run (𝓝[unitInterval] s) (𝓝 (c.run s)) :=
      IGBlueprint.Lib.N1_2.continuousOn_run c s hs
    have hcl' : NeBot (𝓝[unitInterval] s ⊓ map τ (𝓝 y1)) := by
      have hle : map τ (𝓝 y1) ≤ 𝓟 unitInterval :=
        le_principal_iff.2 (Filter.mem_map.2 (mem_of_superset hnb fun y hy => hIcc (hτ1 y hy)))
      have : 𝓝[unitInterval] s ⊓ map τ (𝓝 y1) = 𝓝 s ⊓ map τ (𝓝 y1) := by
        rw [nhdsWithin, inf_assoc, inf_of_le_right hle]
      rw [this]
      exact hcl
    have ht : Tendsto c.run (𝓝[unitInterval] s ⊓ map τ (𝓝 y1)) (𝓝 (c.run s) ⊓ map (c.run ∘ τ) (𝓝 y1)) := by
      refine tendsto_inf.2 ⟨hcw.mono_left inf_le_left, ?_⟩
      rw [← Filter.map_map]
      exact tendsto_map.mono_left inf_le_right
    exact ht.neBot
  have hlim : Tendsto (c.run ∘ τ) (𝓝 y1) (𝓝 (cm f y1)) :=
    ((continuous_cm h.ext).tendsto y1).congr'
      (eventually_of_mem hnb fun y hy => (hτ2 y hy).symm)
  have heq : c.run s = cm f y1 := by
    have : NeBot (𝓝 (c.run s) ⊓ map (c.run ∘ τ) (𝓝 y1)) := hmap
    exact eq_of_nhds_neBot (NeBot.mono this (inf_le_inf_left _ hlim))
  exact h.free _ (hτ1 y1 hy1) s hs (heq.trans (hτ2 y1 hy1).symm)

/-! ### The chord -/

/-- **The image of a chord** between two angles with one finite value `pt w` on the boundary: a Jordan curve which meets
the lines at `w` only, its two sides, and the two caps of the disc. One cap goes inside (`I`), the other outside; the
boundary values over the arc of the inner cap lie in the closure of the inside. -/
lemma chord (h : Setting f U c B α β) {y1 y2 : ℝ} (h12 : y1 < y2) (h21 : y2 < y1 + 2 * π) {w : ℂ}
    (h1 : cm f y1 = pt w) (h2 : cm f y2 = pt w) :
    ∃ Γ I E : Set ℂ, IsOpen I ∧ IsOpen E ∧ Disjoint I E ∧ closure I ⊆ I ∪ Γ ∧
      (∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → S ⊆ I ∨ S ⊆ E) ∧
      (∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → ¬ IsBounded S → S ⊆ E) ∧
      (∀ ρ : ℂ, ∀ r : ℝ, 0 ≤ r → Γ ⊆ closedBall ρ r → I ⊆ closedBall ρ r) ∧
      (∀ v ∈ Γ, pt v ∈ c.trace ∨ pt v ∈ B → v = w) ∧
      (∀ v ∈ Γ, ∃ s ∈ Icc (0 : ℝ) 1, pt v = f (pt (((1 - s : ℝ)) • cis y1 + s • cis y2))) ∧
      ∃ p q : ℝ, ((p = y1 ∧ q = y2) ∨ (p = y2 ∧ q = y1 + 2 * π)) ∧
        (∀ y ∈ Ioo p q, ∀ v : ℂ, cm f y = pt v → v ∈ closure I) ∧
        (y2 - y1 < π → p = y2 → (0 : ℂ) ∈ I) := by
  set m := (y1 + y2) / 2 with hm
  set hh := (y2 - y1) / 2 with hhh
  have hh0 : 0 < hh := by rw [hhh]; linarith
  have hhπ : hh < π := by rw [hhh]; linarith
  have hsin : 0 < Real.sin hh := Real.sin_pos_of_pos_of_lt_pi hh0 hhπ
  have hcos1 : Real.cos hh < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hhπ.le hh0
    rwa [Real.cos_zero] at this
  have hcosm1 : -1 < Real.cos hh := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hh0.le (le_refl π) hhπ
    rwa [Real.cos_pi] at this
  set n := cis m with hn
  set L : ℂ → ℝ := fun z => (z * (starRingEnd ℂ) n).re with hL
  have hnn : n * (starRingEnd ℂ) n = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, norm_cis']
    simp
  have hcisn : ∀ y : ℝ, cis y * (starRingEnd ℂ) n = cis (y - m) := by
    intro y
    have hc : (starRingEnd ℂ) n = cis (-m) := by
      rw [hn]
      unfold cis
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hc]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcisre : ∀ y : ℝ, (cis y).re = Real.cos y := fun y => by
    unfold cis
    exact Complex.exp_ofReal_mul_I_re y
  have hLcis : ∀ (r y : ℝ), L ((r : ℂ) * cis y) = r * Real.cos (y - m) := by
    intro r y
    simp only [hL]
    rw [mul_assoc, hcisn, Complex.re_ofReal_mul, hcisre]
  have hLy1 : L (cis y1) = Real.cos hh := by
    have := hLcis 1 y1
    rw [Complex.ofReal_one, one_mul, one_mul] at this
    rw [this, show y1 - m = -hh by rw [hm, hhh]; ring, Real.cos_neg]
  have hLy2 : L (cis y2) = Real.cos hh := by
    have := hLcis 1 y2
    rw [Complex.ofReal_one, one_mul, one_mul] at this
    rw [this, show y2 - m = hh by rw [hm, hhh]; ring]
  set z : ℝ → ℂ := fun s => ((1 - s : ℝ)) • cis y1 + s • cis y2 with hz
  have hzL : ∀ s : ℝ, L (z s) = Real.cos hh := by
    intro s
    have e1 := hLy1
    have e2 := hLy2
    simp only [hL] at e1 e2 ⊢
    simp only [hz, add_mul, smul_mul_assoc, Complex.add_re, Complex.smul_re, smul_eq_mul, e1, e2]
    ring
  have hne : cis y1 ≠ cis y2 := by
    intro he
    have e : cis (y2 - m) = cis (y1 - m) := by rw [← hcisn, ← hcisn, he]
    rw [show y2 - m = hh by rw [hm, hhh]; ring, show y1 - m = -hh by rw [hm, hhh]; ring] at e
    have := congrArg Complex.im e
    unfold cis at this
    rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at this
    linarith
  have hzball : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ ball (0 : ℂ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff]
    exact norm_combo_lt_of_ne (norm_cis' y1).le (norm_cis' y2).le hne (by linarith [hs.2]) hs.1 (by ring)
  have hzcl : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ closedBall (0 : ℂ) 1 := fun s hs =>
    (convex_closedBall (0 : ℂ) 1) (cis_closed y1) (cis_closed y2) (by linarith [hs.2]) hs.1 (by ring)
  have hz0 : z 0 = cis y1 := by simp [hz]
  have hz1 : z 1 = cis y2 := by simp [hz]
  have hwpole : pt w ≠ pole := OnePoint.coe_ne_infty w
  have hfin : ∀ s ∈ Icc (0 : ℝ) 1, f (pt (z s)) ≠ pole := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hz0]
      exact fun e => hwpole (h1.symm.trans e)
    rcases eq_or_lt_of_le hs.2 with h1' | h1'
    · rw [h1', hz1]
      exact fun e => hwpole (h2.symm.trans e)
    exact fun e => pole_notMem h (e ▸ chart_mem h.ext (hzball s ⟨h0, h1'⟩))
  set φ : ℂ → ℂ := fun v => value (f (pt v)) with hφ
  have hbf : ∀ v ∈ ball (0 : ℂ) 1, f (pt v) ≠ pole := fun v hv e => pole_notMem h (e ▸ chart_mem h.ext hv)
  have hptφ : ∀ v ∈ ball (0 : ℂ) 1, pt (φ v) = f (pt v) := fun v hv => pt_value (hbf v hv)
  have hφc : ContinuousOn φ (ball (0 : ℂ) 1) :=
    continuousOn_value ((chartCont h.ext).mono ball_subset_closedBall) hbf
  have hφi : InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    refine chart_inj h.ext ha hb ?_
    rw [← hptφ a ha, ← hptφ b hb, hab]
  set u : ℝ → ℂ := fun s => φ (z s) with hu
  have hzc : Continuous z := by rw [hz]; fun_prop
  have huc : ContinuousOn u (Icc 0 1) :=
    continuousOn_value ((chartCont h.ext).comp hzc.continuousOn hzcl) hfin
  have huw0 : u 0 = w := by
    simp only [hu, hφ, hz0]
    exact congrArg value h1
  have huw1 : u 1 = w := by
    simp only [hu, hφ, hz1]
    exact congrArg value h2
  have huU : ∀ s ∈ Ioo (0 : ℝ) 1, u s ≠ w := by
    intro s hs e
    have : f (pt (z s)) = cm f y1 := by
      rw [← hptφ _ (hzball s hs), h1]
      exact congrArg pt e
    exact disc_ne_cm h (hzball s hs) y1 this
  have hui : InjOn u (Ico 0 1) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with ha0 | ha0 <;> rcases eq_or_lt_of_le hb.1 with hb0 | hb0
    · rw [← ha0, ← hb0]
    · exact absurd (by rw [← hab, ← ha0, huw0]) (huU b ⟨hb0, hb.2⟩)
    · exact absurd (by rw [hab, ← hb0, huw0]) (huU a ⟨ha0, ha.2⟩)
    · have := hφi (hzball a ⟨ha0, ha.2⟩) (hzball b ⟨hb0, hb.2⟩) hab
      have hd : (a - b) • (cis y2 - cis y1) = 0 := by
        have e : z a - z b = (a - b) • (cis y2 - cis y1) := by
          simp only [hz]
          module
        rw [← e, this, sub_self]
      rcases smul_eq_zero.1 hd with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.1 h0).symm hne
  set Γ := u '' Icc 0 1 with hΓ
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ :=
    IGBlueprint.Lib.N74_1Jordan.jordan_of_loop huc hui (huw0.trans huw1.symm)
  have hΓc : IsClosed Γ := (isCompact_Icc.image_of_continuousOn huc).isClosed
  obtain ⟨x₁, hx₁, x₀, hx₀, hb, hub, hdisj, hcov, hfr1, hfr0⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hJ
  set I := connectedComponentIn Γᶜ x₁ with hI
  set E := connectedComponentIn Γᶜ x₀ with hE
  have hIo : IsOpen I := hΓc.isOpen_compl.connectedComponentIn
  have hEo : IsOpen E := hΓc.isOpen_compl.connectedComponentIn
  have hsplit : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → S ⊆ I ∨ S ⊆ E :=
    fun S hS hSΓ => hS.subset_or_subset hIo hEo hdisj (fun v hv => by
      have : v ∈ Γᶜ := fun hc => disjoint_left.1 hSΓ hv hc
      rw [hcov] at this
      exact this)
  have hunb : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → ¬ IsBounded S → S ⊆ E := by
    intro S hS hSΓ hSb
    rcases hsplit S hS hSΓ with h' | h'
    · exact absurd (hb.subset h') hSb
    · exact h'
  have hclI : closure I ⊆ I ∪ Γ := by
    rw [closure_eq_self_union_frontier, hfr1]
  have hsmall : ∀ ρ : ℂ, ∀ r : ℝ, 0 ≤ r → Γ ⊆ closedBall ρ r → I ⊆ closedBall ρ r := by
    intro ρ r hr hΓr
    have hext : (closedBall ρ r)ᶜ ⊆ E := by
      refine hunb _ (IGBlueprint.Lib.N74_1Cross.isPreconnected_compl_closedBall ρ hr)
        (disjoint_left.2 fun v hv hvΓ => hv (hΓr hvΓ)) fun hbd => ?_
      have : IsBounded (univ : Set ℂ) := by
        rw [← compl_union_self (closedBall ρ r)]
        exact hbd.union isBounded_closedBall
      exact NormedSpace.unbounded_univ ℝ ℂ this
    intro v hv
    by_contra hc
    exact disjoint_left.1 hdisj hv (hext hc)
  have hΓz : ∀ v ∈ Γ, ∃ s ∈ Icc (0 : ℝ) 1, pt v = f (pt (z s)) := by
    rintro v ⟨s, hs, rfl⟩
    exact ⟨s, hs, pt_value (hfin s hs)⟩
  have hΓw : ∀ v ∈ Γ, pt v ∈ c.trace ∨ pt v ∈ B → v = w := by
    rintro v ⟨s, hs, rfl⟩ hv
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, huw0]
    rcases eq_or_lt_of_le hs.2 with h1' | h1'
    · rw [h1', huw1]
    have hU : pt (u s) ∈ U := by
      rw [show pt (u s) = f (pt (z s)) from hptφ _ (hzball s ⟨h0, h1'⟩)]
      exact chart_mem h.ext (hzball s ⟨h0, h1'⟩)
    rcases hv with hv | hv
    · exact absurd hv (h.off _ hU).1
    · exact absurd hv (h.off _ hU).2
  -- the two caps
  set S := ball (0 : ℂ) 1 ∩ {v | Real.cos hh < L v} with hS
  set G := ball (0 : ℂ) 1 ∩ {v | L v < Real.cos hh} with hG
  have hLlin : IsLinearMap ℝ L := by
    constructor
    · intro a b
      simp only [hL, add_mul, Complex.add_re]
    · intro r a
      simp only [hL, smul_mul_assoc, Complex.smul_re]
  have hSp : IsPreconnected (φ '' S) :=
    (((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_gt hLlin _)).isPreconnected).image _
      (hφc.mono inter_subset_left)
  have hGp : IsPreconnected (φ '' G) :=
    (((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_lt hLlin _)).isPreconnected).image _
      (hφc.mono inter_subset_left)
  have hcapΓ : ∀ v ∈ ball (0 : ℂ) 1, L v ≠ Real.cos hh → φ v ∉ Γ := by
    rintro v hv hLv ⟨s, hs, he⟩
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, huw0] at he
      refine disc_ne_cm h hv y1 ?_
      rw [← hptφ v hv, ← he, h1]
    rcases eq_or_lt_of_le hs.2 with h1' | h1'
    · rw [h1', huw1] at he
      refine disc_ne_cm h hv y1 ?_
      rw [← hptφ v hv, ← he, h1]
    have := hφi (hzball s ⟨h0, h1'⟩) hv he
    exact hLv (this ▸ hzL s)
  have hSΓ : Disjoint (φ '' S) Γ := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩
    exact hcapΓ v hv.1 (ne_of_gt hv.2)
  have hGΓ : Disjoint (φ '' G) Γ := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩
    exact hcapΓ v hv.1 (ne_of_lt hv.2)
  -- the caps are on different sides: the image of a neighbourhood of the middle of the chord covers one
  set v0 := z (1 / 2) with hv0
  have hv0b : v0 ∈ ball (0 : ℂ) 1 := hzball _ (by constructor <;> norm_num)
  have hcover : ∀ N ∈ 𝓝 v0, ∀ᶠ b in 𝓝 (φ v0), ∃ v ∈ N ∩ ball (0 : ℂ) 1, φ v = b := by
    intro N hN
    obtain ⟨O, hON, hOo, hvO⟩ := _root_.mem_nhds_iff.1 hN
    set K := closedBall (0 : ℂ) 1 \ O with hK
    have hKc : IsCompact ((fun v => f (pt v)) '' K) :=
      ((isCompact_closedBall (0 : ℂ) 1).diff hOo).image_of_continuousOn ((chartCont h.ext).mono diff_subset)
    have hv0K : f (pt v0) ∉ (fun v => f (pt v)) '' K := by
      rintro ⟨v, hv, he⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv.1) with hlt | heq
      · exact hv.2 (chart_inj h.ext (mem_ball_zero_iff.2 hlt) hv0b he ▸ hvO)
      · refine disc_ne_cm h hv0b (Complex.arg v) ?_
        unfold cm
        rw [IGBlueprint.Lib.N1_4.cpt_arg heq]
        exact he.symm
    have hW : U ∩ ((fun v => f (pt v)) '' K)ᶜ ∈ 𝓝 (f (pt v0)) :=
      inter_mem (h.ext.1.2.1.1.mem_nhds (chart_mem h.ext hv0b)) (hKc.isClosed.isOpen_compl.mem_nhds hv0K)
    have hW' : ∀ᶠ b in 𝓝 (φ v0), pt b ∈ U ∩ ((fun v => f (pt v)) '' K)ᶜ := by
      refine OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ?_
      change U ∩ ((fun v => f (pt v)) '' K)ᶜ ∈ 𝓝 (pt (φ v0))
      rw [hptφ v0 hv0b]
      exact hW
    refine hW'.mono fun b hb => ?_
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := h.ext.1.2.2.1.surjOn hb.1
    refine ⟨v, ⟨hON ?_, hv⟩, ?_⟩
    · by_contra hvO'
      exact hb.2 ⟨v, ⟨ball_subset_closedBall hv, hvO'⟩, he⟩
    · simp only [hφ, he]
      rfl
  have hv0Γ : φ v0 ∈ Γ := ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  have hmeet : ∀ W : Set ℂ, φ v0 ∈ closure W → Disjoint W Γ → ∃ v ∈ S ∪ G, φ v ∈ W := by
    intro W hcl hWΓ
    obtain ⟨b, hbW, v, hv, rfl⟩ :=
      ((mem_closure_iff_frequently.1 hcl).and_eventually (hcover univ univ_mem)).exists
    refine ⟨v, ?_, hbW⟩
    have hvΓ : φ v ∉ Γ := fun hc => disjoint_left.1 hWΓ hbW hc
    rcases lt_trichotomy (L v) (Real.cos hh) with hlt | heq | hgt
    · exact Or.inr ⟨hv.2, hlt⟩
    · exfalso
      -- a disc point on the line of the chord is on the chord
      set t := (v * (starRingEnd ℂ) n).im with ht
      have hvn : v * (starRingEnd ℂ) n = (Real.cos hh : ℂ) + (t : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (v * (starRingEnd ℂ) n)]
        rw [show (v * (starRingEnd ℂ) n).re = Real.cos hh from heq]
      have htsin : |t| < Real.sin hh := by
        have hnorm : ‖v * (starRingEnd ℂ) n‖ < 1 := by
          rw [norm_mul, RCLike.norm_conj, hn, norm_cis', mul_one]
          exact mem_ball_zero_iff.1 hv.2
        have hsq : ‖v * (starRingEnd ℂ) n‖ ^ 2 = Real.cos hh ^ 2 + t ^ 2 := by
          rw [hvn, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        have : t ^ 2 < Real.sin hh ^ 2 := by
          have h1' : ‖v * (starRingEnd ℂ) n‖ ^ 2 < 1 := by
            nlinarith [norm_nonneg (v * (starRingEnd ℂ) n)]
          nlinarith [Real.sin_sq_add_cos_sq hh]
        exact abs_lt_of_sq_lt_sq this hsin.le
      set s := (t + Real.sin hh) / (2 * Real.sin hh) with hs
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := by
        have := abs_lt.1 htsin
        constructor
        · exact div_pos (by linarith) (by linarith)
        · rw [hs, div_lt_one (by linarith)]
          linarith
      have hzs : z s * (starRingEnd ℂ) n = v * (starRingEnd ℂ) n := by
        rw [hvn]
        simp only [hz, add_mul, smul_mul_assoc, hcisn]
        rw [show y1 - m = -hh by rw [hm, hhh]; ring, show y2 - m = hh by rw [hm, hhh]; ring]
        have e2 : cis hh = (Real.cos hh : ℂ) + (Real.sin hh : ℂ) * Complex.I := by
          unfold cis
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have e1 : cis (-hh) = (Real.cos hh : ℂ) - (Real.sin hh : ℂ) * Complex.I := by
          unfold cis
          rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
            Complex.ofReal_sin]
          ring
        have et : t = (2 * s - 1) * Real.sin hh := by
          rw [hs]
          field_simp
          ring
        rw [e1, e2, et, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      have hzv : z s = v := by
        have := congrArg (· * n) hzs
        simpa only [mul_assoc, mul_comm ((starRingEnd ℂ) n) n, hnn, mul_one] using this
      exact hvΓ ⟨s, Ioo_subset_Icc_self hs01, by simp only [hu, hzv]⟩
    · exact Or.inl ⟨hv.2, hgt⟩
  have hsides : (φ '' S ⊆ I ∧ φ '' G ⊆ E) ∨ (φ '' G ⊆ I ∧ φ '' S ⊆ E) := by
    have hIΓ : Disjoint I Γ := disjoint_left.2 fun v hv => connectedComponentIn_subset _ _ hv
    have hEΓ : Disjoint E Γ := disjoint_left.2 fun v hv => connectedComponentIn_subset _ _ hv
    obtain ⟨a, ha, haI⟩ := hmeet I (frontier_subset_closure (hfr1.symm ▸ hv0Γ)) hIΓ
    obtain ⟨b, hb', hbE⟩ := hmeet E (frontier_subset_closure (hfr0.symm ▸ hv0Γ)) hEΓ
    rcases hsplit _ hSp hSΓ with hSI | hSE <;> rcases hsplit _ hGp hGΓ with hGI | hGE
    · exact absurd hbE (disjoint_left.1 hdisj (by
        rcases hb' with hb' | hb'
        · exact hSI (mem_image_of_mem φ hb')
        · exact hGI (mem_image_of_mem φ hb')))
    · exact Or.inl ⟨hSI, hGE⟩
    · exact Or.inr ⟨hGI, hSE⟩
    · exact absurd haI (disjoint_right.1 hdisj (by
        rcases ha with ha | ha
        · exact hSE (mem_image_of_mem φ ha)
        · exact hGE (mem_image_of_mem φ ha)))
  -- the boundary values over the arc of a cap are limits from the cap
  have hlim : ∀ (C : Set ℂ), C ⊆ ball (0 : ℂ) 1 → ∀ y : ℝ,
      (∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * cis y ∈ C) → ∀ v : ℂ, cm f y = pt v → v ∈ closure (φ '' C) := by
    intro C hC y hev v hv
    have hball : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * cis y ∈ closedBall (0 : ℂ) 1 :=
      hev.mono fun r hr => ball_subset_closedBall (hC hr)
    have ht : Tendsto (fun r : ℝ => (r : ℂ) * cis y) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] (cis y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hball⟩
      have hc : Continuous fun r : ℝ => (r : ℂ) * cis y := by fun_prop
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using this
    have ht2 : Tendsto (fun r : ℝ => f (pt ((r : ℂ) * cis y))) (𝓝[<] (1 : ℝ)) (𝓝 (pt v)) := by
      have := ((chartCont h.ext) (cis y) (cis_closed y)).tendsto.comp ht
      rw [show f (pt (cis y)) = pt v from hv] at this
      exact this
    have ht3 : Tendsto (fun r : ℝ => φ ((r : ℂ) * cis y)) (𝓝[<] (1 : ℝ)) (𝓝 v) := by
      have hva : ContinuousAt value (pt v) := (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
      exact hva.tendsto.comp ht2
    exact mem_closure_of_tendsto ht3 (hev.mono fun r hr => mem_image_of_mem φ hr)
  have hrad : ∀ y : ℝ, ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * cis y ∈ ball (0 : ℂ) 1 := by
    intro y
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [mem_ball_zero_iff, norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have hcont1 : ∀ y : ℝ, Tendsto (fun r : ℝ => r * Real.cos (y - m)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.cos (y - m))) := by
    intro y
    have hc : Continuous fun r : ℝ => r * Real.cos (y - m) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using this
  have hSarc : ∀ y ∈ Ioo y1 y2, ∀ v : ℂ, cm f y = pt v → v ∈ closure (φ '' S) := by
    intro y hy
    refine hlim S inter_subset_left y ?_
    have hc : Real.cos hh < Real.cos (y - m) := by
      rw [← Real.cos_abs (y - m)]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hhπ.le (abs_lt.2 ?_)
      constructor <;> · rw [hm, hhh]; linarith [hy.1, hy.2]
    filter_upwards [hrad y, (hcont1 y).eventually (Ioi_mem_nhds hc)] with r hr hr'
    refine ⟨hr, ?_⟩
    change Real.cos hh < L ((r : ℂ) * cis y)
    rw [hLcis]
    exact hr'
  have hGarc : ∀ y ∈ Ioo y2 (y1 + 2 * π), ∀ v : ℂ, cm f y = pt v → v ∈ closure (φ '' G) := by
    intro y hy
    refine hlim G inter_subset_left y ?_
    have hc : Real.cos (y - m) < Real.cos hh := by
      have hlo : hh < y - m := by rw [hm, hhh]; linarith [hy.1]
      have hhi : y - m < 2 * π - hh := by rw [hm, hhh]; linarith [hy.2]
      rcases le_total (y - m) π with hle | hle
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi hh0.le hle hlo
      · rw [← Real.cos_two_pi_sub (y - m)]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hh0.le (by linarith) (by linarith)
    filter_upwards [hrad y, (hcont1 y).eventually (Iio_mem_nhds hc)] with r hr hr'
    refine ⟨hr, ?_⟩
    change L ((r : ℂ) * cis y) < Real.cos hh
    rw [hLcis]
    exact hr'
  refine ⟨Γ, I, E, hIo, hEo, hdisj, hclI, hsplit, hunb, hsmall, hΓw, hΓz, ?_⟩
  rcases hsides with ⟨hSI, hGE⟩ | ⟨hGI, hSE⟩
  · exact ⟨y1, y2, Or.inl ⟨rfl, rfl⟩, fun y hy v hv => closure_mono hSI (hSarc y hy v hv),
      fun _ he => absurd he h12.ne⟩
  · refine ⟨y2, y1 + 2 * π, Or.inr ⟨rfl, rfl⟩, fun y hy v hv => closure_mono hGI (hGarc y hy v hv),
      fun hπ _ => ?_⟩
    have h0G : (0 : ℂ) ∈ G := by
      refine ⟨mem_ball_self one_pos, ?_⟩
      have : 0 < Real.cos hh :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by rw [hhh]; linarith⟩
      simpa [hL] using this
    have h0I := hGI (mem_image_of_mem φ h0G)
    have : φ 0 = 0 := by
      simp only [hφ, h.zero]
      rfl
    rwa [this] at h0I

/-! ### The line on the sides of the chord -/

lemma icc_of_J (h : Setting f U c B α β) {t : ℝ} (ht : t ∈ Ioo α β) : t ∈ unitInterval :=
  ⟨h.α0.le.trans ht.1.le, ht.2.le.trans h.β1.le⟩

lemma run_ne_pole (h : Setting f U c B α β) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : c.run s ≠ pole :=
  fun e => hs.2.ne (h.last s ⟨hs.1, hs.2.le⟩ e)

lemma eq_time (h : Setting f U c B α β) {t s : ℝ} (ht : t ∈ Ioo α β) (hs : s ∈ Ico (0 : ℝ) 1)
    (he : c.run s = c.run t) : s = t := h.free t ht s ⟨hs.1, hs.2.le⟩ he

lemma cont_value_run (h : Setting f U c B α β) {S : Set ℝ} (hS : S ⊆ Ico (0 : ℝ) 1) :
    ContinuousOn (fun s => value (c.run s)) S :=
  continuousOn_value ((IGBlueprint.Lib.N1_2.continuousOn_run c).mono
    (hS.trans Ico_subset_Icc_self)) fun _ hs => run_ne_pole h (hS hs)

lemma after_outside (h : Setting f U c B α β) {Γ E : Set ℂ}
    (hunb : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → ¬ IsBounded S → S ⊆ E)
    {w : ℂ} (hΓw : ∀ v ∈ Γ, pt v ∈ c.trace ∨ pt v ∈ B → v = w) {t1 : ℝ} (ht1 : t1 ∈ Ioo α β)
    (hw : c.run t1 = pt w) : ∀ s ∈ Ioo t1 1, value (c.run s) ∈ E := by
  have ht10 : 0 < t1 := h.α0.trans ht1.1
  have ht11 : t1 < 1 := ht1.2.trans h.β1
  have hsub : Ioo t1 1 ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨(ht10.trans hs.1).le, hs.2⟩
  have hpt : ∀ s ∈ Ico (0 : ℝ) 1, pt (value (c.run s)) = c.run s := fun s hs => pt_value (run_ne_pole h hs)
  set Q := (fun s => value (c.run s)) '' Ioo t1 1 with hQ
  have hQp : IsPreconnected Q := isPreconnected_Ioo.image _ (cont_value_run h hsub)
  have hQΓ : Disjoint Q Γ := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hv
    have htr : pt (value (c.run s)) ∈ c.trace := by
      rw [hpt s (hsub hs)]
      exact mem_image_of_mem _ ⟨(hsub hs).1, hs.2.le⟩
    have : value (c.run s) = w := hΓw _ hv (Or.inl htr)
    have he : c.run s = c.run t1 := by
      rw [← hpt s (hsub hs), this, hw]
    exact hs.1.ne' (eq_time h ht1 (hsub hs) he)
  have hQb : ¬ IsBounded Q := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hK : IsClosed (pt '' closedBall (0 : ℂ) R) :=
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
    have h1 : (1 : ℝ) ∈ closure (Ioo t1 1) := by
      rw [closure_Ioo ht11.ne]
      exact ⟨ht11.le, le_rfl⟩
    have hc : ContinuousWithinAt c.run (Ioo t1 1) 1 :=
      (IGBlueprint.Lib.N1_2.continuousOn_run c 1 ⟨zero_le_one, le_rfl⟩).mono
        (hsub.trans Ico_subset_Icc_self)
    have := hc.mem_closure h1 (t := pt '' closedBall (0 : ℂ) R) fun s hs =>
      ⟨value (c.run s), hR (mem_image_of_mem _ hs), hpt s (hsub hs)⟩
    rw [hK.closure_eq, h.finish] at this
    obtain ⟨v, -, hv⟩ := this
    exact OnePoint.coe_ne_infty v hv
  intro s hs
  exact hunb Q hQp hQΓ hQb (mem_image_of_mem _ hs)

lemma before_outside (h : Setting f U c B α β) {Γ I E : Set ℂ}
    (hsplit : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → S ⊆ I ∨ S ⊆ E)
    {w : ℂ} (hΓw : ∀ v ∈ Γ, pt v ∈ c.trace ∨ pt v ∈ B → v = w) {t1 : ℝ} (ht1 : t1 ∈ Ioo α β)
    (hw : c.run t1 = pt w) (h0 : value (c.run 0) ∉ I) : ∀ s ∈ Ico 0 t1, value (c.run s) ∈ E := by
  have ht10 : 0 < t1 := h.α0.trans ht1.1
  have ht11 : t1 < 1 := ht1.2.trans h.β1
  have hsub : Ico 0 t1 ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht11⟩
  have hpt : ∀ s ∈ Ico (0 : ℝ) 1, pt (value (c.run s)) = c.run s := fun s hs => pt_value (run_ne_pole h hs)
  set P := (fun s => value (c.run s)) '' Ico 0 t1 with hP
  have hPp : IsPreconnected P := isPreconnected_Ico.image _ (cont_value_run h hsub)
  have hPΓ : Disjoint P Γ := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hv
    have htr : pt (value (c.run s)) ∈ c.trace := by
      rw [hpt s (hsub hs)]
      exact mem_image_of_mem _ ⟨(hsub hs).1, (hsub hs).2.le⟩
    have : value (c.run s) = w := hΓw _ hv (Or.inl htr)
    have he : c.run s = c.run t1 := by
      rw [← hpt s (hsub hs), this, hw]
    exact hs.2.ne (eq_time h ht1 (hsub hs) he)
  intro s hs
  rcases hsplit P hPp hPΓ with hI | hE
  · exact absurd (hI (mem_image_of_mem _ ⟨le_rfl, ht10⟩)) h0
  · exact hE (mem_image_of_mem _ hs)

/-! ### The line time is monotone -/

lemma inj_near (h : Setting f U c B α β) {y0 t0 : ℝ} (ht0 : t0 ∈ Ioo α β) (h0 : cm f y0 = c.run t0) :
    ∃ δ > 0, InjOn (cm f) (Ioo (y0 - δ) (y0 + δ)) := by
  have ht00 : 0 < t0 := h.α0.trans ht0.1
  have ht01 : t0 ∈ Ico (0 : ℝ) 1 := ⟨ht00.le, ht0.2.trans h.β1⟩
  set w := value (c.run t0) with hw
  have hpw : pt w = c.run t0 := pt_value (run_ne_pole h ht01)
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  set O : Set ℂ := {v | v ≠ value (c.run 0)} ∩ {v | v ≠ 0} ∩ {v | pt v ∉ B} with hO
  have hOo : IsOpen O := (isOpen_ne.inter isOpen_ne).inter
    (h.closedB.isOpen_compl.preimage OnePoint.continuous_coe)
  have hwO : w ∈ O := by
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · have : c.run 0 = c.run t0 := by
        rw [← pt_value (run_ne_pole h h00), ← hpw, e]
      exact ht00.ne (eq_time h ht0 h00 this)
    · refine (h.off _ h.zeroU).1 ?_
      rw [← show pt w = pt 0 by rw [e], hpw]
      exact mem_image_of_mem _ (icc_of_J h ht0)
    · change pt w ∉ B
      rw [hpw]
      exact h.offB t0 ht0
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hOo.mem_nhds hwO)
  have hcy : f (pt (cis y0)) = pt w := by
    rw [hpw, ← h0]
    rfl
  have hnb : ∀ᶠ v in 𝓝[closedBall (0 : ℂ) 1] (cis y0), f (pt v) ∈ pt '' ball w r := by
    refine (chartCont h.ext (cis y0) (cis_closed y0)).preimage_mem_nhdsWithin ?_
    rw [hcy]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem pt (mem_ball_self hr))
  obtain ⟨δ1, hδ1, hδ1s⟩ := Metric.mem_nhdsWithin_iff.1 hnb
  obtain ⟨δ0, hδ0, τ, -, hτ⟩ := param h ht0 h0
  set δ := min (min δ0 δ1) 1 with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ0 hδ1) one_pos
  have hsub0 : Ioo (y0 - δ) (y0 + δ) ⊆ Ioo (y0 - δ0) (y0 + δ0) := by
    have : δ ≤ δ0 := (min_le_left _ _).trans (min_le_left _ _)
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hclose : ∀ y ∈ Ioo (y0 - δ) (y0 + δ), dist (cis y) (cis y0) < δ1 := by
    intro y hy
    have hd : |y - y0| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hle : δ ≤ δ1 := (min_le_left _ _).trans (min_le_right _ _)
    have e : cis y - cis y0 = cis y0 * (Complex.exp (Complex.I * ((y - y0 : ℝ) : ℂ)) - 1) := by
      unfold cis
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [dist_eq_norm, e, norm_mul, norm_cis', one_mul]
    exact lt_of_le_of_lt (Real.norm_exp_I_mul_ofReal_sub_one_le) (lt_of_lt_of_le hd hle)
  refine ⟨δ, hδpos, ?_⟩
  have key : ∀ a ∈ Ioo (y0 - δ) (y0 + δ), ∀ b ∈ Ioo (y0 - δ) (y0 + δ), a < b → cm f a ≠ cm f b := by
    intro a ha b hb hab he
    obtain ⟨ht1, ht1e⟩ := hτ a (hsub0 ha)
    set t1 := τ a with ht1d
    have ht1I : t1 ∈ Ico (0 : ℝ) 1 := ⟨(h.α0.trans ht1.1).le, ht1.2.trans h.β1⟩
    set w' := value (c.run t1) with hw'
    have hpw' : pt w' = c.run t1 := pt_value (run_ne_pole h ht1I)
    have h1 : cm f a = pt w' := by rw [hpw', ht1e]
    have h2 : cm f b = pt w' := by rw [← he, h1]
    have hle1 : δ ≤ 1 := min_le_right _ _
    have hπ : b - a < π := by
      have := Real.pi_gt_three
      linarith [ha.1, hb.2]
    obtain ⟨Γ, I, E, hIo, hEo, hdisj, -, hsplit, hunb, hsmall, hΓw, hΓz, p, q, hpq, harc, h0I⟩ :=
      chord h hab (by linarith [Real.pi_pos]) h1 h2
    have hΓr : Γ ⊆ closedBall w r := by
      intro v hv
      obtain ⟨s, hs, hse⟩ := hΓz v hv
      set z := ((1 - s : ℝ)) • cis a + s • cis b with hz
      have hzcl : z ∈ closedBall (0 : ℂ) 1 :=
        (convex_closedBall (0 : ℂ) 1) (cis_closed a) (cis_closed b) (by linarith [hs.2]) hs.1 (by ring)
      have hzd : z ∈ ball (cis y0) δ1 :=
        (convex_ball (cis y0) δ1) (hclose a ha) (hclose b hb) (by linarith [hs.2]) hs.1 (by ring)
      obtain ⟨v', hv', hve⟩ := hδ1s ⟨hzd, hzcl⟩
      have : v' = v := OnePoint.coe_injective (hve.trans hse.symm)
      exact ball_subset_closedBall (this ▸ hv')
    have hIr := hsmall w r hr.le hΓr
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, -⟩
    swap
    · exact (hrO (hIr (h0I hπ hp))).1.2 rfl
    rw [hp, hq] at harc
    have h0n : value (c.run 0) ∉ I := fun hc => (hrO (hIr hc)).1.1 rfl
    have hbef := before_outside h hsplit hΓw ht1 hpw'.symm h0n
    have haft := after_outside h hunb hΓw ht1 hpw'.symm
    have hconst : ∀ y ∈ Ioo a b, f (cpt y) = pt w' := by
      intro y hy
      have hy' : y ∈ Ioo (y0 - δ) (y0 + δ) := ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩
      obtain ⟨hs, hse⟩ := hτ y (hsub0 hy')
      set s := τ y with hsd
      have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨(h.α0.trans hs.1).le, hs.2.trans h.β1⟩
      have hv : cm f y = pt (value (c.run s)) := by rw [pt_value (run_ne_pole h hsI), hse]
      have hcl := harc y hy _ hv
      have hnE : value (c.run s) ∉ E := fun hc => by
        have := (hdisj.closure_left hEo)
        exact disjoint_left.1 this hcl hc
      rcases lt_trichotomy s t1 with hlt | heq | hgt
      · exact absurd (hbef s ⟨hsI.1, hlt⟩) hnE
      · change cm f y = pt w'
        rw [← hse, heq, hpw']
      · exact absurd (haft s ⟨hgt, hsI.2⟩) hnE
    exact not_const_on_arc h.ext hab (pt w') hconst
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd he (key a ha b hb hab)
  · exact hab
  · exact absurd he.symm (key b hb a ha hab)

/-- At an angle which shows the free arc the line time is strictly monotone. -/
lemma up_or_down (h : Setting f U c B α β) {y0 t0 : ℝ} (ht0 : t0 ∈ Ioo α β) (h0 : cm f y0 = c.run t0) :
    Up f c y0 ∨ Down f c y0 := by
  obtain ⟨δ0, hδ0, τ, hτc, hτ⟩ := param h ht0 h0
  obtain ⟨δ1, hδ1, hinj⟩ := inj_near h ht0 h0
  set δ := min δ0 δ1 with hδ
  have hδpos : 0 < δ := lt_min hδ0 hδ1
  have hs0 : Ioo (y0 - δ) (y0 + δ) ⊆ Ioo (y0 - δ0) (y0 + δ0) := by
    have : δ ≤ δ0 := min_le_left _ _
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hs1 : Ioo (y0 - δ) (y0 + δ) ⊆ Ioo (y0 - δ1) (y0 + δ1) := by
    have : δ ≤ δ1 := min_le_right _ _
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hτi : InjOn τ (Ioo (y0 - δ) (y0 + δ)) := by
    intro a ha b hb e
    refine hinj (hs1 ha) (hs1 hb) ?_
    rw [← (hτ a (hs0 ha)).2, ← (hτ b (hs0 hb)).2, e]
  have hval : ∀ y ∈ Ioo (y0 - δ) (y0 + δ), τ y ∈ Ico (0 : ℝ) 1 ∧ c.run (τ y) = cm f y := by
    intro y hy
    have := hτ y (hs0 hy)
    exact ⟨⟨(h.α0.trans this.1.1).le, this.1.2.trans h.β1⟩, this.2⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) (hτc.mono hs0) hτi with hm | hm
  · exact Or.inl ⟨δ, hδpos, τ, hm, hval⟩
  · exact Or.inr ⟨δ, hδpos, τ, hm, hval⟩

lemma not_both (h : Setting f U c B α β) {x t0 : ℝ} (ht0 : t0 ∈ Ioo α β) (h0 : cm f x = c.run t0)
    (hu : Up f c x) (hd : Down f c x) : False := by
  obtain ⟨ε1, hε1, τ1, hm1, hτ1⟩ := hu
  obtain ⟨ε2, hε2, τ2, hm2, hτ2⟩ := hd
  obtain ⟨δ, hδ, τ, -, hτ⟩ := param h ht0 h0
  set e := min (min ε1 ε2) δ with he
  have hepos : 0 < e := lt_min (lt_min hε1 hε2) hδ
  have hsub : ∀ r : ℝ, e ≤ r → Ioo (x - e) (x + e) ⊆ Ioo (x - r) (x + r) := fun r hr =>
    Ioo_subset_Ioo (by linarith) (by linarith)
  have h1 := hsub ε1 ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hsub ε2 ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hsub δ (min_le_right _ _)
  have heq : ∀ y ∈ Ioo (x - e) (x + e), τ1 y = τ2 y := by
    intro y hy
    obtain ⟨hJ, hr⟩ := hτ y (h3 hy)
    rw [eq_time h hJ (hτ1 y (h1 hy)).1 ((hτ1 y (h1 hy)).2.trans hr.symm),
      eq_time h hJ (hτ2 y (h2 hy)).1 ((hτ2 y (h2 hy)).2.trans hr.symm)]
  have ha : x ∈ Ioo (x - e) (x + e) := ⟨by linarith, by linarith⟩
  have hb : x + e / 2 ∈ Ioo (x - e) (x + e) := ⟨by linarith, by linarith⟩
  have l1 := hm1 (h1 ha) (h1 hb) (by linarith)
  have l2 := hm2 (h2 ha) (h2 hb) (by linarith)
  rw [heq x ha, heq _ hb] at l1
  exact lt_asymm l1 l2

lemma dir_nhds {s : Bool} {x : ℝ} (hx : Dir f c s x) : ∀ᶠ y in 𝓝 x, Dir f c s y := by
  have aux : ∀ ε > 0, ∀ y ∈ Ioo (x - ε / 2) (x + ε / 2), Ioo (y - ε / 2) (y + ε / 2) ⊆ Ioo (x - ε) (x + ε) :=
    fun ε _ y hy => Ioo_subset_Ioo (by linarith [hy.1]) (by linarith [hy.2])
  cases s
  · obtain ⟨ε, hε, τ, hm, hτ⟩ := (show Up f c x from hx)
    filter_upwards [Ioo_mem_nhds (show x - ε / 2 < x by linarith) (show x < x + ε / 2 by linarith)] with y hy
    exact (show Up f c y from ⟨ε / 2, by linarith, τ, hm.mono (aux ε hε y hy), fun z hz => hτ z (aux ε hε y hy hz)⟩)
  · obtain ⟨ε, hε, τ, hm, hτ⟩ := (show Down f c x from hx)
    filter_upwards [Ioo_mem_nhds (show x - ε / 2 < x by linarith) (show x < x + ε / 2 by linarith)] with y hy
    exact (show Down f c y from ⟨ε / 2, by linarith, τ, hm.mono (aux ε hε y hy), fun z hz => hτ z (aux ε hε y hy hz)⟩)

/-! ### One angle for each direction -/

/-- Two angles with one direction and one value of the free arc differ by full turns. -/
lemma same_dir (h : Setting f U c B α β) {s : Bool} {y1 y2 t1 : ℝ} (ht1 : t1 ∈ Ioo α β)
    (h1 : cm f y1 = c.run t1) (h2 : cm f y2 = c.run t1) (d1 : Dir f c s y1) (d2 : Dir f c s y2) :
    ∃ k : ℤ, y2 = y1 + 2 * π * k := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set k := ⌊(y2 - y1) / (2 * π)⌋ with hk
  refine ⟨k, ?_⟩
  set y3 := y2 + 2 * π * ((-k : ℤ) : ℝ) with hy3
  have h3 : cm f y3 = c.run t1 := by rw [hy3, cm_turn, h2]
  have d3 : Dir f c s y3 := dir_turn d2 (-k)
  have hlo : y1 ≤ y3 := by
    have := Int.floor_le ((y2 - y1) / (2 * π))
    rw [← hk, le_div_iff₀ h2π] at this
    rw [hy3]
    push_cast
    linarith
  have hhi : y3 < y1 + 2 * π := by
    have := Int.lt_floor_add_one ((y2 - y1) / (2 * π))
    rw [← hk, div_lt_iff₀ h2π] at this
    rw [hy3]
    push_cast
    linarith
  rcases eq_or_lt_of_le hlo with he | hlt
  · rw [hy3] at he
    push_cast at he
    linarith
  exfalso
  have ht1I : t1 ∈ Ico (0 : ℝ) 1 := ⟨(h.α0.trans ht1.1).le, ht1.2.trans h.β1⟩
  set w := value (c.run t1) with hw
  have hpw : pt w = c.run t1 := pt_value (run_ne_pole h ht1I)
  obtain ⟨Γ, I, E, hIo, hEo, hdisj, -, hsplit, hunb, hsmall, hΓw, hΓz, p, q, hpq, harc, -⟩ :=
    chord h hlt hhi (h1.trans hpw.symm) (h3.trans hpw.symm)
  have haft := after_outside h hunb hΓw ht1 hpw.symm
  have hends : p < q ∧ cm f p = c.run t1 ∧ cm f q = c.run t1 ∧ Dir f c s p ∧ Dir f c s q := by
    have h1' : cm f (y1 + 2 * π) = c.run t1 := by
      have := cm_turn f y1 1
      rw [Int.cast_one, mul_one] at this
      rw [this, h1]
    have d1' : Dir f c s (y1 + 2 * π) := by
      have := dir_turn d1 1
      rwa [Int.cast_one, mul_one] at this
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hlt, h1, h3, d1, d3⟩
    · exact ⟨hhi, h3, h1', d3, d1'⟩
  obtain ⟨hpq', hp, hq, dp, dq⟩ := hends
  have hbad : ∀ y ∈ Ioo p q, ∀ τy ∈ Ico (0 : ℝ) 1, c.run τy = cm f y → t1 < τy → False := by
    intro y hy τy hτy he hgt
    have hv : cm f y = pt (value (c.run τy)) := by rw [pt_value (run_ne_pole h hτy), he]
    exact disjoint_left.1 (hdisj.closure_left hEo) (harc y hy _ hv) (haft τy ⟨hgt, hτy.2⟩)
  cases s
  · obtain ⟨ε, hε, τ, hm, hτ⟩ := (show Up f c p from dp)
    set y := p + min ε (q - p) / 2 with hy
    have hmin : 0 < min ε (q - p) := lt_min hε (by linarith)
    have hpm : p ∈ Ioo (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
    have hym : y ∈ Ioo (p - ε) (p + ε) := by
      have := min_le_left ε (q - p)
      exact ⟨by linarith, by linarith⟩
    have hyq : y ∈ Ioo p q := by
      have := min_le_right ε (q - p)
      exact ⟨by linarith, by linarith⟩
    have hτp : τ p = t1 := eq_time h ht1 (hτ p hpm).1 ((hτ p hpm).2.trans hp)
    exact hbad y hyq (τ y) (hτ y hym).1 (hτ y hym).2 (hτp ▸ hm hpm hym hyq.1)
  · obtain ⟨ε, hε, τ, hm, hτ⟩ := (show Down f c q from dq)
    set y := q - min ε (q - p) / 2 with hy
    have hmin : 0 < min ε (q - p) := lt_min hε (by linarith)
    have hqm : q ∈ Ioo (q - ε) (q + ε) := ⟨by linarith, by linarith⟩
    have hym : y ∈ Ioo (q - ε) (q + ε) := by
      have := min_le_left ε (q - p)
      exact ⟨by linarith, by linarith⟩
    have hyq : y ∈ Ioo p q := by
      have := min_le_right ε (q - p)
      exact ⟨by linarith, by linarith⟩
    have hτq : τ q = t1 := eq_time h ht1 (hτ q hqm).1 ((hτ q hqm).2.trans hq)
    exact hbad y hyq (τ y) (hτ y hym).1 (hτ y hym).2 (hτq ▸ hm hym hqm hyq.2)

/-! ### One arc -/

/-- A continuous function which increases locally on an interval increases. -/
lemma strictMonoOn_of_local {T : ℝ → ℝ} {C : Set ℝ} (hC : OrdConnected C) (hT : ContinuousOn T C)
    (hloc : ∀ x ∈ C, ∃ ε > 0, StrictMonoOn T (Ioo (x - ε) (x + ε))) : StrictMonoOn T C := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ C := hC.out ha hb
  have key : ∀ m ∈ Icc a b, IsMaxOn T (Icc a b) m → m = b := by
    intro m hm hmax
    by_contra hne
    have hmb : m < b := lt_of_le_of_ne hm.2 hne
    obtain ⟨ε, hε, hmono⟩ := hloc m (hsub hm)
    set y := m + min ε (b - m) / 2 with hy
    have hmin : 0 < min ε (b - m) := lt_min hε (by linarith)
    have h1 := min_le_left ε (b - m)
    have h2 := min_le_right ε (b - m)
    have hyI : y ∈ Icc a b := ⟨by linarith [hm.1], by linarith⟩
    have := hmono (a := m) ⟨by linarith, by linarith⟩ (b := y) ⟨by linarith, by linarith⟩ (by linarith)
    exact absurd (hmax hyI) (not_le.2 this)
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) (hT.mono hsub)
  have hmb := key m hm hmax
  rw [hmb] at hmax
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  refine lt_of_le_of_ne (hmax haI) fun e => hab.ne (key a haI fun y hy => ?_)
  change T y ≤ T a
  rw [e]
  exact hmax hy

/-- The angles of one direction which show the free arc: the turns of one arc, which shows all of it. -/
lemma one_arc (h : Setting f U c B α β) {s : Bool} {θ : ℝ} (hθD : Dir f c s θ)
    (hθ : cm f θ ∈ c.run '' Ioo α β) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * π ∧ θ ∈ Ioo a b ∧
      {x | cm f x ∈ c.run '' Ioo α β ∧ Dir f c s x} = ⋃ k : ℤ, Ioo (a + 2 * π * k) (b + 2 * π * k) ∧
      ∀ t ∈ Ioo α β, ∃ y ∈ Ioo a b, cm f y = c.run t := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set ED := {x | cm f x ∈ c.run '' Ioo α β ∧ Dir f c s x} with hED
  have hEDo : IsOpen ED := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨⟨t, ht, hte⟩, hd⟩
    obtain ⟨δ, hδ, τ, -, hτ⟩ := param h ht hte.symm
    filter_upwards [dir_nhds hd, Ioo_mem_nhds (show x - δ < x by linarith) (show x < x + δ by linarith)]
      with y hy1 hy2
    exact ⟨⟨τ y, (hτ y hy2).1, (hτ y hy2).2⟩, hy1⟩
  set C := connectedComponentIn ED θ with hC
  have hθE : θ ∈ ED := ⟨hθ, hθD⟩
  have hθC : θ ∈ C := mem_connectedComponentIn hθE
  have hCo : IsOpen C := hEDo.connectedComponentIn
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCE : C ⊆ ED := connectedComponentIn_subset _ _
  -- the line time
  have hex : ∀ y ∈ ED, ∃ t ∈ Ioo α β, c.run t = cm f y := fun y hy => hy.1
  choose! T hTJ hTr using hex
  have hTloc : ∀ x ∈ ED, ∃ ε > 0, ContinuousOn T (Ioo (x - ε) (x + ε)) ∧
      StrictMonoOn (fun y => if s then -T y else T y) (Ioo (x - ε) (x + ε)) := by
    intro x hx
    obtain ⟨e1, he1, he1s⟩ := Metric.isOpen_iff.1 hEDo x hx
    rw [Real.ball_eq_Ioo] at he1s
    obtain ⟨δ, hδ, τ, hτc, hτ⟩ := param h (hTJ x hx) (hTr x hx).symm
    have hTτ : ∀ y ∈ Ioo (x - e1) (x + e1), y ∈ Ioo (x - δ) (x + δ) → T y = τ y := by
      intro y hy hy'
      have hJ := hTJ y (he1s hy)
      exact (h.free _ (hτ y hy').1 _ (icc_of_J h hJ) ((hTr y (he1s hy)).trans (hτ y hy').2.symm))
    have hmon : ∃ e2 > 0, ∃ σ : ℝ → ℝ, StrictMonoOn (fun y => if s then -σ y else σ y) (Ioo (x - e2) (x + e2)) ∧
        ∀ y ∈ Ioo (x - e2) (x + e2), σ y ∈ Ico (0 : ℝ) 1 ∧ c.run (σ y) = cm f y := by
      have hd := hx.2
      revert hd
      cases s
      · rintro ⟨e2, he2, σ, hm, hσ⟩
        exact ⟨e2, he2, σ, hm, hσ⟩
      · rintro ⟨e2, he2, σ, hm, hσ⟩
        exact ⟨e2, he2, σ, hm.neg, hσ⟩
    obtain ⟨e2, he2, σ, hm, hσ⟩ := hmon
    set e := min (min e1 e2) δ with he
    have hepos : 0 < e := lt_min (lt_min he1 he2) hδ
    have hsub : ∀ r : ℝ, e ≤ r → Ioo (x - e) (x + e) ⊆ Ioo (x - r) (x + r) := fun r hr =>
      Ioo_subset_Ioo (by linarith) (by linarith)
    have s1 := hsub e1 ((min_le_left _ _).trans (min_le_left _ _))
    have s2 := hsub e2 ((min_le_left _ _).trans (min_le_right _ _))
    have s3 := hsub δ (min_le_right _ _)
    have hTσ : ∀ y ∈ Ioo (x - e) (x + e), T y = σ y := by
      intro y hy
      have hJ := hTJ y (he1s (s1 hy))
      exact (eq_time h hJ (hσ y (s2 hy)).1 ((hσ y (s2 hy)).2.trans (hTr y (he1s (s1 hy))).symm)).symm
    refine ⟨e, hepos, (hτc.mono s3).congr fun y hy => hTτ y (s1 hy) (s3 hy), ?_⟩
    intro a ha b hb hab
    have := hm (s2 ha) (s2 hb) hab
    simp only [hTσ a ha, hTσ b hb]
    exact this
  have hTc : ContinuousOn T ED := by
    intro x hx
    obtain ⟨ε, hε, hc, -⟩ := hTloc x hx
    exact (hc.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  set T' := fun y => if s then -T y else T y with hT'
  have hT'c : ContinuousOn T' C := by
    rw [hT']
    cases s
    · exact hTc.mono hCE
    · exact (hTc.mono hCE).neg
  have hmono : StrictMonoOn T' C := by
    refine strictMonoOn_of_local hCp.ordConnected hT'c fun x hx => ?_
    obtain ⟨ε, hε, -, hm⟩ := hTloc x (hCE hx)
    exact ⟨ε, hε, hm⟩
  have hTeq : ∀ y y' : ℝ, y ∈ ED → y' ∈ ED → cm f y = cm f y' → T y = T y' := by
    intro y y' hy hy' e
    exact h.free _ (hTJ y' hy') _ (icc_of_J h (hTJ y hy)) (by rw [hTr y hy, hTr y' hy', e])
  have hnoturn : ∀ y ∈ C, y + 2 * π ∉ C := by
    intro y hy hc
    have he : cm f (y + 2 * π) = cm f y := by
      have := cm_turn f y 1
      rwa [Int.cast_one, mul_one] at this
    have hlt := hmono hy hc (by linarith)
    have := hTeq _ _ (hCE hc) (hCE hy) he
    simp only [hT', this, lt_self_iff_false] at hlt
  have hbdd : C ⊆ Icc (θ - 2 * π) (θ + 2 * π) := by
    intro y hy
    constructor
    · by_contra hc
      have : θ - 2 * π ∈ C := hCp.ordConnected.out hy hθC ⟨(not_le.1 hc).le, by linarith⟩
      exact hnoturn _ this (by rwa [sub_add_cancel])
    · by_contra hc
      have : θ + 2 * π ∈ C := hCp.ordConnected.out hθC hy ⟨by linarith, (not_le.1 hc).le⟩
      exact hnoturn _ hθC this
  have hbb : BddBelow C := bddBelow_Icc.mono hbdd
  have hba : BddAbove C := bddAbove_Icc.mono hbdd
  set a := sInf C with ha
  set b := sSup C with hb
  have hCab : C = Ioo a b := by
    refine Subset.antisymm (fun y hy => ?_) (IsConnected.Ioo_csInf_csSup_subset ⟨⟨θ, hθC⟩, hCp⟩ hbb hba)
    obtain ⟨e, he, hes⟩ := Metric.isOpen_iff.1 hCo y hy
    rw [Real.ball_eq_Ioo] at hes
    have h1 : y - e / 2 ∈ C := hes ⟨by linarith, by linarith⟩
    have h2 : y + e / 2 ∈ C := hes ⟨by linarith, by linarith⟩
    have l1 := csInf_le hbb h1
    have l2 := le_csSup hba h2
    exact ⟨by linarith, by linarith⟩
  have hθab : θ ∈ Ioo a b := hCab ▸ hθC
  have hab : a < b := hθab.1.trans hθab.2
  have hlen : b - a ≤ 2 * π := by
    by_contra hc
    have hc' := not_le.1 hc
    set y := a + (b - a - 2 * π) / 2 with hy
    have h1 : y ∈ C := by
      rw [hCab]
      exact ⟨by linarith, by linarith⟩
    have h2 : y + 2 * π ∈ C := by
      rw [hCab]
      exact ⟨by linarith, by linarith⟩
    exact hnoturn y h1 h2
  -- the arc shows all of the free arc
  have hall : Ioo α β ⊆ T '' C := by
    have hopen : IsOpen (T '' C) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, he, hes⟩ := Metric.isOpen_iff.1 hCo y hy
      rw [Real.ball_eq_Ioo] at hes
      have h1 : y - e / 2 ∈ C := hes ⟨by linarith, by linarith⟩
      have h2 : y + e / 2 ∈ C := hes ⟨by linarith, by linarith⟩
      have hI : Icc (y - e / 2) (y + e / 2) ⊆ C := hCp.ordConnected.out h1 h2
      have l1 := hmono h1 hy (by linarith)
      have l2 := hmono hy h2 (by linarith)
      have hiv : Ioo (T' (y - e / 2)) (T' (y + e / 2)) ⊆ T' '' C := fun v hv => by
        obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by linarith) (hT'c.mono hI) (Ioo_subset_Icc_self hv)
        exact mem_image_of_mem _ (hI hz)
      have hn : T' '' C ∈ 𝓝 (T' y) := mem_of_superset (Ioo_mem_nhds l1 l2) hiv
      cases s
      · simpa [hT'] using hn
      · have hn' : (fun v : ℝ => -v) ⁻¹' (T' '' C) ∈ 𝓝 (T y) := by
          refine continuous_neg.continuousAt.preimage_mem_nhds ?_
          simpa [hT'] using hn
        refine mem_of_superset hn' fun v hv => ?_
        obtain ⟨z, hz, he'⟩ := hv
        exact ⟨z, hz, by simpa [hT'] using he'⟩
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen
      ⟨T θ, hTJ θ hθE, mem_image_of_mem _ hθC⟩ ?_
    rintro t ⟨hcl, ht⟩
    -- an angle over the limit time
    have hK : IsCompact (Icc a b ∩ cm f ⁻¹' {c.run t}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_cm h.ext))
    have hmem : c.run t ∈ cm f '' Icc a b := by
      have hcI : IsClosed (cm f '' Icc a b) := (isCompact_Icc.image (continuous_cm h.ext)).isClosed
      have hsub : c.run '' (T '' C) ⊆ cm f '' Icc a b := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, Ioo_subset_Icc_self (hCab ▸ hy), ?_⟩
        exact (hTr y (hCE hy)).symm
      have hcw : ContinuousWithinAt c.run (T '' C) t :=
        (IGBlueprint.Lib.N1_2.continuousOn_run c t (icc_of_J h ht)).mono
          (by rintro _ ⟨y, hy, rfl⟩; exact icc_of_J h (hTJ y (hCE hy)))
      exact closure_minimal hsub hcI (hcw.mem_closure_image hcl)
    obtain ⟨y, hyab, hye⟩ := hmem
    have hyd : Dir f c s y := by
      have hud := up_or_down h ht hye
      -- points of `C` come near `y`
      have hfreq : ∀ e > 0, ∃ z ∈ C, z ∈ Ioo (y - e) (y + e) := by
        intro e he
        have hyc : y ∈ closure C := by
          rw [hCab, closure_Ioo hab.ne]
          exact hyab
        obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hyc e he
        rw [Real.dist_eq, abs_lt] at hd
        exact ⟨z, hz, by linarith [hd.2], by linarith [hd.1]⟩
      have hother : Dir f c (!s) y → Dir f c s y := by
        intro ho
        exfalso
        obtain ⟨e1, he1, he1s⟩ := Metric.mem_nhds_iff.1 (dir_nhds ho)
        obtain ⟨δ, hδ, τ, -, hτ⟩ := param h ht hye
        obtain ⟨z, hz, hzI⟩ := hfreq (min e1 δ) (lt_min he1 hδ)
        have z1 : z ∈ ball y e1 := by
          have := min_le_left e1 δ
          rw [Real.ball_eq_Ioo]
          exact ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
        have z2 : z ∈ Ioo (y - δ) (y + δ) := by
          have := min_le_right e1 δ
          exact ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
        have dz := (hCE hz).2
        have dz' : Dir f c (!s) z := he1s z1
        cases s
        · exact not_both h (hτ z z2).1 (hτ z z2).2.symm dz dz'
        · exact not_both h (hτ z z2).1 (hτ z z2).2.symm dz' dz
      cases s
      · rcases hud with hu | hd
        · exact hu
        · exact hother hd
      · rcases hud with hu | hd
        · exact hother hu
        · exact hd
    have hyE : y ∈ ED := ⟨⟨t, ht, hye.symm⟩, hyd⟩
    have hyC : y ∈ C := by
      obtain ⟨e, he, hes⟩ := Metric.isOpen_iff.1 hEDo y hyE
      have hyc : y ∈ closure C := by
        rw [hCab, closure_Ioo hab.ne]
        exact hyab
      obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hyc e he
      have hzb : z ∈ ball y e := by rwa [mem_ball, dist_comm]
      have hu : IsPreconnected (C ∪ ball y e) :=
        IsPreconnected.union z hz hzb hCp (convex_ball y e).isPreconnected
      exact hu.subset_connectedComponentIn (Or.inl hθC) (union_subset hCE hes) (Or.inr (mem_ball_self he))
    exact ⟨y, hyC, h.free t ht _ (icc_of_J h (hTJ y hyE)) ((hTr y hyE).trans hye)⟩
  have hshow : ∀ t ∈ Ioo α β, ∃ y ∈ Ioo a b, cm f y = c.run t := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := hall ht
    exact ⟨y, hCab ▸ hy, by rw [← hyt, hTr y (hCE hy)]⟩
  refine ⟨a, b, hab, hlen, hθab, ?_, hshow⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨y', hy', he⟩ := hall (hTJ y hy)
    have hcm : cm f y' = c.run (T y) := by rw [← he, hTr y' (hCE hy')]
    obtain ⟨k, hk⟩ := same_dir h (hTJ y hy) hcm (hTr y hy).symm (hCE hy').2 hy.2
    refine mem_iUnion.2 ⟨k, ?_⟩
    have := hCab ▸ hy'
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine iUnion_subset fun k y hy => ?_
    have hy' : y + 2 * π * ((-k : ℤ) : ℝ) ∈ C := by
      rw [hCab]
      push_cast
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hE := hCE hy'
    have e1 : y + 2 * π * ((-k : ℤ) : ℝ) + 2 * π * (k : ℝ) = y := by
      push_cast
      ring
    have d := dir_turn hE.2 k
    rw [e1] at d
    have hc := hE.1
    rw [cm_turn] at hc
    exact ⟨hc, d⟩

/-! ### The boundary and the landing -/

lemma on_circle (h : Setting f U c B α β) {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1) (hU : f (pt v) ∉ U) :
    cm f (Complex.arg v) = f (pt v) := by
  have h1 : ‖v‖ = 1 := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv) with hlt | heq
    · exact absurd (chart_mem h.ext (mem_ball_zero_iff.2 hlt)) hU
    · exact heq
  unfold cm
  rw [IGBlueprint.Lib.N1_4.cpt_arg h1]

lemma cis_arg {v : ℂ} (h1 : ‖v‖ = 1) : cis (Complex.arg v) = v :=
  OnePoint.coe_injective (IGBlueprint.Lib.N1_4.cpt_arg h1)

lemma frontier_shown (h : Setting f U c B α β) {z : Sph} (hz : z ∈ frontier U) : ∃ y, cm f y = z := by
  have hcl : closure U ⊆ (fun v => f (pt v)) '' closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (chartCont h.ext)).isClosed
    intro p hp
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := h.ext.1.2.2.1.surjOn hp
    exact ⟨v, ball_subset_closedBall hv, he⟩
  have hzU : z ∉ U := fun hc => by
    rw [h.ext.1.2.1.1.frontier_eq] at hz
    exact hz.2 hc
  obtain ⟨v, hv, rfl⟩ := hcl (frontier_subset_closure hz)
  exact ⟨_, on_circle h hv hzU⟩

/-- A path in `U` which tends to a point of the free arc lands at an angle of the circle. -/
lemma lands (h : Setting f U c B α β) {P : ℝ → Sph} {a t1 : ℝ} (ha : 0 < a) (hP : ContinuousOn P (Icc 0 a))
    (hU : ∀ t ∈ Ico 0 a, P t ∈ U) (ht1 : t1 ∈ Ioo α β) (hPa : P a = c.run t1) :
    ∃ θ, cm f θ = c.run t1 ∧ Tendsto (fun t => InverseOn f disc (P t)) (𝓝[<] a) (𝓝 (pt (cis θ))) := by
  set g : ℝ → ℂ := fun t => value (InverseOn f disc (P t)) with hg
  have hinv : ∀ t ∈ Ico 0 a, g t ∈ ball (0 : ℂ) 1 ∧ InverseOn f disc (P t) = pt (g t) ∧ f (pt (g t)) = P t := by
    intro t ht
    obtain ⟨x, hx, hxe⟩ := h.ext.1.2.2.1.surjOn (hU t ht)
    have := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ f x = P t) ⟨x, hx, hxe⟩
    obtain ⟨v, hv, hve⟩ := this.1
    have hI : InverseOn f disc (P t) = pt v := hve.symm
    have hgv : g t = v := by
      simp only [hg, hI]
      rfl
    refine ⟨hgv ▸ hv, by rw [hgv, hI], ?_⟩
    rw [hgv, hve]
    exact this.2
  have hlimit : ∀ (l : Filter ℝ) (v : ℂ) (z : Sph), MapClusterPt v l g →
      (∀ᶠ t in l, t ∈ Ico 0 a) → Tendsto P l (𝓝 z) → v ∈ closedBall (0 : ℂ) 1 ∧ f (pt v) = z := by
    intro l v z hcl hl hPl
    have hmem : ∀ᶠ t in l, g t ∈ closedBall (0 : ℂ) 1 :=
      hl.mono fun t ht => ball_subset_closedBall (hinv t ht).1
    have hv : v ∈ closedBall (0 : ℂ) 1 :=
      isClosed_closedBall.mem_of_frequently_of_tendsto (b := 𝓝 v ⊓ map g l) (f := id)
        (by
          have : NeBot (𝓝 v ⊓ map g l) := hcl
          exact (Eventually.filter_mono inf_le_right (show ∀ᶠ w in map g l, w ∈ closedBall (0 : ℂ) 1 from hmem)).frequently)
        (tendsto_id.mono_left inf_le_left)
    refine ⟨hv, ?_⟩
    have hmapne : NeBot (map g (l ⊓ comap g (𝓝 v))) := by
      rw [Filter.push_pull, inf_comm]
      exact hcl
    have hne : NeBot (l ⊓ comap g (𝓝 v)) := Filter.NeBot.of_map hmapne
    have h1 : Tendsto g (l ⊓ comap g (𝓝 v)) (𝓝[closedBall (0 : ℂ) 1] v) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, hmem.filter_mono inf_le_left⟩
    have h2 : Tendsto (fun t => f (pt (g t))) (l ⊓ comap g (𝓝 v)) (𝓝 (f (pt v))) :=
      (chartCont h.ext v hv).tendsto.comp h1
    have h3 : Tendsto (fun t => f (pt (g t))) (l ⊓ comap g (𝓝 v)) (𝓝 z) :=
      (hPl.mono_left inf_le_left).congr'
        ((hl.filter_mono inf_le_left).mono fun t ht => ((hinv t ht).2.2).symm)
    exact tendsto_nhds_unique h2 h3
  have hgc : ContinuousOn g (Ico 0 a) := by
    intro t0 ht0
    have hself : ∀ᶠ t in 𝓝[Ico 0 a] t0, t ∈ Ico 0 a := self_mem_nhdsWithin
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
      (hself.mono fun t ht => ball_subset_closedBall (hinv t ht).1) fun v _ hcl => ?_
    have hPl : Tendsto P (𝓝[Ico 0 a] t0) (𝓝 (P t0)) :=
      (hP t0 (Ico_subset_Icc_self ht0)).mono Ico_subset_Icc_self
    obtain ⟨hv, he⟩ := hlimit _ v _ hcl hself hPl
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv) with hlt | heq
      · exact mem_ball_zero_iff.2 hlt
      · refine absurd (hU t0 ht0) ?_
        have := cm_notMem h (Complex.arg v)
        unfold cm at this
        rw [IGBlueprint.Lib.N1_4.cpt_arg heq, he] at this
        exact this
    exact chart_inj h.ext hvb (hinv t0 ht0).1 (he.trans (hinv t0 ht0).2.2.symm)
  -- the limit
  set z := c.run t1 with hz
  set K := {v ∈ closedBall (0 : ℂ) 1 | f (pt v) = z} with hK
  have hzU : z ∉ U := fun hc => (h.off _ hc).1 (mem_image_of_mem _ (icc_of_J h ht1))
  have hKfin : K.Finite := by
    have hsub : ∀ s : Bool, (cis '' {y | cm f y = z ∧ Dir f c s y}).Subsingleton := by
      rintro s _ ⟨y1, ⟨e1, d1⟩, rfl⟩ _ ⟨y2, ⟨e2, d2⟩, rfl⟩
      obtain ⟨k, hk⟩ := same_dir h ht1 e1 e2 d1 d2
      have := congrArg (fun q : Sph => value q) (cpt_turn y1 k)
      rw [hk]
      exact this.symm
    refine ((hsub false).finite.union (hsub true).finite).subset fun v hv => ?_
    have h1 : ‖v‖ = 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv.1) with hlt | heq
      · exact absurd (hv.2 ▸ chart_mem h.ext (mem_ball_zero_iff.2 hlt)) hzU
      · exact heq
    have hcm : cm f (Complex.arg v) = z := (on_circle h hv.1 (hv.2 ▸ hzU)).trans hv.2
    rcases up_or_down h ht1 hcm with hu | hd
    · exact Or.inl ⟨_, ⟨hcm, hu⟩, cis_arg h1⟩
    · exact Or.inr ⟨_, ⟨hcm, hd⟩, cis_arg h1⟩
  have hev : ∀ᶠ t in 𝓝[<] a, t ∈ Ico 0 a := Ico_mem_nhdsLT ha
  have hPl : Tendsto P (𝓝[<] a) (𝓝 z) := by
    rw [← hPa]
    exact ((hP a ⟨ha.le, le_rfl⟩).mono Ico_subset_Icc_self).mono_left
      (le_of_eq (nhdsWithin_Ico_eq_nhdsLT ha).symm)
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt
    (u := g) (f := 𝓝[<] a)
    (le_principal_iff.2 (show closedBall (0 : ℂ) 1 ∈ map g (𝓝[<] a) from
      mem_map.2 (mem_of_superset hev fun t ht => ball_subset_closedBall (hinv t ht).1)))
  have hpK : p ∈ K := hlimit _ p _ hp hev hPl
  have htend : Tendsto g (𝓝[<] a) (𝓝 p) := by
    obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 (hKfin.diff (t := {p})).isClosed.isOpen_compl p
      (fun hc => hc.2 rfl)
    rw [Metric.tendsto_nhds]
    intro ε hε
    set e := min ε (r / 2) with he
    have hepos : 0 < e := lt_min hε (by linarith)
    suffices ∀ᶠ t in 𝓝[<] a, dist (g t) p < e from this.mono fun t ht => ht.trans_le (min_le_left _ _)
    by_contra hc
    have hfar : ∃ᶠ t in 𝓝[<] a, e ≤ dist (g t) p := (not_eventually.1 hc).mono fun t ht => not_lt.1 ht
    have hnear : ∃ᶠ t in 𝓝[<] a, dist (g t) p < e :=
      mapClusterPt_iff_frequently.1 hp _ (ball_mem_nhds p hepos)
    have hsph : ∃ᶠ t in 𝓝[<] a, g t ∈ sphere p e ∧ t ∈ Ico 0 a := by
      rw [(nhdsLT_basis a).frequently_iff]
      intro l hl
      have hIoo : ∀ᶠ t in 𝓝[<] a, t ∈ Ioo (max l 0) a := Ioo_mem_nhdsLT (max_lt hl ha)
      obtain ⟨u1, hu1, hu1I⟩ := (hnear.and_eventually hIoo).exists
      obtain ⟨u2, hu2, hu2I⟩ := (hfar.and_eventually hIoo).exists
      have hsub : uIcc u1 u2 ⊆ Ioo (max l 0) a := ordConnected_Ioo.uIcc_subset hu1I hu2I
      have hsub' : uIcc u1 u2 ⊆ Ico 0 a := fun t ht =>
        ⟨((le_max_right l 0).trans_lt (hsub ht).1).le, (hsub ht).2⟩
      have hcont : ContinuousOn (fun t => dist (g t) p) (uIcc u1 u2) :=
        (continuous_id.dist (continuous_const (y := p))).comp_continuousOn (hgc.mono hsub')
      obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc hcont
        (show e ∈ uIcc (dist (g u1) p) (dist (g u2) p) from
          mem_uIcc_of_le hu1.le hu2)
      exact ⟨t, ⟨(le_max_left l 0).trans_lt (hsub ht).1, (hsub ht).2⟩, hte, hsub' ht⟩
    have : NeBot (𝓝[<] a ⊓ 𝓟 {t | g t ∈ sphere p e ∧ t ∈ Ico 0 a}) := frequently_mem_iff_neBot.1 hsph
    obtain ⟨q, hq, hqc⟩ := (isCompact_sphere p e).exists_mapClusterPt
      (u := g) (f := 𝓝[<] a ⊓ 𝓟 {t | g t ∈ sphere p e ∧ t ∈ Ico 0 a})
      (le_principal_iff.2 (show sphere p e ∈ map g _ from
        mem_map.2 (mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun t ht => ht.1)))
    have hqK : q ∈ K := hlimit _ q _ hqc
      (mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun t ht => ht.2)
      (hPl.mono_left inf_le_left)
    rw [mem_sphere] at hq
    have hqp : q ≠ p := fun e' => by
      rw [e', dist_self] at hq
      exact hepos.ne hq
    have hqb : q ∈ ball p r := by
      rw [mem_ball, hq]
      exact (min_le_right _ _).trans_lt (by linarith)
    exact hrK hqb ⟨hqK, hqp⟩
  have hp1 : ‖p‖ = 1 := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hpK.1) with hlt | heq
    · exact absurd (hpK.2 ▸ chart_mem h.ext (mem_ball_zero_iff.2 hlt)) hzU
    · exact heq
  refine ⟨Complex.arg p, (on_circle h hpK.1 (hpK.2 ▸ hzU)).trans hpK.2, ?_⟩
  rw [cis_arg hp1]
  exact ((OnePoint.continuous_coe.tendsto p).comp htend).congr'
    (hev.mono fun t ht => (hinv t ht).2.1.symm)

#print axioms one_arc
#print axioms lands

end IGBlueprint.E4Side
