import IGBlueprint.Lib.N34_4BounceLander

/-!
# Node 34.4: the helper ray at a contact from inside (FACT 1 of the bounce step), and between contacts

`ray_helper_of`: the ray `u` meets a wall `z` from one side of it, not coming along the wall. There is a helper ray from a
dyadic point which joins `u` just before the contact, has the same past in the two samples up to the contact, is fresh
there, and whatever it does beyond the contact in both samples the ray `u` does too.

`twins_neg`: while a ray of the lower angle is inside the window, the two samples cannot separate (`inner_twins_of` is
the upper angle).

The words of the past agreement are written out: `∃ σ : Iic s ≃o Iic t, ∀ r : Iic s, y (σ r) = x r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N32_2Fin (pth_ne)

/-! ### Uniqueness of the time change of pasts -/

/-- A time change of the whole line, restricted to a past. -/
theorem past_of_iso {x y : ℝ → ℂ} (Φ : ℝ ≃o ℝ) {s t : ℝ} (hs : Φ s = t) (h : ∀ r ≤ s, y (Φ r) = x r) :
    ∃ σ : Iic s ≃o Iic t, ∀ r : Iic s, y (σ r) = x r := by
  have hm : ∀ r : Iic s, Φ r ∈ Iic t := fun r => hs ▸ Φ.monotone r.2
  refine ⟨StrictMono.orderIsoOfSurjective (fun r : Iic s => (⟨Φ r, hm r⟩ : Iic t))
    (fun a b hab => Φ.strictMono (show (a : ℝ) < b from hab)) (fun τ => ?_), fun r => h r r.2⟩
  have h1 : Φ.symm τ ≤ s := by rw [← Φ.le_iff_le, Φ.apply_symm_apply, hs]; exact τ.2
  exact ⟨⟨Φ.symm τ, h1⟩, Subtype.ext (Φ.apply_symm_apply _)⟩

/-- If two time changes into `y` could be interchanged step by step down to minus infinity, `x` would return to its
starting point. -/
theorem past_descent {x : ℝ → ℂ} {u : ℂ} (hbot : Tendsto x atBot (𝓝 u)) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {r : ℝ} (hne : x r ≠ u)
    (hstep : ∀ ρ ≤ r, ∃ ρ' < ρ, g ρ' = f ρ ∧ x ρ' = x ρ) : ∃ a ≤ r, f a = g a := by
  choose! n hn using hstep
  set a : ℕ → ℝ := fun i => n^[i] r with ha
  have hsucc : ∀ i, a (i+1) = n (a i) := fun i => Function.iterate_succ_apply' n i r
  have hle : ∀ i, a i ≤ r := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hsucc]; exact (hn _ ih).1.le.trans ih
  have hx : ∀ i, x (a i) = x r := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hsucc, (hn _ (hle i)).2.2, ih]
  have hanti : Antitone a := antitone_nat_of_succ_le fun i => by
    rw [hsucc]; exact (hn _ (hle i)).1.le
  have hlim : Tendsto a atTop atBot ∨ ∃ l, Tendsto a atTop (𝓝 l) := by
    by_cases h : BddBelow (range a)
    · exact Or.inr ⟨_, tendsto_atTop_ciInf hanti h⟩
    · refine Or.inl (tendsto_atBot.2 fun b => ?_)
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddBelow_iff.1 h b
      exact eventually_atTop.2 ⟨i, fun j hj => (hanti hj).trans hi.le⟩
  rcases hlim with h | ⟨l, hl⟩
  · have h1 : Tendsto (fun i => x (a i)) atTop (𝓝 u) := hbot.comp h
    simp only [hx] at h1
    exact absurd (tendsto_nhds_unique tendsto_const_nhds h1) hne
  · have hl' : Tendsto (fun i => a (i+1)) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun i => g (a (i+1))) atTop (𝓝 (g l)) := (hg.tendsto l).comp hl'
    have h2 : (fun i => g (a (i+1))) = fun i => f (a i) := by
      funext i; rw [hsucc]; exact (hn _ (hle i)).2.1
    rw [h2] at h1
    refine ⟨l, le_of_tendsto' hl hle, ?_⟩
    exact tendsto_nhds_unique ((hf.tendsto l).comp hl) h1

/-- Two time changes of pasts between the same two paths are equal. -/
theorem past_iso_unique {x y : ℝ → ℂ} {u : ℂ} (hy : ∀ s, LocArc y s) (hbot : Tendsto x atBot (𝓝 u))
    (hne : ∀ r, x r ≠ u) {f g : ℝ ≃o ℝ} {s s' : ℝ} (h : ∀ r ≤ s, y (f r) = x r) (h' : ∀ r ≤ s', y (g r) = x r)
    {r : ℝ} (hr : r ≤ s) (hr' : r ≤ s') : f r = g r := by
  have hfc : Continuous f := f.continuous
  have hgc : Continuous g := g.continuous
  have hyf : ∀ ρ ≤ r, y (f ρ) = x ρ := fun ρ hρ => h ρ (hρ.trans hr)
  have hyg : ∀ ρ ≤ r, y (g ρ) = x ρ := fun ρ hρ => h' ρ (hρ.trans hr')
  by_contra hcon
  set A : Set ℝ := {ρ | f ρ = g ρ} ∩ Iic r with hA
  have hAc : IsClosed A := (isClosed_eq hfc hgc).inter isClosed_Iic
  rcases A.eq_empty_or_nonempty with he | hne'
  · have hdiff : ∀ ρ ≤ r, f ρ ≠ g ρ := fun ρ hρ e => by
      have : ρ ∈ A := ⟨e, hρ⟩
      rw [he] at this
      exact this
    have key : ∀ F G : ℝ ≃o ℝ, (∀ ρ ≤ r, y (F ρ) = x ρ) → (∀ ρ ≤ r, y (G ρ) = x ρ) → (∀ ρ ≤ r, F ρ ≠ G ρ) →
        ¬ F r < G r := by
      intro F G hF hG hd hlt
      have hall : ∀ ρ ≤ r, F ρ < G ρ := by
        intro ρ hρ
        by_contra hc
        have h0 : (0:ℝ) ∈ Icc (G ρ - F ρ) (G r - F r) := ⟨by linarith [not_lt.1 hc], by linarith⟩
        obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc hρ (G.continuous.sub F.continuous).continuousOn h0
        have hb0' : G b - F b = 0 := hb0
        exact hd b hb.2 (by linarith)
      obtain ⟨a, ha, e⟩ := past_descent hbot F.continuous G.continuous (hne r) (fun ρ hρ => by
        set q := G.symm (F ρ) with hq
        have hGq : G q = F ρ := G.apply_symm_apply _
        have hqρ : q < ρ := by
          rw [← G.lt_iff_lt, hGq]; exact hall ρ hρ
        exact ⟨q, hqρ, hGq, by rw [← hG q (hqρ.le.trans hρ), hGq, hF ρ hρ]⟩)
      exact hd a ha e
    rcases lt_or_gt_of_ne (hdiff r le_rfl) with hlt | hlt
    · exact key f g hyf hyg hdiff hlt
    · exact key g f hyg hyf (fun ρ hρ => (hdiff ρ hρ).symm) hlt
  · have hbdd : BddAbove A := ⟨r, fun _ h => h.2⟩
    set a := sSup A with ha
    have haA : a ∈ A := hAc.csSup_mem hne' hbdd
    have har : a < r := lt_of_le_of_ne haA.2 fun e => hcon (e ▸ haA.1)
    obtain ⟨d, hd, -, hinj⟩ := hy (f a)
    have hnb : Ioo (f a - d) (f a + d) ∈ 𝓝 (f a) := Ioo_mem_nhds (by linarith) (by linarith)
    have h1 : ∀ᶠ ρ in 𝓝 a, f ρ ∈ Ioo (f a - d) (f a + d) := hfc.continuousAt.preimage_mem_nhds hnb
    have h2 : ∀ᶠ ρ in 𝓝 a, g ρ ∈ Ioo (f a - d) (f a + d) :=
      hgc.continuousAt.preimage_mem_nhds (haA.1 ▸ hnb)
    obtain ⟨ρ, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT har : Ioo a r ∈ 𝓝[>] a)).exists
    have e : f ρ = g ρ := hinj (Ioo_subset_Icc_self h3) (Ioo_subset_Icc_self h4)
      (by rw [hyf ρ h5.2.le, hyg ρ h5.2.le])
    exact absurd (le_csSup hbdd ⟨e, h5.2.le⟩) (not_le.2 h5.1)

/-! ### The past of a ray which has joined another one -/

/-- A ray which has joined `x` at the time `m` in both samples, with the same past up to there, has the same past up to
every later time of `x` up to which `x` has. -/
theorem past_run {x x₂ y₁ y₂ : ℝ → ℂ} {φ E E₂ G : ℝ ≃o ℝ} {m c : ℝ} (hmc : m ≤ c)
    (hE : ∀ r ≥ m, y₁ (E r) = x r) (hE₂ : ∀ r ≥ φ m, y₂ (E₂ r) = x₂ r) (hG : G (E m) = E₂ (φ m))
    (hGy : ∀ q ≤ E m, y₂ (G q) = y₁ q) (hφ : ∀ r ≤ c, x₂ (φ r) = x r) :
    ∃ H : ℝ ≃o ℝ, H (E c) = E₂ (φ c) ∧ ∀ q ≤ E c, y₂ (H q) = y₁ q := by
  set g : ℝ ≃o ℝ := E.symm.trans (φ.trans E₂) with hg
  have hgv : ∀ q, g q = E₂ (φ (E.symm q)) := fun q => rfl
  obtain ⟨H, h1, h2⟩ := glue_iso G g (E m) (by rw [hgv, E.symm_apply_apply, hG])
  refine ⟨H, by rw [h2 _ (E.monotone hmc), hgv, E.symm_apply_apply], fun q hq => ?_⟩
  rcases le_total q (E m) with h | h
  · rw [h1 q h, hGy q h]
  · have h3 : m ≤ E.symm q := by rw [← E.le_iff_le, E.apply_symm_apply]; exact h
    have h4 : E.symm q ≤ c := by rw [← E.le_iff_le, E.apply_symm_apply]; exact hq
    rw [h2 q h, hgv, hE₂ _ (φ.monotone h3), hφ _ h4, ← hE _ h3, E.apply_symm_apply]

/-! ### A path on the line of a wall runs along it -/

/-- A path which, just before it meets `w` at a straightened point, stays on the straightened line, runs along `w`: in the
same direction (and then they came together) or in the opposite one. -/
theorem runs_along {x w : ℝ → ℂ} (hx : Continuous x) {s r₁ : ℝ} (hxa : LocArc x s) (hc : w r₁ = x s)
    {f : Flattening} (hf : f.straight (pass w) r₁) (hw : ContinuousAt w r₁) (hwc : Continuous w) {a : ℝ} (ha : a < s)
    (h0 : ∀ r ∈ Ioc a s, (f.F (x r)).im = 0) :
    Co (neg w) (neg x) (-r₁) (-s) ∨ Co w (neg x) r₁ (-s) := by
  obtain ⟨-, hf0, N, hN, hmono, hreal⟩ := hf
  change f.F (w r₁) = 0 at hf0
  change StrictMonoOn (fun t => (f.F (w t)).re) N at hmono
  change ∀ t ∈ N, (f.F (w t)).im = 0 at hreal
  obtain ⟨η, hη, hηN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  have hηI : Icc (r₁ - η) (r₁ + η) ⊆ N := by rwa [← Real.closedBall_eq_Icc]
  set h : ℝ → ℝ := fun q => (f.F (w q)).re with hh
  set g : ℝ → ℝ := fun r => (f.F (x r)).re with hg
  have hhc : Continuous h := Complex.continuous_re.comp (f.F.continuous.comp hwc)
  have hgc : Continuous g := Complex.continuous_re.comp (f.F.continuous.comp hx)
  have hr₁I : r₁ ∈ Icc (r₁ - η) (r₁ + η) := ⟨by linarith, by linarith⟩
  have hhr : h r₁ = 0 := by simp [hh, hf0]
  have hgs : g s = 0 := by simp [hg, ← hc, hf0]
  have hlo : h (r₁ - η) < 0 := hhr ▸ hmono (hηI ⟨le_rfl, by linarith⟩) (hηI hr₁I) (by linarith)
  have hhi : 0 < h (r₁ + η) := hhr ▸ hmono (hηI hr₁I) (hηI ⟨by linarith, le_rfl⟩) (by linarith)
  obtain ⟨d, hd, -, hinj⟩ := hxa
  have hgn : ∀ᶠ r in 𝓝 s, g r ∈ Ioo (h (r₁ - η)) (h (r₁ + η)) :=
    hgc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by rw [hgs]; exact hlo) (by rw [hgs]; exact hhi))
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.1 hgn
  obtain ⟨b, hb1, hb2⟩ : ∃ b, max (max a (s - d)) (s - ε) < b ∧ b < s :=
    exists_between (max_lt (max_lt ha (by linarith)) (by linarith))
  have hba : a < b := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hb1
  have hbd : s - d < b := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hb1
  have hbε : s - ε < b := lt_of_le_of_lt (le_max_right _ _) hb1
  have hgrange : ∀ r ∈ Icc b s, g r ∈ Ioo (h (r₁ - η)) (h (r₁ + η)) := fun r hr =>
    hεg (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hIm : ∀ r ∈ Icc b s, (f.F (x r)).im = 0 := fun r hr => h0 r ⟨hba.trans_le hr.1, hr.2⟩
  have hginj : InjOn g (Icc b s) := fun p hp q hq hpq => by
    refine hinj ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩ (f.F.injective ?_)
    exact Complex.ext hpq (by rw [hIm p hp, hIm q hq])
  have : CompactSpace (Icc b s) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hemb : IsEmbedding (fun r : Icc b s => g r) :=
    (Continuous.isClosedEmbedding (hgc.comp continuous_subtype_val)
      fun p q e => Subtype.ext (hginj p.2 q.2 e)).isEmbedding
  -- the inverse along a segment of the wall whose values are values of `g`
  have inv : ∀ p q : ℝ, p ≤ q → Icc p q ⊆ Icc (r₁ - η) (r₁ + η) → (∀ z ∈ Icc p q, h z ∈ g '' Icc b s) →
      ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ z ∈ Icc p q, ψ z ∈ Icc b s ∧ g (ψ z) = h z ∧ x (ψ z) = w z) := by
    intro p q hpq hsub hval
    have hch : ∀ z : Icc p q, ∃ r : Icc b s, g r = h z := fun z => by
      obtain ⟨r, hr, e⟩ := hval z z.2
      exact ⟨⟨r, hr⟩, e⟩
    choose ψ₀ hψ₀ using hch
    have hψc : Continuous ψ₀ := by
      rw [hemb.continuous_iff]
      have : (fun r : Icc b s => g r) ∘ ψ₀ = fun z : Icc p q => h z := funext hψ₀
      rw [this]; exact hhc.comp continuous_subtype_val
    refine ⟨fun z => ψ₀ (projIcc p q hpq z), continuous_subtype_val.comp (hψc.comp continuous_projIcc), fun z hz => ?_⟩
    simp only [projIcc_of_mem hpq hz]
    refine ⟨(ψ₀ ⟨z, hz⟩).2, hψ₀ ⟨z, hz⟩, f.F.injective (Complex.ext (hψ₀ ⟨z, hz⟩) ?_)⟩
    rw [hIm _ (ψ₀ ⟨z, hz⟩).2, hreal z (hηI (hsub hz))]
  have hbs : b ≤ s := hb2.le
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hbs hgc.continuousOn hginj with hinc | hdec
  · left
    have hgb : g b < 0 := hgs ▸ hinc ⟨le_rfl, hbs⟩ ⟨hbs, le_rfl⟩ hb2
    obtain ⟨q₀, hq₀, hq₀v⟩ := intermediate_value_Icc (show r₁ - η ≤ r₁ by linarith) hhc.continuousOn
      (show g b ∈ Icc (h (r₁ - η)) (h r₁) from ⟨(hgrange b ⟨le_rfl, hbs⟩).1.le, by rw [hhr]; exact hgb.le⟩)
    have hq₀r : q₀ < r₁ := lt_of_le_of_ne hq₀.2 fun e => by rw [e, hhr] at hq₀v; linarith
    have hsub : Icc q₀ r₁ ⊆ Icc (r₁ - η) (r₁ + η) := Icc_subset_Icc hq₀.1 (by linarith)
    have hmon : StrictMonoOn h (Icc q₀ r₁) := hmono.mono (hsub.trans hηI)
    have hval : ∀ z ∈ Icc q₀ r₁, h z ∈ g '' Icc b s := fun z hz => by
      have h1 : g b ≤ h z := hq₀v ▸ hmon.monotoneOn ⟨le_rfl, hq₀r.le⟩ hz hz.1
      have h2 : h z ≤ g s := by rw [hgs, ← hhr]; exact hmon.monotoneOn hz ⟨hq₀r.le, le_rfl⟩ hz.2
      exact intermediate_value_Icc hbs hgc.continuousOn ⟨h1, h2⟩
    obtain ⟨ψ, hψc, hψ⟩ := inv q₀ r₁ hq₀r.le hsub hval
    have hψr : ψ r₁ = s := by
      obtain ⟨h1, h2, -⟩ := hψ r₁ ⟨hq₀r.le, le_rfl⟩
      exact hginj h1 ⟨hbs, le_rfl⟩ (by rw [h2, hhr, hgs])
    have hneg : ∀ z ∈ Icc (-r₁) (-q₀), -z ∈ Icc q₀ r₁ := fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    refine ⟨-q₀, by linarith, fun z => -ψ (-z), by simp [hψr], ⟨(hψc.comp continuous_neg).neg.continuousOn,
      fun p hp q hq hpq => ?_, fun z hz => ?_⟩⟩
    · have h1 := hψ _ (hneg p hp)
      have h2 := hψ _ (hneg q hq)
      have h3 : h (-q) < h (-p) := hmon (hneg q hq) (hneg p hp) (by linarith)
      rw [← h1.2.1, ← h2.2.1] at h3
      exact neg_lt_neg ((hinc.lt_iff_lt h2.1 h1.1).1 h3)
    · change x (- -ψ (-z)) = w (-z)
      rw [neg_neg]; exact (hψ _ (hneg z hz)).2.2
  · right
    have hgb : 0 < g b := hgs ▸ hdec ⟨le_rfl, hbs⟩ ⟨hbs, le_rfl⟩ hb2
    obtain ⟨q₀, hq₀, hq₀v⟩ := intermediate_value_Icc (show r₁ ≤ r₁ + η by linarith) hhc.continuousOn
      (show g b ∈ Icc (h r₁) (h (r₁ + η)) from ⟨by rw [hhr]; exact hgb.le, (hgrange b ⟨le_rfl, hbs⟩).2.le⟩)
    have hq₀r : r₁ < q₀ := lt_of_le_of_ne hq₀.1 fun e => by rw [← e, hhr] at hq₀v; linarith
    have hsub : Icc r₁ q₀ ⊆ Icc (r₁ - η) (r₁ + η) := Icc_subset_Icc (by linarith) hq₀.2
    have hmon : StrictMonoOn h (Icc r₁ q₀) := hmono.mono (hsub.trans hηI)
    have hval : ∀ z ∈ Icc r₁ q₀, h z ∈ g '' Icc b s := fun z hz => by
      have h1 : g s ≤ h z := by rw [hgs, ← hhr]; exact hmon.monotoneOn ⟨le_rfl, hq₀r.le⟩ hz hz.1
      have h2 : h z ≤ g b := hq₀v ▸ hmon.monotoneOn hz ⟨hq₀r.le, le_rfl⟩ hz.2
      exact intermediate_value_Icc' hbs hgc.continuousOn ⟨h1, h2⟩
    obtain ⟨ψ, hψc, hψ⟩ := inv r₁ q₀ hq₀r.le hsub hval
    have hψr : ψ r₁ = s := by
      obtain ⟨h1, h2, -⟩ := hψ r₁ ⟨le_rfl, hq₀r.le⟩
      exact hginj h1 ⟨hbs, le_rfl⟩ (by rw [h2, hhr, hgs])
    refine ⟨q₀, hq₀r, fun z => -ψ z, by simp [hψr], ⟨hψc.neg.continuousOn, fun p hp q hq hpq => ?_, fun z hz => ?_⟩⟩
    · have h1 := hψ _ hp
      have h2 := hψ _ hq
      have h3 : h p < h q := hmon hp hq hpq
      rw [← h1.2.1, ← h2.2.1] at h3
      exact neg_lt_neg ((hdec.lt_iff_gt h1.1 h2.1).1 h3)
    · change x (- -ψ z) = w z
      rw [neg_neg]; exact (hψ _ hz).2.2

/-! ### The two samples -/

variable {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ}
  {h₁ h₂ : PlaneField}

/-- **FACT 1: the helper at a contact from inside.** `u` has angle `θ'`, the wall `z` has angle `θ`. -/
theorem ray_helper_of (hS : dyadicSeeds ⊤ ⊆ S) (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂)
    {W : Window} (hN : fieldCongr (sd k).r (restrictField W h₁) (restrictField W h₂)) {θ θ' : ℝ}
    (hθ : θ = π/2 ∨ θ = -π/2) (hθ' : θ' = π/2 ∨ θ' = -π/2) {u z : ℂ} (hu : u ∈ S) (hz : z ∈ S) {s t r₁ : ℝ}
    (hp : ∃ σ : Iic s ≃o Iic t, ∀ r : Iic s,
      pth (N32_1Fin.rays F θ' h₂) u (σ r) = pth (N32_1Fin.rays F θ' h₁) u r)
    (hc : pth (N32_1Fin.rays F θ h₁) z r₁ = pth (N32_1Fin.rays F θ' h₁) u s) {f : Flattening} {d : Side}
    (hf : f.straight (pass (pth (N32_1Fin.rays F θ h₁) z)) r₁)
    (hW : ∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) z r₁), 0 < d.sign * (f.F p).im → p ∈ points W)
    (hside : ∀ᶠ r in 𝓝 s, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F θ' h₁) u r)).im)
    (hin : ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) z)) (neg (pth (N32_1Fin.rays F θ' h₁) u)) (-r₁) (-s)) :
    ∃ v ∈ S, v ≠ z ∧ ∃ sc tc : ℝ,
      (∃ σ : Iic sc ≃o Iic tc, ∀ r : Iic sc,
        pth (N32_1Fin.rays F θ' h₂) v (σ r) = pth (N32_1Fin.rays F θ' h₁) v r) ∧
      (∃ ε > 0, ∃ τ : ℝ ≃o ℝ, τ s = sc ∧
        ∀ r, |r - s| < ε → pth (N32_1Fin.rays F θ' h₁) v (τ r) = pth (N32_1Fin.rays F θ' h₁) u r) ∧
      (∀ r < sc, pth (N32_1Fin.rays F θ' h₁) v sc ∉ (pass (pth (N32_1Fin.rays F θ' h₁) v)).earlier r) ∧
      ((∃ s' > sc, ∃ t' > tc, ∃ σ : Iic s' ≃o Iic t', ∀ r : Iic s',
          pth (N32_1Fin.rays F θ' h₂) v (σ r) = pth (N32_1Fin.rays F θ' h₁) v r) →
        ∃ s' > s, ∃ t' > t, ∃ σ : Iic s' ≃o Iic t', ∀ r : Iic s',
          pth (N32_1Fin.rays F θ' h₂) u (σ r) = pth (N32_1Fin.rays F θ' h₁) u r) := by
  have V₁ := A₁.view hθ'
  have V₂ := A₂.view hθ'
  set x := pth (N32_1Fin.rays F θ' h₁) u with hx
  set x₂ := pth (N32_1Fin.rays F θ' h₂) u with hx₂
  set w := pth (N32_1Fin.rays F θ h₁) z with hw
  have hr := V₁.ridge hu
  have hwr : Ridge w z := by
    rcases hθ with rfl | rfl
    · exact (A₁.view (Or.inl rfl)).ridge hz
    · exact (A₁.view (Or.inr rfl)).ridge hz
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨φ, hφs, hφv⟩ := iso_of_Iic σ
  have hφ : ∀ r ≤ s, x₂ (φ r) = x r := fun r hr => by rw [hφv r hr]; exact hσ ⟨r, hr⟩
  -- the ray is strictly on the side of the wall just before the contact
  have hnorev : ¬ Co w (neg x) r₁ (-s) := by
    have hθθ : θ = θ' ∨ θ = -θ' := by
      rcases hθ with rfl | rfl <;> rcases hθ' with rfl | rfl
      exacts [.inl rfl, .inr (by ring), .inr (by ring), .inl rfl]
    rcases hθθ with e | e
    · have hzw : pth (N32_1Fin.rays F θ' h₁) z = w := by rw [hw, e]
      have h1 := V₁.cL z hz u hu r₁ s
      rw [hzw] at h1
      exact (h1 hc).norev
    · have h1 := V₁.oR z hz u hu r₁ s (by rw [← e]; exact hc)
      rw [← e] at h1
      exact h1.rev
  have hstrict : ∀ a < s, ∃ r ∈ Ioo a s, 0 < d.sign * (f.F (x r)).im := by
    intro a ha
    by_contra hcon
    push Not at hcon
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hside
    obtain ⟨b, hb1, hb2⟩ : ∃ b, max a (s - ε) < b ∧ b < s := exists_between (max_lt ha (by linarith))
    have hsign : d.sign ≠ 0 := by cases d <;> norm_num [Side.sign]
    have h0 : ∀ r ∈ Ioc b s, (f.F (x r)).im = 0 := by
      intro r hr
      rcases hr.2.eq_or_lt with e | e
      · have h3 : f.F (w r₁) = 0 := hf.2.1
        rw [e, ← hc, h3, Complex.zero_im]
      have h1 := hεs (y := r) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.1, (le_max_right a (s - ε)).trans_lt hb1])
      have h2 := hcon r ⟨((le_max_left _ _).trans_lt hb1).trans hr.1, e⟩
      exact (mul_eq_zero.1 (le_antisymm h2 h1)).resolve_left hsign
    rcases runs_along hr.cont (hr.arc s) hc hf (hwr.cont.continuousAt) hwr.cont hb2 h0 with h | h
    · exact hin h
    · exact hnorev h
  obtain ⟨dx, hdx, -, hxinj⟩ := hr.arc s
  -- a simple time of `u`, just before the contact, strictly on the side and near the wall point
  have hWx : ∀ᶠ p in 𝓝 (x s), 0 < d.sign * (f.F p).im → p ∈ points W := hc ▸ hW
  obtain ⟨Nb, hNbs, hNbo, hxN⟩ := _root_.mem_nhds_iff.1 hWx
  have hxn : ∀ᶠ r in 𝓝 s, x r ∈ Nb := hr.cont.continuousAt.preimage_mem_nhds (hNbo.mem_nhds hxN)
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1 hxn
  obtain ⟨b, hb1, hb2⟩ : ∃ b, max (s - dx) (s - ε) < b ∧ b < s :=
    exists_between (max_lt (by linarith) (by linarith))
  obtain ⟨c, hcI, hcpos⟩ := hstrict b hb2
  have hsc : Continuous fun r => d.sign * (f.F (x r)).im :=
    continuous_const.mul (Complex.continuous_im.comp (f.F.continuous.comp hr.cont))
  have hUo : IsOpen (Ioo b s ∩ {r | 0 < d.sign * (f.F (x r)).im}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hsc)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo c ⟨hcI, hcpos⟩
  obtain ⟨t₀, ht₀, hsim⟩ := exists_sim_time V₁ hu (p := c - ρ) (q := c + ρ) (by linarith)
  have ht₀U : t₀ ∈ Ioo b s ∩ {r | 0 < d.sign * (f.F (x r)).im} := hρU (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht₀.1, ht₀.2])
  obtain ⟨⟨hbt, hts⟩, ht₀pos⟩ := ht₀U
  have hbdx : s - dx < b := (le_max_left _ _).trans_lt hb1
  have hbε : s - ε < b := (le_max_right _ _).trans_lt hb1
  have ht₀N : x t₀ ∈ Nb := hεN (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hne : x t₀ ≠ x s := fun e => hts.ne (hxinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e)
  have hxz : x t₀ ≠ z := by
    by_cases h : u = z
    · exact h ▸ pth_ne V₁ hu t₀
    · exact V₁.neL u hu z hz h t₀
  set R : ℝ := dist (x t₀) (x s) / 2 with hR
  have hR0 : 0 < R := by have := dist_pos.2 hne; positivity
  set O : Set ℂ := Nb ∩ {p | 0 < d.sign * (f.F p).im} ∩ ball (x t₀) R ∩ {z}ᶜ with hOdef
  have hOo : IsOpen O := ((hNbo.inter (isOpen_lt continuous_const
    (continuous_const.mul (Complex.continuous_im.comp f.F.continuous)))).inter isOpen_ball).inter isOpen_compl_singleton
  have hOm : O ∈ 𝓝 (x t₀) := hOo.mem_nhds ⟨⟨⟨ht₀N, ht₀pos⟩, mem_ball_self hR0⟩, hxz⟩
  have hOW : O ⊆ points W := fun p hp => hNbs hp.1.1.1 hp.1.1.2
  set δ : ℝ := min (t₀ - b) (s - t₀) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ t₀ - b := min_le_left _ _
  have hδ2 : δ ≤ s - t₀ := min_le_right _ _
  obtain ⟨v, hv, hvO, m, hm, E, E₂, G, hE, hE₂, hEO, hGm, T, hmT, -, hGy⟩ :=
    lander hS A₁ A₂ hN hθ' hu φ hsim hδ0 (fun r hr => hφ r (by linarith [hr.2])) (t₀ - δ - 1)
      (fun r hr => absurd hr.2 (by linarith [hr.1])) hOm hOW
  have hms : m < s := by linarith [hm.2]
  have hbm : b < m := by linarith [hm.1]
  set y₁ := pth (N32_1Fin.rays F θ' h₁) v with hy₁
  set y₂ := pth (N32_1Fin.rays F θ' h₂) v with hy₂
  obtain ⟨H, hHs, hHy⟩ := past_run hms.le hE hE₂ hGm (fun q hq => hGy q (hq.trans hmT.le)) hφ
  refine ⟨v, hv, hvO.2, E s, H (E s), past_of_iso H rfl hHy, ⟨s - m, by linarith, E, rfl, fun r hr =>
    hE r (by linarith [(abs_lt.1 hr).1])⟩, ?_, ?_⟩
  · -- the helper is fresh at the contact
    have hys : y₁ (E s) = x s := hE s hms.le
    intro r hr
    change y₁ (E s) ∉ (pass y₁).earlier r
    rw [hys]
    change x s ∉ closure (y₁ '' (univ ∩ Iic r))
    have hEr : E.symm r < s := by rw [← E.lt_iff_lt, E.apply_symm_apply]; exact hr
    have hsub : y₁ '' (univ ∩ Iic r) ⊆ closedBall (x t₀) R ∪ x '' Icc m (E.symm r) := by
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      rcases le_total q (E m) with h | h
      · exact Or.inl (ball_subset_closedBall (hEO q h).1.2)
      · have h1 : m ≤ E.symm q := by rw [← E.le_iff_le, E.apply_symm_apply]; exact h
        exact Or.inr ⟨E.symm q, ⟨h1, E.symm.monotone hq⟩, by
          have h2 := hE _ h1
          rw [E.apply_symm_apply] at h2
          exact h2.symm⟩
    intro h
    have h1 := closure_mono hsub h
    rw [closure_union, isClosed_closedBall.closure_eq, (isCompact_Icc.image (V₁.ridge hu).cont).isClosed.closure_eq] at h1
    rcases h1 with h1 | ⟨a, ha, e⟩
    · rw [mem_closedBall, dist_comm, hR] at h1
      linarith [dist_pos.2 hne]
    · have h2 : a < s := ha.2.trans_lt hEr
      exact h2.ne (hxinj ⟨by linarith [ha.1], by linarith⟩ ⟨by linarith, by linarith⟩ e)
  · -- what the helper does beyond the contact, `u` does too
    rintro ⟨s', hs', t', ht', σ', hσ'⟩
    obtain ⟨Φ, hΦs, hΦv⟩ := iso_of_Iic σ'
    have hΦ : ∀ q ≤ s', y₂ (Φ q) = y₁ q := fun q hq => by rw [hΦv q hq]; exact hσ' ⟨q, hq⟩
    have hΦH : Φ (E s) = H (E s) := past_iso_unique (V₂.ridge hv).arc (V₁.ridge hv).bot (pth_ne V₁ hv) hΦ hHy
      hs'.le le_rfl
    set g : ℝ ≃o ℝ := E.trans (Φ.trans E₂.symm) with hg
    have hgv : ∀ r, g r = E₂.symm (Φ (E r)) := fun r => rfl
    have hgs : g s = φ s := by rw [hgv, hΦH, hHs, E₂.symm_apply_apply]
    obtain ⟨P, hP1, hP2⟩ := glue_iso φ g s hgs.symm
    have hs'' : s < E.symm s' := by rw [← E.lt_iff_lt, E.apply_symm_apply]; exact hs'
    refine ⟨E.symm s', hs'', P (E.symm s'), ?_, past_of_iso P rfl fun r hr => ?_⟩
    · rw [← hφs, ← hP1 s le_rfl]; exact P.strictMono hs''
    rcases le_total r s with h | h
    · rw [hP1 r h]; exact hφ r h
    · have h1 : φ m ≤ g r := (φ.monotone hms.le).trans (hgs ▸ g.monotone h)
      have h2 : E r ≤ s' := by rw [← E.apply_symm_apply s', E.le_iff_le]; exact hr
      rw [hP2 r h]
      change pth (N32_1Fin.rays F θ' h₂) u (g r) = x r
      rw [← hE₂ _ h1, hgv, E₂.apply_symm_apply, hΦ _ h2, hE r (hms.le.trans h)]

/-- **Between contacts, the lower angle:** while a ray is inside the window the two samples cannot separate. -/
theorem twins_neg (hS : dyadicSeeds ⊤ ⊆ S) (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂)
    {W : Window} (hN : fieldCongr (sd k).r (restrictField W h₁) (restrictField W h₂)) {θ : ℝ}
    (hθ : θ = -π/2) {u : ℂ} (hu : u ∈ S) {s t : ℝ}
    (hp : ∃ σ : Iic s ≃o Iic t, ∀ r : Iic s,
      pth (N32_1Fin.rays F θ h₂) u (σ r) = pth (N32_1Fin.rays F θ h₁) u r)
    (hs : pth (N32_1Fin.rays F θ h₁) u s ∈ points W) :
    ∃ s' > s, ∃ t' > t, ∃ σ : Iic s' ≃o Iic t', ∀ r : Iic s',
      pth (N32_1Fin.rays F θ h₂) u (σ r) = pth (N32_1Fin.rays F θ h₁) u r := by
  have hθ' : θ = π/2 ∨ θ = -π/2 := Or.inr hθ
  have V₁ := A₁.view hθ'
  have V₂ := A₂.view hθ'
  set x := pth (N32_1Fin.rays F θ h₁) u with hx
  set x₂ := pth (N32_1Fin.rays F θ h₂) u with hx₂
  have hr := V₁.ridge hu
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨φ, hφs, hφv⟩ := iso_of_Iic σ
  have hφ : ∀ r ≤ s, x₂ (φ r) = x r := fun r hr => by rw [hφv r hr]; exact hσ ⟨r, hr⟩
  obtain ⟨d, hd, hdW⟩ := Metric.mem_nhds_iff.1 (hr.cont.continuousAt.preimage_mem_nhds (W.2.mem_nhds hs))
  have hnear : ∀ q, s - d < q → q < s + d → x q ∈ points W := fun q h1 h2 =>
    hdW (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨t₀, ht₀, hsim⟩ := exists_sim_time V₁ hu (p := s - d/2) (q := s) (by linarith)
  set δ : ℝ := min (d/2) (s - t₀) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith [ht₀.2])
  have hδ1 : δ ≤ d/2 := min_le_left _ _
  have hδ2 : δ ≤ s - t₀ := min_le_right _ _
  obtain ⟨v, hv, -, m, hm, E, E₂, G, hE, hE₂, -, hGm, T, hmT, hsT, hGy⟩ :=
    lander hS A₁ A₂ hN hθ' hu φ hsim hδ0 (fun r hr => hφ r (by linarith [hr.2])) s
      (fun r hr => hnear r (by linarith [hr.1, ht₀.1]) (by linarith [hr.2]))
      (W.2.mem_nhds (hnear t₀ (by linarith [ht₀.1]) (by linarith [ht₀.2]))) subset_rfl
  have hms : m < s := by linarith [hm.2]
  set y₁ := pth (N32_1Fin.rays F θ h₁) v with hy₁
  set y₂ := pth (N32_1Fin.rays F θ h₂) v with hy₂
  -- the two clocks of the helper agree up to the time of `u`
  obtain ⟨H, hHs, hHy⟩ := past_run hms.le hE hE₂ hGm (fun q hq => hGy q (hq.trans hmT.le)) hφ
  have hGs : G (E s) = E₂ (φ s) := by
    rw [← hHs]
    exact past_iso_unique (V₂.ridge hv).arc (V₁.ridge hv).bot (pth_ne V₁ hv) hGy hHy hsT.le le_rfl
  set g : ℝ ≃o ℝ := E.trans (G.trans E₂.symm) with hg
  have hgv : ∀ r, g r = E₂.symm (G (E r)) := fun r => rfl
  have hgs : g s = φ s := by rw [hgv, hGs, E₂.symm_apply_apply]
  obtain ⟨P, hP1, hP2⟩ := glue_iso φ g s hgs.symm
  have hs'' : s < E.symm T := by rw [← E.lt_iff_lt, E.apply_symm_apply]; exact hsT
  refine ⟨E.symm T, hs'', P (E.symm T), ?_, past_of_iso P rfl fun r hr => ?_⟩
  · rw [← hφs, ← hP1 s le_rfl]; exact P.strictMono hs''
  rcases le_total r s with h | h
  · rw [hP1 r h]; exact hφ r h
  · have h1 : φ m ≤ g r := (φ.monotone hms.le).trans (hgs ▸ g.monotone h)
    have h2 : E r ≤ T := by rw [← E.apply_symm_apply T, E.le_iff_le]; exact hr
    rw [hP2 r h]
    change pth (N32_1Fin.rays F θ h₂) u (g r) = x r
    rw [← hE₂ _ h1, hgv, E₂.apply_symm_apply, hGy _ h2, hE r (hms.le.trans h)]

end IGBlueprint.Lib.N34_4
