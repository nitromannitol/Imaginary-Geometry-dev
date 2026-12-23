import IGBlueprint.Lib.N34_4BandDefs

/-!
# A contact with a wall which the ray has already joined

The joined half of piece D2 of `bandReading` (node 34.4). If the ray and the wall ran together before the contact,
then they do so after it, in both samples, so the agreement of the two samples goes on along the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_2Fin (Co neg Fol)
open IGBlueprint.Lib.N28_4Fin (CR)

/-- Two time changes of an agreement glue: up to `s` along the order isomorphism, after `s` along `f`. -/
theorem pastEq_glue {x y : ℝ → ℂ} {s t u : ℝ} (hp : PastEq x y s t) (hsu : s < u) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc s u)) (hfm : StrictMonoOn f (Icc s u)) (hfs : f s = t)
    (hf : ∀ r ∈ Icc s u, y (f r) = x r) : PastEq x y u (f u) := by
  obtain ⟨σ, hσ⟩ := hp
  have htu : t < f u := by
    rw [← hfs]
    exact hfm (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu
  have hfge : ∀ r ∈ Icc s u, t ≤ f r := fun r hr => by
    rw [← hfs]; exact hfm.monotoneOn (left_mem_Icc.2 hsu.le) hr hr.1
  have hfle : ∀ r ∈ Icc s u, f r ≤ f u := fun r hr =>
    hfm.monotoneOn hr (right_mem_Icc.2 hsu.le) hr.2
  let g : Iic u → ℝ := fun r => if h : (r : ℝ) ≤ s then (σ ⟨r, h⟩ : ℝ) else f r
  have g1 : ∀ (r : Iic u) (h : (r : ℝ) ≤ s), g r = σ ⟨r, h⟩ := fun r h => dif_pos h
  have g2 : ∀ r : Iic u, ¬ (r : ℝ) ≤ s → g r = f r := fun r h => dif_neg h
  have mem : ∀ r : Iic u, ¬ (r : ℝ) ≤ s → (r : ℝ) ∈ Icc s u := fun r h => ⟨(not_le.1 h).le, r.2⟩
  have hg : ∀ r : Iic u, g r ∈ Iic (f u) := fun r => by
    by_cases h : (r : ℝ) ≤ s
    · rw [g1 r h]
      exact le_trans (σ ⟨r, h⟩).2 htu.le
    · rw [g2 r h]; exact hfle _ (mem r h)
  have hmono : StrictMono (fun r : Iic u => (⟨g r, hg r⟩ : Iic (f u))) := by
    intro a b hab
    have hab' : (a : ℝ) < b := hab
    refine Subtype.mk_lt_mk.2 ?_
    by_cases hb : (b : ℝ) ≤ s
    · have ha : (a : ℝ) ≤ s := hab'.le.trans hb
      rw [g1 a ha, g1 b hb]
      exact Subtype.coe_lt_coe.2 (σ.strictMono (Subtype.mk_lt_mk.2 hab'))
    · rw [g2 b hb]
      by_cases ha : (a : ℝ) ≤ s
      · rw [g1 a ha]
        refine lt_of_le_of_lt (σ ⟨a, ha⟩).2 ?_
        rw [← hfs]
        exact hfm (left_mem_Icc.2 hsu.le) (mem b hb) (not_le.1 hb)
      · rw [g2 a ha]
        exact hfm (mem a ha) (mem b hb) hab'
  have hsurj : Function.Surjective (fun r : Iic u => (⟨g r, hg r⟩ : Iic (f u))) := by
    rintro ⟨v, hv⟩
    by_cases h : v ≤ t
    · set r := σ.symm ⟨v, h⟩ with hr
      have hrs : (r : ℝ) ≤ s := r.2
      refine ⟨⟨r, hrs.trans hsu.le⟩, Subtype.ext ?_⟩
      show g ⟨r, hrs.trans hsu.le⟩ = v
      rw [g1 _ hrs]
      have : σ ⟨(r : ℝ), hrs⟩ = ⟨v, h⟩ := by
        show σ r = ⟨v, h⟩
        rw [hr, σ.apply_symm_apply]
      rw [this]
    · have h' : t < v := not_le.1 h
      have hv' : v ∈ Icc (f s) (f u) := ⟨by rw [hfs]; exact h'.le, hv⟩
      obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc hsu.le hfc hv'
      have hrs : ¬ r ≤ s := fun hle => by
        have : r = s := le_antisymm hle hr.1
        rw [this, hfs] at hrv
        exact h'.ne hrv
      refine ⟨⟨r, hr.2⟩, Subtype.ext ?_⟩
      show g ⟨r, hr.2⟩ = v
      rw [g2 _ hrs]; exact hrv
  refine ⟨StrictMono.orderIsoOfSurjective _ hmono hsurj, fun r => ?_⟩
  show y (g r) = x r
  by_cases h : (r : ℝ) ≤ s
  · rw [g1 r h]; exact hσ ⟨r, h⟩
  · rw [g2 r h]; exact hf _ (mem r h)

/-- Running together before two times gives earlier times of contact from which they run together forwards. -/
theorem co_of_coneg {w x : ℝ → ℂ} {r s : ℝ} (h : Co (neg w) (neg x) (-r) (-s)) :
    ∃ r' s', r' < r ∧ w r' = x s' ∧ Co w x r' s' := by
  obtain ⟨q, hq, ρ, hρ, F⟩ := h
  set m := (-r + q) / 2 with hm
  have h1 : -r < m := by rw [hm]; linarith
  have h2 : m < q := by rw [hm]; linarith
  have hmI : m ∈ Icc (-r) q := ⟨h1.le, h2.le⟩
  have hpos : ∀ a ∈ Icc (-r) q, x (-(ρ a)) = w (-a) := fun a ha => F.pos a ha
  have hsub : MapsTo (fun a : ℝ => -a) (Icc (-m) r) (Icc (-r) q) := fun a ha =>
    ⟨neg_le_neg ha.2, le_trans (by linarith [ha.1]) h2.le⟩
  refine ⟨-m, -(ρ m), by linarith, (hpos m hmI).symm, r, by linarith, fun a => -(ρ (-a)), ?_, ?_⟩
  · show -(ρ (- -m)) = -(ρ m)
    rw [neg_neg]
  · refine ⟨?_, ?_, fun a ha => ?_⟩
    · exact (F.cont.comp continuous_neg.continuousOn hsub).neg
    · intro a ha b hb hab
      exact neg_lt_neg (F.mono (hsub hb) (hsub ha) (neg_lt_neg hab))
    · show x (-(ρ (-a))) = w a
      rw [hpos (-a) (hsub ha), neg_neg]

/-- Walls which the ray never follows forwards were not followed before the contact either. -/
theorem not_coneg_of_never {w x : ℝ → ℂ} {r s : ℝ} (h : ∀ r' s', w r' = x s' → ¬ Co w x r' s') :
    ¬ Co (neg w) (neg x) (-r) (-s) := fun hc => by
  obtain ⟨r', s', -, hws, hco⟩ := co_of_coneg hc
  exact h r' s' hws hco

/-- The joined case: the two samples go on together along the wall. -/
theorem joined_beyond {x₁ x₂ w₁ w₂ : ℝ → ℂ} {s t r₁ r₂ ε : ℝ} (hp : PastEq x₁ x₂ s t) (hc : w₁ r₁ = x₁ s)
    (hε : 0 < ε) (σ : ℝ ≃o ℝ) (hσ : σ r₁ = r₂) (hσw : ∀ r, |r - r₁| < ε → w₂ (σ r) = w₁ r)
    (hco : Co (neg w₁) (neg x₁) (-r₁) (-s)) (h₁ : CR w₁ x₁ r₁ s) (h₂ : w₂ r₂ = x₂ t → CR w₂ x₂ r₂ t) :
    Beyond x₁ x₂ s t := by
  have hp' := hp
  obtain ⟨τ, hτ⟩ := hp'
  have htop : x₂ t = x₁ s := by
    have h := hτ ⟨s, show s ≤ s from le_rfl⟩
    have e : τ ⟨s, show s ≤ s from le_rfl⟩ = (⟨t, show t ≤ t from le_rfl⟩ : Iic t) := τ.map_top
    rwa [e] at h
  have hw₂ : w₂ r₂ = x₂ t := by
    rw [htop, ← hc, ← hσ]
    exact hσw r₁ (by rw [sub_self, abs_zero]; exact hε)
  -- after the contact the wall is followed in the first sample
  obtain ⟨q, hq, φ, hφ, F⟩ := h₁.keep hco
  -- before the contact it was followed in the second sample as well
  have hco₂ : Co (neg w₂) (neg x₂) (-r₂) (-t) := by
    obtain ⟨p, hp1, ρ, hρ, G⟩ := hco
    -- a short stretch before the contact
    set d := min (p - -r₁) (ε / 2) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdp : -r₁ + d ≤ p := by have := min_le_left (p - -r₁) (ε / 2); linarith
    have hdε : d ≤ ε / 2 := min_le_right _ _
    set q₂ := -(σ (r₁ - d)) with hq₂
    have hq₂r : -r₂ < q₂ := by
      rw [hq₂, ← hσ]
      exact neg_lt_neg (σ.strictMono (by linarith))
    have back : ∀ a ∈ Icc (-r₂) q₂, -(σ.symm (-a)) ∈ Icc (-r₁) (-r₁ + d) := by
      intro a ha
      have e1 : σ.symm (-a) ≤ r₁ := by
        rw [σ.symm_apply_le, hσ]; linarith [ha.1]
      have e2 : r₁ - d ≤ σ.symm (-a) := by
        rw [σ.le_symm_apply]; have := ha.2; rw [hq₂] at this; linarith
      exact ⟨neg_le_neg e1, by linarith⟩
    have inI : ∀ a ∈ Icc (-r₂) q₂, -(σ.symm (-a)) ∈ Icc (-r₁) p := fun a ha =>
      ⟨(back a ha).1, (back a ha).2.trans hdp⟩
    have ρle : ∀ b ∈ Icc (-r₁) p, -(ρ b) ≤ s := fun b hb => by
      have h := G.mono.monotoneOn (left_mem_Icc.2 hp1.le) hb hb.1
      rw [hρ] at h; linarith
    -- the time change of the past, as a function on the line
    set T : ℝ → ℝ := fun v => (τ ⟨min v s, min_le_right v s⟩ : ℝ) with hT
    have hTc : Continuous T :=
      continuous_subtype_val.comp (τ.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
    have hTe : ∀ v (hv : v ≤ s), T v = τ ⟨v, hv⟩ := fun v hv => by
      have : (⟨min v s, min_le_right v s⟩ : Iic s) = ⟨v, hv⟩ := Subtype.ext (min_eq_left hv)
      show (τ _ : ℝ) = _
      rw [this]
    have hTm : StrictMonoOn T (Iic s) := fun a ha b hb hab => by
      rw [hTe a ha, hTe b hb]
      exact Subtype.coe_lt_coe.2 (τ.strictMono (Subtype.mk_lt_mk.2 hab))
    have hTs : T s = t := by
      rw [hTe s le_rfl]
      exact congrArg Subtype.val τ.map_top
    refine ⟨q₂, hq₂r, fun a => -(T (-(ρ (-(σ.symm (-a)))))), ?_, ?_, ?_, ?_⟩
    · show -(T (-(ρ (-(σ.symm (- -r₂)))))) = -t
      rw [neg_neg, ← hσ, σ.symm_apply_apply, hρ, neg_neg, hTs]
    · refine (hTc.comp_continuousOn ?_).neg
      refine (G.cont.comp ?_ inI).neg
      exact (σ.symm.continuous.comp continuous_neg).neg.continuousOn
    · intro a ha b hb hab
      have h1 : -(σ.symm (-a)) < -(σ.symm (-b)) := neg_lt_neg (σ.symm.strictMono (neg_lt_neg hab))
      have h2 := G.mono (inI a ha) (inI b hb) h1
      have h3 := hTm (ρle _ (inI b hb)) (ρle _ (inI a ha)) (neg_lt_neg h2)
      exact neg_lt_neg h3
    · intro a ha
      have hb := inI a ha
      have hle := ρle _ hb
      show x₂ (- -(T (-(ρ (-(σ.symm (-a))))))) = w₂ (- a)
      rw [neg_neg, hTe _ hle]
      refine (hτ ⟨_, hle⟩).trans ?_
      have e1 := G.pos _ hb
      simp only [neg, neg_neg] at e1
      show x₁ (-(ρ (-(σ.symm (-a))))) = w₂ (-a)
      rw [e1]
      have hclose : |σ.symm (-a) - r₁| < ε := by
        have h1 := (back a ha).1
        have h2 := (back a ha).2
        rw [abs_lt]; constructor <;> linarith
      rw [← hσw _ hclose, σ.apply_symm_apply]
  obtain ⟨q', hq', ψ, hψ, H⟩ := (h₂ hw₂).keep hco₂
  -- a common stretch after the contact
  have hcont : ∀ᶠ r in 𝓝[≥] r₁, r ∈ Icc r₁ q ∧ σ r ∈ Icc r₂ q' ∧ |r - r₁| < ε := by
    have h1 : Icc r₁ q ∈ 𝓝[≥] r₁ := Icc_mem_nhdsGE hq
    have h2 : ∀ᶠ r in 𝓝[≥] r₁, σ r < q' := by
      have : σ r₁ < q' := by rw [hσ]; exact hq'
      exact nhdsWithin_le_nhds (σ.continuous.tendsto r₁ (Iio_mem_nhds this))
    have h3 : ∀ᶠ r in 𝓝[≥] r₁, |r - r₁| < ε := by
      refine nhdsWithin_le_nhds (Metric.ball_mem_nhds r₁ hε |> fun h => ?_)
      filter_upwards [h] with r hr
      rwa [Metric.mem_ball, Real.dist_eq] at hr
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with r a b c d
    exact ⟨a, ⟨by rw [← hσ]; exact σ.monotone d, b.le⟩, c⟩
  obtain ⟨m, hm1, hm⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hcont
  have hm1' : r₁ < m := hm1
  have hI : Icc r₁ m ⊆ Icc r₁ q := fun r hr => (hm hr).1
  -- the times of the ray on that stretch
  have hφm := F.mono.mono hI
  have hφc := F.cont.mono hI
  have hsu : s < φ m := by
    rw [← hφ]
    exact hφm (left_mem_Icc.2 hm1'.le) (right_mem_Icc.2 hm1'.le) hm1'
  have himg : φ '' Icc r₁ m = Icc s (φ m) := by
    have h := hφc.image_Icc_of_monotoneOn hm1'.le hφm.monotoneOn
    rwa [hφ] at h
  set e := Function.invFunOn φ (Icc r₁ m) with he
  have hmem : ∀ v ∈ Icc s (φ m), e v ∈ Icc r₁ m ∧ φ (e v) = v := fun v hv => by
    have hv' : v ∈ φ '' Icc r₁ m := by rw [himg]; exact hv
    exact ⟨Function.invFunOn_mem hv', Function.invFunOn_eq hv'⟩
  have hem : StrictMonoOn e (Icc s (φ m)) := fun a ha b hb hab => by
    by_contra h
    have h' := hφm.monotoneOn (hmem b hb).1 (hmem a ha).1 (not_lt.1 h)
    rw [(hmem a ha).2, (hmem b hb).2] at h'
    exact absurd hab (not_lt.2 h')
  have heimg : e '' Icc s (φ m) = Icc r₁ m := by
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (hmem v hv).1
    · have hv : φ r ∈ Icc s (φ m) := by rw [← himg]; exact ⟨r, hr, rfl⟩
      exact ⟨φ r, hv, hφm.injOn (hmem _ hv).1 hr (hmem _ hv).2⟩
  have hec : ContinuousOn e (Icc s (φ m)) := by
    have hres : Continuous fun v : Icc s (φ m) => (⟨e v, (hmem _ v.2).1⟩ : Icc r₁ m) := by
      refine Monotone.continuous_of_surjective (fun a b hab => ?_) (fun r => ?_)
      · exact Subtype.mk_le_mk.2 (hem.monotoneOn a.2 b.2 hab)
      · have : (r : ℝ) ∈ e '' Icc s (φ m) := by rw [heimg]; exact r.2
        obtain ⟨v, hv, hvr⟩ := this
        exact ⟨⟨v, hv⟩, Subtype.ext hvr⟩
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hres)
  have hes : e s = r₁ := by
    have hs : s ∈ Icc s (φ m) := left_mem_Icc.2 hsu.le
    refine hφm.injOn (hmem s hs).1 (left_mem_Icc.2 hm1'.le) ?_
    rw [(hmem s hs).2, hφ]
  set f : ℝ → ℝ := fun v => ψ (σ (e v)) with hf
  have hσI : MapsTo (fun v => σ (e v)) (Icc s (φ m)) (Icc r₂ q') := fun v hv => (hm (hmem v hv).1).2.1
  have hfc : ContinuousOn f (Icc s (φ m)) :=
    H.cont.comp (σ.continuous.comp_continuousOn hec) hσI
  have hfm : StrictMonoOn f (Icc s (φ m)) := fun a ha b hb hab =>
    H.mono (hσI ha) (hσI hb) (σ.strictMono (hem ha hb hab))
  have hfs : f s = t := by
    show ψ (σ (e s)) = t
    rw [hes, hσ, hψ]
  have hfx : ∀ v ∈ Icc s (φ m), x₂ (f v) = x₁ v := fun v hv => by
    have h1 := hm (hmem v hv).1
    calc x₂ (f v) = w₂ (σ (e v)) := H.pos _ (hσI hv)
      _ = w₁ (e v) := hσw _ h1.2.2
      _ = x₁ (φ (e v)) := (F.pos _ h1.1).symm
      _ = x₁ v := by rw [(hmem v hv).2]
  have htf : t < f (φ m) := by
    rw [← hfs]
    exact hfm (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu
  exact ⟨φ m, hsu, f (φ m), htf, pastEq_glue hp hsu hfc hfm hfs hfx⟩

end IGBlueprint.Lib.N34_4
