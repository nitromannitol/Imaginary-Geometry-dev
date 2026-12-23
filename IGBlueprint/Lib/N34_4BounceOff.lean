import IGBlueprint.Lib.N31_7FinWorld
import IGBlueprint.Lib.N32_1FinDefs

/-!
# A ray and a wall at a contact which neither has visited before: the ray leaves the wall before it

The side condition `hoff` of `frame_cuts`: from the facts of the ray world (no reversed following) and from `hin`
(the two do not follow each other backwards).
-/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_2Fin (Co neg LocArc Fol)
open IGBlueprint.Lib.N32_1Fin (World pth)

/-- A map into an arc is continuous when read through the arc. -/
theorem arc_read {α β : ℝ → ℂ} {I J : Set ℝ} (hI : IsCompact I) (hα : ContinuousOn α I) (hi : InjOn α I)
    (hβ : ContinuousOn β J) (hsub : β '' J ⊆ α '' I) :
    ∃ g : ℝ → ℝ, ContinuousOn g J ∧ ∀ v ∈ J, g v ∈ I ∧ α (g v) = β v := by
  have h : ∀ v ∈ J, ∃ r ∈ I, α r = β v := fun v hv => hsub ⟨v, hv, rfl⟩
  choose! g hg hge using h
  refine ⟨g, ?_, fun v hv => ⟨hg v hv, hge v hv⟩⟩
  haveI : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have he : IsClosedEmbedding (I.restrict α) :=
    (continuousOn_iff_continuous_domRestrict.1 hα).isClosedEmbedding (injOn_iff_injective.1 hi)
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun v : J => (⟨g v, hg v v.2⟩ : I)) := by
    rw [he.isEmbedding.continuous_iff]
    have h2 : (I.restrict α) ∘ (fun v : J => (⟨g v, hg v v.2⟩ : I)) = J.restrict β := by
      funext v
      exact hge v v.2
    rw [h2]
    exact continuousOn_iff_continuous_domRestrict.1 hβ
  exact continuous_subtype_val.comp h1

/-- If the ray runs on the wall up to the contact, then the two follow each other backwards, or one follows the other
reversed. -/
theorem off_of_norev {x w : ℝ → ℂ} {p q : ℝ} (xc : Continuous x) (wc : Continuous w) (xa : LocArc x p)
    (wa : LocArc w q) (hm : w q = x p) (h₁ : ¬ Co (neg w) (neg x) (-q) (-p)) (h₂ : ¬ Co w (neg x) q (-p)) :
    ∃ η > 0, ∀ r < p, ∃ r' ∈ Ioo r p, x r' ∉ w '' Icc (q - η) (q + η) := by
  obtain ⟨d₁, hd₁, -, xi⟩ := xa
  obtain ⟨d₂, hd₂, -, wi⟩ := wa
  refine ⟨d₂, hd₂, fun r hr => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, hr₀, hr₀p⟩ : ∃ r₀, max r (p - d₁) < r₀ ∧ r₀ < p :=
    exists_between (max_lt hr (by linarith))
  have hr₀r : r < r₀ := (le_max_left _ _).trans_lt hr₀
  have hr₀d : p - d₁ < r₀ := (le_max_right _ _).trans_lt hr₀
  set I := Icc r₀ p with hI
  set K := Icc (q - d₂) (q + d₂) with hK
  have xiI : InjOn x I := xi.mono (Icc_subset_Icc hr₀d.le (by linarith))
  have hqK : q ∈ K := ⟨by linarith, by linarith⟩
  have hsub : x '' I ⊆ w '' K := by
    rintro _ ⟨v, hv, rfl⟩
    rcases hv.2.lt_or_eq with h | h
    · exact hcon v ⟨hr₀r.trans_le hv.1, h⟩
    · exact ⟨q, hqK, by rw [h]; exact hm⟩
  obtain ⟨g, gc, hg⟩ := arc_read isCompact_Icc wc.continuousOn wi xc.continuousOn hsub
  have pI : p ∈ I := ⟨hr₀p.le, le_rfl⟩
  have r0I : r₀ ∈ I := ⟨le_rfl, hr₀p.le⟩
  have gp : g p = q := wi (hg p pI).1 hqK ((hg p pI).2.trans hm.symm)
  have gi : InjOn g I := fun a ha b hb h => xiI ha hb (by rw [← (hg a ha).2, ← (hg b hb).2, h])
  -- the wall time, read back on the ray
  have back : ∀ J : Set ℝ, J ⊆ g '' I → J ⊆ K → ∃ f : ℝ → ℝ, ContinuousOn f J ∧ ∀ v ∈ J, f v ∈ I ∧ x (f v) = w v ∧
      g (f v) = v := by
    intro J hJ hJK
    have hs : w '' J ⊆ x '' I := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hJ hv
      exact ⟨a, ha, ((hg a ha).2).symm⟩
    obtain ⟨f, fc, hf⟩ := arc_read isCompact_Icc xc.continuousOn xiI wc.continuousOn hs
    refine ⟨f, fc, fun v hv => ⟨(hf v hv).1, (hf v hv).2, ?_⟩⟩
    exact wi (hg _ (hf v hv).1).1 (hJK hv) ((hg _ (hf v hv).1).2.trans (hf v hv).2)
  rcases gc.strictMonoOn_of_injOn_Icc' hr₀p.le gi with hmono | hanti
  · have hlt : g r₀ < q := gp ▸ hmono r0I pI hr₀p
    have hJ : Icc (g r₀) q ⊆ g '' I := by
      have h := intermediate_value_Icc hr₀p.le gc
      rwa [gp] at h
    obtain ⟨f, fc, hf⟩ := back _ hJ (Icc_subset_Icc (hg r₀ r0I).1.1 (by linarith))
    have fm : StrictMonoOn f (Icc (g r₀) q) := fun a ha b hb hab => by
      by_contra h
      have h' := hmono.monotoneOn (hf b hb).1 (hf a ha).1 (not_lt.1 h)
      rw [(hf b hb).2.2, (hf a ha).2.2] at h'
      exact absurd h' (not_le.2 hab)
    have fq : f q = p := by
      have hq : q ∈ Icc (g r₀) q := ⟨hlt.le, le_rfl⟩
      exact gi (hf q hq).1 pI ((hf q hq).2.2.trans gp.symm)
    have mt : MapsTo Neg.neg (Icc (-q) (-g r₀)) (Icc (g r₀) q) := fun v hv =>
      ⟨le_neg_of_le_neg hv.2, neg_le_of_neg_le hv.1⟩
    refine h₁ ⟨-g r₀, neg_lt_neg hlt, fun v => -f (-v), by simp [fq], ?_, ?_, ?_⟩
    · exact (fc.comp continuousOn_neg mt).neg
    · intro a ha b hb hab
      exact neg_lt_neg (fm (mt hb) (mt ha) (neg_lt_neg hab))
    · intro v hv
      simpa [neg] using (hf _ (mt hv)).2.1
  · have hlt : q < g r₀ := gp ▸ hanti r0I pI hr₀p
    have hJ : Icc q (g r₀) ⊆ g '' I := by
      have h := intermediate_value_Icc' hr₀p.le gc
      rwa [gp] at h
    obtain ⟨f, fc, hf⟩ := back _ hJ (Icc_subset_Icc (by linarith) (hg r₀ r0I).1.2)
    have fm : StrictAntiOn f (Icc q (g r₀)) := fun a ha b hb hab => by
      by_contra h
      have h' := hanti.antitoneOn (hf a ha).1 (hf b hb).1 (not_lt.1 h)
      rw [(hf b hb).2.2, (hf a ha).2.2] at h'
      exact absurd h' (not_le.2 hab)
    have fq : f q = p := by
      have hq : q ∈ Icc q (g r₀) := ⟨le_rfl, hlt.le⟩
      exact gi (hf q hq).1 pI ((hf q hq).2.2.trans gp.symm)
    refine h₂ ⟨g r₀, hlt, fun v => -f v, by simp [fq], ?_, ?_, ?_⟩
    · exact fc.neg
    · intro a ha b hb hab
      exact neg_lt_neg (fm ha hb hab)
    · intro v hv
      simpa [neg] using (hf v hv).2.1

/-- No ray of the world follows another reversed, at a point where they meet. -/
theorem norev_of {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} (Wd : World k e e' S) {f g : ℂ → PlaneRay}
    (hf : f = e ∨ f = e') (hg : g = e ∨ g = e') {a u : ℂ} (ha : a ∈ S) (hu : u ∈ S) {s t : ℝ}
    (h : pth f a s = pth g u t) : ¬ Co (pth f a) (neg (pth g u)) s (-t) := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · exact (Wd.cL a ha u hu s t h).norev
  · exact (Wd.oL a ha u hu s t h).rev
  · exact (Wd.oR a ha u hu s t h).rev
  · exact (Wd.cR a ha u hu s t h).norev

/-- "Do not follow each other backwards" passes to the other sample through the common past of the ray and the
common germ of the wall. -/
theorem noback_transfer {a₁ a₂ c₁ c₂ : ℝ → ℂ} {r₁ r₂ sc tc : ℝ} (σ : Iic sc ≃o Iic tc)
    (hσ : ∀ r : Iic sc, c₂ (σ r) = c₁ r) {ε : ℝ} (hε : 0 < ε) (σw : ℝ ≃o ℝ) (h0 : σw r₁ = r₂)
    (hw : ∀ r, |r - r₁| < ε → a₂ (σw r) = a₁ r) (h : ¬ Co (neg a₁) (neg c₁) (-r₁) (-sc)) :
    ¬ Co (neg a₂) (neg c₂) (-r₂) (-tc) := by
  rintro ⟨u, hu, τ, h1, hF⟩
  refine h ?_
  -- the wall time of the first sample, read in the second one
  set m : ℝ → ℝ := fun v => -σw (-v) with hm
  have mc : Continuous m := (σw.continuous.comp continuous_neg).neg
  have mm : StrictMono m := fun a b hab => neg_lt_neg (σw.strictMono (neg_lt_neg hab))
  have m0 : m (-r₁) = -r₂ := by simp [hm, h0]
  have hev : ∀ᶠ v in 𝓝 (-r₁), m v < u ∧ |(-v) - r₁| < ε := by
    refine (mc.continuousAt.eventually_lt_const (m0 ▸ hu)).and ?_
    have : ContinuousAt (fun v : ℝ => |(-v) - r₁|) (-r₁) := by fun_prop
    exact this.eventually_lt_const (by simpa using hε)
  obtain ⟨u', hu', hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds hev)
  have mmem : ∀ v ∈ Icc (-r₁) u', m v ∈ Icc (-r₂) u := fun v hv =>
    ⟨m0 ▸ mm.monotone hv.1, (hsub hv).1.le⟩
  have hr2u : -r₂ ∈ Icc (-r₂) u := ⟨le_rfl, hu.le⟩
  have τle : ∀ v ∈ Icc (-r₁) u', -τ (m v) ≤ tc := fun v hv => by
    have := hF.mono.monotoneOn hr2u (mmem v hv) (mmem v hv).1
    rw [h1] at this
    linarith
  -- the new reparametrization
  let ρ : Icc (-r₁) u' → ℝ := fun v => -(σ.symm ⟨-τ (m v), τle v v.2⟩ : ℝ)
  classical
  let σ' : ℝ → ℝ := fun v => if hv : v ∈ Icc (-r₁) u' then ρ ⟨v, hv⟩ else 0
  have σ'eq : ∀ v (hv : v ∈ Icc (-r₁) u'), σ' v = ρ ⟨v, hv⟩ := fun v hv => dif_pos hv
  have h0mem : -r₁ ∈ Icc (-r₁) u' := ⟨le_rfl, hu'.le⟩
  refine ⟨u', hu', σ', ?_, ?_, ?_, ?_⟩
  · rw [σ'eq _ h0mem]
    have e : (⟨-τ (m (-r₁)), τle _ h0mem⟩ : Iic tc) = σ ⟨sc, self_mem_Iic⟩ := by
      have top : σ ⟨sc, self_mem_Iic⟩ = ⟨tc, self_mem_Iic⟩ := by
        refine le_antisymm (σ ⟨sc, self_mem_Iic⟩).2 ?_
        have := σ.monotone (show σ.symm ⟨tc, self_mem_Iic⟩ ≤ ⟨sc, self_mem_Iic⟩ from (σ.symm ⟨tc, self_mem_Iic⟩).2)
        rwa [σ.apply_symm_apply] at this
      rw [top]
      exact Subtype.ext (by simp [m0, h1])
    show -(σ.symm ⟨-τ (m (-r₁)), τle _ h0mem⟩ : ℝ) = -sc
    rw [e, σ.symm_apply_apply]
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (Icc (-r₁) u').domRestrict σ' = ρ := funext fun v => σ'eq v v.2
    rw [e]
    have τc : Continuous (fun v : Icc (-r₁) u' => τ (m v)) :=
      hF.cont.comp_continuous (mc.comp continuous_subtype_val) (fun v => mmem v v.2)
    exact (continuous_subtype_val.comp (σ.symm.continuous.comp (Continuous.subtype_mk τc.neg _))).neg
  · intro a ha b hb hab
    rw [σ'eq a ha, σ'eq b hb]
    refine neg_lt_neg (Subtype.coe_lt_coe.2 (σ.symm.strictMono (Subtype.mk_lt_mk.2 ?_)))
    exact neg_lt_neg (hF.mono (mmem a ha) (mmem b hb) (mm hab))
  · intro v hv
    rw [σ'eq v hv]
    have h3 := hσ (σ.symm ⟨-τ (m v), τle v hv⟩)
    rw [σ.apply_symm_apply] at h3
    have h4 := hF.pos (m v) (mmem v hv)
    have h5 := hw (-v) (hsub hv).2
    simp only [neg, ρ, neg_neg] at h4 ⊢
    rw [← h3, h4, ← h5]
    simp [hm]

end IGBlueprint.Lib.N34_4
