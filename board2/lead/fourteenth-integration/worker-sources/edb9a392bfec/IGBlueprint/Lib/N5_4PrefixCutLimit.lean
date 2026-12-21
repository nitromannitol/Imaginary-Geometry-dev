import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N5_4PrefixLanding

/-! Proper physical edge cuts accumulating at the reference first contact yield convergent mapped canonical prefixes. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_4

open N4_3Rep
local notation "I" => unitInterval

theorem mapped_landing_prefixes_of_cuts {c d : Curve} {F : SphereMap} {K : Set Sph}
    (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0)
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hFH : MapsTo F half half) (hF0 : F (pt 0) = pt 0)
    (hK : F '' K ⊆ halfᶜ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0:ℝ) 1)
    (hland : c.run t₀ ∈ K) (hne : c.run t₀ ≠ pt 0)
    (hdir : c.run '' Ioo 0 t₀ ⊆ half)
    (hcuts : ∀ s ∈ Ioo 0 t₀, ∃ u ∈ Ioo s t₀, ((c.part 0 u).map F).Prefix d) :
    ∀ t ∈ Ioc (0:ℝ) 1, (c.map F).run t ∈ F '' K →
      (c.map F).run '' Ioo 0 t ⊆ half →
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
        (∀ n, u n ∈ Ioo 0 t ∧ ((c.map F).part 0 (u n)).Prefix d) := by
  have hnt : ¬ c.trace.Subsingleton := by
    intro h
    apply hne
    rw [← h0]
    exact h ⟨t₀,⟨ht₀.1.le,ht₀.2⟩,rfl⟩ ⟨0,by simp,rfl⟩
  let p := N17_2Chart.comp F c.rep hFc (fun u => hc (N17_2Chart.rep_mem_trace c u))
  obtain ⟨hstrict,hcont,hsurj,hp0,hp1,hmap,hpart⟩ :=
    mapped_prefix_clock isClosed_closure.isCompact hc hFc hFi hnt
  let T : I := ⟨t₀,⟨ht₀.1.le,ht₀.2⟩⟩
  have hT0 : 0 < (Phi p T : ℝ) := by
    have h := hstrict (show (0:I) < T from ht₀.1)
    rw [hp0] at h
    exact h
  have hTland : (c.map F).run (Phi p T) ∈ F '' K := by rw [hmap]; exact mem_image_of_mem F hland
  have hTdir : (c.map F).run '' Ioo 0 (Phi p T : ℝ) ⊆ half := by
    rintro _ ⟨s,hs,rfl⟩
    let S : I := ⟨s,hs.1.le,hs.2.le.trans (Phi p T).2.2⟩
    obtain ⟨v,hv⟩ := hsurj S
    have hv0 : (0:I) < v := by
      by_contra hn
      have he := le_antisymm (le_of_not_gt hn) v.2.1
      rw [he,hp0] at hv
      exact hs.1.ne' (congrArg Subtype.val hv).symm
    have hvT : v < T := by
      by_contra hn
      have hh := hstrict.monotone (le_of_not_gt hn)
      rw [hv] at hh
      exact hs.2.not_ge hh
    rw [show s = (Phi p v : ℝ) from (congrArg Subtype.val hv).symm,hmap]
    exact hFH (hdir ⟨v,⟨hv0,hvT⟩,rfl⟩)
  intro t ht htK htdir
  have hteq : t = (Phi p T : ℝ) := by
    rcases lt_trichotomy t (Phi p T : ℝ) with hlt|heq|hgt
    · exact (hK htK (hTdir ⟨t,⟨ht.1,hlt⟩,rfl⟩)).elim
    · exact heq
    · exact (hK hTland (htdir ⟨Phi p T,⟨hT0,hgt⟩,rfl⟩)).elim
  let s : ℕ → ℝ := fun n => t₀ - t₀/((n:ℝ)+2)
  have hs (n : ℕ) : s n ∈ Ioo 0 t₀ := by
    have hn : (1:ℝ) < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv := div_lt_self ht₀.1 hn
    exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith [div_pos ht₀.1 (by positivity : (0:ℝ)<(n:ℝ)+2)]⟩
  choose v hv hpv using fun n => hcuts (s n) (hs n)
  have hsLim : Tendsto s atTop (𝓝 t₀) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat t₀
    have hh : Tendsto (fun n : ℕ => t₀ / ((n:ℝ)+2)) atTop (𝓝 0) := by
      simpa [Function.comp_def,Nat.cast_add] using h.comp (tendsto_add_atTop_nat 2)
    simpa [s] using tendsto_const_nhds.sub hh
  have hvLim : Tendsto v atTop (𝓝 t₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hsLim tendsto_const_nhds
      (fun n => (hv n).1.le) (fun n => (hv n).2.le)
  let V : ℕ → I := fun n => ⟨v n,⟨(hs n).1.le.trans (hv n).1.le,(hv n).2.le.trans ht₀.2⟩⟩
  have hVlim : Tendsto V atTop (𝓝 T) := tendsto_subtype_rng.2 hvLim
  let u := fun n => (Phi p (V n) : ℝ)
  have hu := continuous_subtype_val.continuousAt.tendsto.comp (hcont.continuousAt.tendsto.comp hVlim)
  refine ⟨u,hteq.symm ▸ hu,fun n => ?_⟩
  have hu0 : 0 < u n := by
    have hh := hstrict (show (0:I) < V n from (hs n).1.trans (hv n).1)
    rw [hp0] at hh
    exact hh
  have hut : u n < t := by rw [hteq]; exact hstrict (show V n < T from (hv n).2)
  refine ⟨⟨hu0,hut⟩,?_⟩
  rw [← hpart (V n)]
  exact hpv n

end IGBlueprint.Lib.N5_4
