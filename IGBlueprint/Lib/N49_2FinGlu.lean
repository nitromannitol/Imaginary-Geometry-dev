import IGBlueprint.Lib.N49_2FinTow
import IGBlueprint.Lib.N36_2FinCmp

/-!
# Node 49.2: gluing nested paths

`half_of_img`: a chart maps only interior points into the open image. `glue`: paths `γ n` on the unit interval with `γ (n+1) ∘ ι n = γ n`
which tend to one point outside the ranges of `J n` are the parts of one path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- **A chart maps only interior points into the open image.** -/
theorem half_of_img {f : SphereMap} {U : Region} (h : Extended f half U) (hU : U ⊆ half) {y : Sph} (hy : y ∈ closure half) (hf : f y ∈ U) :
    y ∈ half := by
  obtain ⟨x, hx, e⟩ := h.1.2.2.1.surjOn hf
  by_contra hn
  have hne : x ≠ y := fun e' => hn (e' ▸ hx)
  obtain ⟨O₁, O₂, o1, o2, m1, m2, hd⟩ := t2_separation hne
  have hpole : pole ∉ U := fun h' => by obtain ⟨w, -, hw⟩ := hU h'; exact OnePoint.coe_ne_infty w hw
  have h1 : IsOpen (f '' (half ∩ O₁)) := by
    have e2 : half ∩ O₁ = pt '' (pt ⁻¹' (half ∩ O₁)) := by
      refine (image_preimage_eq_of_subset ?_).symm
      rintro _ ⟨⟨w, -, rfl⟩, -⟩; exact ⟨w, rfl⟩
    rw [e2]
    refine N36_2Fin.open_img h.1 hpole ((N36_2Fin.open_half.inter o1).preimage OnePoint.continuous_coe) ?_
    rintro w ⟨h', -⟩; exact N36_2Fin.half_mem.1 h'
  have h2 : ∀ᶠ z in 𝓝[closure half] y, f z ∈ f '' (half ∩ O₁) :=
    (h.2 y hy).eventually_mem (h1.mem_nhds ⟨x, ⟨hx, m1⟩, e⟩)
  have h3 : ∀ᶠ z in 𝓝[half] y, f z ∈ f '' (half ∩ O₁) := h2.filter_mono (nhdsWithin_mono _ subset_closure)
  have h4 : ∀ᶠ z in 𝓝[half] y, z ∈ O₂ := mem_nhdsWithin_of_mem_nhds (o2.mem_nhds m2)
  have : (𝓝[half] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  obtain ⟨z, ⟨⟨z', ⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
  have : z' = z := h.1.2.2.1.injOn a1 a5 a3
  exact disjoint_left.1 hd a2 (this ▸ a4)

section Glue

variable {ι : ℕ → I → I} {J : ℕ → I → I} {γ : ℕ → I → Sph} {x₀ : Sph}

/-- The parameters of a path in a later path. -/
theorem lift_le (eJ : ∀ n t, J (n+1) (ι n t) = J n t) (eγ : ∀ n t, γ (n+1) (ι n t) = γ n t) {n m : ℕ} (h : n ≤ m) (t : I) :
    ∃ t', J m t' = J n t ∧ γ m t' = γ n t := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨t, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨t', h1, h2⟩ := ih
    exact ⟨ι m t', (eJ m t').trans h1, (eγ m t').trans h2⟩

theorem same_val (hJ : ∀ n, StrictMono (J n)) (eJ : ∀ n t, J (n+1) (ι n t) = J n t) (eγ : ∀ n t, γ (n+1) (ι n t) = γ n t) {n m : ℕ} {t t' : I}
    (h : J n t = J m t') : γ n t = γ m t' := by
  obtain ⟨a, a1, a2⟩ := lift_le eJ eγ (le_max_left n m) t
  obtain ⟨b, b1, b2⟩ := lift_le eJ eγ (le_max_right n m) t'
  have : a = b := (hJ _).injective (a1.trans (h.trans b1.symm))
  rw [← a2, ← b2, this]

/-- **The path with the given parts.** -/
theorem glue (hJ : ∀ n, StrictMono (J n)) (cJ : ∀ n, Continuous (J n)) (eJ : ∀ n t, J (n+1) (ι n t) = J n t)
    (j0 : Tendsto (fun n => J n 0) atTop (𝓝 0)) (j1 : Tendsto (fun n => J n 1) atTop (𝓝 1)) (cγ : ∀ n, Continuous (γ n))
    (eγ : ∀ n t, γ (n+1) (ι n t) = γ n t) (g0 : Tendsto (fun n => γ n 0) atTop (𝓝 x₀)) (g1 : Tendsto (fun n => γ n 1) atTop (𝓝 x₀))
    (hO : ∀ O ∈ 𝓝 x₀, ∀ᶠ n in atTop, ∀ m, n ≤ m → ∀ t, J m t ∉ Icc (J n 0) (J n 1) → γ m t ∈ O) :
    ∃ g : I → Sph, Continuous g ∧ (∀ n t, g (J n t) = γ n t) ∧ g 0 = x₀ ∧ g 1 = x₀ := by
  let g : I → Sph := fun s => if h : ∃ p : ℕ × I, J p.1 p.2 = s then γ h.choose.1 h.choose.2 else x₀
  have hg : ∀ n t, g (J n t) = γ n t := fun n t => by
    have h : ∃ p : ℕ × I, J p.1 p.2 = J n t := ⟨(n, t), rfl⟩
    show (if h : ∃ p : ℕ × I, J p.1 p.2 = J n t then γ h.choose.1 h.choose.2 else x₀) = _
    rw [dite_eq_left h]; exact same_val hJ eJ eγ h.choose_spec
  have hg' : ∀ s, (¬ ∃ p : ℕ × I, J p.1 p.2 = s) → g s = x₀ := fun s h => dite_eq_right h
  have t0 : ∀ t : I, (0 : I) ≤ t := fun t => t.2.1
  have t1 : ∀ t : I, t ≤ (1 : I) := fun t => t.2.2
  have e0 : g 0 = x₀ := by
    by_cases h : ∃ p : ℕ × I, J p.1 p.2 = 0
    · obtain ⟨⟨n, t⟩, h⟩ := h
      have h1 : t = 0 := le_antisymm ((hJ n).le_iff_le.1 (by rw [show J n t = 0 from h]; exact t0 _)) (t0 _)
      subst h1
      refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) g0
      filter_upwards [eventually_ge_atTop n] with m hm
      obtain ⟨t', h2, h3⟩ := lift_le eJ eγ hm 0
      have h4 : t' = 0 := le_antisymm ((hJ m).le_iff_le.1 (by rw [h2, show J n 0 = 0 from h]; exact t0 _)) (t0 _)
      rw [(congrArg g h.symm).trans (hg n 0), ← h3, h4]
    · exact hg' _ h
  have e1 : g 1 = x₀ := by
    by_cases h : ∃ p : ℕ × I, J p.1 p.2 = 1
    · obtain ⟨⟨n, t⟩, h⟩ := h
      have h1 : t = 1 := le_antisymm (t1 _) ((hJ n).le_iff_le.1 (by rw [show J n t = 1 from h]; exact t1 _))
      subst h1
      refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) g1
      filter_upwards [eventually_ge_atTop n] with m hm
      obtain ⟨t', h2, h3⟩ := lift_le eJ eγ hm 1
      have h4 : t' = 1 := le_antisymm (t1 _) ((hJ m).le_iff_le.1 (by rw [h2, show J n 1 = 1 from h]; exact t1 _))
      rw [(congrArg g h.symm).trans (hg n 1), ← h3, h4]
    · exact hg' _ h
  -- outside the range of `J n` the path is near `x₀`
  have far : ∀ O ∈ 𝓝 x₀, ∀ᶠ n in atTop, ∀ s, s ∉ Icc (J n 0) (J n 1) → g s ∈ O := fun O h => by
    filter_upwards [hO O h] with n hn s hs
    by_cases h1 : ∃ p : ℕ × I, J p.1 p.2 = s
    · obtain ⟨⟨m, t⟩, h1⟩ := h1
      obtain ⟨t', h2, h3⟩ := lift_le eJ eγ (le_max_right n m) t
      have h4 : J (max n m) t' = s := h2.trans h1
      rw [← h4, hg]
      exact hn _ (le_max_left _ _) _ (by rw [h4]; exact hs)
    · rw [hg' _ h1]; exact mem_of_mem_nhds h
  have hsur : ∀ n s, s ∈ Icc (J n 0) (J n 1) → ∃ t, J n t = s := fun n s hs => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) (cJ n).continuousOn hs
    exact ⟨t, ht⟩
  -- the path is continuous on the range of `J n`
  have near : ∀ n, ContinuousOn g (Icc (J n 0) (J n 1)) := fun n => by
    have hm : ∀ t, J n t ∈ Icc (J n 0) (J n 1) := fun t => ⟨(hJ n).monotone (t0 t), (hJ n).monotone (t1 t)⟩
    have hc : Continuous fun t => (⟨J n t, hm t⟩ : Icc (J n 0) (J n 1)) := (cJ n).subtype_mk _
    have h1 : Topology.IsQuotientMap fun t => (⟨J n t, hm t⟩ : Icc (J n 0) (J n 1)) := by
      refine hc.isClosedMap.isQuotientMap hc fun s => ?_
      obtain ⟨t, ht⟩ := hsur n s s.2
      exact ⟨t, Subtype.ext ht⟩
    rw [continuousOn_iff_continuous_restrict, h1.continuous_iff]
    exact (cγ n).congr fun t => (hg n t).symm
  refine ⟨g, continuous_iff_continuousAt.2 fun s => ?_, hg, e0, e1⟩
  by_cases hs : ∃ n, s ∈ interior (Icc (J n 0) (J n 1))
  · obtain ⟨n, h⟩ := hs
    exact (near n).continuousAt (mem_interior_iff_mem_nhds.1 h)
  · have hx : g s = x₀ := by
      rcases eq_or_ne s 0 with rfl | h0
      · exact e0
      rcases eq_or_ne s 1 with rfl | h1
      · exact e1
      exfalso
      have l0 : (0 : I) < s := lt_of_le_of_ne (t0 _) h0.symm
      have l1 : s < 1 := lt_of_le_of_ne (t1 _) h1
      obtain ⟨n, h2, h3⟩ := ((j0.eventually (gt_mem_nhds l0)).and (j1.eventually (lt_mem_nhds l1))).exists
      exact hs ⟨n, mem_interior.2 ⟨Ioo (J n 0) (J n 1), Ioo_subset_Icc_self, isOpen_Ioo, h2, h3⟩⟩
    show Tendsto g (𝓝 s) (𝓝 (g s))
    rw [hx]
    intro O h
    obtain ⟨O', hO', hc, hsub⟩ := exists_mem_nhds_isClosed_subset h
    obtain ⟨n, hn⟩ := (far O' hO').exists
    have hcl : Tendsto g (𝓝[Icc (J n 0) (J n 1)] s) (𝓝 x₀) := by
      by_cases h1 : s ∈ Icc (J n 0) (J n 1)
      · have := near n s h1; rw [ContinuousWithinAt, hx] at this; exact this
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [isClosed_Icc.closure_eq])]; exact tendsto_bot
    have h2 : ∀ᶠ r in 𝓝[Icc (J n 0) (J n 1)] s, g r ∈ O := hcl h
    rw [eventually_nhdsWithin_iff] at h2
    refine mem_map.2 ?_
    filter_upwards [h2] with r hr
    by_cases h3 : r ∈ Icc (J n 0) (J n 1)
    · exact hr h3
    · exact hsub (hn r h3)

end Glue

end IGBlueprint.Lib.N49_2Fin
