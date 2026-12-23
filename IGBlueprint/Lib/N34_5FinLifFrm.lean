import IGBlueprint.Lib.N34_5FinWal

/-!
# Node 34.5, step `LiftStep`: the chart of the disk at a mark

`Frame.inner`: the image of the open disk is the translated window, and no other point of the closed disk has a value there.
`fibre`: the chart of a lens has countable fibres on the closed half-plane. `mark_block`: the block of the contour in the disk of a mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ}

theorem Frame.inner {g : SphereMap} {f : ℂ → ℂ} {G : ℂ → Sph} {w v : ℝ} {T : SphereMap} {V : Set ℂ} (F : Frame g u f G w v T)
    (hg : IsUniformization g half (pt '' V)) :
    (∀ p, p ∈ f '' D ↔ p + u ∈ V) ∧ ∀ ω ∈ closure D, ∀ z ∈ D, G ω = pt (f z) → ω = z := by
  obtain ⟨t1, t2⟩ := N34_5FinDsk.coord_conf (S := H) (V := D) F.strip.1.1.1
  obtain ⟨g1, g2⟩ := N34_5FinDsk.coord_conf (S := H) (V := V) hg
  have hf : ∀ ζ ∈ H, f (localCoord T ζ) = localCoord g ζ - u := fun ζ hζ => by
    obtain ⟨ω, -, h1, h2⟩ := F.bdry _ (subset_closure (mem_image_of_mem pt hζ))
    have h3 : localCoord T ζ = ω := OnePoint.coe_injective ((t1 ζ hζ).symm.trans h1)
    rw [← h3, F.val _ (t2.2.mapsTo hζ), g1 ζ hζ] at h2
    rw [sub_eq_add_neg]
    exact OnePoint.coe_injective h2
  have hinv : IsConformalBijection (Function.invFunOn (localCoord T) H) D H :=
    InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H t2
  have hr := t2.2.surjOn.rightInvOn_invFunOn
  have hf' : EqOn f (fun ω => localCoord g (Function.invFunOn (localCoord T) H ω) - u) D := fun ω hω => by
    have := hf _ (hinv.2.mapsTo hω)
    rwa [hr hω] at this
  have hfd : DifferentiableOn ℂ f D := ((g2.1.comp hinv.1 hinv.2.mapsTo).sub_const u).congr hf'
  have hfi : InjOn f D := fun x hx y hy h => by
    rw [hf' hx, hf' hy] at h
    exact hinv.2.injOn hx hy (g2.2.injOn (hinv.2.mapsTo hx) (hinv.2.mapsTo hy) (sub_left_injective h))
  refine ⟨fun p => ⟨?_, fun hp => ?_⟩, fun ω hω z hz h => ?_⟩
  · rintro ⟨ω, hω, rfl⟩
    rw [hf' hω]
    show localCoord g _ - u + u ∈ V
    rw [sub_add_cancel]
    exact g2.2.mapsTo (hinv.2.mapsTo hω)
  · obtain ⟨ζ, hζ, h1⟩ := g2.2.surjOn hp
    exact ⟨_, t2.2.mapsTo hζ, by rw [hf ζ hζ, h1, add_sub_cancel_right]⟩
  · have hc : IsConformalBijection f D (f '' D) := ⟨hfd, hfi.bijOn_image⟩
    have hi := (InteractingSLE.isConformalBijection_invFunOn isOpen_ball hc).1.continuousOn (f z) ⟨z, hz, rfl⟩
    have hl := hfi.leftInvOn_invFunOn
    have : (𝓝[D] ω).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hω
    have h1 : Tendsto f (𝓝[D] ω) (𝓝 (f z)) := by
      have h2 : Tendsto G (𝓝[D] ω) (𝓝 (pt (f z))) := h ▸ ((F.cont ω hω).mono subset_closure)
      refine OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x hx using F.val x hx
    have h3 : Tendsto (fun x => Function.invFunOn f D (f x)) (𝓝[D] ω) (𝓝 (Function.invFunOn f D (f z))) :=
      hi.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, by filter_upwards [self_mem_nhdsWithin] with x hx using ⟨x, hx, rfl⟩⟩)
    rw [hl hz] at h3
    refine tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) (h3.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using hl hx

theorem exp_fibre (z p : ℂ) : {w : ℂ | Complex.exp w + z = p}.Countable := by
  rcases Set.eq_empty_or_nonempty {w : ℂ | Complex.exp w + z = p} with h | ⟨w₀, h₀⟩
  · rw [h]; exact countable_empty
  · refine (countable_range fun n : ℤ => w₀ + n * (2 * π * Complex.I)).mono fun w hw => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_right_cancel ((show _ = p from hw).trans (show _ = p from h₀).symm))
    exact ⟨n, hn.symm⟩

/-- The chart of a lens has countable fibres on the closed half-plane. -/
theorem fibre {l : Lens} (h : LiftOK l) (z : ℂ) (p : Sph) : {x ∈ closure half | l.chartAt z x = p}.Countable := by
  have h1 : {ζ ∈ closure H \ {0} | l.chartAt z (pt ζ) = p}.Countable := by
    refine MapsTo.countable_of_injOn (f := l.liftMap) (t := {w | Complex.exp w + z = value p}) (fun ζ hζ => ?_)
      (h.inj.mono fun ζ hζ => hζ.1) (exp_fibre z _)
    show _ = value p
    rw [← hζ.2, chart_lift h z hζ.1]; rfl
  refine ((h1.image pt).union (countable_singleton (pt 0) |>.insert pole)).mono ?_
  rintro x ⟨hx, hp⟩
  rcases eq_or_ne x pole with rfl | hne
  · exact Or.inr (Or.inl rfl)
  obtain ⟨ζ, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
  by_cases h0 : ζ = 0
  · exact Or.inr (Or.inr (by rw [h0]; rfl))
  · exact Or.inl ⟨ζ, ⟨⟨mem_clH.2 (N1_1.mem_closure_half hx), h0⟩, hp⟩, rfl⟩

/-- **The block of the contour in the disk of a mark.** -/
theorem mark_block (G : Geo k q L R c) {l : Lens} (hl : l.atWalls k (wls (L i) (R i)) .right) :
    LiftOK l ∧ Extended (l.chartAt (q i)) half (onSphere (l.window (q i))) ∧ l.orderedBlock (q i) (c.side (q i) .right) := by
  obtain ⟨E, E', a, n, hE, hE', -, -, -, hw⟩ := Pin.rays_of_geo G i
  refine ⟨(Pin.walls_of hE hE' (hw ▸ hl)).1, ?_⟩
  rcases le_or_gt k 2 with hk | hk
  · obtain ⟨h1, h2, h3, -⟩ := (G.one hk i).2 l hl
    rw [h1]
    exact ⟨h2.1.1, h3⟩
  · obtain ⟨-, h2, -, h3⟩ := (G.many hk i .right).2.2 l hl
    exact ⟨h2.1, h3⟩

end IGBlueprint.Lib.N34_5Fin
