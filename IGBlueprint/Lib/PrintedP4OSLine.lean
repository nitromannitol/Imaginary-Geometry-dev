import IGBlueprint.Lib.PrintedP4OSApart

/-!
# An arc of a boundary line, and a path which is apart from it

The arc is read in the chart `w ↦ (w - z₀)⁻¹`, where the far end of a line which goes to infinity is the point `0`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedRays

open Set Filter Topology IGBlueprint.Lib.N30_1Fin IGBlueprint.PrintedIV.OneSidedPaths IGBlueprint.PrintedIV.OneSidedCore

/-- The path `β` is, on `(0, 1)`, the image of the part `(0, c)` of `Y` in the chart at `z₀`, and near its inner points
the image of `Y` is `β`. -/
structure LineData (Y : ℝ → ℂ) (z0 : ℂ) (c : ℝ) (β : ℝ → ℂ) : Prop where
  pos : 0 < c
  le : c ≤ 1
  arc : ArcOf β (fun u => (Y u - z0)⁻¹) (fun r => c * r)
  cont : ContinuousOn Y (Ioo 0 1)
  loc : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ᶠ w in 𝓝 (β ρ), w ∈ (fun w => (w - z0)⁻¹) '' (Y '' Ioo 0 1) → w ∈ β '' Icc 0 1

lemma LineData.time {Y β : ℝ → ℂ} {z0 : ℂ} {c : ℝ} (B : LineData Y z0 c β) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    c * ρ ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos B.pos hρ.1, (mul_le_of_le_one_left hρ.1.le B.le).trans_lt hρ.2⟩

/-- A change of clock which is only known on an open set keeps the absence of a switch. -/
lemma noSwitch_compOn {a f : ℝ → ℝ} {r : ℝ} {U : Set ℝ} (hU : IsOpen U) (hr : r ∈ U) (ha : ContinuousOn a U)
    (ham : StrictMonoOn a U) (h : NoSwitch f (a r)) : NoSwitch (f ∘ a) r := by
  have hc : ContinuousAt a r := ha.continuousAt (hU.mem_nhds hr)
  have hl : Tendsto a (𝓝[<] r) (𝓝[<] (a r)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hr)] with v hv hvU
    exact ham hvU hr hv
  have hg : Tendsto a (𝓝[>] r) (𝓝[>] (a r)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hr)] with v hv hvU
    exact ham hr hvU hv
  exact ⟨fun c => h.1 ⟨hl.frequently c.1, hg.frequently c.2⟩, fun c => h.2 ⟨hl.frequently c.1, hg.frequently c.2⟩⟩

/-- **A path is apart from an arc of a line** if their shared stretches have finitely many ends and, off finitely many
points, a contact is inside a shared stretch or is seen from one side by a flattening of the line. -/
theorem apart_line {X α β Y : ℝ → ℂ} {g : ℝ → ℝ} {z0 : ℂ} {c : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hX : ContinuousOn X I) (hgI : MapsTo g (Ioo 0 1) I) (A : ArcOf α (fun r => (X r - z0)⁻¹) g)
    (B : LineData Y z0 c β) (hne : ∀ r ∈ I, X r ≠ z0)
    (hfr : (frontier (interior (I ∩ X ⁻¹' (Y '' Ioo 0 1)))).Finite) {Bad : Set ℂ} (hBad : Bad.Finite)
    (hc : ∀ r ∈ I, ∀ u ∈ Ioo (0 : ℝ) 1, X r = Y u → X r ∉ Bad →
      r ∈ closure (interior (I ∩ X ⁻¹' (Y '' Ioo 0 1))) ∨
        ∃ F : ℂ ≃ₜ ℂ, Flat F Y u ∧ NoSwitch (fun v => (F (X v)).im) r) : Apart α β := by
  set M : ℂ → ℂ := fun w => (w - z0)⁻¹ with hM
  have hMi : Function.Injective M := fun u v e => sub_left_inj.1 (inv_injective e)
  set S := I ∩ X ⁻¹' (Y '' Ioo 0 1) with hS
  have hpre : (fun r => (X r - z0)⁻¹) ⁻¹' (M '' (Y '' Ioo 0 1)) = X ⁻¹' (Y '' Ioo 0 1) := by
    show X ⁻¹' (M ⁻¹' (M '' (Y '' Ioo 0 1))) = _
    rw [hMi.preimage_image]
  have hov : (frontier (interior (α ⁻¹' (β '' Icc 0 1)))).Finite := by
    refine overlap_finite_of_loc A B.arc (L := M '' (Y '' Ioo 0 1)) ?_ B.loc hI hgI (by rwa [hpre])
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [B.arc.read ρ hρ]
    exact ⟨_, ⟨_, B.time hρ, rfl⟩, rfl⟩
  refine apart_of_flat A.cont B.arc.cont B.arc.inj hov (hBad.image M) fun τ hτ ρ hρ he hnb hcl => ?_
  have hα : α τ = M (X (g τ)) := A.read τ hτ
  have hβ : β ρ = M (Y (c * ρ)) := B.arc.read ρ hρ
  have hXY : X (g τ) = Y (c * ρ) := hMi (hα.symm.trans (he.trans hβ))
  have hnB : X (g τ) ∉ Bad := fun h => hnb (hα ▸ mem_image_of_mem M h)
  rcases hc (g τ) (hgI hτ) (c * ρ) (B.time hρ) hXY hnB with h1 | ⟨F, hF, hns⟩
  · refine absurd ?_ hcl
    rw [mem_closure_iff_nhds]
    intro V hV
    have hev : ∀ᶠ r in 𝓝 τ, r ∈ V ∧ r ∈ Ioo (0 : ℝ) 1 ∧
        (α r ∈ M '' (Y '' Ioo 0 1) → α r ∈ β '' Icc 0 1) := by
      refine Filter.Eventually.and hV (Filter.Eventually.and (isOpen_Ioo.mem_nhds hτ) ?_)
      have := B.loc ρ hρ
      rw [← he] at this
      exact A.cont.continuousAt.eventually this
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hN : ∀ r ∈ Ioo (τ - d) (τ + d), r ∈ V ∧ r ∈ Ioo (0 : ℝ) 1 ∧
        (α r ∈ M '' (Y '' Ioo 0 1) → α r ∈ β '' Icc 0 1) := fun r hr => hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have m1 : τ - d / 2 ∈ Ioo (τ - d) (τ + d) := ⟨by linarith, by linarith⟩
    have m2 : τ + d / 2 ∈ Ioo (τ - d) (τ + d) := ⟨by linarith, by linarith⟩
    have hle : τ - d / 2 ≤ τ + d / 2 := by linarith
    have hsub : Icc (τ - d / 2) (τ + d / 2) ⊆ Ioo (τ - d) (τ + d) := fun r hr =>
      ⟨m1.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
    have hJ : Ioo (g (τ - d / 2)) (g (τ + d / 2)) ∈ 𝓝 (g τ) :=
      Ioo_mem_nhds (A.mono (hN _ m1).2.1 hτ (by linarith)) (A.mono hτ (hN _ m2).2.1 (by linarith))
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff_nhds.1 h1 _ hJ
    have hgc : ContinuousOn g (Icc (τ - d / 2) (τ + d / 2)) := A.clock.mono fun r hr => (hN r (hsub hr)).2.1
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hle hgc (Ioo_subset_Icc_self hv1)
    set N' := Ioo (τ - d) (τ + d) ∩ g ⁻¹' interior S with hN'
    have hN'o : IsOpen N' :=
      (A.clock.mono fun r hr => (hN r hr).2.1).isOpen_inter_preimage isOpen_Ioo isOpen_interior
    have hN'W : N' ⊆ α ⁻¹' (β '' Icc 0 1) := fun s hs => by
      refine (hN s hs.1).2.2 ?_
      rw [A.read s (hN s hs.1).2.1]
      exact ⟨_, (interior_subset (s := S) hs.2).2, rfl⟩
    exact ⟨r, (hN r (hsub hr)).1, interior_maximal hN'W hN'o ⟨hsub hr, hv2⟩⟩
  · have hns' : NoSwitch (fun u => (F (X (g u))).im) τ :=
      noSwitch_compOn (f := fun v => (F (X v)).im) isOpen_Ioo hτ A.clock A.mono hns
    have hmul : ContinuousAt (fun u : ℝ => c * u) ρ := (continuous_const_mul c).continuousAt
    have hYc : ContinuousAt (fun u => Y (c * u)) ρ :=
      (B.cont.continuousAt (isOpen_Ioo.mem_nhds (B.time hρ))).comp_of_eq hmul rfl
    have hXg : ContinuousAt (fun u => X (g u)) τ :=
      (hX.continuousAt (hI.mem_nhds (hgI hτ))).comp_of_eq (A.clock.continuousAt (isOpen_Ioo.mem_nhds hτ)) rfl
    have hF' : Flat F (fun u => Y (c * u)) ρ := ⟨hF.1, hmul.eventually hF.2⟩
    obtain ⟨F', h1, h2⟩ := flat_inv (z0 := z0) (p := X (g τ)) (α := fun u => X (g u)) (β := fun u => Y (c * u))
      hXg hYc rfl hXY.symm (hne _ (hgI hτ)) hF' hns'
    have eα : ∀ᶠ u in 𝓝 τ, (X (g u) - z0)⁻¹ = α u := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
      exact (A.read u hu).symm
    have eβ : ∀ᶠ u in 𝓝 ρ, (Y (c * u) - z0)⁻¹ = β u := by
      filter_upwards [isOpen_Ioo.mem_nhds hρ] with u hu
      exact (B.arc.read u hu).symm
    refine ⟨F', ⟨?_, ?_⟩, noSwitch_congr (eα.mono fun u hu => ?_) h2⟩
    · rw [B.arc.read ρ hρ]; exact h1.1
    · filter_upwards [h1.2, eβ] with u hu hu'
      rw [← hu']; exact hu
    · show (F' ((X (g u) - z0)⁻¹)).im = (F' (α u)).im
      rw [hu]

/-- **A closed set into which no time enters from the left without staying has at most one end of an interval.** -/
theorem frontier_interior_of_persists {S : Set ℝ} (hS : IsClosed S)
    (h : ∀ t : ℝ, (∀ᶠ r in 𝓝[<] t, r ∈ S) → ∀ᶠ r in 𝓝[>] t, r ∈ S) : (frontier (interior S)).Subsingleton := by
  have up : ∀ p ∈ interior S, Ici p ⊆ S := by
    intro p hp
    by_contra hn
    obtain ⟨x, hx, hxS⟩ := not_subset.1 hn
    set T := Ici p \ S with hT
    have hTne : T.Nonempty := ⟨x, hx, hxS⟩
    have hTb : BddBelow T := ⟨p, fun t ht => ht.1⟩
    set c := sInf T with hcT
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    have hpc : p < c := by
      have : p + d ≤ c := le_csInf hTne fun t ht => by
        by_contra hlt
        rw [not_le] at hlt
        refine ht.2 (interior_subset (hball ?_))
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [show p ≤ t from ht.1]
      linarith
    have hIco : ∀ r, p ≤ r → r < c → r ∈ S := fun r hr hrc => by
      by_contra hrS
      exact absurd (csInf_le hTb ⟨hr, hrS⟩) (not_le.2 hrc)
    have hl : ∀ᶠ r in 𝓝[<] c, r ∈ S := by
      filter_upwards [Ioo_mem_nhdsLT hpc] with r hr
      exact hIco r hr.1.le hr.2
    have hcS : c ∈ S := hS.mem_of_tendsto (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio c))) hl
    have hn' : ∀ᶠ r in 𝓝 c, r ∈ S := by
      rw [← nhdsLT_sup_nhdsGE c, ← nhdsGT_sup_nhdsWithin_singleton, eventually_sup, eventually_sup]
      exact ⟨hl, h c hl, by rw [nhdsWithin_singleton]; exact hcS⟩
    obtain ⟨e, he, hball'⟩ := Metric.eventually_nhds_iff.1 hn'
    obtain ⟨t, ht, hte⟩ := exists_lt_of_csInf_lt hTne (show sInf T < c + e by rw [← hcT]; linarith)
    refine ht.2 (hball' ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [csInf_le hTb ht]
  have key : ∀ x ∈ frontier (interior S), ∀ y ∈ frontier (interior S), ¬ x < y := by
    intro x hx y hy hxy
    rw [isOpen_interior.frontier_eq] at hx hy
    obtain ⟨p, hpy, hp⟩ := mem_closure_iff_nhds.1 hx.1 _ (Iio_mem_nhds hxy)
    exact hy.2 (interior_maximal (fun r hr => up p hp (mem_Ioi.1 hr).le) isOpen_Ioi hpy)
  intro x hx y hy
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

end IGBlueprint.PrintedIV.OneSidedRays
