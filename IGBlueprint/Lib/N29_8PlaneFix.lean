import IGBlueprint.Lib.N29_8PlaneUniq
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 29.8, from the plane to the fibres: a code fixes its lens

`map_eq`: if a code is in the relation with the indices of a scaled lens, then its map is the map of the lens.
`rel_unique`: then its path is the traversal of the lens, and it pulls back every field as the lens does.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo

theorem far_of_pole {ι : Type*} {G : Filter ι} {g : ι → ℂ} (h : Tendsto (fun i => pt (g i)) G (𝓝 pole)) :
    Tendsto (fun i => ‖g i‖) G atTop := by
  have h1 : Tendsto g G (comap (fun z : ℂ => (z : OnePoint ℂ)) (𝓝 OnePoint.infty)) := tendsto_comap_iff.2 h
  rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
  exact tendsto_norm_atTop_iff_cobounded.2 h1

variable {p : Seed} {θ φ : ℝ} {e e₂ : PlaneRay} {l : Lens} {n j : ℕ} {k : ℤ} {F : C(Hs, ℂ)} {A : C(Hs, ℝ)}
  {r : RawCurve} {χ : C(unitInterval, ℝ)}

/-- A traversal in the sphere, from the numbers. -/
theorem run_pt {b : Passage} {t₀ t₁ : ℝ} {χ' : ℝ → ℝ}
    (hT : Trip e₂ l b t₀ t₁ χ' (value ∘ (l.traversal b.packedLine).run)) :
    ∀ u ∈ Ioo (0 : ℝ) 1, pt (value ((l.traversal b.packedLine).run u)) = (l.traversal b.packedLine).run u := by
  intro u hu
  have h1 : (l.traversal b.packedLine).run u ≠ pole := fun h2 => (hT.trav.mem u hu).2 (by
    show value ((l.traversal b.packedLine).run u) = 0
    rw [h2]; rfl)
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
  rw [← hw]; rfl

open QuantumZipper.CA (realMobius) in
/-- **The map of the code is the map of the lens, and its path is the traversal.** -/
theorem map_eq (hc : Clean e) (hP : N29_8Geo.Pair p θ φ e e₂)
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) (hs : l.scaled) (hk : Key l n j k)
    (hF : ChartOK n j e.tipLog F) (hr : PathOK e₂.tipLog F r χ) :
    (∀ z ∈ H, ext0 F z = l.liftMap z) ∧ Curve.ofRaw r = l.transit p φ e₂.sequence := by
  obtain ⟨t₀, t₁, χ', hT⟩ := hP.trip hl
  set c := l.traversal (sheets p φ e₂.sequence 0).packedLine with hcdef
  have hV := image_eq hc hl hF hk.pt
  have hd := hP.dense hl hT
  obtain ⟨ψ, hψc, hψm, hψ, hψ0, hψ1, hψχ⟩ := exists_reclock hT hV hr hd
  have hFb : BijOn (ext0 F) H (points l.dom) := by
    refine ⟨fun z hz => ?_, hF.injOn, fun w hw => ?_⟩
    · rw [← hV, ← ext0_image]; exact mem_image_of_mem _ hz
    · rw [← hV, ← ext0_image] at hw; exact hw
  have hlb : BijOn l.liftMap H (points l.dom) := ⟨hT.ok.maps, hT.ok.inj.mono H_sub, hT.ok.surj⟩
  obtain ⟨a, b, c', d, hdet, hM⟩ := exists_mob hF.diff hFb hT.ok.diff hlb
  set S := onSet e₂.tipLog F r χ with hS
  have hψS : ∀ u ∈ S, ψ u ∈ Ioo (0 : ℝ) 1 ∧ value (c.run (ψ u)) = realMobius a b c' d (value (r u)) := by
    intro u hu
    obtain ⟨h1, h2⟩ := reads hT hV hu
    have h3 := hψ u u.2
    have h4 : ψ u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne h3.1 fun h => ?_, lt_of_le_of_ne h3.2 fun h => ?_⟩
      · have := hψχ u; rw [← h, hT.trav.zero] at this; exact h1.1.ne this
      · have := hψχ u; rw [h, hT.trav.one] at this; exact h1.2.ne this.symm
    refine ⟨h4, ?_⟩
    have h5 := hT.pos_eq h4
    rw [hψχ u] at h5
    obtain ⟨h6, h7⟩ := hM _ (value_mem hu.1).1
    refine h5.symm.trans (hT.ok.inj (Trip.pos_spec ?_).1 (H_sub h6) (h2.trans h7))
    rw [← hψχ u]; exact hT.time_mem h4
  have hne : ∀ u : unitInterval, (𝓝[S] u).NeBot := fun u =>
    mem_closure_iff_nhdsWithin_neBot.1 (hr.dense' u)
  have := hne 0; have := hne 1
  have hSH : ∀ u, ∀ᶠ v in 𝓝[S] u, value (r v) ∈ H := fun u =>
    eventually_mem_nhdsWithin.mono fun v hv => (value_mem hv.1).1
  have hψt : ∀ u, Tendsto (fun v : unitInterval => ψ v) (𝓝[S] u) (𝓝 (ψ u)) := fun u =>
    ((hψc.comp_continuous continuous_subtype_val Subtype.prop).tendsto u).mono_left nhdsWithin_le_nhds
  -- the Möbius map fixes zero and infinity
  obtain ⟨s, hs0, hsM⟩ := mob_dil hdet (F := 𝓝[S] 0) (F' := 𝓝[S] 1) (z := fun u => value (r u)) (hSH 0)
    (by
      have h1 : ContinuousAt value (r 0) := by rw [hr.start]; exact N1_1.continuousAt_value 0
      have h2 := (h1.tendsto.comp (r.continuous.tendsto 0)).mono_left (nhdsWithin_le_nhds (s := S))
      rw [hr.start] at h2; exact h2)
    (by
      have h1 := hT.trav.path 0 ⟨le_rfl, one_pos⟩
      have h2 : Tendsto (fun v : unitInterval => ψ v) (𝓝[S] 0) (𝓝[Ico 0 1] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hψ0 ▸ hψt 0, eventually_mem_nhdsWithin.mono fun v hv =>
          Ioo_subset_Ico_self (hψS v hv).1⟩
      have h3 := h1.tendsto.comp h2
      rw [hT.trav.start] at h3
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun v hv => (hψS v hv).2))
    (hSH 1)
    (by
      refine far_of_pole (((r.continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := S))).congr' ?_ |>.trans (by rw [hr.fin]))
      exact eventually_mem_nhdsWithin.mono fun v hv => (value_mem hv.1).2.symm)
    (by
      have h2 : Tendsto (fun v : unitInterval => ψ v) (𝓝[S] 1) (𝓝[<] 1) :=
        tendsto_nhdsWithin_iff.2 ⟨hψ1 ▸ hψt 1, eventually_mem_nhdsWithin.mono fun v hv => (hψS v hv).1.2⟩
      exact (hT.trav.far.comp h2).congr' (eventually_mem_nhdsWithin.mono fun v hv => by
        show ‖value (c.run (ψ v))‖ = _
        rw [(hψS v hv).2]))
  -- the scale
  have hs1 : s = 1 := by
    obtain ⟨z, hz, h1⟩ := hF.scale
    obtain ⟨w, hw, hw1, h2⟩ := hs
    rw [hk.sInf] at h2
    obtain ⟨h3, h4⟩ := hM z z.2
    have h5 : l.project (realMobius a b c' d z) = l.project w := by
      rw [h2, ← h1, ← ext0_eq (F : Hs → ℂ) z.2, h4]; rfl
    have h6 := (hc.chart hl).2.1.injOn h3 hw h5
    rw [hsM _ z.2] at h6
    have h7 := congrArg norm h6
    rw [norm_mul, hz, hw1, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_one] at h7
    exact h7
  subst hs1
  have hid : ∀ z ∈ H, realMobius a b c' d z = z := fun z hz => by rw [hsM z hz]; simp
  refine ⟨fun z hz => by rw [(hM z hz).2, hid z hz], ?_⟩
  -- the path
  have hcc : ContinuousOn c.run (Icc (0 : ℝ) 1) := N1_2.continuousOn_run _
  have hrun : ∀ u : unitInterval, r u = c.run (ψ u) := by
    have h1 : Continuous fun u : unitInterval => c.run (ψ u) :=
      (hcc.comp hψc fun u hu => hψ u hu).comp_continuous continuous_subtype_val Subtype.prop
    have h2 : closure S ⊆ {u | r u = c.run (ψ u)} := closure_minimal (fun u hu => by
      obtain ⟨h3, h4⟩ := hψS u hu
      show r u = c.run (ψ u)
      rw [← run_pt hT _ h3, h4, hid _ (value_mem hu.1).1, (value_mem hu.1).2]) (isClosed_eq r.continuous h1)
    rw [hr.dense'.closure_eq] at h2
    exact fun u => h2 (mem_univ u)
  have h1 : Curve.ofFun (c.run ∘ ψ) = Curve.ofRaw r := N1_2.ofFun_eq_ofRaw hrun
  rw [← h1, StrongMarkov.ofFun_comp' hcc hψ hψc hψm hψ0 hψ1]
  exact N1_2.ofFun_run (N4_3Rep.hasRep c)

/-- A code with the map and the argument of a lens pulls back every field as the lens does. -/
theorem fld_eq {c : Code} (h1 : ∀ z ∈ H, ext0 c.F z = l.liftMap z) (h2 : ∀ z ∈ H, ext0 c.A z = l.argument z)
    (g : PlaneField) : fld p φ c g = l.field p φ g := by
  refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => ?_) (fun z hz => ?_) _
  · show Complex.exp (ext0 c.F z) = Complex.exp (l.liftMap z)
    rw [h1 z hz]
  · simp only [h1 z hz, h2 z hz]

/-- **A code in the relation fixes its lens.** -/
theorem rel_unique {a b : RayPath} {c : Code} (hc : Clean (rayDecode a))
    (hP : N29_8Geo.Pair p θ φ (rayDecode a) (rayDecode b)) (hl : l.incident (sheets p θ (rayDecode a).sequence 0)
      (sheets p θ (rayDecode a).sequence 1)) (hs : l.scaled) (hk : Key l n j k) (h : Rel n j k a b c) :
    Curve.ofRaw c.r = l.transit p φ (rayDecode b).sequence ∧ ∀ g, fld p φ c g = l.field p φ g := by
  have hF := h.chart; have hr := h.path
  rw [log_eq hc.fine h.lineA] at hF
  rw [log_eq hP.new h.lineB] at hr
  obtain ⟨h1, h2⟩ := map_eq hc hP hl hs hk hF hr
  exact ⟨h2, fld_eq h1 (arg_eq hc hl hk h.arg hF.diff hF.injOn h1)⟩

end IGBlueprint.Lib.N29_8Plane
