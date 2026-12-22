import IGBlueprint.S27OrderData

/-!
# Boundary values of a chart that lands in a compact set (node 27.4)

`F` maps the open half disk into a compact set `K`, and `f` is continuous and injective on `K`. If
`f ∘ F` is the restriction of a map `P` that is continuous up to the real segment, then `F` extends
continuously to the real segment, with values in `K`, and the extension `extH F` satisfies
`f ∘ extH F = P`. Hence it is injective wherever `P` is.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.N27_4CapBoundary

/-- The half disk with its real segment. -/
def shoreDisk (r : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < r}

/-- Extension from the open upper half plane by limits. -/
def extH (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  open Classical in if z ∈ H then F z else limUnder (𝓝[H] z) F

theorem neBot_nhdsWithin_H {z : ℂ} (hz : 0 ≤ z.im) : (𝓝[H] z).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show closure H = {w : ℂ | 0 ≤ w.im} from InteractingSLE.closure_H]
  exact hz

theorem halfDisk_mem {r : ℝ} {z : ℂ} (hz : z ∈ shoreDisk r) : halfDisk r ∈ 𝓝[H] z :=
  inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz.2)))

/-- A continuous injective map of a compact set detects convergence. -/
theorem tendsto_of_comp {X : Type*} {l : Filter X} [l.NeBot] {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) (hi : InjOn f K) {F : X → ℂ} (hF : ∀ᶠ x in l, F x ∈ K)
    {y : ℂ} (hy : Tendsto (fun x => f (F x)) l (𝓝 y)) :
    ∃ p ∈ K, f p = y ∧ Tendsto F l (𝓝 p) := by
  have hcl : IsClosed (f '' K) := (hK.image_of_continuousOn hf).isClosed
  obtain ⟨p, hp, hpy⟩ := hcl.mem_of_tendsto hy (hF.mono fun x hx => mem_image_of_mem f hx)
  refine ⟨p, hp, hpy, hK.tendsto_nhds_of_unique_mapClusterPt hF fun q hq hcq => ?_⟩
  obtain ⟨U, hU, hUq⟩ := mapClusterPt_iff_ultrafilter.1 hcq
  have h1 : Tendsto F U (𝓝[K] q) := tendsto_nhdsWithin_iff.2 ⟨hUq, hU hF⟩
  have h2 : f q = y := tendsto_nhds_unique ((hf q hq).tendsto.comp h1) (hy.mono_left hU)
  exact hi hq hp (h2.trans hpy.symm)

variable {r : ℝ} {K : Set ℂ} {f F P : ℂ → ℂ}

theorem extH_spec (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K)
    (hFK : MapsTo F (halfDisk r) K) (hP : ContinuousOn P (shoreDisk r))
    (hFP : ∀ z ∈ halfDisk r, f (F z) = P z) {z : ℂ} (hz : z ∈ shoreDisk r) :
    extH F z ∈ K ∧ f (extH F z) = P z ∧ Tendsto F (𝓝[H] z) (𝓝 (extH F z)) := by
  haveI := neBot_nhdsWithin_H hz.1
  have hhd := halfDisk_mem hz
  have hsub : halfDisk r ⊆ shoreDisk r := fun w hw => ⟨le_of_lt hw.1, mem_ball_zero_iff.1 hw.2⟩
  have hlim : Tendsto (fun w => f (F w)) (𝓝[H] z) (𝓝 (P z)) := by
    have h1 : Tendsto P (𝓝[halfDisk r] z) (𝓝 (P z)) := (hP z hz).mono_left (nhdsWithin_mono _ hsub)
    have h2 : 𝓝[H] z ≤ 𝓝[halfDisk r] z :=
      le_inf (inf_le_left) (le_principal_iff.2 hhd)
    refine (h1.mono_left h2).congr' ?_
    filter_upwards [hhd] with w hw using (hFP w hw).symm
  obtain ⟨p, hp, hpy, ht⟩ := tendsto_of_comp hK hf hi (mem_of_superset hhd fun w hw => hFK hw) hlim
  have he : extH F z = p := by
    unfold extH
    split_ifs with hzH
    · have hzd : z ∈ halfDisk r := ⟨hzH, mem_ball_zero_iff.2 hz.2⟩
      exact hi (hFK hzd) hp ((hFP z hzd).trans hpy.symm)
    · exact ht.limUnder_eq
  rw [he]
  exact ⟨hp, hpy, ht⟩

theorem continuousOn_extH (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K)
    (hFK : MapsTo F (halfDisk r) K) (hP : ContinuousOn P (shoreDisk r))
    (hFP : ∀ z ∈ halfDisk r, f (F z) = P z) : ContinuousOn (extH F) (shoreDisk r) := by
  intro z hz
  haveI : (𝓝[shoreDisk r] z).NeBot := nhdsWithin_neBot_of_mem hz
  have hs := fun w (hw : w ∈ shoreDisk r) => extH_spec hK hf hi hFK hP hFP hw
  have hlim : Tendsto (fun w => f (extH F w)) (𝓝[shoreDisk r] z) (𝓝 (P z)) := by
    refine (hP z hz).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (hs w hw).2.1.symm
  obtain ⟨p, hp, hpy, ht⟩ := tendsto_of_comp hK hf hi
    (mem_of_superset self_mem_nhdsWithin fun w hw => (hs w hw).1) hlim
  have he : extH F z = p := hi (hs z hz).1 hp ((hs z hz).2.1.trans hpy.symm)
  change Tendsto (extH F) _ (𝓝 (extH F z))
  rwa [he]

theorem injOn_extH (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K)
    (hFK : MapsTo F (halfDisk r) K) (hP : ContinuousOn P (shoreDisk r))
    (hFP : ∀ z ∈ halfDisk r, f (F z) = P z) {T : Set ℂ} (hT : T ⊆ shoreDisk r) (hPi : InjOn P T) :
    InjOn (extH F) T := by
  intro z hz w hw he
  refine hPi hz hw ?_
  rw [← (extH_spec hK hf hi hFK hP hFP (hT hz)).2.1, ← (extH_spec hK hf hi hFK hP hFP (hT hw)).2.1, he]

/-- The closed half disk. -/
def closedHalf (s : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ s}

theorem isCompact_closedHalf (s : ℝ) : IsCompact (closedHalf s) :=
  (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)) fun _ hz => mem_closedBall_zero_iff.2 hz.2

theorem closedHalf_subset {s : ℝ} (hsr : s < r) : closedHalf s ⊆ shoreDisk r :=
  fun _ hz => ⟨hz.1, hz.2.trans_lt hsr⟩

theorem closure_halfDisk_subset (s : ℝ) : closure (halfDisk s) ⊆ closedHalf s :=
  closure_minimal (fun _ hz => ⟨le_of_lt hz.1, (mem_ball_zero_iff.1 hz.2).le⟩)
    (isCompact_closedHalf s).isClosed

/-- A path whose image converges converges in the closed half disk. -/
theorem tendsto_reading {X : Type*} {l : Filter X} [l.NeBot] {E : ℂ → ℂ}
    (hE : ContinuousOn E (shoreDisk r)) (hEi : InjOn E (shoreDisk r)) {s : ℝ} (hsr : s < r)
    {y : X → ℂ} (hy : ∀ᶠ x in l, y x ∈ closedHalf s) {z : ℂ} (hz : z ∈ closedHalf s)
    (hlim : Tendsto (fun x => E (y x)) l (𝓝 (E z))) : Tendsto y l (𝓝 z) := by
  have hsub := closedHalf_subset hsr
  obtain ⟨p, hp, hpz, ht⟩ := tendsto_of_comp (isCompact_closedHalf s) (hE.mono hsub)
    (hEi.mono hsub) hy hlim
  rwa [hEi (hsub hp) (hsub hz) hpz] at ht

end IGBlueprint.N27_4CapBoundary
