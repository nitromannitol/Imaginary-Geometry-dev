import IGBlueprint.Lib.N37_4FinBdb

/-!
# Node 37.4: one chart for a whole open boundary arc

`Fam.injOn_bdry`: the boundary values are injective. `Fam.exists_pole`: one point of the circle is not taken. `Fam.exists_map`: the
half plane is mapped onto the domain, and near an increasing image of the arc the map behaves like the given charts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H)

namespace IGBlueprint.Lib.N37_4Fin.Bd.Fam

variable {S : Set ℂ} {P : Set ℝ} {ι : Type} {A : ι → Set ℝ} {c : ι → ℂ → ℂ} {Y : ι → ℝ → ℝ} (F : Fam S P A c Y)
  {κ : ℂ → ℂ} (hκ : BijOn κ S (ball 0 1)) {b : ℝ → ℂ}
  (hb : ∀ i, ∀ p ∈ A i, map (κ ∘ c i) (𝓝[H] (Y i p : ℂ)) = 𝓝[ball 0 1] (b p))
include F hb

include hκ in
theorem injOn_bdry (hb1 : ∀ p ∈ P, ‖b p‖ = 1) : InjOn b P := by
  intro p hp q hq he
  by_contra hne
  obtain ⟨i, hpi, hqi⟩ := F.dir p hp q hq
  obtain ⟨r, hr, hi⟩ := F.inj i p hpi q hqi
  obtain ⟨r₁, hr₁, -, h1⟩ := F.reg i p hpi
  obtain ⟨r₂, hr₂, -, h2⟩ := F.reg i q hqi
  have hd : 0 < dist (Y i p : ℂ) (Y i q) := dist_pos.2 fun h => hne ((F.Ym i).injOn hpi hqi (Complex.ofReal_injective h))
  set d := dist (Y i p : ℂ) (Y i q) / 2 with hdd
  have hd0 : 0 < d := half_pos hd
  have k1 : (κ ∘ c i) '' (H ∩ ball (Y i p : ℂ) (min (min r r₁) d)) ∈ 𝓝[ball 0 1] (b p) := by
    rw [← hb i p hpi]
    exact image_mem_map (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min (lt_min hr hr₁) hd0))))
  have k2 : (κ ∘ c i) '' (H ∩ ball (Y i q : ℂ) (min (min r r₂) d)) ∈ 𝓝[ball 0 1] (b p) := by
    rw [he, ← hb i q hqi]
    exact image_mem_map (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min (lt_min hr hr₂) hd0))))
  have := neBot_D (hb1 p hp)
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, hwz⟩ := Filter.nonempty_of_mem (inter_mem k1 k2)
  have m1 := hz.2; have m2 := hw.2
  rw [mem_ball, lt_min_iff, lt_min_iff] at m1 m2
  have e1 : c i w = c i z := hκ.injOn (h2 ⟨hw.1, m2.1.2⟩) (h1 ⟨hz.1, m1.1.2⟩) hwz
  have e2 := hi z ⟨hz.1, m1.1.1⟩ w ⟨hw.1, m2.1.1⟩ e1.symm
  rw [e2] at m1
  have := dist_triangle_left (Y i p : ℂ) (Y i q) w
  linarith [m1.2, m2.2]

omit hb in
theorem exists_pole (hb1 : ∀ p ∈ P, ‖b p‖ = 1) (hinj : InjOn b P) (hop : ∀ p ∈ P, 𝓝[sphere 0 1] (b p) ≤ map b (𝓝 p)) :
    ∃ q₀ : ℂ, ‖q₀‖ = 1 ∧ ∀ p ∈ P, b p ≠ q₀ := by
  by_contra! hall
  have hnb : ∀ s : Set ℝ, IsOpen s → ∀ p ∈ P ∩ s, b p ∈ interior (b '' (P ∩ s) ∪ (sphere (0 : ℂ) 1)ᶜ) := fun s hs p hp => by
    rw [mem_interior_iff_mem_nhds]
    have h1 : b '' (P ∩ s) ∈ 𝓝[sphere 0 1] (b p) := hop p hp.1 (image_mem_map ((F.Po.inter hs).mem_nhds hp))
    obtain ⟨O, hO, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    refine mem_of_superset hO fun w hw => ?_
    by_cases h : w ∈ sphere (0 : ℂ) 1
    · exact Or.inl (h2 ⟨hw, h⟩)
    · exact Or.inr h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (F.Po.mem_nhds F.P0)
  have hpm : ∀ x : ℝ, |x| < ε → x ∈ P := fun x hx => hball (by rwa [mem_ball, Real.dist_eq, sub_zero])
  have hpos : ε / 2 ∈ P ∩ Ioi 0 := ⟨hpm _ (by rw [abs_of_pos (half_pos hε)]; linarith), half_pos hε⟩
  have hneg : -(ε / 2) ∈ P ∩ Iio 0 := ⟨hpm _ (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith), by
    show -(ε / 2) < 0; linarith⟩
  have hT := LQGMetric.JordanMap.jm_isPreconnected_sphere_diff (p := b 0) (mem_sphere_zero_iff_norm.2 (hb1 0 F.P0))
  have hmem : ∀ x ∈ P, x ≠ 0 → b x ∈ sphere (0 : ℂ) 1 \ {b 0} := fun x hx h0 =>
    ⟨mem_sphere_zero_iff_norm.2 (hb1 x hx), fun h => h0 (hinj hx F.P0 h)⟩
  obtain ⟨w, hw, hw1, hw2⟩ := hT _ _ isOpen_interior isOpen_interior (fun w hw => by
      obtain ⟨x, hx, rfl⟩ := hall w (mem_sphere_zero_iff_norm.1 hw.1)
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inr (hnb _ isOpen_Iio x ⟨hx, h⟩)
      · exact absurd (by rw [h]; rfl) hw.2
      · exact Or.inl (hnb _ isOpen_Ioi x ⟨hx, h⟩))
    ⟨_, hmem _ hpos.1 hpos.2.ne', hnb _ isOpen_Ioi _ hpos⟩ ⟨_, hmem _ hneg.1 hneg.2.ne, hnb _ isOpen_Iio _ hneg⟩
  obtain ⟨x, hx, hxw⟩ := (interior_subset hw1).resolve_right fun h => h hw.1
  obtain ⟨y, hy, hyw⟩ := (interior_subset hw2).resolve_right fun h => h hw.1
  have := hinj hx.1 hy.1 (hxw.trans hyw.symm)
  have h1 := hx.2; have h2 := hy.2
  simp only [mem_Ioi, mem_Iio] at h1 h2
  linarith

omit hb in
/-- **One chart for the whole arc.** -/
theorem exists_map : ∃ (φ : ℂ → ℂ) (g : ℝ → ℝ), DifferentiableOn ℂ φ H ∧ InjOn φ H ∧ MapsTo φ H S ∧ StrictMonoOn g P ∧
    ContinuousOn g P ∧ g 0 = 0 ∧ ∀ i, ∀ p ∈ A i, Tendsto φ (𝓝[H] (g p : ℂ)) (map (c i) (𝓝[H] (Y i p : ℂ))) := by
  obtain ⟨κ, hκ, hκd, G, hG, hGd, hl⟩ := QuantumZipper.CA.RMT.riemann_mapping_of_hasHoloSqrt F.op F.pc F.ne F.univ F.sq
  obtain ⟨b, hb, hb'⟩ := F.exists_bdry hκ hκd hG hGd hl
  have hb1 : ∀ p ∈ P, ‖b p‖ = 1 := fun p hp => (hb' p hp).1
  have hinj := F.injOn_bdry hκ hb hb1
  have hcont : ContinuousOn b P := fun p hp => by
    obtain ⟨-, N, hNo, hpN, -, h, -⟩ := hb' p hp
    exact (h.continuousAt (hNo.mem_nhds hpN)).continuousWithinAt
  obtain ⟨q₀, hq₀, hne⟩ := F.exists_pole hb1 hinj fun p hp => by
    obtain ⟨-, N, -, -, -, -, h, -⟩ := hb' p hp; exact h
  have hq0 : q₀ ≠ 0 := fun h => by rw [h, norm_zero] at hq₀; exact zero_ne_one hq₀
  set m₀ : ℝ := (mob q₀ (b 0)).re with hm₀
  set g : ℝ → ℝ := fun p => (mob q₀ (b p)).re - m₀ with hg
  have hreal : ∀ p ∈ P, mob q₀ (b p) = ((g p + m₀ : ℝ) : ℂ) := fun p hp => by
    refine Complex.ext (by simp [hg]) ?_
    rw [mob_im hq₀ (hne p hp), hb1 p hp, Complex.ofReal_im]; simp
  have hback : ∀ p ∈ P, bom q₀ ((g p : ℂ) + (m₀ : ℂ)) = b p := fun p hp => by
    rw [← Complex.ofReal_add, ← hreal p hp, bom_mob hq0 (hne p hp)]
  have hgc : ContinuousOn g P := by
    refine ContinuousOn.sub (Complex.continuous_re.comp_continuousOn fun p hp => ?_) continuousOn_const
    exact (mob_diff (hne p hp)).continuousAt.comp_continuousWithinAt (hcont p hp)
  have hgi : InjOn g P := fun p hp q hq h => hinj hp hq (by rw [← hback p hp, ← hback q hq, h])
  have hgm : StrictMonoOn g P := by
    obtain ⟨-, N, hNo, h0N, hNP, -, -, hm⟩ := hb' 0 F.P0
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hNo.mem_nhds h0N)
    have hN : ∀ x : ℝ, |x| < ε → x ∈ N := fun x hx => hball (by rwa [mem_ball, Real.dist_eq, sub_zero])
    have h1 : ε / 2 ∈ N := hN _ (by rw [abs_of_pos (half_pos hε)]; linarith)
    have h2 : -(ε / 2) ∈ N := hN _ (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
    have hmono := hm q₀ hq₀ hne h2 h1 (by linarith)
    intro p hp q hq hpq
    have hsub : Icc (min p (-(ε / 2))) (max q (ε / 2)) ⊆ P := F.Pc.out
      (by rcases min_choice p (-(ε / 2)) with h | h <;> rw [h]; exacts [hp, hNP h2])
      (by rcases max_choice q (ε / 2) with h | h <;> rw [h]; exacts [hq, hNP h1])
    have hle : min p (-(ε / 2)) ≤ max q (ε / 2) := (min_le_left _ _).trans (hpq.le.trans (le_max_left _ _))
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hle (hgc.mono hsub) (hgi.mono hsub) with h | h
    · exact h ⟨min_le_left _ _, hpq.le.trans (le_max_left _ _)⟩ ⟨(min_le_left _ _).trans hpq.le, le_max_left _ _⟩ hpq
    · have h3 := h ⟨min_le_right _ _, (by linarith : -(ε / 2) ≤ ε / 2).trans (le_max_right _ _)⟩
        ⟨(min_le_right _ _).trans (by linarith), le_max_right _ _⟩ (by linarith : -(ε / 2) < ε / 2)
      simp only [hg] at h3
      have h4 : (mob q₀ (b (-(ε / 2)))).re ≤ (mob q₀ (b (ε / 2))).re := hmono
      linarith
  have hsh : ∀ z ∈ H, 0 < (z + (m₀ : ℂ)).im := fun z hz => by
    have h : 0 < z.im := hz
    simpa using h
  refine ⟨fun z => G (bom q₀ (z + m₀)), g, ?_, ?_, ?_, hgm, hgc, sub_self _, fun i p hp => ?_⟩
  · refine hGd.comp ((bom_diff q₀).comp (differentiableOn_id.add_const _) fun z hz => im_ne (hsh z hz).le) fun z hz => ?_
    exact bom_mem hq₀ (hsh z hz)
  · intro z hz w hw h
    have h1 := hG.injOn (bom_mem hq₀ (hsh z hz)) (bom_mem hq₀ (hsh w hw)) h
    have h2 := congrArg (mob q₀) h1
    rw [mob_bom hq0 (im_ne (hsh z hz).le), mob_bom hq0 (im_ne (hsh w hw).le)] at h2
    exact add_right_cancel h2
  · exact fun z hz => hG.mapsTo (bom_mem hq₀ (hsh z hz))
  · have hpP := F.AP i hp
    have h1 : Tendsto (fun z : ℂ => bom q₀ (z + m₀)) (𝓝[H] (g p : ℂ)) (𝓝[ball 0 1] (b p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : ((g p : ℂ) + (m₀ : ℂ)) + I ≠ 0 := im_ne (by simp)
        have h3 : ContinuousAt (fun z : ℂ => bom q₀ (z + m₀)) (g p : ℂ) := by
          unfold bom
          exact ((continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sub continuousAt_const))).div
            ((continuousAt_id.add continuousAt_const).add continuousAt_const) h2
        have h4 := h3.tendsto
        simp only [hback p hpP] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using bom_mem hq₀ (hsh z hz)
    have h2 : Tendsto G (𝓝[ball 0 1] (b p)) (map (c i) (𝓝[H] (Y i p : ℂ))) := by
      rw [← hb i p hp, tendsto_map'_iff]
      refine Tendsto.congr' ?_ tendsto_map
      filter_upwards [F.ev_mem hp] with z hz using (hl hz).symm
    exact h2.comp h1

end IGBlueprint.Lib.N37_4Fin.Bd.Fam
